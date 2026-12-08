"""Render the two formal companions. Requires Pandoc, XeLaTeX and the series fonts."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from build_manuscripts import AUTHOR, HERE, ROOT, pandoc, prepare_inlines


def linked_pdf(node):
    if isinstance(node, list):
        return [linked_pdf(v) for v in node]
    if not isinstance(node, dict):
        return node
    if node.get("t") == "Link":
        url = node["c"][-1][0]
        if url.startswith("../manuscript/") and url.endswith(".md"):
            node["c"][-1][0] = url[:-3] + ".pdf"
    return {k: linked_pdf(v) for k, v in node.items()}


def build(lang):
    folder = ROOT / "companion"
    md = folder / f"companion-ii-{lang}.md"
    raw = pandoc(["-f","markdown+tex_math_dollars","-t","json"], md.read_bytes())
    doc = linked_pdf(prepare_inlines(json.loads(raw)))
    blocks = doc["blocks"]
    title = blocks[0]["c"][2]
    def to_tex(parts):
        return pandoc(["-f","json","-t","latex","--no-highlight","--wrap=none"],
                      json.dumps({**doc, "blocks": parts}).encode()).decode()
    front = to_tex([{"t":"Plain","c":title}]).strip()
    byline = to_tex([blocks[1]]).strip()
    for block in blocks[2:]:
        if block["t"] == "Header":
            block["c"][0] -= 1
    tex = (HERE / "layout" / f"series_{lang}.tex").read_text()
    tex += r"""
\usepackage{unicode-math}
\setmathfont{Latin Modern Math}
\raggedbottom
\widowpenalty=7000 \clubpenalty=7000
"""
    tex += r"\hypersetup{colorlinks=true,allcolors=blue!32!black,pdfauthor={" + AUTHOR + r"},pdftitle={Paper II - Formal companion ("+lang+r")}}" + "\n"
    tex += r"\begin{document}\begin{center}{\LARGE\bfseries "+front+r"\par}\medskip "+byline+r"\end{center}"+"\n"
    tex += to_tex(blocks[2:]) + r"\end{document}"+"\n"
    md.with_suffix(".tex").write_text(tex)
    env = {**os.environ, "SOURCE_DATE_EPOCH":"1796688000","FORCE_SOURCE_DATE":"1","TZ":"UTC"}
    with tempfile.TemporaryDirectory() as out:
        for _ in range(2):
            cmd = ["xelatex","-halt-on-error","-interaction=nonstopmode",f"-output-directory={out}",md.with_suffix(".tex").name]
            p = subprocess.run(cmd, cwd=folder, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if p.returncode:
                raise RuntimeError(p.stdout.decode(errors="replace")[-6000:])
        log = (Path(out)/md.with_suffix(".log").name).read_text()
        for line in log.splitlines():
            if "Overfull" in line or "Missing character" in line:
                print(md.name,line)
        shutil.copyfile(Path(out)/md.with_suffix(".pdf").name,md.with_suffix(".pdf"))


if __name__ == "__main__":
    for language in ("en","es"):
        build(language)
