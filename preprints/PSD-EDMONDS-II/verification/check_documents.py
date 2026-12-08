"""Check bilingual documents and their relative links. Requires PyMuPDF."""
from hashlib import sha256
from pathlib import Path
import re

import fitz

ROOT = Path(__file__).resolve().parents[1]


def check_pair(name, directory):
    tags = {}
    names = {}
    for lang in ("en","es"):
        src = ROOT / directory / f"{name}-ii-{lang}.md"
        md = src.read_text()
        tex = src.with_suffix(".tex").read_text()
        assert "AUDITPLACEHOLDER" not in md and "AUDITPLACEHOLDER" not in tex
        targets = re.findall(r'\]\(([^)\s]+)\)', md)
        for target in targets:
            if not re.match(r'^[a-z][a-z0-9+.-]*:', target) and not target.startswith('#'):
                assert (src.parent / target.split('#')[0]).is_file(), (src,target)
        tags[lang] = re.findall(r'\\tag\{([\d.]+)\}',md)
        assert len(tags[lang]) == len(set(tags[lang]))
        names[lang] = re.findall(r'`([A-Za-z]\w*_[a-zA-Z_]\w*)`',md)
        with fitz.open(src.with_suffix(".pdf")) as pdf:
            text = '\n'.join(p.get_text() for p in pdf)
            assert "??" not in text and "\ufffd" not in text and len(pdf)>1
            assert all(tag in text for tag in tags[lang])
            print(f"{src.stem}: {len(pdf)} pages, {len(tags[lang])} equation tags, {len(targets)} Markdown links")
    assert tags['en'] == tags['es']
    if directory == 'companion':
        assert names['en'] == names['es']


def check_manifest():
    lines = (ROOT / 'verification' / 'SHA256SUMS').read_text().splitlines()
    seen = set()
    for line in lines:
        expected, name = line.split('  ',maxsplit=1)
        assert name not in seen
        seen.add(name)
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    print(f"SHA-256 manifest: {len(seen)} matching files")


if __name__ == '__main__':
    check_pair('paper','manuscript')
    check_pair('companion','companion')
    check_manifest()
