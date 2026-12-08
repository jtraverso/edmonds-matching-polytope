# Sparse positive semidefinite cones and matching polytopes

**Juan Pablo Traverso Gianini · Paper II · Draft 0.4 · December 8, 2026**

For a normalized sparse positive semidefinite matrix, when does squaring its entries on the edges generate the matching polytope? After taking the convex hull, equality holds exactly for triangle-free graphs. Before taking the hull, equality holds exactly for disjoint unions of stars, including isolated vertices.

¿Cuándo generan el politopo de emparejamientos los cuadrados de las entradas sobre las aristas de una matriz semidefinida positiva dispersa normalizada? Al tomar la envolvente convexa, la igualdad vale exactamente para los grafos libres de triángulos. Antes de tomarla, vale exactamente para las uniones disjuntas de estrellas, incluidos los vértices aislados.

| | English | Español |
|---|---|---|
| Manuscript · Manuscrito | [PDF](manuscript/paper-ii-en.pdf) · [TeX](manuscript/paper-ii-en.tex) · [Markdown](manuscript/paper-ii-en.md) | [PDF](manuscript/paper-ii-es.pdf) · [TeX](manuscript/paper-ii-es.tex) · [Markdown](manuscript/paper-ii-es.md) |
| Formal companion · Companion de formalización | [PDF](companion/companion-ii-en.pdf) · [TeX](companion/companion-ii-en.tex) · [Markdown](companion/companion-ii-en.md) | [PDF](companion/companion-ii-es.pdf) · [TeX](companion/companion-ii-es.tex) · [Markdown](companion/companion-ii-es.md) |

## Verification · Verificación

The audited revision passed 72 declaration queries. The companion gives the axiom list for each declaration, the mathematical scope, and commands for replay. La revisión auditada pasó 72 consultas de declaraciones. El companion identifica los axiomas de cada una, su alcance matemático y los comandos de reproducción. [Lean source](https://github.com/jtraverso/edmonds-matching-polytope/tree/94dd85abf873f58861bb0ab5bd24a83079c7a149) · [CI](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48160615956) · [Transcript](verification/axiom-audit-72.txt) · [Checkpoint](CHECKPOINT.md)

The worked examples use exact rational arithmetic. The checksum manifest covers the bilingual documents, figures, audit transcripts, and supporting scripts. Los ejemplos utilizan aritmética racional exacta. El manifiesto contiene las sumas de comprobación de los documentos bilingües, las figuras, las auditorías y los scripts. [Examples](verification/check_examples.py) · [Checksums](verification/SHA256SUMS)

A clean checkout of the certified commit can be checked offline with `python verification/check_lean_snapshot.py --source /path/to/checkout`. Add `--observed path/to/lean-output.txt` to compare a fresh Lean transcript declaration by declaration. Una copia limpia de la revisión certificada permite repetir la comparación sin conexión. [Source archive](https://github.com/jtraverso/edmonds-matching-polytope/archive/94dd85abf873f58861bb0ab5bd24a83079c7a149.zip)

## Series · Serie

Paper I establishes the adaptive dual formula applied in §6. El Paper I demuestra la fórmula dual adaptativa utilizada en la sección 6. [Paper I, Preprint 1.0.1](https://doi.org/10.5281/zenodo.24973117)

## Reproduction · Reproducción

From this directory, run `python reproducibility/draw_path.py`, `python reproducibility/build_manuscripts.py`, and `python reproducibility/build_companions.py` to regenerate the figure and the four PDFs. The scripts use Python 3, NumPy, Matplotlib, Pandoc, XeLaTeX, Latin Modern, and the English and Spanish Babel resources. The standalone TeX manuscript sources resolve their figure relative to the manuscript directory. Desde este directorio, los tres comandos regeneran la figura y los cuatro PDF. Los fuentes TeX resuelven la figura a partir de la carpeta del manuscrito.

To verify the archived files, use `sha256sum -c verification/SHA256SUMS` in this directory. Para verificar los archivos, ejecute ese mismo comando desde este directorio.
