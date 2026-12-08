# Paper II · Research checkpoint · Draft 0.4

Juan Pablo Traverso Gianini · December 8, 2026

The audited Lean revision is `94dd85abf873f58861bb0ab5bd24a83079c7a149`. The verification run passed 72 explicit, distinct axiom queries. Of these, 71 printed `[propext, Classical.choice, Quot.sound]`. Every other dependency set appears verbatim below. [Audited source](https://github.com/jtraverso/edmonds-matching-polytope/tree/94dd85abf873f58861bb0ab5bd24a83079c7a149) · [Verification run](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48160615956) · [Exact transcript](verification/axiom-audit-72.txt)

- `[propext, Quot.sound]` — `PSDEdmonds.twoLeafStar_noTriangle`.

## Mathematical scope

Theorem 1.1 identifies the matching polytope with the convex hull of the squared entries of a normalized sparse PSD matrix exactly on triangle-free graphs. Lemma 2.1 bounds the second moment by twice the smaller inertia count. Its equality case determines the multiplicities in a saturated odd principal block. Sections 5 and 6 treat optimal matching realizations, every positive exponent, star forests, and the adaptive budget of Paper I. The companion records the Lean statement at each point of this argument. The figure in §5 gives the exact raw and convexified sections of the four-vertex path.

The audit covers Theorem 1.1 in both directions, the inertia bound and its equality criterion in Lemma 2.1, and the spectrum, cubic identity, and shifted rank in Proposition 3.1. It includes weighted attainment, the Frobenius maximum, the full positive-exponent classification (Theorem 5.2), and the squared-image characterization (Theorem 5.3). The formal statement of Theorem 5.3 uses the equivalent local condition that each edge has an endpoint of degree at most one. For Corollary 6.1 the audited statements bound the ordered entrywise absolute sum by $2\sqrt{m\nu(G)}$. Identifying its maximum with the adaptive budget uses the dual formula in Paper I, as explained in §6 of the manuscript.


## Traceability

- [First core certificate, 22 queries](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48133333882), revision `79bc30742981f888164f8c392877da69547a3a39`.
- [Independent 51-query certificate](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48159905948), revision `850420611e791307301d91276be125b9a0ca7d6f`. The two-leaf star triangle-freeness declaration uses propositional extensionality and quotient soundness. The other 50 use all three listed axioms.
- [Draft 0.3 checkpoint](https://github.com/jtraverso/edmonds-matching-polytope/blob/27a5400d2393c3e1a276f92dbfff5ce86270b324/preprints/PSD-EDMONDS-II/CHECKPOINT.md) and [historical Edmonds development](https://github.com/jtraverso/edmonds-matching-polytope/tree/6198b8314ac88a5638120fcf15d5b58c024caaab).
- Lean 4.35.0-rc3 and mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`.
- [Exact finite examples](verification/examples.txt), [document checks](verification/document-checks.txt), [SHA-256 manifest](verification/SHA256SUMS), and [literature comparison](verification/related-work.md).
