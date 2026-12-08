# PSD–Edmonds Paper II — checkpoint 2026-12-08

## Source and dependency contract

- Independent research branch: research/psd-edmonds-paper-ii (original Edmonds main and the Paper I freeze remain untouched).
- Imported Edmonds proof: 6198b8314ac88a5638120fcf15d5b58c024caaab, MatchingPolytope.edmonds_matching_polytope.
- Toolchain: Lean v4.35.0-rc3; Mathlib c55e6e786f49471c72fbddbec5415808896aec1e. No cross-toolchain imports of Paper I.
- First formal candidate: 5404186e98df47e2ec5eeeb9a77eb3b85ede4003. [CI run 48128850993](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48128850993): PSDMoments and imported Edmonds Matching compiled, PSDMatrix failed on API/coercion elaboration; no new axiom audit was reached.
- Matrix repair: 99fec83237a47fa9a02603b520ad0743fc53ba99; [CI run 48129705332](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48129705332) started. Fixes spectral API, explicit finite trace sums and subtype coercions; no mathematical statement changed. Second CI completed with two remaining PSDMatrix elaboration errors (spectral nonnegativity as set membership, nested subtype sums). The first/third moment module and imported Edmonds theorem built. Both remaining reported errors are addressed at ee4091ef4e03fe64e4a71a4c38e6a04c3da8ebc8; full certification OPEN.
- Mathematical manuscript: [manuscript-en.md](manuscript-en.md), Draft 0.3. No release, DOI deposit, Palomar submission or publication.

## MATH — closed arguments, pending independent review

1. Finite first/third-moment lemma: each eigenvalue >= -1, moments one and three zero imply sum of squares <= 2 min(n_positive,n_negative) <= 2 floor(n/2). Two pointwise cubic polynomial certificates, exact factorizations in manuscript.
2. PSD correction on triangle-free support: local degree via e_i - row_i test; odd sets via applying the moment bound to every principal submatrix.
3. Every matching incidence vector is realized by its 0-1 adjacency correction; convex hull equality by Edmonds.
4. Triangle obstruction: all-ones 3x3 block proves necessity of triangle freedom.
5. Weighted exact quadratic optimization (arbitrary real weights), maximum Frobenius mass = 2 matching number.
6. All absolute powers r >= 2 preserve the convex hull; 2 is sharp uniformly (two-leaf star).

## Historical candidate inventory (superseded by core certification below)

- MatchingPolytope/PSDMoments.lean: two scalar polynomial certificates, finite moment bound.
- MatchingPolytope/PSDMatrix.lean: spectral trace powers, eigenvalue lower bound, trace moments, local degree, principal submatrix bound.
- MatchingPolytope/PSDEdmonds.lean: graph support, edge-square map, row and internal-edge counting via the existing Multi.sum_degree, genuine matching polytope membership, matching realization and convex hull identity.
- MatchingPolytope/PSDConsequences.lean: candidate proof of triangle obstruction and equivalence, and weighted optimum transfer. Added separately at abd15fe5dba2b6c9e568f62feaa4914867e2b23c; not yet part of the core audit target.
- MatchingPolytope/PSDAudit.lean: 22 explicit #print axioms queries. CI rejects any axiom beyond propext, Classical.choice, Quot.sound, and missing declarations.
- .github/workflows/psd-edmonds.yml: targeted build and audit; no build on Paper I.

## Historical gates (core closed; extension remains open)

- Obtain actual Lean build and exact audit output; fix any elaboration errors and repeat targeted CI. No new declaration may be marked CERT until this succeeds.
- Compile and audit the candidate triangle obstruction/necessity and weighted optimum transfer, then formalize the real-power consequences if included in the full-formalization scope. The power threshold remains MATH only; the new consequences module remains candidate.
- Independent mathematical review and bibliographic priority search.
- Keep Paper I, Edmonds main branch and historical Palomar records unchanged.

## Core certification — 22/22 PASS

Immutable certified source 79bc30742981f888164f8c392877da69547a3a39. CI [48133333882](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48133333882) completed successfully (8968 build tasks). All 22 distinct queries printed exactly [propext, Classical.choice, Quot.sound]. The main theorem `PSDEdmonds.psdSquares_convexHull_eq_matchingPolytope` is CERT, including every blossom inequality and the converse matching realization. Exact log retained in [axiom-audit-22.txt](axiom-audit-22.txt). The third CI compiled PSDMatrix; the fourth fixed Sym2 quotient elaboration, G.irrefl, convexHull_min and PSD sum normalization. No placeholders or imported Challenge theorem.

## Full-paper extension — candidate

Expanded audit to 42 queries at 52d4104e5ce93944288ddcf86781240461258caa. Includes the triangle binary witness, iff characterization, attained weighted optimizer, downward closure, real powers, two-leaf-star counterexample and sharp uniform threshold. CI [48134097372](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48134097372) started, result OPEN. The core certificate remains valid independently. Paper I and original Edmonds main unchanged; no release or DOI deposit.

## Extension round 2 — 45-query gate

The fifth build 48134097372 rebuilt the certified core and stopped in PSDConsequences.lean at a single numerical normalization goal 2 = 1 + 1. All other reported diagnostics in that module were linter warnings. Corrected by norm_num at fad1236e2ac7a5caf42a4ff0f51f456445b56f21. PSDPowers, PSDSharpness and PSDFrobenius remain candidates pending their compilation. Extended audit now has 45 declarations at d6d0264c3e3a6e5b2355714be59bd8ed9a1a6eb4; CI [48134628334](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48134628334) observed in progress. Draft 0.2 records the immutable certified core and the distinction between CERT and OPEN. No new claim of full-paper certification. Remaining gates: actual 45-query audit, independent review and bibliographic priority search. The auxiliary l1 inequality in Section 6 remains a mathematical consequence.

## Draft 0.3 — mathematical and editorial review

Manuscript revision 6fc15f83acee70c983ac391dd1e85858500db145. All three reviewer extensions are proved mathematically: classification for every positive real exponent (for 0<r<2 precisely maximum degree <=1), equality of the unconvexified squared image with the matching polytope precisely on star forests, and equality in the stronger inertia bound with exact odd-set saturation multiplicities. The latter also gives rank (|S|+1)/2 of the normalized PSD block. Section 6 derives B_ad <= 2 sqrt(m nu) from Paper I's Theorem 10.1 and the quadratic optimization theorem. Editorial conventions are aligned with Paper I, including MSC, keywords, section-based statement/equation numbering, acknowledgments and AI disclosure. Eight cited references, including Deaett (2011), Balla–Letzter–Sudakov (2020), Lu–Wu–Zhou (arXiv:2610.22902, 2026, Corollary 5.1, weak-support rank convention), and Stephen–Tunçel (1999). The priority search is preliminary; no definitive novelty claim.

Formal F1: separate candidate PSDInertia.lean, revision c9a2190a28865d76e52d9213f34fe2bece24e15c, explicitly states the min(positive count, negative count) bound and its equality criterion. It is not in the 45-query audit yet. The original 22-declaration CERT pin 79bc307 remains intact. The sixth CI built PSDConsequences and PSDPowers and stopped on the decidability of NoTriangle twoLeafStar; the seventh CI 48142696999 built PSDSharpness after unfolding NoTriangle and stopped on a real-valued incidence sum rewrite in PSDFrobenius. The next repair c19929207d8057fcf3a9e29efe86bea35e044e0a replaces the rewrite with the filtered constant sum. CI [48143552133](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48143552133) observed in progress. F2 is included in the 45-query gate; F3: exact dependency sets are recorded for the 22 certified declarations, and any further exact-set claim requires reading the new audit output. The full small-exponent per-graph classification, star-forest characterization, and matrix/blossom rigidity require further formal proof beyond the existing gate. No release, DOI deposit, Palomar submission, or Paper I changes.
