# Formal companion to *Sparse positive semidefinite cones and matching polytopes*

**Juan Pablo Traverso Gianini · Paper II · Research draft 0.4 · December 8, 2026**

## 1. From the manuscript to the formal statements

The vertices form a finite type $V$. An unordered edge is an element of the edge set of the simple graph $G$, so a vector of edge weights has one coordinate per edge. The matrix $A$ in Lean denotes the correction $Y$ of the paper. Its hypotheses are Hermitian symmetry over the reals, positive semidefiniteness of $I+A$, and the condition `Supported G A`. The last condition forces a zero diagonal and permits zero on every edge. The subtype representing a principal block also admits the empty set. [Manuscript in English](../manuscript/paper-ii-en.md)

**Theorem 1.1.** The proof begins with two scalar inequalities, one for each sign of an eigenvalue. Summation cancels the first and third moments. On each odd principal block, the resulting trace bound counts both orientations of every internal edge. The degree bound comes from a separate quadratic-form calculation on a single row. These estimates put the squared edge vector in the matching polytope. In the opposite direction, the adjacency matrix of each matching gives a feasible correction with the prescribed zero–one squared entries. The development imports the historical theorem `MatchingPolytope.edmonds_matching_polytope` to identify the convex hull of matching vectors with the linear inequalities. [Edmonds source](https://github.com/jtraverso/edmonds-matching-polytope/tree/6198b8314ac88a5638120fcf15d5b58c024caaab)

**Lemma 2.1 and Proposition 3.1.** The counts of strictly positive and strictly negative eigenvalues include multiplicities. Equality in the inertia bound forces the spectrum into $\{-1,0,1\}$ by the zeros of the scalar slack at each index. For a saturated odd block of order $2k+1$, its zero trace gives equal positive and negative multiplicities. Its second moment gives their common value $k$. Thus one eigenvalue is zero. Adding the identity shifts the spectrum to $0,1,2$, with multiplicities $k,1,k$, respectively. The rank of the shifted block is $k+1$. Section 2 identifies which parts of this argument have named audit entries.

**Corollary 5.1 and Theorem 5.2.** A single matching attains the linear objective on the matching polytope and on the squared PSD image, also when some weights are negative. Taking unit weights and counting each edge twice converts the squared Frobenius norm into twice the cardinality of a maximum matching. For $r\ge2$, the coordinate power decreases every feasible squared coordinate in $[0,1]$ and fixes each matching vector. Below two, two adjacent edges give a feasible correction whose powered coordinates violate the shared vertex's degree inequality. In maximum degree at most one, the two-by-two blocks realize the full edge cube independently.

**Theorem 5.3 and Corollary 6.1.** On a star the squared image is a simplex. A path on four distinct vertices gives a midpoint of two matchings whose squared edge entries cannot be realized. This obstruction applies even when the path has a chord, because the other edge coordinates of the midpoint vanish. The adaptive estimate in §6 combines the Frobenius maximum with Cauchy–Schwarz and the dual formula in Paper I. The Lean developments of the two papers have separate toolchain pins.

## 2. Verification and declaration index

The index records 72 distinct declarations from the successful verification run at commit `94dd85abf873f58861bb0ab5bd24a83079c7a149`. The environment pairs Lean 4.35.0-rc3 with mathlib revision `c55e6e786f49471c72fbddbec5415808896aec1e`. Exactly 71 declarations use all three of propositional extensionality, classical choice, and quotient soundness. The proof that the two-leaf star is triangle-free uses only `propext` and `Quot.sound`. [Source](https://github.com/jtraverso/edmonds-matching-polytope/tree/94dd85abf873f58861bb0ab5bd24a83079c7a149) · [Build and audit](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48160615956) · [Exact transcript](../verification/axiom-audit-72.txt)

The audit covers Theorem 1.1 in both directions, the inertia bound and its equality criterion in Lemma 2.1, and the spectrum, cubic identity, and shifted rank in Proposition 3.1. It includes weighted attainment, the Frobenius maximum, the full positive-exponent classification (Theorem 5.2), and the squared-image characterization (Theorem 5.3). The formal statement of Theorem 5.3 uses the equivalent local condition that each edge has an endpoint of degree at most one. For Corollary 6.1 the audited statements bound the ordered entrywise absolute sum by $2\sqrt{m\nu(G)}$. Identifying its maximum with the adaptive budget uses the dual formula in Paper I, as explained in §6 of the manuscript.

All names below belong to the namespace `PSDEdmonds`. Under each module heading, the printed list applies to every declaration in that group.

### PSDMoments

Axioms `[propext, Classical.choice, Quot.sound]`.

`square_le_positive_indicator`, `square_le_negative_indicator`, `moment_square_bound`.

### PSDMatrix

Axioms `[propext, Classical.choice, Quot.sound]`.

`trace_pow_eq_sum_eigenvalues`, `eigenvalue_ge_neg_one`, `trace_square_bound`, `trace_cube_zero_of_triple_zero`, `trace_square_eq_entry_square`, `entry_square_bound`, `row_square_bound`, `principal_entry_square_bound`.

### PSDEdmonds

Axioms `[propext, Classical.choice, Quot.sound]`.

`supported_triple_zero`, `edgeSquare_pair`, `edgeSquare_nonneg`, `row_eq_inner_cut`, `row_eq_cut`, `double_inner_edges`, `squares_mem_matchingPolytope`, `convex_psdSquares_subset`, `psd_one_add_of_row_sum_le_one`, `matchingVectors_subset_psdSquares`, `psdSquares_convexHull_eq_matchingPolytope`.

### PSDConsequences

Axioms `[propext, Classical.choice, Quot.sound]`.

`triangle_binary_witness`, `triangle_obstruction`, `psdSquares_convexHull_eq_iff`, `weightValue_smul_add`, `matching_optimizer_is_psd_optimizer`, `matchingVectors_finite`, `exists_common_weighted_optimizer`.

### PSDPowers

Axioms `[propext, Classical.choice, Quot.sound]`.

`matchingPolytope_downward`, `matchingPolytope_coordinate_le_one`, `matchingVectors_binary`, `square_rpow_eq_abs_rpow`, `binary_fixed_by_power`, `matchingVectors_subset_powerVectors`, `powerVectors_subset_matchingPolytope`, `power_convexHull_eq_matchingPolytope`, `power_convexHull_eq_iff`, `half_power_mass_gt_one`.

### PSDSharpness

Axioms `[propext, Quot.sound]`.

`twoLeafStar_noTriangle`.

Axioms `[propext, Classical.choice, Quot.sound]`.

`twoLeafStar_power_obstruction`, `power_threshold_uniform`.

### PSDFrobenius

Axioms `[propext, Classical.choice, Quot.sound]`.

`trace_square_eq_twice_edge_square`, `sum_incidence_eq_card`, `exists_matching_trace_optimizer`.

### PSDInertia

Axioms `[propext, Classical.choice, Quot.sound]`.

`positiveCount_cast`, `negativeCount_cast`, `moment_square_bound_inertia`, `positive_slack_zero_iff`, `negative_slack_zero_iff`, `moment_square_eq_inertia_iff`.

### PSDBlossom

Axioms `[propext, Classical.choice, Quot.sound]`.

`odd_moment_saturation`, `cube_eq_self_of_trinary_spectrum`, `saturated_blossom_cube_eq`, `blossom_saturation_iff_spectrum`.

### PSDClassification

Axioms `[propext, Classical.choice, Quot.sound]`.

`all_edges_matchingVector_of_degree_le_one`, `embedded_two_leaf_power_obstruction`, `power_convexHull_eq_iff_degree`, `power_convexHull_classification`.

### PSDStarSufficiency

Axioms `[propext, Classical.choice, Quot.sound]`.

`noTriangle_of_leaf_endpoint`, `psd_one_add_of_leaf_endpoint`, `psdSquares_eq_of_leaf_endpoint`.

### PSDRawPath

Axioms `[propext, Classical.choice, Quot.sound]`.

`saturated_row_mulVec`, `embedded_three_edge_path_obstruction`.

### PSDStarClassification

Axioms `[propext, Classical.choice, Quot.sound]`.

`leaf_endpoint_of_psdSquares_eq`, `psdSquares_eq_iff_leaf_endpoint`.

### PSDDegreeOne

Axioms `[propext, Classical.choice, Quot.sound]`.

`matchingPolytope_eq_unitCube_of_degree_le_one`, `powerVectors_eq_unitCube_of_degree_le_one`.

### PSDBlossomRank

Axioms `[propext, Classical.choice, Quot.sound]`.

`rank_one_add_of_trinary_spectrum`, `saturated_blossom_shifted_rank`.

### PSDAdaptiveBound

Axioms `[propext, Classical.choice, Quot.sound]`.

`sum_abs_eq_twice_edge_abs`, `exists_matching_entrywise_bound`.

## 3. Reproducing the checks

With the pinned Lean toolchain, run the commands below in the repository at the audited revision. The first command retrieves mathlib's compiled dependencies. The second builds the imported modules. The last invokes Lean on the audit source and prints the axiom dependencies of the named declarations.

```sh
lake exe cache get
lake build MatchingPolytope.PSDAudit
lake env lean MatchingPolytope/PSDAudit.lean
```

A separate Python script checks the four cubic identities with rational arithmetic, enumerates all 1,100 labelled graphs of orders zero through five, and tests 289 rational points in the section of the four-vertex path drawn in the paper. Among the enumerated graphs, 440 are triangle-free, 148 are star forests, and 44 have maximum degree at most one. At the midpoint in Figure 1 the determinant of $I+Y$ is $-1/4$ for every choice of signs. These finite checks illustrate the distinctions among the graph classes and give exact test cases for the figure. [Script](../verification/check_examples.py) · [Output](../verification/examples.txt)
