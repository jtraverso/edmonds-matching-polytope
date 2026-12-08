# Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Research article · Draft 0.3 · December 8, 2026**

## Abstract

Let $G$ be a finite simple graph and let $Y$ range over real symmetric matrices supported on its edges, with $I+Y$ positive semidefinite (PSD). The convex hull of the vectors of squared edge entries is the matching polytope of $G$ if and only if $G$ is triangle-free. The main ingredient is an inertia-sensitive spectral moment inequality: for real numbers $\lambda_i\ge-1$ with vanishing first and third moments, their squared sum is at most twice the smaller of the positive and negative multiplicities, with equality precisely when every $\lambda_i$ belongs to $\{-1,0,1\}$. Applied to principal submatrices, this inequality gives all the odd-set constraints in Edmonds' description and characterizes the spectra of their saturated realizations. A local PSD test gives the degree constraints. Matching adjacency matrices attain all linear objectives in the squared edge entries. The convex-hull identity extends to absolute powers $r\ge2$ on triangle-free graphs; for $0<r<2$ it holds exactly on graphs of maximum degree at most one. The squared image itself equals the matching polytope exactly on disjoint unions of stars. A Lean development verifies the moment bound with its parity term and the convex-hull identity for triangle-free graphs, using the existing formalization of Edmonds' theorem.

**2020 Mathematics Subject Classification.** Primary 05C70, 90C22. Secondary 05C50, 15B48, 52B12, 68V20.

**Keywords.** Matching polytope, sparse positive semidefinite matrices, spectral moments, inertia, odd-set inequalities, star forests, Lean.

## 1. Introduction and main theorem

Let $G=(V,E)$ be a finite simple graph of order $n=|V|$. Write $\mathbb S^V$ for the real symmetric matrices indexed by $V$, and let $X\succeq0$ mean that $X$ is positive semidefinite (PSD). Consider the normalized sparse correction set

$$
\mathcal C(G)=\{Y\in\mathbb S^V:I+Y\succeq0,\ 
Y_{ij}=0\text{ whenever }\{i,j\}\notin E\}.
\tag{1.1}
$$

The support condition includes the diagonal, and edge entries are allowed to vanish. For an unordered edge $e=\{i,j\}$, write $Y_e=Y_{ij}$; this is well defined by symmetry. For $r>0$, let

$$
\mathcal Q_r(G)=\{(|Y_e|^r)_{e\in E}:Y\in\mathcal C(G)\}.
\tag{1.2}
$$

For a matching $M$ of $G$, let $\chi^M$ be its incidence vector. The matching polytope $P_M(G)=\operatorname{conv}\{\chi^M:M\text{ a matching of }G\}$ is described by Edmonds' theorem [1] (see also Schrijver [2]): its points are the nonnegative vectors satisfying

$$
\sum_{e\ni v}x_e\le1\quad(v\in V),\qquad
\sum_{e\in E(S)}x_e\le\frac{|S|-1}{2}
\quad(S\subseteq V,\ |S|\text{ odd}),
\tag{1.3}
$$

where $E(S)$ consists of the edges with both endpoints in $S$.

**Theorem 1.1 (PSD squares and matchings).** For every finite simple graph $G$,

$$
\operatorname{conv}\mathcal Q_2(G)=P_M(G)
\quad\Longleftrightarrow\quad G\text{ is triangle-free}.
\tag{1.4}
$$

The identity concerns a nonlinear coordinate map from a sparse PSD set, followed by convexification. In particular, it gives an exact matching interpretation of quadratic edge objectives (Corollary 5.1). This differs from the iterative semidefinite lifting representation of the matching polytope studied by Stephen and Tunçel [8].

Sparse Gram matrices of triangle-free graphs have also been studied through minimum semidefinite rank. Deaett [5] proves the lower bound of half the order in the absence of isolated vertices and investigates equality. Balla, Letzter, and Sudakov [6] place orthonormal representations in a broader extremal framework. Under the convention allowing zeros on edges, Lu, Wu, and Zhou [7, Corollary 5.1] record the consequence of the Rosenfeld–Deaett bound and Tutte–Berge that the minimum rank of $I+Y$ for $Y\in\mathcal C(G)$ is $n-\nu(G)$, where $\nu(G)$ is the matching number. Theorem 1.1 instead determines the convex hull of the entire vector of squared entries; it therefore controls all edge-weighted quadratic objectives simultaneously.

The second principal result is the moment inequality in Lemma 2.1. Its proof uses no graph hypothesis and its equality case leads to a spectral description of saturated odd-set inequalities. Section 5 establishes the classifications by exponent and by convexity of the squared image. Section 6 relates the quadratic result to the adaptive completion budget in [3].

All statements include the empty and edgeless graphs. The maximum degree of the empty graph is taken to be zero.

## 2. An inertia-sensitive spectral moment inequality

**Lemma 2.1 (moment bound and equality).** Let $(\lambda_i)_{i=1}^n$ be a finite list of real numbers such that $\lambda_i\ge-1$, $\sum_i\lambda_i=0$, and $\sum_i\lambda_i^3=0$. Let $n_+$ and $n_-$ count its strictly positive and strictly negative terms. Then

$$
\sum_i\lambda_i^2\le2\min(n_+,n_-)
\le2\lfloor n/2\rfloor.
\tag{2.1}
$$

Equality in the first inequality holds if and only if $\lambda_i\in\{-1,0,1\}$ for every $i$.

**Proof.** For $x\ge-1$,

$$
2x^2\le4\mathbf1_{\{x>0\}}+3x^3-5x,
\tag{2.2}
$$

$$
2x^2\le4\mathbf1_{\{x<0\}}+x^3+x.
\tag{2.3}
$$

The differences between the right- and left-hand sides factor as follows:

| Inequality | Domain | Difference |
|---|---|---|
| (2.2) | $x>0$ | $(x-1)^2(3x+4)$ |
| (2.2) | $-1\le x\le0$ | $(-x)(1+x)(5-3x)$ |
| (2.3) | $x\ge0$ | $x(x-1)^2$ |
| (2.3) | $-1\le x<0$ | $(1+x)(x^2-3x+4)$ |

Each expression is nonnegative on its domain. In the last row, $x^2-3x+4$ is strictly positive. Summing (2.2) and (2.3) separately and using the two vanishing moments gives

$$
2\sum_i\lambda_i^2\le4n_+,\qquad
2\sum_i\lambda_i^2\le4n_-.
$$

Since $n_++n_-\le n$, this proves (2.1).

If equality holds in the first inequality of (2.1), choose the summed inequality corresponding to the smaller multiplicity. Every summand of its nonnegative slack sum must vanish. The displayed factorizations show that the only possible values are $-1$, $0$, and $1$. Conversely, for a list with these values, the first moment gives $n_+=n_-$, and its squared sum is $n_++n_-$. This proves the equivalence. $\square$

The parity bound is sharp for every $n$: take $\lfloor n/2\rfloor$ copies of each of $-1$ and $1$, with one additional zero if $n$ is odd.

**Corollary 2.2 (matrix form).** If $A=A^T$, $I+A\succeq0$, and $\operatorname{tr}A=\operatorname{tr}(A^3)=0$, then

$$
\sum_{i,j} A_{ij}^2=\operatorname{tr}(A^2)
\le2\min(n_+(A),n_-(A))\le2\lfloor n/2\rfloor.
\tag{2.4}
$$

Equality in the inertia bound holds if and only if $A^3=A$.

**Proof.** Apply Lemma 2.1 to the eigenvalues of $A$. The identity $\operatorname{tr}(A^2)=\sum_{i,j} A_{ij}^2$ uses symmetry, and $A^3=A$ is equivalent, by orthogonal diagonalization, to every eigenvalue belonging to $\{-1,0,1\}$. $\square$

## 3. Degree and odd-set inequalities

Suppose $G$ is triangle-free and $Y\in\mathcal C(G)$. Put $x_e=Y_e^2$. These coordinates are nonnegative.

### 3.1. Degree inequalities

Fix $i\in V$, let $e_i$ be the $i$th coordinate vector, and put $u=Ye_i$. Triangle freedom and the support condition give

$$
Y_{ij}Y_{jk}Y_{ki}=0\qquad(i,j,k\in V).
\tag{3.1}
$$

In particular, $u^TYu=0$ and $e_i^Tu=0$. Testing $I+Y$ on $e_i-u$ yields

$$
0\le(e_i-u)^T(I+Y)(e_i-u)
=1-\sum_jY_{ij}^2.
\tag{3.2}
$$

Thus $x$ satisfies the degree inequalities in (1.3). This is the normalized case of the row bound in [3, Lemma 8.1].

### 3.2. Odd-set inequalities and equality

For $S\subseteq V$, the principal submatrix $Y[S]$ has zero diagonal and satisfies $I_S+Y[S]\succeq0$. By (3.1),

$$
\operatorname{tr}(Y[S]^3)=\sum_{i,j,k\in S}Y_{ij}Y_{jk}Y_{ki}=0.
$$

Corollary 2.2 therefore gives

$$
2\sum_{e\in E(S)}x_e
=\operatorname{tr}(Y[S]^2)\le2\lfloor |S|/2\rfloor.
\tag{3.3}
$$

For odd $|S|$ this is the blossom inequality in (1.3); for even $|S|$ it also follows from summing degrees. Edmonds' theorem now implies $\mathcal Q_2(G)\subseteq P_M(G)$, and hence $\operatorname{conv}\mathcal Q_2(G)\subseteq P_M(G)$.

**Proposition 3.1 (rigidity of a saturated odd set).** Let $S\subseteq V$ have odd cardinality. For $Y\in\mathcal C(G)$ on a triangle-free graph,

$$
\sum_{e\in E(S)}Y_e^2=\frac{|S|-1}{2}
$$

if and only if the spectrum of $Y[S]$ consists of $(|S|-1)/2$ copies of each of $-1$ and $1$, and a single zero. In particular, every saturated realization satisfies

$$
Y[S]^3=Y[S],\qquad
\operatorname{rank}(I_S+Y[S])=\frac{|S|+1}{2}.
\tag{3.4}
$$

**Proof.** Write $|S|=2k+1$. Saturation forces equality at both steps of (2.4), so every eigenvalue is $-1$, $0$, or $1$. The zero trace gives equal multiplicities of $-1$ and $1$; the squared trace $2k$ fixes these multiplicities at $k$. The remaining eigenvalue is zero. The rank follows by adding one to every eigenvalue. Conversely, these multiplicities give squared trace $2k$ and hence saturation. $\square$

## 4. Reverse inclusion and the triangle obstruction

For a matching $M$, set $Y_e=1$ on $M$ and set all other entries of $Y$ to zero. After permuting the vertices, $I+Y$ is block diagonal, with blocks $\begin{pmatrix}1&1\\1&1\end{pmatrix}$ on matched pairs and scalar blocks $1$ on unmatched vertices. Thus $Y\in\mathcal C(G)$ and its squared edge vector is $\chi^M$. It follows that $P_M(G)\subseteq\operatorname{conv}\mathcal Q_2(G)$ for every graph.

Conversely, if $G$ contains a triangle, take $Y_e=1$ on its three edges and zero elsewhere. The corresponding block of $I+Y$ is the all-ones matrix of order three; all other vertices carry identity blocks. The squared edge vector has incident mass two at each vertex of the triangle, in violation of (1.3). This proves the necessity of triangle freedom and completes the proof of Theorem 1.1. $\square$

## 5. Exact optimization, powers, and convexity

### 5.1. Weighted objectives

**Corollary 5.1 (exact quadratic optimization).** If $G$ is triangle-free and $w:E\to\mathbb R$ is arbitrary, then

$$
\max_{Y\in\mathcal C(G)}\sum_{e\in E}w_eY_e^2
=\max_{M\text{ a matching}}\sum_{e\in M}w_e.
\tag{5.1}
$$

Both maxima are attained, and a maximizing matching supplies a maximizing PSD correction.

**Proof.** A linear objective has the same supremum on a set and its convex hull. By Theorem 1.1, its maximum over the convex hull is attained at a matching incidence vector. The matching adjacency construction in Section 4 realizes that vector in $\mathcal Q_2(G)$. $\square$

Taking all weights equal to one gives

$$
\max_{Y\in\mathcal C(G)}\operatorname{tr}(Y^2)=2\nu(G).
\tag{5.2}
$$

### 5.2. Classification for positive exponents

**Theorem 5.2 (all positive powers).** For every finite simple graph $G$ and real $r>0$,

$$
\operatorname{conv}\mathcal Q_r(G)=P_M(G)
\quad\Longleftrightarrow\quad
\begin{cases}
G\text{ is triangle-free},&r\ge2,\\
\Delta(G)\le1,&0<r<2.
\end{cases}
\tag{5.3}
$$

**Proof.** Every two-by-two principal submatrix of $I+Y$ on an edge is PSD, so $|Y_e|\le1$. For $r\ge2$,

$$
0\le |Y_e|^r\le Y_e^2.
$$

The inequalities (1.3) show that $P_M(G)$ is downward closed in the nonnegative orthant. Consequently Theorem 1.1 implies $\mathcal Q_r(G)\subseteq P_M(G)$ when $G$ is triangle-free. The matching adjacency matrices realize their incidence vectors for every $r>0$, giving the reverse convex-hull inclusion. On a graph containing a triangle, the witness in Section 4 has the same binary edge vector for every positive exponent, so equality fails.

Now let $0<r<2$. If a vertex has two distinct neighbors, set the two corresponding edge entries to $1/\sqrt2$ and all other edge entries to zero, including the edge between the two neighbors if it exists. The nonzero part of $Y$ is the adjacency correction of a two-leaf star with eigenvalues $-1,0,1$. Hence it is feasible, but the incident power mass at the center is

$$
2(1/\sqrt2)^r=2^{1-r/2}>1.
$$

The degree inequality fails. Finally, when $\Delta(G)\le1$, the graph is a union of disjoint edges and isolated vertices. On each edge the PSD block admits every absolute value in $[0,1]$ independently of the others. Taking any positive power leaves this interval unchanged, so $\mathcal Q_r(G)=[0,1]^E=P_M(G)$. $\square$

### 5.3. When convexification is unnecessary

A star forest is a graph whose connected components are stars, including isolated vertices.

**Theorem 5.3 (the unconvexified squared image).** For every finite simple graph $G$,

$$
\mathcal Q_2(G)=P_M(G)
\quad\Longleftrightarrow\quad G\text{ is a star forest}.
\tag{5.4}
$$

In particular, on the class of triangle-free graphs, $\mathcal Q_2(G)$ is convex exactly for star forests.

**Proof.** On a star with center $v$ and $d$ leaves, write the correction in block form,

$$
I+Y=\begin{pmatrix}1&u^T\\u&I_d\end{pmatrix}.
$$

By the Schur complement, this matrix is PSD if and only if $\sum_{j=1}^d u_j^2\le1$. The squared image is therefore the simplex of nonnegative edge vectors with total mass at most one, which is precisely the matching polytope of the star. Taking products over connected components proves sufficiency.

For necessity, if $\mathcal Q_2(G)=P_M(G)$, Theorem 1.1 implies that $G$ is triangle-free. Suppose there is a path of length three, with distinct vertices $v_1,v_2,v_3,v_4$. The path need not be induced. Let $x$ have value $1/2$ on its three edges and zero on every other edge. This is the average of the incidence vectors of the matching consisting of the two outer edges and the matching consisting of the middle edge. Hence $x\in P_M(G)$.

If $x\in\mathcal Q_2(G)$, choose a realizing $Y\in\mathcal C(G)$ and write $e=e_{v_2}$. The degree inequality (3.2) at $v_2$ is saturated, so

$$
(e-Ye)^T(I+Y)(e-Ye)=0.
$$

For a PSD matrix $X$, the condition $z^TXz=0$ implies $Xz=0$, by its spectral decomposition. Applying this to $X=I+Y$ gives $(I+Y)(e-Ye)=0$, or $Y^2e=e$. However, all entries outside the selected path are zero. It follows that

$$
|(Y^2)_{v_4v_2}|=|Y_{v_4v_3}Y_{v_3v_2}|=\frac12,
$$

contradicting $Y^2e=e$.

It remains to note that every connected triangle-free graph with no path of length three is a star. If some vertex $v$ has at least two neighbors, each neighbor must have degree one: a second neighbor of any of them, together with another neighbor of $v$, would form a path of length three, since triangle freedom rules out coinciding vertices. Connectedness then forces every vertex other than $v$ to be one of its leaves. If no vertex has degree at least two, the connected graph is an edge or an isolated vertex. This proves necessity. The last assertion follows from Theorem 1.1. $\square$

## 6. The adaptive PSD completion budget

In [3, Theorem 10.1], the adaptive trace budget for robust positive semidefinite completion is identified with

$$
B_{\mathrm{ad}}(G)=\max_{Y\in\mathcal C(G)}\sum_{i,j}|Y_{ij}|.
$$

Combining Corollary 5.1 with Cauchy–Schwarz yields a bound in terms of the matching number.

**Corollary 6.1.** If $G$ is triangle-free with $m=|E|$ edges, then

$$
B_{\mathrm{ad}}(G)\le2\sqrt{m\nu(G)}.
\tag{6.1}
$$

**Proof.** By (5.2), for every feasible correction $Y$,

$$
\sum_{i,j}|Y_{ij}|=2\sum_{e\in E}|Y_e|
\le2\sqrt{m\sum_{e\in E}Y_e^2}
\le2\sqrt{m\nu(G)}.
$$

The nonempty case follows by the adaptive dual formula, and the empty case has budget zero. $\square$

This improves the edge-count bound $2m$ whenever $\nu(G)<m$. Equality in (6.1) holds, for example, on disjoint unions of edges and isolated vertices: the matching containing every edge has $m=\nu(G)$ and realizes the objective $2m$.

The exact matching formulation (5.1) concerns the quadratic objective in the sparse PSD correction. Its integral optimum follows from the classical matching polytope description; the coordinate map in (1.2) is nonlinear, rather than an affine semidefinite lifting of $P_M(G)$.

## Appendix A. Formal verification in Lean

The formal development uses Lean v4.35.0-rc3 and Mathlib revision c55e6e786f49471c72fbddbec5415808896aec1e. It imports the matching theorem proved in [4], `MatchingPolytope.edmonds_matching_polytope`, through its proof library. The original proof and the statements of [4] are unchanged.

The certified source revision is [79bc30742981f888164f8c392877da69547a3a39](https://github.com/jtraverso/edmonds-matching-polytope/tree/79bc30742981f888164f8c392877da69547a3a39). The [associated build](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48133333882) completed 8,968 tasks, and the 22 distinct axiom queries in its audit returned exactly the three standard axioms

$$
\mathcal A_0=\{\texttt{propext},\ \texttt{Classical.choice},\ \texttt{Quot.sound}\}.
$$

Table A.1 lists these declarations, all in the namespace `PSDEdmonds`. They verify the two scalar inequalities, the parity bound in (2.1), its matrix form with the parity term, the local degree test, the odd-set inequalities, the unordered-edge counting, the realization of matching vectors, and equality (1.4) on triangle-free graphs. The certified equality is with the inequality-defined matching polytope of [4]; the imported Edmonds theorem identifies that polytope with the convex hull of matching incidence vectors.

**Table A.1.** Axiom dependencies at the certified core revision.

| Declaration | Axioms |
|---|---|
| `square_le_positive_indicator` | $\mathcal A_0$ |
| `square_le_negative_indicator` | $\mathcal A_0$ |
| `moment_square_bound` | $\mathcal A_0$ |
| `trace_pow_eq_sum_eigenvalues` | $\mathcal A_0$ |
| `eigenvalue_ge_neg_one` | $\mathcal A_0$ |
| `trace_square_bound` | $\mathcal A_0$ |
| `trace_cube_zero_of_triple_zero` | $\mathcal A_0$ |
| `trace_square_eq_entry_square` | $\mathcal A_0$ |
| `entry_square_bound` | $\mathcal A_0$ |
| `row_square_bound` | $\mathcal A_0$ |
| `principal_entry_square_bound` | $\mathcal A_0$ |
| `supported_triple_zero` | $\mathcal A_0$ |
| `edgeSquare_pair` | $\mathcal A_0$ |
| `edgeSquare_nonneg` | $\mathcal A_0$ |
| `row_eq_inner_cut` | $\mathcal A_0$ |
| `row_eq_cut` | $\mathcal A_0$ |
| `double_inner_edges` | $\mathcal A_0$ |
| `squares_mem_matchingPolytope` | $\mathcal A_0$ |
| `convex_psdSquares_subset` | $\mathcal A_0$ |
| `psd_one_add_of_row_sum_le_one` | $\mathcal A_0$ |
| `matchingVectors_subset_psdSquares` | $\mathcal A_0$ |
| `psdSquares_convexHull_eq_matchingPolytope` | $\mathcal A_0$ |

The strengthened inertia term and equality case in Lemma 2.1, the spectral rigidity conclusions of Corollary 2.2 and Proposition 3.1, the triangle obstruction, and the results of Sections 5–6 have mathematical proofs in the text. They are outside the independent declaration audit of Table A.1. The companion source contains further formal developments for these results; the immutable certified scope is distinguished here from the current research source.

## Acknowledgments

The author thanks the reviewers of the research drafts for their suggestions concerning the equality cases, the exponent classification, the star-forest characterization, and the presentation of the formal results.

## Use of artificial intelligence and computational tools

ChatGPT was used in developing proof approaches, preparing and checking Lean source, and revising the exposition. Lean and Mathlib provide the mechanical verification recorded in Appendix A. The author remains responsible for the mathematical arguments, references, code, and presentation. No AI system is listed as an author.

## References

1. J. Edmonds. *Maximum matching and a polyhedron with 0,1-vertices*. Journal of Research of the National Bureau of Standards, Section B **69B** (1965), 125–130. [DOI](https://doi.org/10.6028/jres.069B.013).

2. A. Schrijver. *Short proofs on the matching polyhedron*. Journal of Combinatorial Theory, Series B **34** (1983), 104–108. [DOI](https://doi.org/10.1016/0095-8956(83)90011-4).

3. J. P. Traverso Gianini. *Robust positive semidefinite completion: compatible reserves and attained duality in Lean*. Paper I, Draft 0.13, 2026. [Manuscript](https://github.com/jtraverso/lovasz-theta/blob/f8e05185e66b4c4171a890851b0bf1ad4007de06/preprints/THETA-SDP/01_manuscript/theta-sdp-note-en.md).

4. J. P. Traverso Gianini. *Edmonds' matching polytopes in Lean 4*. Formal development, 2026. [Source revision 6198b83](https://github.com/jtraverso/edmonds-matching-polytope/tree/6198b8314ac88a5638120fcf15d5b58c024caaab).

5. L. Deaett. *The minimum semidefinite rank of a triangle-free graph*. Linear Algebra and its Applications **434** (2011), 1945–1955. [DOI](https://doi.org/10.1016/j.laa.2010.11.052).

6. I. Balla, S. Letzter, and B. Sudakov. *Orthonormal representations of H-free graphs*. Discrete & Computational Geometry **64** (2020), 654–670. [DOI](https://doi.org/10.1007/s00454-020-00185-0).

7. Y. Lu, Q. Wu, and Q. Zhou. *Triangle-free Rank–Ramsey graphs from ordered incidence lifts*. Preprint, 2026. [arXiv:2610.22902](https://arxiv.org/abs/2610.22902).

8. T. Stephen and L. Tunçel. *On a representation of the matching polytope via semidefinite liftings*. Mathematics of Operations Research **24** (1999), 1–7. [DOI](https://doi.org/10.1287/moor.24.1.1).
