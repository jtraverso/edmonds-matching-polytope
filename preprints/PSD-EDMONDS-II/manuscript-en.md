# Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization

**Juan Pablo Traverso Gianini**  
Research draft 0.2 — Paper II, certified core and extended Lean candidate

## Abstract

Let \(G\) be a finite simple graph and let \(Y\) range over real symmetric matrices supported on its edges, with \(I+Y\succeq0\). The convex hull of the vectors of squared edge entries is the matching polytope of \(G\) if and only if \(G\) is triangle-free. The main step is a parity-sensitive spectral moment bound: if \(A=A^\top\), \(I+A\succeq0\), and the first and third spectral moments vanish, then \(\operatorname{tr}(A^2)\le 2\lfloor n/2\rfloor\). Its proof uses two explicit scalar polynomial inequalities. Applied to every principal submatrix, it establishes the odd-set constraints in Edmonds' description, while a local quadratic PSD test establishes the degree constraints. Matching adjacency matrices provide the converse inclusion. As a result, all linear objectives in squared edge entries admit integral matching optimizers. The same convex-hull identity holds for every entrywise absolute power \(r\ge2\); exponent two is sharp uniformly over triangle-free graphs. The accompanying Lean development imports the existing formalization of Edmonds' theorem and certifies the square-image equality for triangle-free graphs. Further formal certificates for the converse characterization, optimizers and real-power threshold are under verification.

## 1. Definitions and main theorem

Let \(G=(V,E)\) be a finite simple graph, \(n=|V|\), and define

\[
\mathcal C(G)=\{Y\in\mathbb S^V:I+Y\succeq0,\ Y_{ij}=0\text{ whenever }\{i,j\}\notin E\}.
\]

The support condition includes the diagonal, since the graph has no loops. For \(r>0\), define
\[
\mathcal Q_r(G)=\{(|Y_{ij}|^r)_{\{i,j\}\in E}:Y\in\mathcal C(G)\}.
\]
Write \(P_M(G)=\operatorname{conv}\{\chi^M:M\subseteq E\text{ a matching}\}\). Edmonds' matching polytope theorem [1] identifies it with the nonnegative vectors satisfying
\[
\sum_{e\ni v}x_e\le1\quad(v\in V),\qquad
\sum_{e\in E(S)}x_e\le (|S|-1)/2
\quad(S\subseteq V,\ |S|\text{ odd}).
\]

**Theorem 1.** For every finite simple graph \(G\),
\[
\operatorname{conv}\mathcal Q_2(G)=P_M(G)
\quad\Longleftrightarrow\quad G\text{ is triangle-free}.
\]

All claims concern real matrices. The empty graph and edgeless graphs are included.

## 2. A parity-sensitive moment lemma

**Lemma 2.** Let \((\lambda_i)_{i=1}^n\) be a finite list of real numbers satisfying \(\lambda_i\ge-1\), \(\sum_i\lambda_i=0\) and \(\sum_i\lambda_i^3=0\). Let \(n_+\) and \(n_-\) count the strictly positive and strictly negative terms. Then
\[
\sum_i\lambda_i^2\le2\min(n_+,n_-)\le2\lfloor n/2\rfloor.
\]

**Proof.** For every real \(x\ge-1\) the inequalities
\[
2x^2\le4\mathbf1_{x>0}+3x^3-5x,\qquad
2x^2\le4\mathbf1_{x<0}+x^3+x
\]
hold. The slack in the first is \((x-1)^2(3x+4)\) for \(x>0\), and \((-x)(1+x)(5-3x)\) for \(-1\le x\le0\). The slack in the second is \(x(x-1)^2\) for \(x\ge0\), and \((1+x)(x^2-3x+4)\) for \(-1\le x<0\). Each displayed factorization is nonnegative on its respective domain. Summing the first inequality gives \(2\sum_i\lambda_i^2\le4n_+\); summing the second gives \(2\sum_i\lambda_i^2\le4n_-\). Since \(n_++n_-\le n\), the result follows. \(\square\)

This bound is sharp for all \(n\): take \(\lfloor n/2\rfloor\) copies of each of \(1,-1\) and, for odd \(n\), a zero.

**Corollary 3.** If \(A\) is a real symmetric \(n\times n\) matrix with \(I+A\succeq0\) and \(\operatorname{tr}A=\operatorname{tr}A^3=0\), then
\[
\sum_{i,j}A_{ij}^2=\operatorname{tr}A^2\le2\lfloor n/2\rfloor.
\]
Indeed, the eigenvalues of \(A\) satisfy Lemma 2. This argument does not require \(A\) to have an entrywise nonnegative sign pattern.

## 3. PSD squares satisfy every matching inequality

Suppose \(G\) is triangle-free and \(Y\in\mathcal C(G)\). Set \(x_{\{i,j\}}=Y_{ij}^2\). Nonnegativity is immediate.

### Degree inequalities

Fix \(i\in V\), write \(u_j=Y_{ij}\), and let \(e_i\) denote the \(i\)-th coordinate vector. Triangle freedom gives
\[
Y_{ij}Y_{jk}Y_{ki}=0\quad\text{for every }i,j,k.
\]
Hence \(u^\top Yu=0\), \(Ye_i=u\), and \(e_i^\top u=0\). Using the PSD test vector \(e_i-u\),
\[
0\le(e_i-u)^\top(I+Y)(e_i-u)
=1-\sum_jY_{ij}^2.
\]
The degree inequality follows, including isolated vertices. This direct matrix proof is equivalent to a Gram/Bessel argument but needs no separate Gram-factorization construction.

### Odd-set inequalities

For every \(S\subseteq V\), the principal submatrix \(Y[S]\) is symmetric with zero diagonal, and \(I_S+Y[S]\succeq0\). Also
\[
\operatorname{tr}(Y[S]^3)=\sum_{i,j,k\in S}Y_{ij}Y_{jk}Y_{ki}=0.
\]
Corollary 3 implies
\[
2\sum_{\{i,j\}\in E(S)}Y_{ij}^2
=\operatorname{tr}(Y[S]^2)\le2\lfloor |S|/2\rfloor.
\]
For odd \(|S|\), this is exactly the required blossom inequality. For even \(|S|\), it agrees with the bound from degree summation. Edmonds' theorem now gives \(\mathcal Q_2(G)\subseteq P_M(G)\), hence the same inclusion for its convex hull.

## 4. Reverse inclusion and necessity

For any matching \(M\), set \(Y_{ij}=1\) on \(M\) and zero otherwise. Permuting vertices makes \(I+Y\) block diagonal, with blocks \(\begin{pmatrix}1&1\\1&1\end{pmatrix}\) on matched pairs and \(1\) on unmatched vertices. This is PSD and its squared edge vector is exactly \(\chi^M\). Thus \(P_M(G)\subseteq\operatorname{conv}\mathcal Q_2(G)\) on every graph.

If \(G\) contains a triangle, set \(Y_{ij}=1\) on its three edges and zero elsewhere. The corresponding principal block of \(I+Y\) is the all-ones \(3\times3\) matrix; the remaining block is an identity. This correction is feasible, but each of the three vertices has squared incident-edge mass two. Its squared vector violates the degree inequality. Thus equality fails on every graph containing a triangle, proving Theorem 1 in both directions. \(\square\)

## 5. Exact weighted optimization and the exponent threshold

**Corollary 4.** If \(G\) is triangle-free and \(w:E\to\mathbb R\) is arbitrary, then
\[
\max_{Y\in\mathcal C(G)}\sum_{e\in E}w_eY_e^2
=\max_{M\text{ matching}}\sum_{e\in M}w_e.
\]
Indeed, linear objectives have the same supremum on a set and its convex hull. The finite family of matching incidence vectors contains an optimizer, and its adjacency correction realizes the same value. No positivity assumption on \(w\) is required.

In particular, \(\max_{Y\in\mathcal C(G)}\operatorname{tr}Y^2=2\nu(G)\). The parity bound in Corollary 3 supplies the necessary odd-set inequalities; the full graph-specific matching number is recovered through Edmonds.

**Corollary 5.** For every \(r\ge2\),
\[
\operatorname{conv}\mathcal Q_r(G)=P_M(G)
\quad\Longleftrightarrow\quad G\text{ is triangle-free}.
\]
For feasible \(Y\), the \(2\times2\) PSD principal submatrices imply \(|Y_e|\le1\). Consequently \(0\le |Y_e|^r\le |Y_e|^2\). The matching polytope is downward closed, as follows immediately from its nonnegativity, degree and odd-set inequalities. Theorem 1 gives the forward inclusion for triangle-free \(G\). Matching adjacency corrections attain their incidence vectors at every positive exponent. For a triangle the same all-ones obstruction applies at every positive exponent.

Exponent two cannot be lowered in a statement valid for all triangle-free graphs. On the two-leaf star, put \(Y_e=1/\sqrt2\) on both edges. The eigenvalues of \(Y\) are \(-1,0,1\), so \(I+Y\succeq0\); but the sum of the two incident absolute \(r\)-th powers is \(2^{1-r/2}>1\) for \(0<r<2\).

## 6. Relation to Paper I and scope

Paper I studies exact adaptive and reserved trace budgets for partial PSD completions. Its adaptive dual characterization involves the entrywise \(\ell_1\)-norm of a sparse correction \(Y\) with \(I+Y\succeq0\). The present theorem identifies the convexified **quadratic** image of the same sparse correction set on triangle-free graphs. It does not assert that the nonconvex image itself is a polytope, nor that the linear-in-absolute-values objective reduces to a matching problem.

For instance, on a triangle-free graph with \(m\) edges and matching number \(\nu(G)\), Cauchy–Schwarz yields \(\sum_{i,j}|Y_{ij}|\le2\sqrt{m\nu(G)}\). This is a consequence rather than a replacement for the adaptive/reserved budget results of Paper I.

The mathematical proof is complete, subject to independent review and a separate priority search. The immutable core revision 79bc30742981f888164f8c392877da69547a3a39 compiled and passed all 22 axiom queries in CI run 48133333882. Each audited declaration depends on exactly propext, Classical.choice and Quot.sound. The verified scope includes both inclusions and their equality for triangle-free graphs, the spectral moment bound and the unordered-edge sums. Separate Lean candidates cover necessity for graphs with triangles, attained weighted and Frobenius optimization, and the sharp real-power threshold. These extensions are not yet certified; the auxiliary entrywise l1 estimate is a mathematical consequence. See CHECKPOINT.md and axiom-audit-22.txt for provenance.

## References and reproducibility

1. J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*, J. Res. Nat. Bur. Standards 69B (1965), 125–130. DOI: 10.6028/jres.069B.013.
2. A. Schrijver, *Short proofs on the matching polyhedron*, J. Combin. Theory Ser. B 34 (1983), 104–108. DOI: 10.1016/0095-8956(83)90011-4.
3. J. P. Traverso Gianini, *Robust positive semidefinite completion: compatible reserves and attained duality in Lean*, Paper I, Draft 0.13, 2026, prepublication manuscript, frozen Lean source 33586aeee4a7133917566e8211d2c3f6302a6051.
4. J. P. Traverso Gianini, *Edmonds' matching polytopes in Lean 4*, source revision 6198b8314ac88a5638120fcf15d5b58c024caaab. This development supplies the imported theorem `MatchingPolytope.edmonds_matching_polytope`.

This is a research candidate, not a released preprint. The certified formal core is in MatchingPolytope/PSDMoments.lean, PSDMatrix.lean and PSDEdmonds.lean at the immutable revision above; the current extension comprises PSDConsequences.lean, PSDPowers.lean, PSDSharpness.lean, PSDFrobenius.lean and the expanded PSDAudit.lean. The proof of Edmonds itself remains unchanged. The candidate source was prepared with assistance from ChatGPT (GPT-6.2); independent review and successful compilation with exact axiom output for the extended scope are required before a full-paper formal freeze or publication.
