module

public import MatchingPolytope.PSDConsequences

/-! Direct realization of matching weights on disjoint unions of stars. -/

@[expose] public section

noncomputable section
open Matrix Finset Set MatchingPolytope
open scoped BigOperators

namespace PSDEdmonds

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If each edge has an endpoint of degree at most one, the graph is triangle-free. -/
theorem noTriangle_of_leaf_endpoint
    (hG : ∀ i j : V, G.Adj i j → G.degree i ≤ 1 ∨ G.degree j ≤ 1) :
    NoTriangle G := by
  intro a b c hab hbc hca
  rcases hG a b hab with ha | hb
  · have hh := Finset.card_le_one.mp (show (G.neighborFinset a).card ≤ 1 from ha)
      b ((G.mem_neighborFinset a b).2 hab) c ((G.mem_neighborFinset a c).2 hca.symm)
    exact hbc.ne hh
  · have hh := Finset.card_le_one.mp (show (G.neighborFinset b).card ≤ 1 from hb)
      c ((G.mem_neighborFinset b c).2 hbc) a ((G.mem_neighborFinset b a).2 hab.symm)
    exact hca.ne hh

/-- The row square bounds suffice for PSD on a star forest. The incidence
at a leaf receives diagonal budget one. At a vertex of degree at least
two each incident edge receives the square of its entry. -/
theorem psd_one_add_of_leaf_endpoint
    (hG : ∀ i j : V, G.Adj i j → G.degree i ≤ 1 ∨ G.degree j ≤ 1)
    (A : Matrix V V ℝ) (hA : A.IsHermitian) (hs : Supported G A)
    (hr : ∀ i, ∑ j, A i j ^ 2 ≤ 1) : ((1 : Matrix V V ℝ) + A).PosSemidef := by
  classical
  let B : Matrix V V ℝ := Matrix.of fun i j =>
    if G.degree i ≤ 1 then (if G.Adj i j then 1 else 0) else A i j ^ 2
  have hrow (i : V) : ∑ j, B i j ≤ 1 := by
    by_cases hi : G.degree i ≤ 1
    · have he : (∑ j, B i j) = ((Finset.univ.filter (G.Adj i)).card : ℝ) := by
        simp only [B, Matrix.of_apply, if_pos hi]
        rw [← Finset.sum_filter]
        simp
      rw [he, ← G.neighborFinset_eq_filter]
      exact_mod_cast hi
    · simpa [B, hi] using hr i
  have hunit (i j : V) : A i j ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun k => A i k ^ 2)
      (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)).trans (hr i)
  have hsym (i j : V) : A j i = A i j := by simpa using hA.apply i j
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_one.add hA, ?_⟩
  intro v
  rw [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  have hed (i j : V) :
      -(B i j * v i ^ 2 + B j i * v j ^ 2) ≤ 2 * (v i * (A i j * v j)) := by
    by_cases hij : G.Adj i j
    · by_cases hi : G.degree i ≤ 1
      · by_cases hj : G.degree j ≤ 1
        · simp only [B, Matrix.of_apply, if_pos hi, if_pos hj, if_pos hij,
            if_pos hij.symm, one_mul]
          nlinarith only [sq_nonneg (v i + A i j * v j),
            mul_nonneg (sub_nonneg.mpr (hunit i j)) (sq_nonneg (v j))]
        · simp only [B, Matrix.of_apply, if_pos hi, if_neg hj, if_pos hij, one_mul, hsym i j]
          nlinarith only [sq_nonneg (v i + A i j * v j)]
      · have hj := (hG i j hij).resolve_left hi
        simp only [B, Matrix.of_apply, if_neg hi, if_pos hj, if_pos hij.symm, one_mul]
        nlinarith only [sq_nonneg (A i j * v i + v j)]
    · have hji : ¬ G.Adj j i := fun h => hij h.symm
      by_cases hi : G.degree i ≤ 1 <;> by_cases hj : G.degree j ≤ 1 <;>
        simp [B, hi, hj, hij, hji, hs i j hij, hs j i hji]
  have hbudget : (∑ i, ∑ j, B i j * v i ^ 2) ≤ ∑ i, v i ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    simpa using mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg (v i))
  have hswap : (∑ i, ∑ j, B j i * v j ^ 2) = ∑ i, ∑ j, B i j * v i ^ 2 := by
    rw [Finset.sum_comm]
  have htotal :
      -((∑ i, ∑ j, B i j * v i ^ 2) + (∑ i, ∑ j, B j i * v j ^ 2)) ≤
        2 * (∑ i, ∑ j, v i * (A i j * v j)) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun i _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun j _ => hed i j))
    simpa only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using h
  rw [hswap] at htotal
  change (∑ i, v i * v i) + (∑ i, v i * ∑ j, A i j * v j) ≥ 0
  simp only [Finset.mul_sum, ← pow_two]
  linarith only [htotal, hbudget]

/-- Every point of the matching polytope on a star forest is realized by
a single matrix, using nonnegative square roots on the allowed edges. -/
theorem psdSquares_eq_of_leaf_endpoint
    (hG : ∀ i j : V, G.Adj i j → G.degree i ≤ 1 ∨ G.degree j ≤ 1) :
    psdSquareVectors G = matchingPolytope G := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    exact convex_psdSquares_subset G (noTriangle_of_leaf_endpoint G hG)
      (subset_convexHull ℝ _ hx)
  · intro x hx
    let A : Matrix V V ℝ := Matrix.of fun i j =>
      if h : G.Adj i j then Real.sqrt (x ⟨s(i,j), (SimpleGraph.mem_edgeSet G).2 h⟩) else 0
    have hA : A.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      rw [star_trivial]
      by_cases h : G.Adj i j
      · have he : (⟨s(j,i), (SimpleGraph.mem_edgeSet G).2 h.symm⟩ : G.edgeSet) =
            ⟨s(i,j), (SimpleGraph.mem_edgeSet G).2 h⟩ := Subtype.ext Sym2.eq_swap
        simp [A, h, h.symm, he]
      · have h' : ¬ G.Adj j i := fun hh => h hh.symm
        simp [A, h, h']
    have hs : Supported G A := by
      intro i j hij
      simp [A, hij]
    have he : x = edgeSquare G A hA := by
      funext e
      obtain ⟨i, j, hij⟩ := Multi.exists_pair (e : Sym2 V)
      have hm := e.2
      rw [hij] at hm
      have h := (SimpleGraph.mem_edgeSet G).1 hm
      have heq : e = ⟨s(i,j), hm⟩ := Subtype.ext hij
      rw [heq, edgeSquare_pair G A hA i j h]
      exact (by simpa [A, h] using (Real.sq_sqrt (hx.1 ⟨s(i,j), hm⟩)).symm)
    have hr (i : V) : ∑ j, A i j ^ 2 ≤ 1 := by
      rw [row_eq_cut G A hA hs i, ← he]
      exact hx.2.1 i
    exact ⟨A, hA, psd_one_add_of_leaf_endpoint G hG A hA hs hr, hs, he⟩

end PSDEdmonds
