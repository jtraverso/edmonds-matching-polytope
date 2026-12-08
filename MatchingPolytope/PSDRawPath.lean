module

public import MatchingPolytope.PSDConsequences

/-! Saturating a degree constraint determines an entire column of the square.
The three-edge path then gives an explicit point missing from the raw image. -/

@[expose] public section
noncomputable section
open Matrix Finset Set MatchingPolytope
open scoped BigOperators

namespace PSDEdmonds

theorem saturated_row_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hPSD : ((1 : Matrix V V ℝ)+A).PosSemidef)
    (hd : ∀ i, A i i = 0) (ht : ∀ i j k, A i j * A j k * A k i = 0)
    (i : V) (hsat : ∑ j, A i j ^ 2 = 1) : A *ᵥ (A i) = Pi.single i 1 := by
  classical
  let e : V → ℝ := Pi.single i 1
  let u : V → ℝ := A i
  have hs (j k : V) : A j k = A k j := by simpa using hA.apply k j
  have hYu : A *ᵥ e = u := by
    funext j
    simp [e,u,Matrix.mulVec_single_one,hs j i]
  have hcross : e ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ u := by
    change Pi.single i (1:ℝ) ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ u
    rw [single_dotProduct,one_mul]
    rfl
  have hue : u ⬝ᵥ e = 0 := by simp [e,u,hd]
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  have hquad : u ⬝ᵥ (A *ᵥ u) = 0 := by
    simp only [dotProduct, Matrix.mulVec, u, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    rw [← mul_assoc, hs i k]
    exact ht i j k
  have hvec : ((1 : Matrix V V ℝ)+A) *ᵥ (e-u) = e-A*ᵥu := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, hYu]
    abel
  have hsq : u ⬝ᵥ u = 1 := by simpa [u,dotProduct,pow_two] using hsat
  have hz : star (e-u) ⬝ᵥ (((1 : Matrix V V ℝ)+A) *ᵥ (e-u)) = 0 := by
    rw [star_trivial,hvec]
    simp only [sub_dotProduct,dotProduct_sub,hee,hue,hcross,hquad,hsq]
    ring
  have hzv := hPSD.dotProduct_mulVec_zero_iff.mp hz
  rw [hvec] at hzv
  exact (sub_eq_zero.mp hzv).symm

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The midpoint of the two alternating matchings on a path of length three
cannot be realized as the coordinatewise square of a single correction. The
path need not be induced. -/
theorem embedded_three_edge_path_obstruction (hG : NoTriangle G) (f : Fin 4 ↪ V)
    (h01 : G.Adj (f 0) (f 1)) (h12 : G.Adj (f 1) (f 2)) (h23 : G.Adj (f 2) (f 3)) :
    ∃ x ∈ matchingPolytope G, x ∉ psdSquareVectors G := by
  classical
  let edge (i j : Fin 4) (h : G.Adj (f i) (f j)) : G.edgeSet :=
    ⟨s(f i,f j),(SimpleGraph.mem_edgeSet G).2 h⟩
  let E : Finset G.edgeSet := {edge 0 1 h01, edge 2 3 h23}
  let F : Finset G.edgeSet := {edge 1 2 h12}
  have hone : Multi.chi F ∈ matchingVectors G := by
    apply chi_mem_matchingVectors
    intro v
    apply Finset.card_le_one.mpr
    intro e he e' he'
    rw [Multi.mem_gcut_singleton (valid_edgeSet G) (Finset.subset_univ F)] at he he'
    exact (Finset.mem_singleton.mp he.1).trans (Finset.mem_singleton.mp he'.1).symm
  have htwo : Multi.chi E ∈ matchingVectors G := by
    apply chi_mem_matchingVectors
    intro v
    apply Finset.card_le_one.mpr
    intro e he e' he'
    rw [Multi.mem_gcut_singleton (valid_edgeSet G) (Finset.subset_univ E)] at he he'
    obtain ⟨he,hv⟩ := he
    obtain ⟨he',hv'⟩ := he'
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at he he'
    rcases he with rfl|rfl <;> rcases he' with rfl|rfl
    · rfl
    · simp only [edge,edgeEnds,Sym2.mem_iff] at hv hv'
      exfalso
      rcases hv with h|h <;> rcases hv' with h'|h' <;>
        have eq := f.injective (h.symm.trans h') <;> norm_num at eq
    · simp only [edge,edgeEnds,Sym2.mem_iff] at hv hv'
      exfalso
      rcases hv with h|h <;> rcases hv' with h'|h' <;>
        have eq := f.injective (h.symm.trans h') <;> norm_num at eq
    · rfl
  let x := (1/2 : ℝ) • Multi.chi E + (1/2 : ℝ) • Multi.chi F
  refine ⟨x,?_,?_⟩
  · have incl : matchingVectors G ⊆ matchingPolytope G := by
      rw [← edmonds_matching_polytope G]
      exact subset_convexHull ℝ _
    exact (convex_matchingPolytope G) (incl htwo) (incl hone)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  · rintro ⟨A,hA,hP,hs,hx⟩
    let B : Matrix (Fin 4) (Fin 4) ℝ := A.submatrix f f
    have hB : B.IsHermitian := hA.submatrix _
    have hI : ((1 : Matrix V V ℝ)+A).submatrix f f = (1 : Matrix (Fin 4) (Fin 4) ℝ)+B := by
      ext i j
      change (1 : Matrix V V ℝ) (f i) (f j) + A (f i) (f j) =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) i j + A (f i) (f j)
      simp only [Matrix.one_apply,f.injective.eq_iff]
    have hPB := hP.submatrix f
    rw [hI] at hPB
    have symmB (i j : Fin 4) : B i j = B j i := by simpa using hB.apply j i
    have vals (i j : Fin 4) (hij : G.Adj (f i) (f j)) :
        B i j ^ 2 =
        (1/2 : ℝ)*(if edge i j hij ∈ E then 1 else 0)
        + (1/2 : ℝ)*(if edge i j hij ∈ F then 1 else 0) := by
      have he : x (edge i j hij) = A (f i) (f j) ^ 2 := (congrFun hx _).trans
        (edgeSquare_pair G A hA (f i) (f j) hij)
      have hchi (s : Finset G.edgeSet) (e : G.edgeSet) :
          Multi.chi s e = (if e ∈ s then (1 : ℝ) else 0) := by
        by_cases h : e ∈ s <;> simp [Multi.chi,h]
      calc
        _ = x (edge i j hij) := he.symm
        _ = (1/2 : ℝ) * Multi.chi E (edge i j hij)
          + (1/2 : ℝ) * Multi.chi F (edge i j hij) := rfl
        _ = _ := by rw [hchi,hchi]
    have pair (i j k l : Fin 4) (hi : G.Adj (f i) (f j)) (hk : G.Adj (f k) (f l)) :
        edge i j hi = edge k l hk ↔ (i=k ∧ j=l ∨ i=l ∧ j=k) := by
      change (⟨s(f i,f j),_⟩ : G.edgeSet) = ⟨s(f k,f l),_⟩ ↔ _
      simp only [Subtype.mk.injEq,Sym2.eq_iff,f.injective.eq_iff]
    have hab : B 1 0 ^ 2 = 1/2 := by
      simpa [E,F,pair] using vals 1 0 h01.symm
    have hbc : B 1 2 ^ 2 = 1/2 := by
      simpa [E,F,pair] using vals 1 2 h12
    have hdc : B 3 2 ^ 2 = 1/2 := by
      simpa [E,F,pair] using vals 3 2 h23.symm
    have hd (i : Fin 4) : B i i = 0 := hs (f i) (f i) G.irrefl
    have h13 : B 1 3 = 0 := by
      by_cases h : G.Adj (f 1) (f 3)
      · have he := vals 1 3 h
        norm_num [E,F,pair] at he
        simpa using he
      · exact hs _ _ h
    have h30 : B 3 0 = 0 := by
      by_cases h : G.Adj (f 3) (f 0)
      · have he := vals 3 0 h
        norm_num [E,F,pair] at he
        simpa using he
      · exact hs _ _ h
    have ht (i j k : Fin 4) : B i j * B j k * B k i = 0 :=
      supported_triple_zero G A hs hG _ _ _
    have hrow : ∑ j, B 1 j ^ 2 = 1 := by
      rw [Fin.sum_univ_four]
      norm_num [hab,hbc,hd,h13]
    have hz := congrFun (saturated_row_mulVec B hB hPB hd ht 1 hrow) (3 : Fin 4)
    change (∑ j, B 3 j * B 1 j) = (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 3 at hz
    rw [Fin.sum_univ_four] at hz
    have hprod : B 3 2 * B 1 2 = 0 := by simpa [h30,hd,h13] using hz
    rcases mul_eq_zero.mp hprod with hz|hz
    · rw [hz] at hdc
      norm_num at hdc
    · rw [hz] at hbc
      norm_num at hbc

end PSDEdmonds
