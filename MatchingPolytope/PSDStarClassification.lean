module

public import MatchingPolytope.PSDRawPath
public import MatchingPolytope.PSDStarSufficiency

/-! The unconvexified PSD square image is the matching polytope exactly
when each edge has a leaf for an endpoint, i.e. when the graph is a star forest. -/

@[expose] public section
noncomputable section
open Matrix Finset Set MatchingPolytope
open scoped BigOperators

namespace PSDEdmonds

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem leaf_endpoint_of_psdSquares_eq
    (heq : psdSquareVectors G = matchingPolytope G) :
    ∀ i j : V, G.Adj i j → G.degree i ≤ 1 ∨ G.degree j ≤ 1 := by
  classical
  have hull : convexHull ℝ (psdSquareVectors G) = matchingPolytope G := by
    rw [heq]
    exact (convex_matchingPolytope G).convexHull_eq
  have hG := (psdSquares_convexHull_eq_iff G).mp hull
  have other (a b : V) (ha : ¬ G.degree a ≤ 1) : ∃ c, G.Adj a c ∧ c ≠ b := by
    by_contra! bad
    apply ha
    apply Finset.card_le_one.mpr
    intro j hj k hk
    exact (bad j ((G.mem_neighborFinset a j).1 hj)).trans
      (bad k ((G.mem_neighborFinset a k).1 hk)).symm
  intro a b hab
  by_cases ha : G.degree a ≤ 1
  · exact Or.inl ha
  by_cases hb : G.degree b ≤ 1
  · exact Or.inr hb
  exfalso
  obtain ⟨c,hac,hcb⟩ := other a b ha
  obtain ⟨d,hbd,hda⟩ := other b a hb
  have hcd : c ≠ d := by
    rintro rfl
    exact hG a b c hab hbd hac.symm
  have hab' := hab.ne
  have hac' := hac.ne
  have hbd' := hbd.ne
  let v : Fin 4 → V := ![c,a,b,d]
  have hv : Function.Injective v := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all [v,ne_comm]
  let f : Fin 4 ↪ V := ⟨v,hv⟩
  obtain ⟨x,hx,hno⟩ := embedded_three_edge_path_obstruction G hG f hac.symm hab hbd
  exact hno (by rw [heq]; exact hx)

theorem psdSquares_eq_iff_leaf_endpoint :
    psdSquareVectors G = matchingPolytope G ↔
      ∀ i j : V, G.Adj i j → G.degree i ≤ 1 ∨ G.degree j ≤ 1 :=
  ⟨leaf_endpoint_of_psdSquares_eq G,psdSquares_eq_of_leaf_endpoint G⟩

end PSDEdmonds
