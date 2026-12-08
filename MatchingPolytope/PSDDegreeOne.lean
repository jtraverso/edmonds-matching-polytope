module

public import MatchingPolytope.PSDClassification
public import MatchingPolytope.PSDStarSufficiency

/-! On a disjoint union of single edges the raw power image is the entire cube. -/

@[expose] public section

noncomputable section
open Matrix Finset Set MatchingPolytope
open scoped BigOperators

namespace PSDEdmonds

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem matchingPolytope_eq_unitCube_of_degree_le_one (hdeg : ∀ i : V, G.degree i ≤ 1) :
    matchingPolytope G = {x : G.edgeSet → ℝ | ∀ e, 0 ≤ x e ∧ x e ≤ 1} := by
  have hone : (fun _ : G.edgeSet => (1 : ℝ)) ∈ matchingPolytope G := by
    rw [← edmonds_matching_polytope G]
    exact subset_convexHull ℝ _ (all_edges_matchingVector_of_degree_le_one G hdeg)
  ext x
  constructor
  · exact fun h e => ⟨h.1 e, matchingPolytope_coordinate_le_one G h e⟩
  · exact fun h => matchingPolytope_downward G hone (fun e => (h e).1) (fun e => (h e).2)

/-- Each coordinate in the unit interval is attained independently,
before taking convex hulls, for every positive real exponent. -/
theorem powerVectors_eq_unitCube_of_degree_le_one (hdeg : ∀ i : V, G.degree i ≤ 1)
    (r : ℝ) (hr : 0 < r) :
    powerVectors G r = {x : G.edgeSet → ℝ | ∀ e, 0 ≤ x e ∧ x e ≤ 1} := by
  have hsq : psdSquareVectors G = {x : G.edgeSet → ℝ | ∀ e, 0 ≤ x e ∧ x e ≤ 1} :=
    (psdSquares_eq_of_leaf_endpoint G (fun i _ _ => Or.inl (hdeg i))).trans
      (matchingPolytope_eq_unitCube_of_degree_le_one G hdeg)
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩ e
    rw [hsq] at hz
    exact ⟨Real.rpow_nonneg (hz e).1 _, Real.rpow_le_one (hz e).1 (hz e).2 (by linarith)⟩
  · intro hx
    let z : G.edgeSet → ℝ := fun e => x e ^ (2/r)
    refine ⟨z, ?_, ?_⟩
    · rw [hsq]
      intro e
      exact ⟨Real.rpow_nonneg (hx e).1 _, Real.rpow_le_one (hx e).1 (hx e).2 (by positivity)⟩
    · funext e
      change x e = (x e ^ (2/r)) ^ (r/2)
      rw [← Real.rpow_mul (hx e).1, show 2 / r * (r / 2) = 1 by field_simp [ne_of_gt hr], Real.rpow_one]

end PSDEdmonds
