module

public import MatchingPolytope.PSDSharpness

/-! Classification of the exponents on each fixed finite graph. -/

@[expose] public section

noncomputable section
open Matrix Finset Set MatchingPolytope
open scoped BigOperators

namespace PSDEdmonds

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem degree_condition_iff :
    (∀ i : V, G.degree i ≤ 1) ↔
      ∀ a b c : V, G.Adj a b → G.Adj a c → b = c := by
  constructor
  · intro h a b c hab hac
    exact Finset.card_le_one.mp (show (G.neighborFinset a).card ≤ 1 from h a)
      b ((G.mem_neighborFinset a b).2 hab) c ((G.mem_neighborFinset a c).2 hac)
  · intro h a
    apply Finset.card_le_one.mpr
    intro b hb c hc
    exact h a b c ((G.mem_neighborFinset a b).1 hb) ((G.mem_neighborFinset a c).1 hc)

/-- The all-ones edge vector of a disjoint union of edges and isolated vertices
is a matching vector. It dominates every vector in the unit edge cube. -/
theorem all_edges_matchingVector_of_degree_le_one (hdeg : ∀ a : V, G.degree a ≤ 1) :
    (fun _ : G.edgeSet => (1 : ℝ)) ∈ matchingVectors G := by
  classical
  let M := matchingSubgraphOf G (Finset.univ : Finset G.edgeSet)
  have hm : M.IsMatching := by
    rintro a ⟨b, e, he, heb⟩
    have hab : M.Adj a b := ⟨e, he, heb⟩
    refine ⟨b, hab, ?_⟩
    intro c hac
    exact (degree_condition_iff G).mp hdeg a c b (M.adj_sub hac) (M.adj_sub hab)
  refine ⟨M, hm, ?_⟩
  funext e
  simp [M, incidence, mem_edgeSet_matchingSubgraphOf]

/-- A pair of incident edges obstructs every exponent below two, even in
the presence of an edge joining their other endpoints. -/
theorem embedded_two_leaf_power_obstruction (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c)
    (r : ℝ) (hr : 0 < r) (hlo : r < 2) :
    convexHull ℝ (powerVectors G r) ≠ matchingPolytope G := by
  classical
  let t : ℝ := Real.sqrt (1/2)
  have ht : t^2 = (1/2 : ℝ) := Real.sq_sqrt (by norm_num)
  let u : V → ℝ := fun i => if i = a then t else if i = b then 1 else 0
  let v : V → ℝ := fun i => if i = a then t else if i = c then 1 else 0
  let A : Matrix V V ℝ := Matrix.of fun i j =>
    if i = j then 0 else u i * u j + v i * v j
  have hA : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    by_cases hij : i = j
    · simp [A, hij]
    · simp [A, hij, Ne.symm hij, mul_comm]
  let d : V → ℝ := fun i => 1 - u i * u i - v i * v i
  have hd : (Matrix.diagonal d).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    by_cases hi : i = a
    · subst i
      simp [d, u, v] <;>
        nlinarith only [ht]
    · by_cases hb : i = b
      · subst i
        simp [d, u, v, hi, hbc]
      · by_cases hc : i = c
        · subst i
          simp [d, u, v, hi, hb]
        · simp [d, u, v, hi, hb, hc]
  have gram (w : V → ℝ) : (Matrix.vecMulVec w w).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star w
  have he : (1 : Matrix V V ℝ) + A =
      (Matrix.vecMulVec u u + Matrix.vecMulVec v v) + Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [A, d, Matrix.vecMulVec] <;> ring
    · simp [A, Matrix.vecMulVec, Matrix.one_apply, Matrix.diagonal_apply, hij]
  have hp : ((1 : Matrix V V ℝ) + A).PosSemidef := by
    rw [he]
    exact ((gram u).add (gram v)).add hd
  have hs : Supported G A := by
    intro i j hn
    by_cases hij : i = j
    · simp [A, hij]
    · have h₁ : u i * u j = 0 := by
        have hu : ¬ ((i = a ∨ i = b) ∧ (j = a ∨ j = b)) := by
          rintro ⟨hi, hj⟩
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
            first | exact hij rfl | exact hn hab | exact hn hab.symm
        by_cases hi : i = a ∨ i = b
        · have hja : j ≠ a := fun h => hu ⟨hi, Or.inl h⟩
          have hjk : j ≠ b := fun h => hu ⟨hi, Or.inr h⟩
          have hz : u j = 0 := by simp [u, hja, hjk]
          rw [hz, mul_zero]
        · have hia : i ≠ a := fun h => hi (Or.inl h)
          have hik : i ≠ b := fun h => hi (Or.inr h)
          have hz : u i = 0 := by simp [u, hia, hik]
          rw [hz, zero_mul]
      have h₂ : v i * v j = 0 := by
        have hv : ¬ ((i = a ∨ i = c) ∧ (j = a ∨ j = c)) := by
          rintro ⟨hi, hj⟩
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
            first | exact hij rfl | exact hn hac | exact hn hac.symm
        by_cases hi : i = a ∨ i = c
        · have hja : j ≠ a := fun h => hv ⟨hi, Or.inl h⟩
          have hjk : j ≠ c := fun h => hv ⟨hi, Or.inr h⟩
          have hz : v j = 0 := by simp [v, hja, hjk]
          rw [hz, mul_zero]
        · have hia : i ≠ a := fun h => hi (Or.inl h)
          have hik : i ≠ c := fun h => hi (Or.inr h)
          have hz : v i = 0 := by simp [v, hia, hik]
          rw [hz, zero_mul]
      simp [A, hij, h₁, h₂]
  have hxab : A a b = t := by simp [A, u, v, hab.ne, hab.ne.symm, hbc]
  have hxac : A a c = t := by simp [A, u, v, hac.ne, hac.ne.symm, hbc.symm]
  let e1 : G.edgeSet := ⟨s(a,b), (SimpleGraph.mem_edgeSet G).2 hab⟩
  let e2 : G.edgeSet := ⟨s(a,c), (SimpleGraph.mem_edgeSet G).2 hac⟩
  have hne : e1 ≠ e2 := fun h => hbc (Sym2.congr_right.1 (congrArg Subtype.val h))
  have hmem (k : V) (hk : G.Adj a k) :
      (⟨s(a,k), (SimpleGraph.mem_edgeSet G).2 hk⟩ : G.edgeSet) ∈ cutEdges G {a} := by
    rw [← gcut_eq_cutEdges G, Multi.mem_gcut_singleton (valid_edgeSet G) Finset.Subset.rfl]
    exact ⟨Finset.mem_univ _, by simp [edgeEnds]⟩
  let y : G.edgeSet → ℝ := fun e => edgeSquare G A hA e ^ (r/2)
  have hy : y ∈ powerVectors G r := ⟨_, ⟨A, hA, hp, hs, rfl⟩, rfl⟩
  have hy1 : y e1 = (1/2 : ℝ)^(r/2) := by
    change (A a b ^ 2) ^ (r/2) = _
    rw [hxab, ht]
  have hy2 : y e2 = (1/2 : ℝ)^(r/2) := by
    change (A a c ^ 2) ^ (r/2) = _
    rw [hxac, ht]
  have hmass : 2 * (1/2 : ℝ)^(r/2) ≤ ∑ e ∈ cutEdges G {a}, y e := by
    calc
      _ = ∑ e ∈ ({e1,e2} : Finset G.edgeSet), y e := by simp [hne, hy1, hy2, two_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (by intro e he'
            simp only [Finset.mem_insert, Finset.mem_singleton] at he'
            rcases he' with rfl | rfl
            · exact hmem b hab
            · exact hmem c hac)
        (fun e _ _ => Real.rpow_nonneg (edgeSquare_nonneg G A hA e) _)
  intro heq
  have hh := subset_convexHull ℝ (powerVectors G r) hy
  rw [heq] at hh
  exact (not_lt_of_ge (hmass.trans (hh.2.1 a))) (half_power_mass_gt_one r hr hlo)

/-- The classification below exponent two on a fixed graph. -/
theorem power_convexHull_eq_iff_degree (r : ℝ) (hr : 0 < r) (hlo : r < 2) :
    convexHull ℝ (powerVectors G r) = matchingPolytope G ↔ ∀ a : V, G.degree a ≤ 1 := by
  constructor
  · intro heq
    apply (degree_condition_iff G).mpr
    intro a b c hab hac
    by_contra hbc
    exact embedded_two_leaf_power_obstruction G a b c hab hac hbc r hr hlo heq
  · intro hdeg
    have hg : NoTriangle G := by
      intro a b c hab hbc hca
      exact hab.ne ((degree_condition_iff G).mp hdeg c a b hca hbc.symm)
    have hone : (fun _ : G.edgeSet => (1 : ℝ)) ∈ matchingPolytope G := by
      rw [← edmonds_matching_polytope G]
      exact subset_convexHull ℝ _ (all_edges_matchingVector_of_degree_le_one G hdeg)
    apply le_antisymm
    · apply convexHull_min _ (convex_matchingPolytope G)
      rintro x ⟨z, hz, rfl⟩
      have hz' := convex_psdSquares_subset G hg (subset_convexHull ℝ _ hz)
      apply matchingPolytope_downward G hone
      · intro e
        exact Real.rpow_nonneg (hz'.1 e) _
      · intro e
        exact Real.rpow_le_one (hz'.1 e) (matchingPolytope_coordinate_le_one G hz' e)
          (by linarith)
    · rw [← edmonds_matching_polytope G]
      exact convexHull_mono (matchingVectors_subset_powerVectors G r hr)

/-- Complete exponent classification, including graphs on an empty vertex type. -/
theorem power_convexHull_classification (r : ℝ) (hr : 0 < r) :
    convexHull ℝ (powerVectors G r) = matchingPolytope G ↔
      if 2 ≤ r then NoTriangle G else ∀ a : V, G.degree a ≤ 1 := by
  by_cases h : 2 ≤ r
  · simpa only [if_pos h] using power_convexHull_eq_iff G r h
  · simpa only [if_neg h] using power_convexHull_eq_iff_degree G r hr (lt_of_not_ge h)

end PSDEdmonds
