module

public import MatchingPolytope.PSDInertia
public import MatchingPolytope.PSDEdmonds

/-! Equality in the principal odd-set inequality. -/

@[expose] public section

noncomputable section
open Matrix Finset Set MatchingPolytope Unitary
open scoped BigOperators

namespace PSDEdmonds

/-- At the odd-dimensional second-moment maximum the spectrum consists of
k copies of each sign and one zero. Counts include multiplicity. -/
theorem odd_moment_saturation {V : Type*} [Fintype V] (a : V → ℝ) (k : ℕ)
    (hcard : Fintype.card V = 2*k+1)
    (ha : ∀ i, -1 ≤ a i) (h1 : ∑ i, a i = 0) (h3 : ∑ i, a i^3 = 0)
    (h2 : ∑ i, a i^2 = 2*(k:ℝ)) :
    (∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1) ∧
      positiveCount a = k ∧ negativeCount a = k ∧
      (∑ i, if a i = 0 then (1:ℕ) else 0) = 1 := by
  classical
  have htotal : positiveCount a + negativeCount a ≤ Fintype.card V := by
    unfold positiveCount negativeCount
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ i : V, (1:ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hp : 0 < a i
        · simp [hp,not_lt_of_ge hp.le]
        · by_cases hn : a i < 0 <;> simp [hp,hn]
      _ = _ := by simp
  have hb := moment_square_bound_inertia a ha h1 h3
  rw [h2] at hb
  have hminlo : k ≤ min (positiveCount a) (negativeCount a) := by
    exact_mod_cast (show (k:ℝ) ≤ (min (positiveCount a) (negativeCount a) : ℕ) by linarith)
  have hmin : min (positiveCount a) (negativeCount a) = k := by omega
  have he := (moment_square_eq_inertia_iff a ha h1 h3).mp (by rw [h2,hmin])
  have hs : (positiveCount a : ℝ) - (negativeCount a : ℝ) = ∑ i, a i := by
    rw [← positiveCount_cast, ← negativeCount_cast, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases he i with h|h|h <;> rw [h] <;> norm_num
  rw [h1] at hs
  have heq : positiveCount a = negativeCount a := by
    exact_mod_cast (sub_eq_zero.mp hs)
  have hp : positiveCount a = k := by simpa [← heq] using hmin
  have hn : negativeCount a = k := heq.symm.trans hp
  refine ⟨he,hp,hn,?_⟩
  have ht : positiveCount a + negativeCount a +
      (∑ i, if a i = 0 then (1:ℕ) else 0) = Fintype.card V := by
    unfold positiveCount negativeCount
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc
      _ = ∑ i : V, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases he i with h|h|h <;> rw [h] <;> norm_num
      _ = _ := by simp
  omega

/-- The spectral theorem sends the scalar cubic identity to the matrix. -/
theorem cube_eq_self_of_trinary_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (he : ∀ i, hA.eigenvalues i = -1 ∨ hA.eigenvalues i = 0 ∨ hA.eigenvalues i = 1) :
    A^3 = A := by
  classical
  let d : V → ℝ := RCLike.ofReal ∘ hA.eigenvalues
  have hd : (Matrix.diagonal d)^3 = Matrix.diagonal d := by
    rw [Matrix.diagonal_pow]
    congr 1
    funext i
    rcases he i with h|h|h <;> norm_num [d,Function.comp_apply,h]
  conv_lhs => rw [hA.spectral_theorem, ← map_pow]
  change conjStarAlgAut ℝ _ hA.eigenvectorUnitary ((Matrix.diagonal d)^3) = A
  rw [hd]
  exact hA.spectral_theorem.symm

open Classical in
/-- The full spectral characterization of an odd-set equality, with multiplicities. -/
theorem blossom_saturation_iff_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoTriangle G)
    (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hPSD : ((1 : Matrix V V ℝ)+A).PosSemidef) (hs : Supported G A)
    (S : Finset V) (k : ℕ) (hcard : S.card = 2*k+1) :
    let a := (hA.submatrix (fun i : S => (i : V))).eigenvalues
    (∑ e ∈ innerEdges G S, edgeSquare G A hA e = (k : ℝ)) ↔
      (∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1) ∧ positiveCount a = k ∧
        negativeCount a = k ∧ (∑ i, if a i = 0 then (1:ℕ) else 0) = 1 := by
  classical
  let B : Matrix S S ℝ := A.submatrix Subtype.val Subtype.val
  have hB : B.IsHermitian := hA.submatrix _
  have hI : ((1 : Matrix V V ℝ)+A).submatrix
      (Subtype.val : S → V) Subtype.val = (1 : Matrix S S ℝ)+B := by
    ext i j
    change (1 : Matrix V V ℝ) (↑i) (↑j) + A (↑i) (↑j) =
      (1 : Matrix S S ℝ) i j + A (↑i) (↑j)
    by_cases hij : i = j
    · subst j
      simp
    · have hne : (↑i : V) ≠ ↑j := fun h => hij (Subtype.ext h)
      simp [Matrix.one_apply,hij,hne]
  have hP := hPSD.submatrix (Subtype.val : S → V)
  rw [hI] at hP
  have hfirst : ∑ i, hB.eigenvalues i = 0 := by
    have ht : B.trace = 0 := Finset.sum_eq_zero fun i _ => hs i i G.irrefl
    have he : B.trace = ∑ i, hB.eigenvalues i := by
      simpa only [pow_one] using trace_pow_eq_sum_eigenvalues B hB 1
    exact he.symm.trans ht
  have hthird : ∑ i, hB.eigenvalues i ^ 3 = 0 := by
    rw [← trace_pow_eq_sum_eigenvalues B hB 3]
    exact trace_cube_zero_of_triple_zero B fun i j l => supported_triple_zero G A hs hG i j l
  have hrow (i : S) : (∑ j : S, B i j ^ 2) = ∑ j ∈ S, A (i : V) j ^ 2 :=
    Finset.sum_coe_sort S (fun j : V => A (i : V) j ^ 2)
  have hsecond : ∑ i, hB.eigenvalues i ^ 2 = 2 * ∑ e ∈ innerEdges G S, edgeSquare G A hA e := by
    rw [← trace_pow_eq_sum_eigenvalues B hB 2, trace_square_eq_entry_square B hB]
    calc
      _ = ∑ i : S, ∑ j ∈ S, A (i : V) j ^ 2 := Finset.sum_congr rfl (fun i _ => hrow i)
      _ = ∑ i ∈ S, ∑ j ∈ S, A i j ^ 2 := Finset.sum_coe_sort S (fun i : V => ∑ j ∈ S, A i j ^ 2)
      _ = _ := double_inner_edges G A hA hs S
  constructor
  · intro hsaturate
    rw [hsaturate] at hsecond
    exact odd_moment_saturation _ k (by simpa only [Fintype.card_coe] using hcard)
      (eigenvalue_ge_neg_one B hB hP) hfirst hthird hsecond
  · rintro ⟨he,hpos,hneg,_⟩
    have hmass : ∑ i, hB.eigenvalues i ^ 2 =
        (positiveCount hB.eigenvalues : ℝ) + (negativeCount hB.eigenvalues : ℝ) := by
      rw [← positiveCount_cast, ← negativeCount_cast, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases he i with h|h|h <;>
        change hB.eigenvalues i = _ at h <;> rw [h] <;> norm_num
    change positiveCount hB.eigenvalues = k at hpos
    change negativeCount hB.eigenvalues = k at hneg
    rw [hpos,hneg] at hmass
    linarith only [hsecond,hmass]

/-- A saturated odd-set on a supported correction forces an exact matrix identity. -/
theorem saturated_blossom_cube_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoTriangle G)
    (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hPSD : ((1 : Matrix V V ℝ)+A).PosSemidef) (hs : Supported G A)
    (S : Finset V) (k : ℕ) (hcard : S.card = 2*k+1)
    (hsat : ∑ e ∈ innerEdges G S, edgeSquare G A hA e = (k : ℝ)) :
    (A.submatrix (fun i : S => (i : V)) (fun j : S => (j : V)))^3 =
      A.submatrix (fun i : S => (i : V)) (fun j : S => (j : V)) := by
  apply cube_eq_self_of_trinary_spectrum _ (hA.submatrix (fun i : S => (i : V)))
  exact ((blossom_saturation_iff_spectrum G hG A hA hPSD hs S k hcard).mp hsat).1

end PSDEdmonds
