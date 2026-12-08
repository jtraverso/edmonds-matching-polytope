module

public import MatchingPolytope.PSDFrobenius

/-! The entrywise estimate used with the adaptive dual formula of Paper I. -/

@[expose] public section

noncomputable section
open Matrix Finset Set MatchingPolytope
open scoped BigOperators

namespace PSDEdmonds

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ordered entrywise sum counts the absolute weight on each edge twice. -/
theorem sum_abs_eq_twice_edge_abs (A : Matrix V V ℝ)
    (hA : A.IsHermitian) (hs : Supported G A) :
    (∑ i, ∑ j, |A i j|) = 2 * ∑ e, Real.sqrt (edgeSquare G A hA e) := by
  classical
  let B : Matrix V V ℝ := fun i j => Real.sqrt |A i j|
  have hB : B.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    have symm : A j i = A i j := by simpa using hA.apply i j
    simp [B, symm]
  have hsup : Supported G B := by
    intro i j h
    simp [B,hs i j h]
  have hedge (e : G.edgeSet) : edgeSquare G B hB e = Real.sqrt (edgeSquare G A hA e) := by
    obtain ⟨i,j,hij⟩ := Multi.exists_pair (e : Sym2 V)
    have he := e.2
    rw [hij] at he
    have heq : e = ⟨s(i,j),he⟩ := Subtype.ext hij
    rw [heq]
    change (Real.sqrt |A i j|)^2 = Real.sqrt (A i j ^ 2)
    rw [Real.sq_sqrt (abs_nonneg _),Real.sqrt_sq_eq_abs]
  have ht := trace_square_eq_twice_edge_square G B hB hsup
  rw [trace_square_eq_entry_square B hB] at ht
  simpa only [B, Real.sq_sqrt (abs_nonneg _), hedge] using ht

/-- A maximum matching bounds the absolute entry sum for every feasible correction. -/
theorem exists_matching_entrywise_bound (hG : NoTriangle G) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      (∀ N : G.Subgraph, N.IsMatching → (edgesOf G N).card ≤ (edgesOf G M).card) ∧
      ∀ A : Matrix V V ℝ, ∀ hA : A.IsHermitian,
        ((1 : Matrix V V ℝ)+A).PosSemidef → Supported G A →
        (∑ i, ∑ j, |A i j|) ≤
          2 * Real.sqrt ((Fintype.card G.edgeSet : ℝ) * ((edgesOf G M).card : ℝ)) := by
  classical
  obtain ⟨M,hm,hmax,B,hB,hpsd,hbs,hopt,hupper⟩ := exists_matching_trace_optimizer G hG
  refine ⟨M,hm,hmax,?_⟩
  intro A hA hP hs
  have hb := hupper A hA hP hs
  rw [hopt, trace_square_eq_twice_edge_square G A hA hs] at hb
  have hmass : (∑ e, edgeSquare G A hA e) ≤ ((edgesOf G M).card : ℝ) := by linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G.edgeSet)
    (fun _ => (1 : ℝ)) (fun e => Real.sqrt (edgeSquare G A hA e))
  simp only [one_mul, one_pow, Real.sq_sqrt (edgeSquare_nonneg G A hA _),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  rw [sum_abs_eq_twice_edge_abs G A hA hs]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
    (hcs.trans (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)))) (by norm_num)

end PSDEdmonds
