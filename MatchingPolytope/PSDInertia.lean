module

public import MatchingPolytope.PSDMoments

/-! Explicit inertia bound and equality in the scalar moment certificate.
The original certified parity theorem remains unchanged. -/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators

namespace PSDEdmonds

open Classical in
def positiveCount {V : Type*} [Fintype V] (a : V → ℝ) : ℕ :=
  ∑ i, if 0 < a i then 1 else 0

open Classical in
def negativeCount {V : Type*} [Fintype V] (a : V → ℝ) : ℕ :=
  ∑ i, if a i < 0 then 1 else 0

theorem positiveCount_cast {V : Type*} [Fintype V] (a : V → ℝ) :
    (∑ i, if 0 < a i then (1:ℝ) else 0) = (positiveCount a : ℝ) := by
  classical
  simp only [positiveCount, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> norm_num

theorem negativeCount_cast {V : Type*} [Fintype V] (a : V → ℝ) :
    (∑ i, if a i < 0 then (1:ℝ) else 0) = (negativeCount a : ℝ) := by
  classical
  simp only [negativeCount, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> norm_num

theorem moment_square_bound_inertia {V : Type*} [Fintype V]
    (a : V → ℝ) (ha : ∀ i, -1 ≤ a i)
    (h1 : ∑ i, a i = 0) (h3 : ∑ i, a i ^ 3 = 0) :
    ∑ i, a i ^ 2 ≤ 2 * ((min (positiveCount a) (negativeCount a) : ℕ) : ℝ) := by
  classical
  have hp := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun i _ => square_le_positive_indicator (a i) (ha i))
  have hn := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun i _ => square_le_negative_indicator (a i) (ha i))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    h1,h3,positiveCount_cast,negativeCount_cast] at hp hn
  rcases le_total (positiveCount a) (negativeCount a) with h|h
  · rw [min_eq_left h]
    linarith only [hp]
  · rw [min_eq_right h]
    linarith only [hn]

theorem positive_slack_zero_iff (x : ℝ) (hx : -1 ≤ x) :
    2*x^2 = 4*(if 0 < x then (1:ℝ) else 0)+3*x^3-5*x ↔
      x = -1 ∨ x = 0 ∨ x = 1 := by
  constructor
  · intro he
    by_cases h : 0 < x
    · simp only [if_pos h] at he
      have hz : (x-1)^2*(3*x+4) = 0 := by nlinarith only [he]
      rcases mul_eq_zero.mp hz with h0|h0
      · right; right
        have hh : x-1=0 := by
          have hsq : (x-1)*(x-1) = 0 := by simpa only [pow_two] using h0
          rcases mul_eq_zero.mp hsq with h'|h' <;> exact h'
        linarith
      · linarith
    · simp only [if_neg h] at he
      have hz : (-x)*(1+x)*(5-3*x) = 0 := by nlinarith only [he]
      rcases mul_eq_zero.mp hz with h0|h0
      · rcases mul_eq_zero.mp h0 with h'|h'
        · right; left; linarith
        · left; linarith
      · linarith [le_of_not_gt h]
  · rintro (rfl|rfl|rfl) <;> norm_num

theorem negative_slack_zero_iff (x : ℝ) (hx : -1 ≤ x) :
    2*x^2 = 4*(if x < 0 then (1:ℝ) else 0)+x^3+x ↔
      x = -1 ∨ x = 0 ∨ x = 1 := by
  constructor
  · intro he
    by_cases h : x < 0
    · simp only [if_pos h] at he
      have hz : (1+x)*(x^2-3*x+4) = 0 := by nlinarith only [he]
      rcases mul_eq_zero.mp hz with h0|h0
      · left; linarith
      · nlinarith [sq_nonneg x]
    · simp only [if_neg h] at he
      have hz : x*(x-1)^2 = 0 := by nlinarith only [he]
      rcases mul_eq_zero.mp hz with h0|h0
      · right; left; exact h0
      · right; right
        have hh : x-1=0 := by
          have hsq : (x-1)*(x-1) = 0 := by simpa only [pow_two] using h0
          rcases mul_eq_zero.mp hsq with h'|h' <;> exact h'
        linarith
  · rintro (rfl|rfl|rfl) <;> norm_num

theorem moment_square_eq_inertia_iff {V : Type*} [Fintype V]
    (a : V → ℝ) (ha : ∀ i, -1 ≤ a i)
    (h1 : ∑ i, a i = 0) (h3 : ∑ i, a i ^ 3 = 0) :
    (∑ i, a i ^ 2) = 2*((min (positiveCount a) (negativeCount a) : ℕ):ℝ) ↔
      ∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1 := by
  classical
  let p : V → ℝ := fun i => 4*(if 0<a i then 1 else 0)+3*a i^3-5*a i-2*a i^2
  let q : V → ℝ := fun i => 4*(if a i<0 then 1 else 0)+a i^3+a i-2*a i^2
  have hp (i : V) : 0 ≤ p i := sub_nonneg.mpr (square_le_positive_indicator (a i) (ha i))
  have hq (i : V) : 0 ≤ q i := sub_nonneg.mpr (square_le_negative_indicator (a i) (ha i))
  have hps : (∑ i, p i) = 4*(positiveCount a:ℝ)-2*∑ i, a i^2 := by
    simp only [p, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      h1,h3,positiveCount_cast, mul_zero, add_zero, sub_zero]
  have hqs : (∑ i, q i) = 4*(negativeCount a:ℝ)-2*∑ i, a i^2 := by
    simp only [q, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      h1,h3,negativeCount_cast, add_zero]
  constructor
  · intro he i
    rcases le_total (positiveCount a) (negativeCount a) with h|h
    · rw [min_eq_left h] at he
      have hz : (∑ i,p i) = 0 := by rw [hps,he]; ring
      have hzero : p i = 0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => hp j)).mp hz i (Finset.mem_univ i)
      apply (positive_slack_zero_iff (a i) (ha i)).mp
      exact (sub_eq_zero.mp hzero).symm
    · rw [min_eq_right h] at he
      have hz : (∑ i,q i) = 0 := by rw [hqs,he]; ring
      have hzero : q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => hq j)).mp hz i (Finset.mem_univ i)
      apply (negative_slack_zero_iff (a i) (ha i)).mp
      exact (sub_eq_zero.mp hzero).symm
  · intro he
    have hp0 : (∑ i,p i) = 0 := Finset.sum_eq_zero fun i _ =>
      sub_eq_zero.mpr ((positive_slack_zero_iff (a i) (ha i)).mpr (he i)).symm
    have hq0 : (∑ i,q i) = 0 := Finset.sum_eq_zero fun i _ =>
      sub_eq_zero.mpr ((negative_slack_zero_iff (a i) (ha i)).mpr (he i)).symm
    rcases le_total (positiveCount a) (negativeCount a) with h|h
    · rw [min_eq_left h]
      linarith only [hp0,hps]
    · rw [min_eq_right h]
      linarith only [hq0,hqs]

end PSDEdmonds
