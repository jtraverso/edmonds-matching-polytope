module

public import MatchingPolytope.PSDBlossom

/-! Rank of the PSD shift at a saturated odd set. -/

@[expose] public section

noncomputable section
open Matrix Finset MatchingPolytope Unitary
open scoped BigOperators

namespace PSDEdmonds

/-- For a ternary Hermitian spectrum, shifting by one kills precisely the negative
eigenvalues. In odd dimension with negative multiplicity k the shifted rank is k+1. -/
theorem rank_one_add_of_trinary_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) (k : ℕ)
    (hcard : Fintype.card V = 2 * k + 1)
    (he : ∀ i, hA.eigenvalues i = -1 ∨ hA.eigenvalues i = 0 ∨ hA.eigenvalues i = 1)
    (hn : negativeCount hA.eigenvalues = k) :
    ((1 : Matrix V V ℝ) + A).rank = k + 1 := by
  classical
  have hd : diagonal (fun i => 1 + hA.eigenvalues i) =
      (1 : Matrix V V ℝ) + diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.one_apply, Matrix.diagonal_apply, hij]
  have hshift : (1 : Matrix V V ℝ) + A = conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (diagonal (fun i => 1 + hA.eigenvalues i)) := by
    rw [hd, map_add, map_one, ← hA.spectral_theorem]
  have hrank : ((1 : Matrix V V ℝ) + A).rank =
      Fintype.card {i : V // 1 + hA.eigenvalues i ≠ 0} := by
    rw [hshift, conjStarAlgAut_apply, ← coe_star]
    simp [-isUnit_iff_ne_zero, -coe_star, Matrix.rank_diagonal]
  have hcount : Fintype.card {i : V // 1 + hA.eigenvalues i ≠ 0} +
      negativeCount hA.eigenvalues = Fintype.card V := by
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
      negativeCount, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : V, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases he i with h | h | h <;> rw [h] <;> norm_num
      _ = _ := by simp
  omega

/-- On a saturated set of 2k+1 vertices, adding the identity to the supported
principal correction gives a matrix of rank k+1. -/
theorem saturated_blossom_shifted_rank {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoTriangle G)
    (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hPSD : ((1 : Matrix V V ℝ) + A).PosSemidef) (hs : Supported G A)
    (S : Finset V) (k : ℕ) (hcard : S.card = 2 * k + 1)
    (hsat : ∑ e ∈ innerEdges G S, edgeSquare G A hA e = (k : ℝ)) :
    ((1 : Matrix S S ℝ) + A.submatrix (fun i : S => (i : V)) (fun j : S => (j : V))).rank =
      k + 1 := by
  have h := (blossom_saturation_iff_spectrum G hG A hA hPSD hs S k hcard).mp hsat
  exact rank_one_add_of_trinary_spectrum _ (hA.submatrix (fun i : S => (i : V))) k
    (by simpa only [Fintype.card_coe] using hcard) h.1 h.2.2.1

end PSDEdmonds
