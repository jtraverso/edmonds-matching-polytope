module

public import MatchingPolytope.PSDSharpness

/-! The unweighted specialization identifies the maximal squared
Frobenius norm with twice the matching number, including attainment. -/

@[expose] public section

noncomputable section
open Matrix Finset Set MatchingPolytope
open scoped BigOperators

namespace PSDEdmonds

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem trace_square_eq_twice_edge_square (A : Matrix V V ℝ)
    (hA : A.IsHermitian) (hs : Supported G A) :
    (A^2).trace = 2 * ∑ e, edgeSquare G A hA e := by
  rw [trace_square_eq_entry_square A hA]
  simpa [innerEdges] using double_inner_edges G A hA hs (Finset.univ : Finset V)

theorem sum_incidence_eq_card (M : G.Subgraph) :
    (∑ e, incidence G M e) = ((edgesOf G M).card : ℝ) := by
  classical
  rw [incidence_eq_chi]
  calc
    _ = ∑ e : G.edgeSet, if e ∈ edgesOf G M then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e ∈ edgesOf G M <;> simp [Multi.chi, he]
    _ = ∑ _e ∈ edgesOf G M, (1 : ℝ) :=
      Finset.sum_ite_mem_eq (edgesOf G M) (fun _ => (1 : ℝ))
    _ = _ := by simp

/-- A maximum-cardinality matching and a maximum-Frobenius PSD correction
are simultaneously attained, with the trace of the square equal to twice its size. -/
theorem exists_matching_trace_optimizer (hG : NoTriangle G) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      (∀ N : G.Subgraph, N.IsMatching → (edgesOf G N).card ≤ (edgesOf G M).card) ∧
      ∃ A : Matrix V V ℝ, A.IsHermitian ∧
        ((1 : Matrix V V ℝ)+A).PosSemidef ∧ Supported G A ∧
        (A^2).trace = 2*((edgesOf G M).card : ℝ) ∧
        ∀ B : Matrix V V ℝ, B.IsHermitian →
          ((1 : Matrix V V ℝ)+B).PosSemidef → Supported G B →
          (B^2).trace ≤ (A^2).trace := by
  obtain ⟨x,hx,hp,hm,ho⟩ := exists_common_weighted_optimizer G hG (fun _ => 1)
  obtain ⟨M,hM,rfl⟩ := hx
  obtain ⟨A,hA,hPSD,hs,he⟩ := hp
  have hmass : (∑ e, edgeSquare G A hA e) = ((edgesOf G M).card : ℝ) := by
    rw [← he,sum_incidence_eq_card]
  refine ⟨M,hM,?_,A,hA,hPSD,hs,?_,?_⟩
  · intro N hN
    have hh := hm (incidence G N) ⟨N,hN,rfl⟩
    simp only [weightValue,one_mul,sum_incidence_eq_card] at hh
    exact_mod_cast hh
  · rw [trace_square_eq_twice_edge_square G A hA hs,hmass]
  · intro B hB hBP hBS
    have hh := ho (edgeSquare G B hB) ⟨B,hB,hBP,hBS,rfl⟩
    simp only [weightValue,one_mul,sum_incidence_eq_card] at hh
    rw [trace_square_eq_twice_edge_square G B hB hBS,
      trace_square_eq_twice_edge_square G A hA hs,hmass]
    linarith only [hh]

end PSDEdmonds
