module

public import MatchingPolytope.PSDPowers

/-! The sharpness witness for every exponent below two is a fixed three-vertex
star. Only the scalar power comparison depends on the exponent. -/

@[expose] public section

noncomputable section
open Matrix Finset Set MatchingPolytope
open scoped BigOperators

namespace PSDEdmonds

def twoLeafStar : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun i j => i = 0 ∧ j ≠ 0)

instance : DecidableRel twoLeafStar.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (fun i j : Fin 3 => i = 0 ∧ j ≠ 0)).Adj)

theorem twoLeafStar_noTriangle : NoTriangle twoLeafStar := by
  unfold NoTriangle
  decide

theorem twoLeafStar_power_obstruction (r : ℝ) (hlo : 0 < r) (hhi : r < 2) :
    convexHull ℝ (powerVectors twoLeafStar r) ≠ matchingPolytope twoLeafStar := by
  classical
  let t : ℝ := Real.sqrt (1/2)
  have ht : t^2 = (1/2:ℝ) := Real.sq_sqrt (by norm_num)
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![0,t,t;t,0,0;t,0,0]
  let u : Fin 3 → ℝ := ![t,1,0]
  let v : Fin 3 → ℝ := ![t,0,1]
  have hA : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    fin_cases i <;> fin_cases j <;> simp [A]
  have he : (1 : Matrix (Fin 3) (Fin 3) ℝ)+A =
      Matrix.vecMulVec u u + Matrix.vecMulVec v v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,u,v,Matrix.vecMulVec,Matrix.one_apply] <;>
      nlinarith only [ht]
  have hp : ((1 : Matrix (Fin 3) (Fin 3) ℝ)+A).PosSemidef := by
    rw [he]
    have hu : (Matrix.vecMulVec u u).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
    have hv : (Matrix.vecMulVec v v).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
    exact hu.add hv
  have hs : Supported twoLeafStar A := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [A,twoLeafStar,SimpleGraph.fromRel_adj] at hij ⊢
  let x := edgeSquare twoLeafStar A hA
  let y : twoLeafStar.edgeSet → ℝ := fun e => x e ^ (r/2)
  have hx : x ∈ psdSquareVectors twoLeafStar := ⟨A,hA,hp,hs,rfl⟩
  have hy : y ∈ powerVectors twoLeafStar r := ⟨x,hx,rfl⟩
  have h01 : twoLeafStar.Adj 0 1 := by decide
  have h02 : twoLeafStar.Adj 0 2 := by decide
  let e1 : twoLeafStar.edgeSet := ⟨s(0,1),(SimpleGraph.mem_edgeSet twoLeafStar).2 h01⟩
  let e2 : twoLeafStar.edgeSet := ⟨s(0,2),(SimpleGraph.mem_edgeSet twoLeafStar).2 h02⟩
  have hne : e1 ≠ e2 := by
    intro h
    have hh : (1:Fin 3) = 2 := Sym2.congr_right.1 (congrArg Subtype.val h)
    norm_num at hh
  have hx1 : x e1 = 1/2 := by
    change edgeSquare twoLeafStar A hA e1 = _
    rw [show e1 = ⟨s(0,1),(SimpleGraph.mem_edgeSet twoLeafStar).2 h01⟩ by rfl,
      edgeSquare_pair twoLeafStar A hA 0 1 h01]
    simpa [A] using ht
  have hx2 : x e2 = 1/2 := by
    change edgeSquare twoLeafStar A hA e2 = _
    rw [show e2 = ⟨s(0,2),(SimpleGraph.mem_edgeSet twoLeafStar).2 h02⟩ by rfl,
      edgeSquare_pair twoLeafStar A hA 0 2 h02]
    simpa [A] using ht
  have hm1 : e1 ∈ cutEdges twoLeafStar {0} := by
    simp [e1,cutEdges,Sym2.mem_iff]
  have hm2 : e2 ∈ cutEdges twoLeafStar {0} := by
    simp [e2,cutEdges,Sym2.mem_iff]
  have hmass : 2*(1/2:ℝ)^(r/2) ≤ ∑ e ∈ cutEdges twoLeafStar {0}, y e := by
    calc
      _ = ∑ e ∈ ({e1,e2}:Finset twoLeafStar.edgeSet), y e := by
        simp [hne,y,hx1,hx2,two_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (by intro e he; simp only [Finset.mem_insert,Finset.mem_singleton] at he
            rcases he with rfl|rfl
            · exact hm1
            · exact hm2)
        (fun e _ _ => Real.rpow_nonneg (edgeSquare_nonneg twoLeafStar A hA e) _)
  intro heq
  have hh := subset_convexHull ℝ (powerVectors twoLeafStar r) hy
  rw [heq] at hh
  have hle := hh.2.1 (0:Fin 3)
  have hgt := half_power_mass_gt_one r hlo hhi
  linarith only [hmass,hle,hgt]

/-- The threshold two is both sufficient for every triangle-free graph
and necessary for a theorem uniform over that class. -/
theorem power_threshold_uniform (r : ℝ) (hr : 0 < r) :
    2 ≤ r ↔ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], NoTriangle G →
      convexHull ℝ (powerVectors G r) = matchingPolytope G := by
  constructor
  · intro h V _ _ G _ hG
    exact power_convexHull_eq_matchingPolytope G hG r h
  · intro h
    by_contra! hlt
    exact twoLeafStar_power_obstruction r hr hlt
      (h (Fin 3) twoLeafStar twoLeafStar_noTriangle)

end PSDEdmonds
