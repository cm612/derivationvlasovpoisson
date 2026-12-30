module

public import ChaosF.Section7.Proofs.OutOMatScales
public import ChaosF.Section7.Proofs.MatrixActualIndex
public import ChaosF.Section7.Proofs.MatrixLightRows

/-! # A uniform displacement cap for repeated matrix entries -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7

theorem out_o_mat_dev_cap {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (S₀ : Finset (Fin N)) {Λ Λ₀ J : ℝ} (hn : 2 ≤ N) (hL : L.Ok F Λ₀)
    (ho : L.Outer) (hp : L.I.Prices F.E b Λ₀ S₀ Z)
    (hJ : 1 ≤ J) (hl : logScale N ≤ J) (h₀ : Λ₀ ≤ J) (h : Λ ≤ J) (hΛ : 0 ≤ Λ)
    (sl : Fin N → ℝ) (hs : DevBound F L b Z Λ S₀ sl) (i : Fin N) (hi : i ∈ S₀) :
    sl i ≤ 5*J^3 * Real.sqrt (L.I.h/likelihoodScale N) := by
  have hΛ₀ : 0 ≤ Λ₀ := (Nat.cast_nonneg _).trans (hp.degree i hi)
  have hJ₀ := zero_le_one.trans hJ
  let U := Real.sqrt (L.I.h/likelihoodScale N)
  have hu : 0 ≤ U := Real.sqrt_nonneg _
  obtain ⟨hb,hD,_⟩ := out_o_mat_displacement hn L ho
  have hprice := matrix_near_row F L b Z S₀ Λ₀ hΛ₀ hn hL hp i hi
  have he : ∑ l ∈ S₀.erase i, bn F L b Z S₀ i l =
      ∑ l ∈ S₀.erase i, matrixNearPrice L.I F.E b (Z i) (Z l) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact matrix_bn_eq F L b Z S₀ hp i j hi (Finset.mem_erase.mp hj).2
      (Finset.mem_erase.mp hj).1.symm
  have hlog := st_logScale_one hn
  have hq : 0 ≤ logScale N := zero_le_one.trans hlog
  refine (hs.edges i hi).trans ?_
  rw [he]
  calc
    _ ≤ Λ * (3*U + Λ₀*(2*logScale N*U)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (hb.trans (mul_le_mul_of_nonneg_left hD (by norm_num))) hprice) hΛ
    _ ≤ J * (3*U + J*(2*J*U)) := by gcongr
    _ = (3*J+2*J^3)*U := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      have hj : J ≤ J^3 := by simpa using pow_le_pow_right₀ hJ (by decide : 1 ≤ 3)
      linarith only [hj]) hu

end ChaosF.Proofs
