module

public import ChaosF.Section7.Proofs.OutOMatKernel
public import ChaosF.Section7.Proofs.OutODrowPoint

/-! # The step matrix on the repeated labels and on a complete receiver row -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7

theorem out_o_mat_pair_bound {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf) (ht : L.I.InTime F.E.T)
    (hn : 0 < N) (hh : 0 < L.I.h) (hr : 0 < rr L) (x z : Phase) :
    let B := L.I.h^2 * L.I.Bker F.E b (rr L) x z
    let P := out_o_drow_pair F.E.φ (L.I.from' b) L.I.a L.I.b (rr L) x z
    0 ≤ P ∧ B ≤ 8*L.I.h*charge N*P ∧ B ≤ 8*L.I.h/rr L*out_o_G F L b x z := by
  intro B P
  let s := L.I.from' b
  let r := rr L
  let d (u : ℝ) := ‖(F.E.φ u s x - F.E.φ u s z).1‖
  have hp := miss_padded hE ht
  have hs := hp (miss_from_mem ht b)
  have hφ (v : Phase) : ContinuousOn (fun u => F.E.φ u s v) (Icc L.I.a L.I.b) := fun u hu =>
    (hE.flow.deriv s hs u (hp hu) v).continuousAt.continuousWithinAt
  have hc : ContinuousOn d (Icc L.I.a L.I.b) := ((hφ x).sub (hφ z)).fst.norm
  have hr₀ : 0 < r := hr
  have hq : 0 ≤ charge N := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hpos (u : ℝ) : 0 < r+d u := add_pos_of_pos_of_nonneg hr₀ (norm_nonneg _)
  have h₃ : ContinuousOn (fun u => ((r+d u)^3)⁻¹) (Icc L.I.a L.I.b) :=
    ((continuousOn_const.add hc).pow 3).inv₀ (fun u _ => (pow_pos (hpos u) _).ne')
  have h₂ : ContinuousOn (fun u => ((r+d u)^2)⁻¹) (Icc L.I.a L.I.b) :=
    ((continuousOn_const.add hc).pow 2).inv₀ (fun u _ => (pow_pos (hpos u) _).ne')
  have hmax (u : ℝ) : 0 < max r (d u) := hr₀.trans_le (le_max_left _ _)
  have hB : ContinuousOn (fun u => (max r (d u)^3)⁻¹) (Icc L.I.a L.I.b) :=
    ((continuousOn_const.sup' hc).pow 3).inv₀ (fun u _ => (pow_pos (hmax u) _).ne')
  have hP : 0 ≤ P := intervalIntegral.integral_nonneg ht.order
    (fun u _ => inv_nonneg.mpr (pow_nonneg (hpos u).le _))
  have hbp : B ≤ 8*L.I.h*charge N*P := by
    change L.I.h^2 * (charge N/L.I.h * ∫ u in L.I.a..L.I.b, (max r (d u)^3)⁻¹) ≤ _
    rw [← mul_assoc, show L.I.h^2 * (charge N/L.I.h) = L.I.h*charge N by field_simp,
      mul_assoc (8:ℝ) L.I.h, mul_comm (8:ℝ), mul_assoc _ (8:ℝ) P]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hh.le hq)
    change _ ≤ 8*(∫ u in L.I.a..L.I.b, ((r+d u)^3)⁻¹)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht.order (hB.intervalIntegrable_of_Icc ht.order)
      ((continuousOn_const.mul h₃).intervalIntegrable_of_Icc ht.order)
    intro u _
    have hm : r+d u ≤ 2*max r (d u) := by linarith [le_max_left r (d u),le_max_right r (d u)]
    have hu := pow_le_pow_left₀ (hpos u).le hm 3
    rw [mul_pow] at hu
    change (max r (d u)^3)⁻¹ ≤ 8*((r+d u)^3)⁻¹
    field_simp [hmax u,hpos u]
    linarith
  refine ⟨hP,hbp,hbp.trans ?_⟩
  have hPG : r*P ≤ ∫ u in L.I.a..L.I.b, ((r+d u)^2)⁻¹ := by
    change r*(∫ u in L.I.a..L.I.b, ((r+d u)^3)⁻¹) ≤ _
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht.order
      ((continuousOn_const.mul h₃).intervalIntegrable_of_Icc ht.order)
      (h₂.intervalIntegrable_of_Icc ht.order)
    intro u _
    calc
      _ ≤ (r+d u)*((r+d u)^3)⁻¹ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (norm_nonneg _)) (inv_nonneg.mpr (pow_nonneg (hpos u).le _))
      _ = _ := by field_simp [(hpos u).ne']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPG hq)
    (show 0 ≤ 8*L.I.h/r by positivity))
  exact le_of_eq (by field_simp; rfl)

theorem out_o_mat_row_bound {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf) (ht : L.I.InTime F.E.T)
    (hn : 0 < N) (hh : 0 < L.I.h) (hr : 0 < rr L) (Z : Config N) (S₀ : Finset (Fin N))
    (i : Fin N) :
    L.I.h^2 * ∑ l ∈ S₀.erase i, L.I.Bker F.E b (rr L) (Z i) (Z l) ≤
      8*L.I.h/scRf N * Drow F L b Z i := by
  let P l := out_o_drow_pair F.E.φ (L.I.from' b) L.I.a L.I.b (rr L) (Z i) (Z l)
  have hb (l) := out_o_mat_pair_bound F L b hE ht hn hh hr (Z i) (Z l)
  have hq : 0 ≤ charge N := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hsum : ∑ l ∈ S₀.erase i, P l ≤ ∑ l ∈ Finset.univ.erase i, P l :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset_erase _ (Finset.subset_univ _)) (fun l _ _ => (hb l).1)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun l _ => (hb l).2.1).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 8*L.I.h*charge N)).trans_eq ?_
  change _ = 8*L.I.h/scRf N * (scRf N*charge N*∑ l ∈ Finset.univ.erase i, P l)
  field_simp

end ChaosF.Proofs
