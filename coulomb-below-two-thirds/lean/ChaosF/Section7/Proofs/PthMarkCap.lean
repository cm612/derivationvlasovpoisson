module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section4.Proofs.RatioGeometry

/-! # A distant reference pair has a bounded propagation kernel -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory

theorem pth_mark_cap {N : ℕ} (F : Pred) (L : Restart N) (pad Cf cf : ℝ)
    (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T)
    (hh : 0 < L.I.h) (hε : F.E.ε N ≤ scD N) (b : Bool) (x y : Phase)
    (hr : 2 * scD N < L.I.pr F.E b x y) :
    L.I.Bker F.E b L.I.d x y ≤ 1 := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hD : 0 < scD N := Real.rpow_pos_of_pos hp _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hDq : scD N ^ 3 = charge N := by
    unfold scD charge
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_neg_one]
    norm_num
  let f := fun u => max L.I.d ‖(L.I.path F.E b u x).1 - (L.I.path F.E b u y).1‖
  have hf (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) : scD N ≤ f u := by
    have hmin := (ratio_price_min L.I F.E hE ht hN b x y).2.2.1 u hu
    have hstrict : scD N < ratioRho L.I F.E b x y u := by linarith
    unfold ratioRho at hstrict
    exact ((lt_max_iff.mp hstrict).resolve_left (not_lt_of_ge hε)).le.trans (le_max_right _ _)
  have hfc : ContinuousOn f (Icc L.I.a L.I.b) :=
    continuousOn_const.sup (((ratio_path_cont L.I F.E hE ht b x).fst.sub
      (ratio_path_cont L.I F.E hE ht b y).fst).norm)
  have hi : (∫ u in L.I.a..L.I.b, (f u ^ 3)⁻¹) ≤ L.I.h * (scD N ^ 3)⁻¹ := by
    calc
      _ ≤ ∫ _u in L.I.a..L.I.b, (scD N ^ 3)⁻¹ := by
        refine intervalIntegral.integral_mono_on ht.order
          (((hfc.pow 3).inv₀ fun u hu => (pow_pos (hD.trans_le (hf u hu)) 3).ne')
            |>.intervalIntegrable_of_Icc ht.order) intervalIntegrable_const fun u hu => ?_
        exact inv_anti₀ (pow_pos hD 3) (pow_le_pow_left₀ hD.le (hf u hu) 3)
      _ = (L.I.b - L.I.a) * (scD N ^ 3)⁻¹ := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ht.length (inv_nonneg.mpr (pow_nonneg hD.le _))
  change charge N / L.I.h * (∫ u in L.I.a..L.I.b, (f u ^ 3)⁻¹) ≤ 1
  refine (mul_le_mul_of_nonneg_left hi (div_nonneg hq hh.le)).trans_eq ?_
  have hq₀ : charge N ≠ 0 := hDq ▸ (pow_pos hD 3).ne'
  rw [hDq]
  field_simp

end ChaosF.Proofs
