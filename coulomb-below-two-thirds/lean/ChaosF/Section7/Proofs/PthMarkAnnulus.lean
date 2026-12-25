module

public import ChaosF.Section7.Proofs.PthRefAnnulus

/-! # The annular term in the outer marker estimate -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory

theorem pth_mark_annulus {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (pad Cf cf : ℝ) (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (b : Bool) (i j : Fin N)
    (hh : 0 < L.I.h) (hd : 0 < L.I.d)
    (hsep : ∀ u ∈ Icc L.I.a L.I.b,
      L.I.d ≤ ‖(L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1‖) :
    (∫ u in L.I.a..L.I.b, charge N *
      ‖radialForce χ (F.E.K N) (scD N / 4) ((L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1)‖) ≤
      2 * scD N * L.I.h * L.I.Bker F.E b L.I.d (Z (L.I.from' b) i) (Z (L.I.from' b) j) := by
  let z := Z (L.I.from' b) i
  let z' := Z (L.I.from' b) j
  let X := fun u => (L.I.path F.E b u z).1 - (L.I.path F.E b u z').1
  let G := fun u => (max L.I.d ‖X u‖ ^ 3)⁻¹
  let K := 2 * scD N * charge N
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hD : 0 < scD N := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hX : ContinuousOn X (Icc L.I.a L.I.b) :=
    (ratio_path_cont L.I F.E hE ht b z).fst.sub (ratio_path_cont L.I F.E hE ht b z').fst
  have hG : ContinuousOn G (Icc L.I.a L.I.b) :=
    ((continuousOn_const.sup' hX.norm).pow 3).inv₀
      (fun u _ => (pow_pos (hd.trans_le (le_max_left L.I.d ‖X u‖)) 3).ne')
  have hi := hG.intervalIntegrable_of_Icc (μ := volume) ht.order
  have hK : Continuous (F.E.K N) := pi_core_continuous hE.cut hε
  have hKr : Continuous (radialForce χ (F.E.K N) (scD N / 4)) :=
    (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK
  have hj : IntervalIntegrable (fun u => charge N *
      ‖radialForce χ (F.E.K N) (scD N / 4) (X u)‖) volume L.I.a L.I.b :=
    (continuousOn_const.mul (hKr.comp_continuousOn hX).norm).intervalIntegrable_of_Icc ht.order
  have hpoint (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) :
      charge N * ‖radialForce χ (F.E.K N) (scD N / 4) (X u)‖ ≤ K * G u := by
    have hd' : L.I.d ≤ ‖X u‖ := hsep u hu
    have hx := hd.trans_le hd'
    by_cases hout : scD N ≤ ‖X u‖
    · have hcut := hχ.outer (‖X u‖ / (scD N / 4))
        ((le_div_iff₀ (by positivity : 0 < scD N / 4)).mpr (by linarith))
      rw [radialForce, hcut, zero_smul, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hq)
        (inv_nonneg.mpr (pow_nonneg (hd.le.trans (le_max_left _ _)) _))
    · unfold radialForce
      rw [norm_smul, Real.norm_of_nonneg (hχ.range _).1]
      have hc := (mul_le_of_le_one_left (norm_nonneg (F.E.K N (X u)))
        (hχ.range (‖X u‖ / (scD N / 4))).2).trans (cap_core_bound hE.cut hε (X u))
      have hcap : 2 / (max (F.E.ε N) ‖X u‖) ^ 2 ≤ 2 / ‖X u‖ ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hx 2)
          (pow_le_pow_left₀ hx.le (le_max_right _ _) 2)
      have hwidth : 2 / ‖X u‖ ^ 2 ≤ 2 * scD N / ‖X u‖ ^ 3 := by
        rw [show 2 / ‖X u‖ ^ 2 = (2 * ‖X u‖) / ‖X u‖ ^ 3 by field_simp [hx.ne']]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_of_not_ge hout) (by norm_num)) (pow_nonneg hx.le _)
      refine (mul_le_mul_of_nonneg_left (hc.trans (hcap.trans hwidth)) hq).trans_eq ?_
      dsimp only [K, G]
      rw [max_eq_right hd']
      ring
  change (∫ u in L.I.a..L.I.b, charge N * ‖radialForce χ (F.E.K N) (scD N / 4) (X u)‖) ≤ _
  calc
    _ ≤ ∫ u in L.I.a..L.I.b, K * G u := intervalIntegral.integral_mono_on ht.order hj (hi.const_mul K) hpoint
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      change K * (∫ u in L.I.a..L.I.b, G u) =
        2 * scD N * L.I.h * (charge N / L.I.h * (∫ u in L.I.a..L.I.b, G u))
      dsimp only [K]
      field_simp [hh.ne']

end ChaosF.Proofs
