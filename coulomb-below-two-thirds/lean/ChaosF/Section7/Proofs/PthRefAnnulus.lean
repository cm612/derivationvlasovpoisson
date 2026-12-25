module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section4.Proofs.RatioGeometry
public import ChaosF.Section6.Proofs.PairCapKernel
public import ChaosF.Section6.Proofs.PiAdd

/-! # Reference impulse on the near annulus -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory

theorem pth_ref_annulus {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (pad Cf cf : ℝ) (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (b : Bool) (i j : Fin N) (r : ℝ)
    (hdw : (∫ v in Icc L.I.a L.I.b, charge N /
      (ratioRho L.I F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j) v) ^ 2) ≤
      16 * L.I.pb F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j)) :
    (∫ u in L.I.a..L.I.b, charge N *
      ‖radialForce χ (F.E.K N) (r / 4) ((L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1)‖) ≤
      32 * L.I.pb F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j) := by
  let z := Z (L.I.from' b) i
  let z' := Z (L.I.from' b) j
  let X := fun u => (L.I.path F.E b u z).1 - (L.I.path F.E b u z').1
  let ρ := ratioRho L.I F.E b z z'
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hX : ContinuousOn X (Icc L.I.a L.I.b) :=
    (ratio_path_cont L.I F.E hE ht b z).fst.sub (ratio_path_cont L.I F.E hE ht b z').fst
  have hρ : ContinuousOn ρ (Icc L.I.a L.I.b) := continuousOn_const.sup' hX.norm
  have hρ₀ (u : ℝ) : 0 < ρ u := hε.trans_le (le_max_left _ _)
  have hK : Continuous (F.E.K N) := pi_core_continuous hE.cut hε
  have hKr : Continuous (radialForce χ (F.E.K N) (r / 4)) :=
    (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK
  have hi : IntervalIntegrable (fun u => charge N *
      ‖radialForce χ (F.E.K N) (r / 4) (X u)‖) volume L.I.a L.I.b :=
    (continuousOn_const.mul (hKr.comp_continuousOn hX).norm).intervalIntegrable_of_Icc ht.order
  have hj : IntervalIntegrable (fun u => charge N / (ρ u) ^ 2) volume L.I.a L.I.b :=
    (continuousOn_const.div (hρ.pow 2) (fun u _ => pow_ne_zero _ (hρ₀ u).ne')).intervalIntegrable_of_Icc ht.order
  have hp (u : ℝ) : charge N * ‖radialForce χ (F.E.K N) (r / 4) (X u)‖ ≤
      2 * (charge N / (ρ u) ^ 2) := by
    unfold radialForce
    rw [norm_smul, Real.norm_of_nonneg (hχ.range _).1]
    have h := (mul_le_of_le_one_left (norm_nonneg (F.E.K N (X u))) (hχ.range (‖X u‖ / (r / 4))).2).trans
      (cap_core_bound hE.cut hε (X u))
    exact (mul_le_mul_of_nonneg_left h hq).trans_eq (by change charge N * (2 / (ρ u) ^ 2) = _; ring)
  change (∫ u in L.I.a..L.I.b, charge N * ‖radialForce χ (F.E.K N) (r / 4) (X u)‖) ≤ _
  calc
    _ ≤ ∫ u in L.I.a..L.I.b, 2 * (charge N / (ρ u) ^ 2) :=
      intervalIntegral.integral_mono_on ht.order hi (hj.const_mul 2) (fun u _ => hp u)
    _ = 2 * (∫ u in Icc L.I.a L.I.b, charge N / (ρ u) ^ 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.order,
        integral_Icc_eq_integral_Ioc]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hdw (by norm_num)).trans_eq (by ring)

end ChaosF.Proofs
