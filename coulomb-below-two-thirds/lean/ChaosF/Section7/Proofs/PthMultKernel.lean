module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.GuardIntegrals

/-! # Pointwise majorant for the multiplier row -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (s : ℝ) (X : Config N) (P : Prof) (Bs : ℕ → ℝ)
  (T pad Cf cf : ℝ)

theorem pth_mult_kernel (hP : F.P.Ok) (hR : 0 < scRf N) (x v : Pos) :
    (((scRf N ^ 2 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ))⁻¹ +
      F.Psi N x v / (scRf N * (scRf N ^ 2 + ‖x‖ ^ 2))) ≤
      2 / scRf N * ((max (scRf N) ‖x‖)^2)⁻¹ := by
  let R := scRf N
  let y := max R ‖x‖
  let d := R^2 + ‖x‖^2
  have hy : 0 < y := hR.trans_le (le_max_left _ _)
  have hd : y^2 ≤ d := by
    unfold y d
    rcases le_total R ‖x‖ with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
  have h₀ := (pow_pos hy 2).trans_le hd
  have he : R * y^2 ≤ d ^ (3/2:ℝ) := by
    have hs : R ≤ d ^ (1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    refine (mul_le_mul hs hd (sq_nonneg _) (by positivity)).trans_eq ?_
    rw [show (3/2:ℝ) = 1/2 + 1 by norm_num,Real.rpow_add h₀,Real.rpow_one]
  calc
    _ ≤ (R * y^2)⁻¹ + 1 / (R * y^2) := by
      exact add_le_add (inv_anti₀ (mul_pos hR (pow_pos hy _)) he)
        (div_le_div₀ zero_le_one (guard_psi_bounds F N hP x v).2
          (mul_pos hR (pow_pos hy _)) (mul_le_mul_of_nonneg_left hd hR.le))
    _ = _ := by change _ = 2 / R * (y^2)⁻¹; field_simp; ring

theorem pth_mult_integral (h : F.Setup s P Bs T pad Cf cf N) (hp : F.P.Ok)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) (i k : Fin N) :
    F.Lrow s X i k ≤ charge N * scTau N * (2 / scRf N *
      ∫ u in F.α..F.θ, ((max (scRf N) ‖(F.rel s X i k u).1‖)^2)⁻¹) := by
  have hc := (guard_rel_cont s X P Bs T pad Cf cf h i k).fst.norm
  let ρ := fun u => max (scRf N) ‖(F.rel s X i k u).1‖
  have hh : ContinuousOn ρ (Icc F.α F.θ) := continuousOn_const.sup' hc
  have hi : IntegrableOn (fun u => 2 / scRf N * ((ρ u)^2)⁻¹) (Icc F.α F.θ) :=
    (continuousOn_const.mul ((hh.pow 2).inv₀ fun u _ =>
      pow_ne_zero _ (hR.trans_le (le_max_left _ _)).ne')).integrableOn_compact isCompact_Icc
  unfold Pred.Lrow
  refine mul_le_mul_of_nonneg_left ?_ (by unfold charge; positivity)
  rw [intervalIntegral.integral_of_le h.ok.order, intervalIntegral.integral_of_le h.ok.order,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun u =>
    add_nonneg (by positivity) (div_nonneg (guard_psi_bounds F N hp _ _).1 (by positivity)))
    hi (ae_of_all _ fun u => pth_mult_kernel F hp hR _ _)

end ChaosF.Proofs
