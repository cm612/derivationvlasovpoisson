module

public import RieszChaos.ProofsB.S5.Perturb.FreeReference

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.S5Perturb

open RieszChaos

set_option maxHeartbeats 400000 in
/-- **Scaled free-reference comparison.**  In the scaled coordinates
`(X,hV)/b` the derivative of the independent Vlasov path differs from the
free transport derivative by at most `2 * K * exp(1+K) * h`. -/
theorem norm_fderiv_scaledPath_independent_sub_freeScaledCLM_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {h b : ℝ} (hb : 0 < b) (hhpos : 0 < h) (hh1 : h ≤ 1) (_hbh : b ≤ h) :
    ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      ‖fderiv ℝ (scaledPath b h (fun q w => independentPath Φ s q w) r) z -
        freeScaledCLM h r‖ ≤
        2 * (vlasovFieldLipConst (α := α) (T := T) (f := f) hbase *
          Real.exp (1 + vlasovFieldLipConst (α := α) (T := T) (f := f) hbase)) * h := by
  let K : ℝ := vlasovFieldLipConst (α := α) (T := T) (f := f) hbase
  have hK1 : 1 ≤ K := vlasovFieldLipConst_one_le (α := α) (T := T) (f := f) hbase
  have hK0 : 0 ≤ K := le_trans zero_le_one hK1
  let S : Phase →L[ℝ] Phase := scalePhaseCLM b h
  let U : Phase →L[ℝ] Phase := unscalePhaseCLM b h
  have hSU : S.comp U = ContinuousLinearMap.id ℝ Phase :=
    scalePhaseCLM_comp_unscalePhaseCLM hb.ne' hhpos.ne'
  have hSnorm : ‖S‖ ≤ 1 / b := norm_scalePhaseCLM_le hb hhpos hh1
  intro r hr z
  have hr1 : r ≤ 1 := le_trans hr.2 hh1
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, hr1⟩
  have hsr_profile : s + r ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr1]⟩
  have hs_profile : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let F : Phase → Phase := fun w => independentPath Φ s r w
  have hFcd : ContDiff ℝ 1 F := by
    have h := characteristic_shifted_contDiff hΦ hsr_profile hs_profile
    simpa [F, independentPath] using h
  have hFdiff : DifferentiableAt ℝ F (U z) := hFcd.differentiable (by simp) (U z)
  have hS : HasFDerivAt (fun x : Phase => S x) S (F (U z)) := S.hasFDerivAt
  have hU : HasFDerivAt (fun x : Phase => U x) U z := U.hasFDerivAt
  have hF : HasFDerivAt F (fderiv ℝ F (U z)) (U z) := hFdiff.hasFDerivAt
  have hcomp := hS.comp z (hF.comp z hU)
  have hfun : (fun x : Phase => S x) ∘ (F ∘ fun x : Phase => U x) =
      scaledPath b h (fun q w => independentPath Φ s q w) r := by
    funext x
    simp [S, U, F, scaledPath_eq_clm, Function.comp_def]
  have hfd : fderiv ℝ (scaledPath b h (fun q w => independentPath Φ s q w) r) z =
      S.comp ((fderiv ℝ F (U z)).comp U) := by
    have := hcomp.fderiv
    rw [hfun] at this
    exact this
  let D : Phase →L[ℝ] Phase := fderiv ℝ F (U z)
  let Dfree : Phase →L[ℝ] Phase :=
    (ContinuousLinearMap.fst ℝ Pos Pos + r • ContinuousLinearMap.snd ℝ Pos Pos).prod
      (ContinuousLinearMap.snd ℝ Pos Pos)
  have hDfree_apply : ∀ v : Phase, Dfree v = (position v + r • velocity v, velocity v) := by
    intro v
    simp [Dfree, position, velocity]
  have hfree_eq : freeScaledCLM h r = S.comp (Dfree.comp U) := by
    apply ContinuousLinearMap.ext
    intro x
    have hUx : unscalePhase b h x = U x := rfl
    have hscale : scalePhase b h (unscalePhase b h x) = x :=
      scalePhase_unscalePhase hb.ne' hhpos.ne' x
    calc freeScaledCLM h r x = freeScaled h r x := by rw [freeScaledCLM_apply]
      _ = freeScaled h r (scalePhase b h (unscalePhase b h x)) := by rw [hscale]
      _ = scalePhase b h (predictionFreeFlow r (unscalePhase b h x)) :=
          (scalePhase_freeFlow hb.ne' hhpos.ne' r (unscalePhase b h x)).symm
      _ = S (Dfree (U x)) := by
          have hD : Dfree (U x) = predictionFreeFlow r (unscalePhase b h x) := by
            rw [hDfree_apply, hUx]
            rfl
          rw [hD]
          exact (scalePhaseCLM_apply b h (predictionFreeFlow r (unscalePhase b h x))).symm
  have hdiff_eq : fderiv ℝ (scaledPath b h (fun q w => independentPath Φ s q w) r) z -
      freeScaledCLM h r = S.comp ((D - Dfree).comp U) := by
    rw [hfd, hfree_eq]
    apply ContinuousLinearMap.ext
    intro x
    simp [ContinuousLinearMap.comp_apply, D]
  rw [hdiff_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ ?_
  · positivity
  intro x
  change ‖S ((D - Dfree) (U x))‖ ≤
    2 * (K * Real.exp (1 + K)) * h * ‖x‖
  have hpoint := norm_fderiv_independentPath_sub_freeFlow_le (α := α) (T := T)
    (f := f) (Φ := Φ) hbase hΦ hs hT hr01 (U z) (U x)
  have hDfree_Ux : Dfree (U x) =
      (position (U x) + r • velocity (U x), velocity (U x)) := hDfree_apply (U x)
  have hdiff_apply : (D - Dfree) (U x) =
      (fderiv ℝ F (U z)) (U x) -
        (position (U x) + r • velocity (U x), velocity (U x)) := by
    simp [D, hDfree_Ux]
  rw [hdiff_apply]
  have hbound_UX : ‖(fderiv ℝ F (U z)) (U x) -
      (position (U x) + r • velocity (U x), velocity (U x))‖ ≤
      K * Real.exp (1 + K) * (r * ‖position (U x)‖ + r ^ 2 * ‖velocity (U x)‖) := by
    simpa [F, K] using hpoint
  have hUx_pos : ‖position (U x)‖ ≤ b * ‖x‖ := by
    have h : position (U x) = b • position x := rfl
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    have hple : ‖position x‖ ≤ ‖x‖ := by
      rw [Prod.norm_def]; exact le_max_left _ _
    exact mul_le_mul_of_nonneg_left hple hb.le
  have hUx_vel : ‖velocity (U x)‖ ≤ (b / h) * ‖x‖ := by
    have h : velocity (U x) = (b / h : ℝ) • velocity x := rfl
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hb hhpos)]
    have hvle : ‖velocity x‖ ≤ ‖x‖ := by
      rw [Prod.norm_def]; exact le_max_right _ _
    exact mul_le_mul_of_nonneg_left hvle (div_nonneg hb.le hhpos.le)
  have hcomb : K * Real.exp (1 + K) *
      (r * ‖position (U x)‖ + r ^ 2 * ‖velocity (U x)‖) ≤
      K * Real.exp (1 + K) * (2 * b * h * ‖x‖) := by
    have hcoef : 0 ≤ K * Real.exp (1 + K) :=
      mul_nonneg hK0 (Real.exp_pos _).le
    have hinside : r * ‖position (U x)‖ + r ^ 2 * ‖velocity (U x)‖ ≤
        2 * b * h * ‖x‖ := by
      have h1 : r * ‖position (U x)‖ ≤ r * (b * ‖x‖) :=
        mul_le_mul_of_nonneg_left hUx_pos hr.1
      have h2 : r ^ 2 * ‖velocity (U x)‖ ≤ r ^ 2 * ((b / h) * ‖x‖) :=
        mul_le_mul_of_nonneg_left hUx_vel (sq_nonneg r)
      have hratio : r ^ 2 / h ≤ r := by
        rw [div_le_iff₀ hhpos]
        nlinarith [hr.1, hr.2]
      have hsum : r * ‖position (U x)‖ + r ^ 2 * ‖velocity (U x)‖ ≤
          r * b * ‖x‖ + r ^ 2 * (b / h) * ‖x‖ := by
        nlinarith [h1, h2]
      have hrew : r ^ 2 * (b / h) = b * (r ^ 2 / h) := by field_simp [hhpos.ne']
      calc r * ‖position (U x)‖ + r ^ 2 * ‖velocity (U x)‖
          ≤ r * b * ‖x‖ + r ^ 2 * (b / h) * ‖x‖ := hsum
        _ = b * (r + r ^ 2 / h) * ‖x‖ := by
            rw [hrew]; ring
        _ ≤ b * (2 * h) * ‖x‖ := by
            have hrplus : r + r ^ 2 / h ≤ 2 * h := by
              have hrh : r ≤ h := hr.2
              have : r + r ^ 2 / h ≤ r + r := by linarith
              linarith
            have hb2h : b * (r + r ^ 2 / h) ≤ b * (2 * h) :=
              mul_le_mul_of_nonneg_left hrplus hb.le
            have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
            have hmul := mul_le_mul_of_nonneg_right hb2h hx0
            simpa [mul_assoc] using hmul
        _ = 2 * b * h * ‖x‖ := by ring
    calc K * Real.exp (1 + K) *
          (r * ‖position (U x)‖ + r ^ 2 * ‖velocity (U x)‖)
        ≤ K * Real.exp (1 + K) * (2 * b * h * ‖x‖) :=
          mul_le_mul_of_nonneg_left hinside hcoef
      _ = K * Real.exp (1 + K) * (2 * b * h * ‖x‖) := rfl
  have hSbound : ‖S ((D - Dfree) (U x))‖ ≤
      (1 / b) * (K * Real.exp (1 + K) * (2 * b * h * ‖x‖)) := by
    have h1 : ‖S ((D - Dfree) (U x))‖ ≤ ‖S‖ * ‖(D - Dfree) (U x)‖ :=
      ContinuousLinearMap.le_opNorm S _
    have h2 : ‖(D - Dfree) (U x)‖ ≤
        K * Real.exp (1 + K) * (2 * b * h * ‖x‖) :=
      le_trans hbound_UX hcomb
    exact h1.trans (mul_le_mul hSnorm h2 (norm_nonneg _) (by positivity))
  calc ‖S ((D - Dfree) (U x))‖
      ≤ (1 / b) * (K * Real.exp (1 + K) * (2 * b * h * ‖x‖)) := hSbound
    _ = 2 * (K * Real.exp (1 + K)) * h * ‖x‖ := by
        field_simp [hb.ne']

end RieszChaos.S5Perturb
