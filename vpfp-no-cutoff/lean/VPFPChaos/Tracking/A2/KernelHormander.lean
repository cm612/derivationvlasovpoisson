module

public import VPFPChaos.Tracking.A2.KernelUniform
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A2: Hörmander-type uniform kernel bounds for the second Riesz kernel

We turn the representation of `DK_a` into uniform pointwise and difference bounds:

* `‖DK_a(x)‖ ≤ C ‖x‖⁻³` for every `x ≠ 0`, uniformly in `a`;
* `‖DK_a(x) - DK_a(x')‖ ≤ C ‖x' - x‖ ‖x‖⁻⁴` when `‖x‖ ≥ 2a` and
  `16 ‖x' - x‖ ≤ ‖x‖`.

The constants depend only on the mollifier `φ`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- Homogeneity of `kC` for positive rescalings. -/
lemma trkA2_kC_smul {c : ℝ} (hc : 0 < c) (z : Pos) :
    kC (c • z) = (c ^ 2)⁻¹ • kC z := by
  rw [trkA2_kC_eq_coulombKernel]
  exact CoulombCutoff.coulombKernel_smul hc z

/-- At `a = 1`, the rescaled mollifier is the original mollifier. -/
lemma trkA2_phiA_one (φ : Pos → ℝ) (u : Pos) : trkA2_phiA φ 1 u = φ u := by
  unfold trkA2_phiA
  simp

/-- The mollified Coulomb field rescales with `K_a(x) = a⁻² K_1(x/a)`. -/
lemma trkA2_K_scale {φ : Pos → ℝ} {a : ℝ} (ha : 0 < a) (x : Pos) :
    trkA2_K φ a x = (a ^ 2)⁻¹ • trkA2_K φ 1 (a⁻¹ • x) := by
  have hρ : ∀ u : Pos, trkA2_phiA φ a (a • u) = (a ^ 3)⁻¹ * φ u := by
    intro u
    unfold trkA2_phiA
    have hsm : a⁻¹ • (a • u) = u := by
      rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rw [hsm]
  have hK1 : trkA2_K φ 1 (a⁻¹ • x) =
      ∫ u : Pos, φ u • kC (a⁻¹ • x - u) := by
    unfold trkA2_K CoulombCutoff.kernelConv
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [trkA2_coulombKernel_one, trkA2_phiA_one]
  let F : Pos → Pos := fun y => trkA2_phiA φ a y • kC (x - y)
  have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Pos))
    (F := Pos) (f := F) (R := a) (hR := ha.le)
  have hfin : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  rw [hfin] at hcomp
  have hcalc : (fun u : Pos => F (a • u)) =
      fun u => (a ^ 5)⁻¹ • (φ u • kC (a⁻¹ • x - u)) := by
    funext u
    dsimp only [F]
    rw [hρ u]
    have hz : x - a • u = a • (a⁻¹ • x - u) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    rw [hz, trkA2_kC_smul ha]
    simp only [smul_smul]
    congr 1
    field_simp [ha.ne']
  have hint_eq : (∫ u : Pos, F (a • u)) =
      (a ^ 5)⁻¹ • ∫ u : Pos, φ u • kC (a⁻¹ • x - u) := by
    rw [hcalc, MeasureTheory.integral_smul]
  have hL : (∫ y : Pos, F y) = a ^ 3 • ∫ u : Pos, F (a • u) := by
    calc (∫ y : Pos, F y)
        = a ^ 3 • ((a ^ 3)⁻¹ • ∫ y : Pos, F y) := by
          rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 ha.ne'), one_smul]
      _ = a ^ 3 • ∫ u : Pos, F (a • u) := by rw [hcomp]
  have hKa : trkA2_K φ a x = ∫ y : Pos, F y := by
    unfold trkA2_K CoulombCutoff.kernelConv
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [F]
    rw [trkA2_coulombKernel_one]
  rw [hKa, hL, hint_eq, hK1]
  simp only [smul_smul]
  congr 1
  field_simp [ha.ne']

/-- Derivative of the scaling identity: `DK_a(x) = a⁻³ DK_1(x/a)`. -/
lemma trkA2_DKernelCLM_scale {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ)
    {a : ℝ} (ha : 0 < a) (x : Pos) :
    trkA2_DKernelCLM φ a x = (a ^ 3)⁻¹ • trkA2_DKernelCLM φ 1 (a⁻¹ • x) := by
  have hlin : DifferentiableAt ℝ (fun z : Pos => a⁻¹ • z) x :=
    ((hasFDerivAt_id x).const_smul a⁻¹).differentiableAt
  have hKdiff : DifferentiableAt ℝ (trkA2_K φ 1) (a⁻¹ • x) :=
    trkA2_K_differentiableAt hφ (a := 1) one_pos (a⁻¹ • x)
  have hcomp : DifferentiableAt ℝ (fun z : Pos => trkA2_K φ 1 (a⁻¹ • z)) x :=
    hKdiff.comp x hlin
  have hfun : trkA2_K φ a = fun z : Pos => (a ^ 2)⁻¹ • trkA2_K φ 1 (a⁻¹ • z) :=
    funext (trkA2_K_scale ha)
  have hsmul_eq : (fun z : Pos => (a ^ 2)⁻¹ • trkA2_K φ 1 (a⁻¹ • z)) =
      (a ^ 2)⁻¹ • (fun z : Pos => trkA2_K φ 1 (a⁻¹ • z)) := by
    funext z
    rfl
  have h1 : fderiv ℝ (fun z : Pos => (a ^ 2)⁻¹ • trkA2_K φ 1 (a⁻¹ • z)) x =
      (a ^ 2)⁻¹ • fderiv ℝ (fun z : Pos => trkA2_K φ 1 (a⁻¹ • z)) x := by
    rw [hsmul_eq]
    exact fderiv_const_smul (𝕜 := ℝ) hcomp ((a ^ 2)⁻¹)
  have h2 : fderiv ℝ (fun z : Pos => trkA2_K φ 1 (a⁻¹ • z)) x =
      (fderiv ℝ (trkA2_K φ 1) (a⁻¹ • x)).comp
        (a⁻¹ • ContinuousLinearMap.id ℝ Pos) := by
    have hlin' : HasFDerivAt (fun z : Pos => a⁻¹ • z)
        (a⁻¹ • ContinuousLinearMap.id ℝ Pos) x :=
      (hasFDerivAt_id x).const_smul a⁻¹
    have hc := fderiv_comp x hKdiff hlin
    simpa [Function.comp_def, hlin'.fderiv] using hc
  unfold trkA2_DKernelCLM
  rw [hfun, h1, h2]
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  set L : Pos →L[ℝ] Pos := fderiv ℝ (trkA2_K φ 1) (a⁻¹ • x)
  change (a ^ 2)⁻¹ • L (a⁻¹ • v) = (a ^ 3)⁻¹ • L v
  rw [map_smul, smul_smul]
  congr 1
  field_simp [ha.ne']

/-- A global bound on `DK_1 = fderiv K_1`, from the direct bound at `a = 1`. -/
lemma trkA2_DKernelCLM_bound_one {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Pos, ‖trkA2_DKernelCLM φ 1 w‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := trkA2_DKernel_bound hφ (a := 1) one_pos
  refine ⟨C, hC0, fun w => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun v => ?_
  change ‖(fderiv ℝ (trkA2_K φ 1) w) v‖ ≤ C * ‖v‖
  rw [← trkA2_DKernel_eq_fderiv hφ one_pos w v]
  exact hC w v

/-- Uniform pointwise bound for the smoothed second Riesz kernel:
`‖DK_a(x)‖ ≤ C ‖x‖⁻³` for every `x ≠ 0`, with `C` independent of `a`. -/
lemma trkA2_DKernelCLM_norm_uniform {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ x : Pos, x ≠ 0 →
      ‖trkA2_DKernelCLM φ a x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ)) := by
  obtain ⟨Ck, hCk0, hCk⟩ := trkA2_fderiv_kC_norm_bound
  obtain ⟨C1, hC10, hC1⟩ := trkA2_DKernelCLM_bound_one hφ
  let Cl : ℝ := Ck * (4 / 3) ^ 3
  let Cs : ℝ := 8 * C1
  have hCl0 : 0 ≤ Cl := by dsimp [Cl]; positivity
  have hCs0 : 0 ≤ Cs := by dsimp [Cs]; positivity
  refine ⟨max Cl Cs, le_trans hCl0 (le_max_left _ _),
    fun a ha x hx => ?_⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hρ_int : Integrable (trkA2_phiA φ a) := trkA2_phiA_integrable hφ ha
  have hρ_nn : ∀ y : Pos, 0 ≤ trkA2_phiA φ a y := fun y => trkA2_phiA_nonneg hφ ha.le y
  by_cases hsmall : ‖x‖ < 2 * a
  · -- small `x`: use scaling to `a = 1`
    have hscale := trkA2_DKernelCLM_scale hφ ha x
    have hcoef : |((a ^ 3)⁻¹ : ℝ)| = (a ^ 3)⁻¹ := by
      rw [abs_of_pos (by positivity)]
    have hC1x : ‖trkA2_DKernelCLM φ 1 (a⁻¹ • x)‖ ≤ C1 := hC1 _
    have hstep : ‖trkA2_DKernelCLM φ a x‖ ≤ C1 * (a ^ 3)⁻¹ := by
      calc ‖trkA2_DKernelCLM φ a x‖
          = (a ^ 3)⁻¹ * ‖trkA2_DKernelCLM φ 1 (a⁻¹ • x)‖ := by
            rw [hscale, norm_smul, Real.norm_eq_abs, hcoef]
        _ ≤ (a ^ 3)⁻¹ * C1 := mul_le_mul_of_nonneg_left hC1x (by positivity)
        _ = C1 * (a ^ 3)⁻¹ := mul_comm _ _
    have hbase : ‖x‖ / 2 ≤ a := by linarith
    have hbasepos : 0 < ‖x‖ / 2 := by positivity
    have hrpow1 : a ^ (-(3 : ℝ)) ≤ (‖x‖ / 2) ^ (-(3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hbasepos hbase (by norm_num)
    have hrpow2 : (‖x‖ / 2) ^ (-(3 : ℝ)) = 8 * ‖x‖ ^ (-(3 : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : (2 : ℝ) ^ (-(3 : ℝ)) = (8 : ℝ)⁻¹ := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [h2]
      field_simp
    have hbound : a ^ (-(3 : ℝ)) ≤ 8 * ‖x‖ ^ (-(3 : ℝ)) :=
      hrpow1.trans (le_of_eq hrpow2)
    have ha3 : (a ^ 3)⁻¹ = a ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg ha.le]
      norm_num
    calc ‖trkA2_DKernelCLM φ a x‖
        ≤ C1 * (a ^ 3)⁻¹ := hstep
      _ = C1 * a ^ (-(3 : ℝ)) := by rw [ha3]
      _ ≤ C1 * (8 * ‖x‖ ^ (-(3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hbound hC10
      _ = Cs * ‖x‖ ^ (-(3 : ℝ)) := by dsimp [Cs]; ring
      _ ≤ max Cl Cs * ‖x‖ ^ (-(3 : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hxpos.le _)
  · -- large `x`: use the convolution representation and the bound on `fderiv kC`
    have hxge : 2 * a ≤ ‖x‖ := le_of_not_gt hsmall
    have hrep := trkA2_DKernelCLM_eq_integral_DkC hφ ha hxge
    have hint := trkA2_integrable_DkC_integral hφ ha hxge
    have hsupp : tsupport (trkA2_phiA φ a) ⊆ closedBall (0 : Pos) (a / 2) :=
      closure_minimal (trkA2_phiA_support_subset hφ ha) isClosed_closedBall
    have hpoint : ∀ y : Pos, ‖trkA2_phiA φ a y • fderiv ℝ kC (x - y)‖ ≤
        (Cl * ‖x‖ ^ (-(3 : ℝ))) * trkA2_phiA φ a y := by
      intro y
      by_cases hy : trkA2_phiA φ a y = 0
      · have hρn : ‖trkA2_phiA φ a y‖ = 0 := by rw [hy, norm_zero]
        rw [norm_smul, hρn, zero_mul]
        change (0 : ℝ) ≤ (Cl * ‖x‖ ^ (-(3 : ℝ))) * trkA2_phiA φ a y
        rw [hy, mul_zero]
      · have hy_supp : y ∈ Function.support (trkA2_phiA φ a) := hy
        have hyl : ‖y‖ ≤ a / 2 := by
          have hmem := hsupp (subset_closure hy_supp)
          simpa [mem_closedBall, dist_zero_right] using hmem
        have hylx : ‖y‖ ≤ ‖x‖ / 4 := by
          have : a / 2 ≤ ‖x‖ / 4 := by linarith
          linarith
        have hdist : 3 * ‖x‖ / 4 ≤ ‖x - y‖ := by
          have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := by
            have := norm_sub_norm_le x y
            linarith
          linarith
        have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hdist
        have hfd := hCk (x - y) (norm_pos_iff.mp hpos)
        have hbasepos : 0 < 3 * ‖x‖ / 4 := by positivity
        have hpow : ‖x - y‖ ^ (-(3 : ℝ)) ≤ (3 * ‖x‖ / 4) ^ (-(3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hbasepos hdist (by norm_num)
        have hpow' : (3 * ‖x‖ / 4) ^ (-(3 : ℝ)) = (4 / 3) ^ 3 * ‖x‖ ^ (-(3 : ℝ)) := by
          have heq : 3 * ‖x‖ / 4 = (3 / 4) * ‖x‖ := by ring
          rw [heq, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4) hxpos.le]
          have h34 : (3 / 4 : ℝ) ^ (-(3 : ℝ)) = (4 / 3) ^ 3 := by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
            norm_num
          rw [h34]
        have hpow'' : ‖x - y‖ ^ (-(3 : ℝ)) ≤
            (4 / 3) ^ 3 * ‖x‖ ^ (-(3 : ℝ)) := hpow.trans (le_of_eq hpow')
        have hfd' : ‖fderiv ℝ kC (x - y)‖ ≤ Cl * ‖x‖ ^ (-(3 : ℝ)) := by
          calc ‖fderiv ℝ kC (x - y)‖
              ≤ Ck * ‖x - y‖ ^ (-(3 : ℝ)) := hfd
            _ ≤ Ck * ((4 / 3) ^ 3 * ‖x‖ ^ (-(3 : ℝ))) :=
                mul_le_mul_of_nonneg_left hpow'' hCk0
            _ = Cl * ‖x‖ ^ (-(3 : ℝ)) := by dsimp [Cl]; ring
        calc ‖trkA2_phiA φ a y • fderiv ℝ kC (x - y)‖
            = ‖trkA2_phiA φ a y‖ * ‖fderiv ℝ kC (x - y)‖ := norm_smul _ _
          _ ≤ trkA2_phiA φ a y * (Cl * ‖x‖ ^ (-(3 : ℝ))) := by
              rw [Real.norm_of_nonneg (hρ_nn y)]
              exact mul_le_mul_of_nonneg_left hfd' (hρ_nn y)
          _ = (Cl * ‖x‖ ^ (-(3 : ℝ))) * trkA2_phiA φ a y := by ring
    have hmaj_int : Integrable (fun y : Pos =>
        (Cl * ‖x‖ ^ (-(3 : ℝ))) * trkA2_phiA φ a y) :=
      hρ_int.const_mul _
    calc ‖trkA2_DKernelCLM φ a x‖
        = ‖∫ y : Pos, trkA2_phiA φ a y • fderiv ℝ kC (x - y)‖ := by rw [hrep]
      _ ≤ ∫ y : Pos, ‖trkA2_phiA φ a y • fderiv ℝ kC (x - y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : Pos, (Cl * ‖x‖ ^ (-(3 : ℝ))) * trkA2_phiA φ a y :=
          integral_mono hint.norm hmaj_int hpoint
      _ = (Cl * ‖x‖ ^ (-(3 : ℝ))) * ∫ y : Pos, trkA2_phiA φ a y := by
          rw [integral_const_mul]
      _ = Cl * ‖x‖ ^ (-(3 : ℝ)) := by rw [trkA2_phiA_integral hφ ha, mul_one]
      _ ≤ max Cl Cs * ‖x‖ ^ (-(3 : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hxpos.le _)

/-- Uniform difference bound for the smoothed second Riesz kernel:
if `4a ≤ ‖w‖` and `16 ‖w' - w‖ ≤ ‖w‖`, then
`‖DK_a(w) - DK_a(w')‖ ≤ C ‖w' - w‖ ‖w‖⁻⁴`, with `C` independent of `a`. -/
lemma trkA2_DKernelCLM_sub_uniform {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (w w' : Pos),
      4 * a ≤ ‖w‖ → 16 * ‖w' - w‖ ≤ ‖w‖ →
      ‖trkA2_DKernelCLM φ a w - trkA2_DKernelCLM φ a w'‖ ≤
        C * ‖w' - w‖ * ‖w‖ ^ (-(4 : ℝ)) := by
  obtain ⟨Ck2, hCk20, hsub⟩ := trkA2_fderiv_kC_sub_bound
  let Cd : ℝ := Ck2 * (8 / 7) ^ 4
  have hCd0 : 0 ≤ Cd := by dsimp [Cd]; positivity
  refine ⟨Cd, hCd0, fun a ha w w' hw hd => ?_⟩
  by_cases hzero : w' - w = 0
  · have hw'e : w' = w := sub_eq_zero.mp hzero
    rw [hw'e]
    simp
  have hdpos : 0 < ‖w' - w‖ := norm_pos_iff.mpr hzero
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw
  have hrep_w := trkA2_DKernelCLM_eq_integral_DkC hφ ha (x := w) (by linarith)
  have hw'2a : 2 * a ≤ ‖w'‖ := by
    have htri : ‖w‖ - ‖w'‖ ≤ ‖w - w'‖ := by
      have := norm_sub_norm_le w w'
      linarith
    have hd' : ‖w - w'‖ = ‖w' - w‖ := norm_sub_rev w w'
    rw [hd'] at htri
    have hdw : ‖w' - w‖ ≤ ‖w‖ / 16 := by linarith
    linarith
  have hrep_w' := trkA2_DKernelCLM_eq_integral_DkC hφ ha (x := w') hw'2a
  have hint_w := trkA2_integrable_DkC_integral hφ ha (x := w) (by linarith)
  have hint_w' := trkA2_integrable_DkC_integral hφ ha (x := w') hw'2a
  have hρ_int : Integrable (trkA2_phiA φ a) := trkA2_phiA_integrable hφ ha
  have hρ_nn : ∀ y : Pos, 0 ≤ trkA2_phiA φ a y := fun y => trkA2_phiA_nonneg hφ ha.le y
  have hsupp : tsupport (trkA2_phiA φ a) ⊆ closedBall (0 : Pos) (a / 2) :=
    closure_minimal (trkA2_phiA_support_subset hφ ha) isClosed_closedBall
  have hdiff_eq : trkA2_DKernelCLM φ a w - trkA2_DKernelCLM φ a w' =
      ∫ y : Pos, (trkA2_phiA φ a y • fderiv ℝ kC (w - y) -
        trkA2_phiA φ a y • fderiv ℝ kC (w' - y)) := by
    rw [hrep_w, hrep_w']
    exact (integral_sub hint_w hint_w').symm
  have hpoint : ∀ y : Pos,
      ‖trkA2_phiA φ a y • fderiv ℝ kC (w - y) -
        trkA2_phiA φ a y • fderiv ℝ kC (w' - y)‖ ≤
        (Cd * ‖w' - w‖ * ‖w‖ ^ (-(4 : ℝ))) * trkA2_phiA φ a y := by
    intro y
    have hnormeq : ‖trkA2_phiA φ a y • fderiv ℝ kC (w - y) -
        trkA2_phiA φ a y • fderiv ℝ kC (w' - y)‖ =
        trkA2_phiA φ a y * ‖fderiv ℝ kC (w - y) - fderiv ℝ kC (w' - y)‖ := by
      have heq : trkA2_phiA φ a y • fderiv ℝ kC (w - y) -
          trkA2_phiA φ a y • fderiv ℝ kC (w' - y) =
          trkA2_phiA φ a y • (fderiv ℝ kC (w - y) - fderiv ℝ kC (w' - y)) := by
        ext v
        simp [smul_sub]
      rw [heq, norm_smul, Real.norm_of_nonneg (hρ_nn y)]
    by_cases hy : trkA2_phiA φ a y = 0
    · rw [hnormeq, hy]
      simp
    · have hy_supp : y ∈ Function.support (trkA2_phiA φ a) := hy
      have hyl : ‖y‖ ≤ a / 2 := by
        have hmem := hsupp (subset_closure hy_supp)
        simpa [mem_closedBall, dist_zero_right] using hmem
      have hz : w - y ≠ 0 := by
        have hge : 7 * ‖w‖ / 8 ≤ ‖w - y‖ := by
          have h1 : ‖w‖ - ‖y‖ ≤ ‖w - y‖ := by
            have := norm_sub_norm_le w y
            linarith
          have ha8 : a / 2 ≤ ‖w‖ / 8 := by linarith
          linarith
        exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hge)
      have hh : w - w' ≠ 0 := by
        exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hzero))
      have hcond : 8 * ‖w - w'‖ ≤ ‖w - y‖ := by
        have hge : 7 * ‖w‖ / 8 ≤ ‖w - y‖ := by
          have h1 : ‖w‖ - ‖y‖ ≤ ‖w - y‖ := by
            have := norm_sub_norm_le w y
            linarith
          have ha8 : a / 2 ≤ ‖w‖ / 8 := by linarith
          linarith
        have hd8 : 8 * ‖w - w'‖ ≤ ‖w‖ / 2 := by
          rw [norm_sub_rev w w']
          linarith
        linarith
      have hsuby := hsub (w - y) (w - w') hz hh hcond
      have hEq : (w - y) - (w - w') = w' - y := by abel
      rw [hEq] at hsuby
      have hpow : ‖w - y‖ ^ (-(4 : ℝ)) ≤
          (8 / 7) ^ 4 * ‖w‖ ^ (-(4 : ℝ)) := by
        have hge : 7 * ‖w‖ / 8 ≤ ‖w - y‖ := by
          have h1 : ‖w‖ - ‖y‖ ≤ ‖w - y‖ := by
            have := norm_sub_norm_le w y
            linarith
          have ha8 : a / 2 ≤ ‖w‖ / 8 := by linarith
          linarith
        have hbasepos : 0 < 7 * ‖w‖ / 8 := by positivity
        have hr := Real.rpow_le_rpow_of_nonpos hbasepos hge (by norm_num : -(4 : ℝ) ≤ 0)
        have heq : 7 * ‖w‖ / 8 = (7 / 8) * ‖w‖ := by ring
        rw [heq, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7 / 8) hwpos.le] at hr
        have h78 : (7 / 8 : ℝ) ^ (-(4 : ℝ)) = (8 / 7) ^ 4 := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 7 / 8)]
          norm_num
        rw [h78] at hr
        linarith
      have hdiffnorm : ‖fderiv ℝ kC (w - y) - fderiv ℝ kC (w' - y)‖ ≤
          Cd * ‖w - w'‖ * ‖w‖ ^ (-(4 : ℝ)) := by
        calc ‖fderiv ℝ kC (w - y) - fderiv ℝ kC (w' - y)‖
            ≤ Ck2 * ‖w - w'‖ * ‖w - y‖ ^ (-(4 : ℝ)) := hsuby
          _ ≤ Ck2 * ‖w - w'‖ * ((8 / 7) ^ 4 * ‖w‖ ^ (-(4 : ℝ))) := by
              gcongr
          _ = Cd * ‖w - w'‖ * ‖w‖ ^ (-(4 : ℝ)) := by dsimp [Cd]; ring
      rw [hnormeq]
      have hd' : ‖w - w'‖ = ‖w' - w‖ := norm_sub_rev w w'
      rw [hd'] at hdiffnorm
      calc trkA2_phiA φ a y * ‖fderiv ℝ kC (w - y) - fderiv ℝ kC (w' - y)‖
          ≤ trkA2_phiA φ a y * (Cd * ‖w' - w‖ * ‖w‖ ^ (-(4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiffnorm (hρ_nn y)
        _ = (Cd * ‖w' - w‖ * ‖w‖ ^ (-(4 : ℝ))) * trkA2_phiA φ a y := by ring
  have hdiff_int : Integrable (fun y : Pos =>
      (trkA2_phiA φ a y • fderiv ℝ kC (w - y) -
        trkA2_phiA φ a y • fderiv ℝ kC (w' - y))) := hint_w.sub hint_w'
  have hmaj_int : Integrable (fun y : Pos =>
      (Cd * ‖w' - w‖ * ‖w‖ ^ (-(4 : ℝ))) * trkA2_phiA φ a y) :=
    hρ_int.const_mul _
  calc ‖trkA2_DKernelCLM φ a w - trkA2_DKernelCLM φ a w'‖
      = ‖∫ y : Pos, (trkA2_phiA φ a y • fderiv ℝ kC (w - y) -
          trkA2_phiA φ a y • fderiv ℝ kC (w' - y))‖ := by rw [hdiff_eq]
    _ ≤ ∫ y : Pos, ‖trkA2_phiA φ a y • fderiv ℝ kC (w - y) -
          trkA2_phiA φ a y • fderiv ℝ kC (w' - y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : Pos, (Cd * ‖w' - w‖ * ‖w‖ ^ (-(4 : ℝ))) * trkA2_phiA φ a y :=
        integral_mono hdiff_int.norm hmaj_int hpoint
    _ = (Cd * ‖w' - w‖ * ‖w‖ ^ (-(4 : ℝ))) * ∫ y : Pos, trkA2_phiA φ a y := by
        rw [integral_const_mul]
    _ = Cd * ‖w' - w‖ * ‖w‖ ^ (-(4 : ℝ)) := by rw [trkA2_phiA_integral hφ ha, mul_one]

end VPFPChaos.Tracking.A2
