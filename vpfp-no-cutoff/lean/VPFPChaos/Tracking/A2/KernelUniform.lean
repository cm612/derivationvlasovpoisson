module

public import VPFPChaos.Tracking.A2.L2Kernel
public import VPFPChaos.Tracking.A2.RieszIdent
public import CoulombCutoff.Infra.Potential.RegularisationKernel
public import CoulombCutoff.Infra.Potential.Regularisation
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# A2: uniform first-derivative bounds for the smoothed second Riesz kernel

We prove uniform-in-`a` bounds for `DK_a = fderiv (K_a)`, where
`K_a = K * φ_a` is the mollified Coulomb field:

* pointwise decay `‖DK_a(x)‖ ≤ C ‖x‖⁻³` for `x ≠ 0`;
* the representation `DK_a(x) = ∫ φ_a(y) • fderiv kC (x - y) dy` for `‖x‖ ≥ 2a`;
* a difference bound `‖DK_a(x) - DK_a(x')‖ ≤ C ‖x' - x‖ ‖x‖⁻⁴` for
  `‖x‖ ≥ 2a` and `8 ‖x' - x‖ ≤ ‖x‖`.

The constants depend only on the mollifier `φ`, not on `a`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- `kC` is `coulombKernel 1`. -/
lemma trkA2_kC_eq_coulombKernel : kC = fun x : Pos => CoulombCutoff.coulombKernel 1 x := by
  funext x
  exact (trkA2_coulombKernel_one x).symm

/-- `kC` is `C¹` away from the origin. -/
lemma trkA2_contDiffAt_kC {z : Pos} (hz : z ≠ 0) : ContDiffAt ℝ 1 kC z := by
  rw [trkA2_kC_eq_coulombKernel]
  exact contDiffAt_coulombKernel 1 hz

/-- `fderiv kC` is the derivative of `coulombKernel 1`. -/
lemma trkA2_fderiv_kC_eq : fderiv ℝ kC = fderiv ℝ (fun x : Pos => CoulombCutoff.coulombKernel 1 x) := by
  rw [trkA2_kC_eq_coulombKernel]

/-- `‖z‖ ^ (-(n : ℝ)) = (‖z‖ ^ n)⁻¹` for a natural number `n`. -/
lemma trkA2_norm_rpow_neg_nat (z : Pos) (n : ℕ) :
    ‖z‖ ^ (-(n : ℝ)) = ((‖z‖ ^ n)⁻¹) := by
  rw [Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]

/-- Pointwise bound for `fderiv kC`: `‖fderiv kC z‖ ≤ C ‖z‖⁻³` for `z ≠ 0`. -/
lemma trkA2_fderiv_kC_norm_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Pos, z ≠ 0 →
      ‖fderiv ℝ kC z‖ ≤ C * ‖z‖ ^ (-(3 : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hC⟩ := CoulombCutoff.exists_regKernel_bounds
  refine ⟨C₁ * (3 / 4) ^ 3, by positivity, fun z hz => ?_⟩
  set r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  set ε := r / 3 with hεdef
  have hε : 0 < ε := by positivity
  have hlt : 2 * ε < r := by rw [hεdef]; linarith
  have hEq : fderiv ℝ (CoulombCutoff.regKernel ε) z = fderiv ℝ kC z := by
    rw [trkA2_fderiv_kC_eq]
    exact CoulombCutoff.fderiv_regKernel_eq hε hlt
  have hbound := (hC ε hε z).1
  rw [hEq] at hbound
  have hpos : 0 < (ε + r) ^ 3 := by positivity
  have hle' : ‖fderiv ℝ kC z‖ ≤ C₁ / (ε + r) ^ 3 :=
    (le_div_iff₀ hpos).2 (by simpa [mul_comm] using hbound)
  have hle : ‖fderiv ℝ kC z‖ ≤ C₁ * ((ε + r) ^ 3)⁻¹ := by
    simpa [div_eq_mul_inv] using hle'
  have hcalc : ε + r = (4 / 3) * r := by rw [hεdef]; ring
  have hrpow : ((4 / 3) * r) ^ 3 = (64 / 27) * r ^ 3 := by ring
  have hr3 : r ^ (-(3 : ℝ)) = (r ^ 3)⁻¹ := by
    rw [Real.rpow_neg hr.le]
    norm_num
  have hfin : C₁ * ((ε + r) ^ 3)⁻¹ = (C₁ * (3 / 4) ^ 3) * r ^ (-(3 : ℝ)) := by
    rw [hcalc, hrpow, hr3]
    field_simp [hr.ne']
    ring
  rwa [hfin] at hle

/-- `fderiv kC` agrees with `fderiv (regKernel ε)` outside the ball of radius `2ε`. -/
lemma trkA2_fderiv_kC_eq_regKernel {ε : ℝ} (hε : 0 < ε) {z : Pos} (hz : 2 * ε < ‖z‖) :
    fderiv ℝ kC z = fderiv ℝ (CoulombCutoff.regKernel ε) z := by
  rw [trkA2_fderiv_kC_eq]
  exact (CoulombCutoff.fderiv_regKernel_eq hε hz).symm

/-- Uniform difference bound for `fderiv kC`: if `8‖h‖ ≤ ‖z‖`, then
`‖fderiv kC z - fderiv kC (z - h)‖ ≤ C ‖h‖ ‖z‖⁻⁴`, with `C` absolute. -/
lemma trkA2_fderiv_kC_sub_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z h : Pos), z ≠ 0 → h ≠ 0 → 8 * ‖h‖ ≤ ‖z‖ →
      ‖fderiv ℝ kC z - fderiv ℝ kC (z - h)‖ ≤
        C * ‖h‖ * ‖z‖ ^ (-(4 : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hC⟩ := CoulombCutoff.exists_regKernel_bounds
  refine ⟨16 * C₂, by positivity, fun z h hz hh hle => ?_⟩
  set ε : ℝ := 2 * ‖h‖ with hεdef
  have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hε : 0 < ε := by rw [hεdef]; positivity
  have h2hε : 2 * ‖h‖ ≤ ε := by rw [hεdef]
  have hzlt : 2 * ε < ‖z‖ := by rw [hεdef]; linarith
  have hzsub : 2 * ε < ‖z - h‖ := by
    have htri : ‖z‖ - ‖h‖ ≤ ‖z - h‖ := by
      have := norm_sub_norm_le z h
      linarith
    rw [hεdef]
    linarith
  have hEqz : fderiv ℝ kC z = fderiv ℝ (CoulombCutoff.regKernel ε) z :=
    trkA2_fderiv_kC_eq_regKernel hε hzlt
  have hEqzh : fderiv ℝ kC (z - h) = fderiv ℝ (CoulombCutoff.regKernel ε) (z - h) :=
    trkA2_fderiv_kC_eq_regKernel hε hzsub
  have hC₂' : ∀ u : Pos, ‖fderiv ℝ (fderiv ℝ (CoulombCutoff.regKernel ε)) u‖ *
      (ε + ‖u‖) ^ 4 ≤ C₂ := fun u => (hC ε hε u).2
  have hsub := CoulombCutoff.norm_fderiv_regKernel_sub_le (ε := ε) hε hC₂'
    (z := z) (h := h) h2hε
  have hpow : ((ε + ‖z‖) ^ 4)⁻¹ ≤ (‖z‖ ^ 4)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg z]) 4
  have hle' : ‖fderiv ℝ kC z - fderiv ℝ kC (z - h)‖ ≤
      16 * C₂ * ‖h‖ * (‖z‖ ^ 4)⁻¹ := by
    calc ‖fderiv ℝ kC z - fderiv ℝ kC (z - h)‖
        = ‖fderiv ℝ (CoulombCutoff.regKernel ε) z -
            fderiv ℝ (CoulombCutoff.regKernel ε) (z - h)‖ := by rw [hEqz, hEqzh]
      _ ≤ 16 * C₂ * ‖h‖ * ((ε + ‖z‖) ^ 4)⁻¹ := hsub
      _ ≤ 16 * C₂ * ‖h‖ * (‖z‖ ^ 4)⁻¹ := by gcongr
  have hr4 : ‖z‖ ^ (-(4 : ℝ)) = (‖z‖ ^ 4)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg z)]
    norm_num
  calc ‖fderiv ℝ kC z - fderiv ℝ kC (z - h)‖
      ≤ 16 * C₂ * ‖h‖ * (‖z‖ ^ 4)⁻¹ := hle'
    _ = 16 * C₂ * ‖h‖ * ‖z‖ ^ (-(4 : ℝ)) := by rw [hr4]

/-- For `‖x‖ ≥ 2a`, the smoothed kernel derivative is the convolution of `φ_a` with
`fderiv kC`: `DK_a(x) = ∫ y, φ_a(y) • fderiv kC (x - y) dy`. -/
lemma trkA2_DKernelCLM_eq_integral_DkC {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ)
    {a : ℝ} (ha : 0 < a) {x : Pos} (hx : 2 * a ≤ ‖x‖) :
    trkA2_DKernelCLM φ a x =
      ∫ y : Pos, trkA2_phiA φ a y • fderiv ℝ kC (x - y) := by
  set ρ := trkA2_phiA φ a with hρdef
  obtain ⟨Ck, hCk0, hCk⟩ := trkA2_fderiv_kC_norm_bound
  have hρ_cont : Continuous ρ := (trkA2_phiA_contDiff hφ a).continuous
  have hρ_int : Integrable ρ := trkA2_phiA_integrable hφ ha
  have hρ_supp : tsupport ρ ⊆ closedBall (0 : Pos) (a / 2) :=
    closure_minimal (trkA2_phiA_support_subset hφ ha) isClosed_closedBall
  have hρ_bound_coord : ∀ y : Pos, y ∈ Function.support ρ → ‖y‖ ≤ a / 2 := by
    intro y hy
    have hmem := hρ_supp (subset_closure hy)
    simpa [mem_closedBall, dist_zero_right] using hmem
  have hk_meas : Measurable kC := by
    rw [trkA2_kC_eq_coulombKernel]
    exact measurable_coulombKernel 1
  have hfd_meas : Measurable (fun z : Pos => fderiv ℝ kC z) := by
    exact measurable_fderiv ℝ kC
  have hF_meas_pt : ∀ x' : Pos, AEStronglyMeasurable
      (fun y : Pos => ρ y • kC (x' - y)) (volume : Measure Pos) := by
    intro x'
    have hmeas : Measurable (fun y : Pos => ρ y • kC (x' - y)) :=
      hρ_cont.measurable.smul (hk_meas.comp (measurable_const.sub measurable_id))
    exact hmeas.aestronglyMeasurable
  have hF'_meas_pt : ∀ x' : Pos, AEStronglyMeasurable
      (fun y : Pos => ρ y • fderiv ℝ kC (x' - y)) (volume : Measure Pos) := by
    intro x'
    have hcomp : Measurable (fun y : Pos => fderiv ℝ kC (x' - y)) :=
      hfd_meas.comp (measurable_const.sub measurable_id)
    exact (hρ_cont.measurable.smul hcomp).aestronglyMeasurable
  -- integrability of the value integrand
  have hF_int : Integrable (fun y : Pos => ρ y • kC (x - y)) (volume : Measure Pos) := by
    let C0 : ℝ := (2 / (3 * a)) ^ 2
    have hC0 : 0 ≤ C0 := by positivity
    have hmaj : Integrable (fun y : Pos => C0 * ‖ρ y‖) (volume : Measure Pos) :=
      hρ_int.norm.const_mul C0
    refine hmaj.mono' (hF_meas_pt x) (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : ρ y = 0
    · simp [hy]
    · have hy_supp : y ∈ Function.support ρ := hy
      have hyl : ‖y‖ ≤ a / 2 := hρ_bound_coord y hy_supp
      have hdist : 3 * a / 2 ≤ ‖x - y‖ := by
        have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := by
          have := norm_sub_norm_le x y
          linarith
        linarith
      have hk : ‖kC (x - y)‖ ≤ C0 := by
        rw [trkA2_kC_norm]
        have hbase : 0 < 3 * a / 2 := by positivity
        have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le hbase hdist
        have h1 : ‖x - y‖ ^ (-(2 : ℝ)) ≤ (3 * a / 2) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hbase hdist (by norm_num)
        have h2 : (3 * a / 2) ^ (-(2 : ℝ)) = C0 := by
          rw [Real.rpow_neg hbase.le]
          norm_num [C0]
          field_simp
        rwa [h2] at h1
      calc ‖ρ y • kC (x - y)‖ = ‖ρ y‖ * ‖kC (x - y)‖ := norm_smul _ _
        _ ≤ ‖ρ y‖ * C0 := mul_le_mul_of_nonneg_left hk (norm_nonneg _)
        _ = C0 * ‖ρ y‖ := mul_comm _ _
  -- integrability of the derivative integrand and its bound
  let bound : Pos → ℝ := fun y => (Ck * a ^ (-(3 : ℝ))) * ‖ρ y‖
  have hbound_int : Integrable bound (volume : Measure Pos) := by
    have hconst : 0 ≤ Ck * a ^ (-(3 : ℝ)) := by
      refine mul_nonneg hCk0 ?_
      exact Real.rpow_nonneg ha.le _
    exact hρ_int.norm.const_mul (Ck * a ^ (-(3 : ℝ)))
  have h_bound_point : ∀ y : Pos, ∀ x' ∈ ball x (a / 2),
      ‖ρ y • fderiv ℝ kC (x' - y)‖ ≤ bound y := by
    intro y x' hx'
    by_cases hy : ρ y = 0
    · have hρn : ‖ρ y‖ = 0 := by rw [hy, norm_zero]
      rw [norm_smul, hρn, zero_mul]
      change (0 : ℝ) ≤ (Ck * a ^ (-(3 : ℝ))) * ‖ρ y‖
      rw [hρn, mul_zero]
    · have hy_supp : y ∈ Function.support ρ := hy
      have hyl : ‖y‖ ≤ a / 2 := hρ_bound_coord y hy_supp
      have hx1 : 3 * a / 2 ≤ ‖x'‖ := by
        have hball : ‖x' - x‖ < a / 2 := by simpa [mem_ball, dist_eq_norm] using hx'
        have h1 : ‖x‖ - ‖x'‖ ≤ ‖x - x'‖ := by
          have := norm_sub_norm_le x x'
          linarith
        rw [norm_sub_rev] at hball
        linarith
      have hdist : a ≤ ‖x' - y‖ := by
        have h1 : ‖x'‖ - ‖y‖ ≤ ‖x' - y‖ := by
          have := norm_sub_norm_le x' y
          linarith
        linarith
      have hfd := hCk (x' - y) (norm_pos_iff.mp (lt_of_lt_of_le ha hdist))
      have hpow : ‖x' - y‖ ^ (-(3 : ℝ)) ≤ a ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ha hdist (by norm_num)
      have hfd' : ‖fderiv ℝ kC (x' - y)‖ ≤ Ck * a ^ (-(3 : ℝ)) :=
        hfd.trans (mul_le_mul_of_nonneg_left hpow hCk0)
      calc ‖ρ y • fderiv ℝ kC (x' - y)‖
          = ‖ρ y‖ * ‖fderiv ℝ kC (x' - y)‖ := norm_smul _ _
        _ ≤ ‖ρ y‖ * (Ck * a ^ (-(3 : ℝ))) :=
            mul_le_mul_of_nonneg_left hfd' (norm_nonneg _)
        _ = bound y := by ring
  -- differentiability of each integrand
  have h_diff : ∀ y : Pos, ∀ x' ∈ ball x (a / 2),
      HasFDerivAt (fun x'' : Pos => ρ y • kC (x'' - y))
        (ρ y • fderiv ℝ kC (x' - y)) x' := by
    intro y x' hx'
    by_cases hy : ρ y = 0
    · have hzero : (fun x'' : Pos => ρ y • kC (x'' - y)) = fun _ => (0 : Pos) := by
        funext z
        simp [hy]
      rw [hzero]
      have hz : (0 : ℝ) • fderiv ℝ kC (x' - y) = (0 : Pos →L[ℝ] Pos) := by
        ext v
        simp
      rw [hy, hz]
      exact hasFDerivAt_const (0 : Pos) x'
    · have hy_supp : y ∈ Function.support ρ := hy
      have hyl : ‖y‖ ≤ a / 2 := hρ_bound_coord y hy_supp
      have hx1 : 3 * a / 2 ≤ ‖x'‖ := by
        have hball : ‖x' - x‖ < a / 2 := by simpa [mem_ball, dist_eq_norm] using hx'
        have h1 : ‖x‖ - ‖x'‖ ≤ ‖x - x'‖ := by
          have := norm_sub_norm_le x x'
          linarith
        rw [norm_sub_rev] at hball
        linarith
      have hdist : a ≤ ‖x' - y‖ := by
        have h1 : ‖x'‖ - ‖y‖ ≤ ‖x' - y‖ := by
          have := norm_sub_norm_le x' y
          linarith
        linarith
      have hne : x' - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le ha hdist)
      have hd : DifferentiableAt ℝ kC (x' - y) :=
        (trkA2_contDiffAt_kC hne).differentiableAt (by norm_num)
      have hinner : HasFDerivAt (fun x'' : Pos => x'' - y)
          (ContinuousLinearMap.id ℝ Pos) x' :=
        (hasFDerivAt_id x').sub_const y
      have hcomp := hd.hasFDerivAt.comp x' hinner
      have hcomp' : HasFDerivAt (fun x'' : Pos => kC (x'' - y))
          (fderiv ℝ kC (x' - y)) x' := by
        simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using hcomp
      exact hcomp'.const_smul (ρ y)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := (volume : Measure Pos)) (𝕜 := ℝ)
    (F := fun x' y => ρ y • kC (x' - y))
    (F' := fun x' y => ρ y • fderiv ℝ kC (x' - y))
    (bound := bound) (x₀ := x) (s := ball x (a / 2))
    (ball_mem_nhds x (by positivity)) (Filter.Eventually.of_forall hF_meas_pt)
    hF_int (hF'_meas_pt x) (Filter.Eventually.of_forall h_bound_point)
    hbound_int (Filter.Eventually.of_forall h_diff)
  have hfun : (fun x' : Pos => ∫ y : Pos, ρ y • kC (x' - y)) = trkA2_K φ a := by
    funext x'
    rw [show trkA2_K φ a x' = ∫ y : Pos,
      trkA2_phiA φ a y • CoulombCutoff.coulombKernel 1 (x' - y) from rfl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [ρ]
    simp only [trkA2_coulombKernel_one]
  rw [hfun] at hmain
  exact hmain.fderiv

/-- Integrability of the convolution integrand in the representation of `DK_a(x)`. -/
lemma trkA2_integrable_DkC_integral {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ)
    {a : ℝ} (ha : 0 < a) {x : Pos} (hx : 2 * a ≤ ‖x‖) :
    Integrable (fun y : Pos =>
      trkA2_phiA φ a y • fderiv ℝ kC (x - y)) (volume : Measure Pos) := by
  set ρ := trkA2_phiA φ a with hρdef
  obtain ⟨Ck, hCk0, hCk⟩ := trkA2_fderiv_kC_norm_bound
  have hρ_cont : Continuous ρ := (trkA2_phiA_contDiff hφ a).continuous
  have hρ_int : Integrable ρ := trkA2_phiA_integrable hφ ha
  have hρ_supp : tsupport ρ ⊆ closedBall (0 : Pos) (a / 2) :=
    closure_minimal (trkA2_phiA_support_subset hφ ha) isClosed_closedBall
  have hρ_bound_coord : ∀ y : Pos, y ∈ Function.support ρ → ‖y‖ ≤ a / 2 := by
    intro y hy
    have hmem := hρ_supp (subset_closure hy)
    simpa [mem_closedBall, dist_zero_right] using hmem
  have hfd_meas : Measurable (fun z : Pos => fderiv ℝ kC z) := measurable_fderiv ℝ kC
  have hmeas : AEStronglyMeasurable (fun y : Pos => ρ y • fderiv ℝ kC (x - y))
      (volume : Measure Pos) := by
    have hcomp : Measurable (fun y : Pos => fderiv ℝ kC (x - y)) :=
      hfd_meas.comp (measurable_const.sub measurable_id)
    exact (hρ_cont.measurable.smul hcomp).aestronglyMeasurable
  have hconst : 0 ≤ Ck * a ^ (-(3 : ℝ)) :=
    mul_nonneg hCk0 (Real.rpow_nonneg ha.le _)
  have hmaj : Integrable (fun y : Pos => (Ck * a ^ (-(3 : ℝ))) * ‖ρ y‖)
      (volume : Measure Pos) := hρ_int.norm.const_mul _
  refine hmaj.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : ρ y = 0
  · have hρn : ‖ρ y‖ = 0 := by rw [hy, norm_zero]
    rw [norm_smul, hρn, zero_mul]
    simp [hρn]
  · have hy_supp : y ∈ Function.support ρ := hy
    have hyl : ‖y‖ ≤ a / 2 := hρ_bound_coord y hy_supp
    have hdist : a ≤ ‖x - y‖ := by
      have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := by
        have := norm_sub_norm_le x y
        linarith
      linarith
    have hfd := hCk (x - y) (norm_pos_iff.mp (lt_of_lt_of_le ha hdist))
    have hpow : ‖x - y‖ ^ (-(3 : ℝ)) ≤ a ^ (-(3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ha hdist (by norm_num)
    have hfd' : ‖fderiv ℝ kC (x - y)‖ ≤ Ck * a ^ (-(3 : ℝ)) :=
      hfd.trans (mul_le_mul_of_nonneg_left hpow hCk0)
    calc ‖ρ y • fderiv ℝ kC (x - y)‖
        = ‖ρ y‖ * ‖fderiv ℝ kC (x - y)‖ := norm_smul _ _
      _ ≤ ‖ρ y‖ * (Ck * a ^ (-(3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hfd' (norm_nonneg _)
      _ = (Ck * a ^ (-(3 : ℝ))) * ‖ρ y‖ := mul_comm _ _

end VPFPChaos.Tracking.A2
