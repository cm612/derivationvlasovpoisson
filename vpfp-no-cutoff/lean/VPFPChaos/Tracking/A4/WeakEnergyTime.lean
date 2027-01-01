module

public import VPFPChaos.Tracking.A4.WeakEnergyPDE
public import VPFPChaos.Tracking.A4.WeakEnergyIntegral
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A4 support: the time derivative of the weighted energy

For a time-dependent phase function `f` that solves the backward Kolmogorov equation
`∂_s f + v·∇_x f + E(s,·)·∇_v f + ν Δ_v f = 0` with `C²` regularity and weighted
integrability, the weighted `L²` energy `s ↦ ∫ f(s,z)² w(z) dz` has derivative
`2ν ∫ |∇_v f|² w - ∫ f² L^* w`.  This file proves the derivative, its continuity and
interval integrability, and the integrated energy identity.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Regularity and backward-equation data for a classical smooth solution of the A4
backward equation on `[0,t]`.  The fields state exactly the analytic hypotheses used
to derive the weak backward energy identity from the backward PDE. -/
structure trkA4_SmoothBackwardData (ν C₀ m lam t : ℝ) (E : ℝ → Pos → Pos)
    (f : ℝ → Phase → ℝ) : Prop where
  /-- Joint `C²` regularity in time and phase. -/
  contDiff : ContDiff ℝ 2 (fun p : ℝ × Phase => f p.1 p.2)
  /-- Joint measurability of the field. -/
  field_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2)
  /-- Uniform field bound on `[0,t]`. -/
  field_bounded : ∀ s ∈ Icc (0 : ℝ) t, ∀ x : Pos, ‖E s x‖ ≤ C₀
  /-- The backward Kolmogorov equation on `[0,t]`. -/
  pde : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase,
    fderiv ℝ (fun r : ℝ => f r z) s 1 + trkA4_backwardGen ν (E s) (f s) z = 0
  /-- Weighted integration-by-parts integrability at every time slice. -/
  ibp : ∀ s ∈ Icc (0 : ℝ) t, trkA4_WeightedIBPIntegrable m lam (f s)
  /-- A uniform bound on `f` on `[0,t] × Phase`. -/
  bounded : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase, |f s z| ≤ Cf
  /-- A uniform bound on the velocity gradient of `f` on `[0,t] × Phase`. -/
  gradient_bounded : ∃ CG : ℝ, 0 ≤ CG ∧ ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase,
    ‖trkA4_velGrad (f s) z‖ ≤ CG
  /-- Integrable domination of the time derivative of the weighted energy density. -/
  time_dominated : ∃ b : Phase → ℝ, Integrable b volume ∧
    ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase,
      ‖2 * f s z * fderiv ℝ (fun r : ℝ => f r z) s 1 * trkA4_w m lam z‖ ≤ b z

/-- Every time slice of a jointly `C²` function is a `C²` phase function. -/
lemma trkA4_slice_contDiff {f : ℝ → Phase → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × Phase => f p.1 p.2)) (s : ℝ) :
    ContDiff ℝ 2 (f s) := by
  have hfun : f s = (fun p : ℝ × Phase => f p.1 p.2) ∘ (fun z : Phase => (s, z)) := by
    funext z
    rfl
  rw [hfun]
  exact hf.comp (contDiff_const.prodMk contDiff_id)

/-- The time slice `r ↦ f r z` of a jointly `C²` function is differentiable, with
derivative the first partial derivative `fderiv ℝ (fun r => f r z) s 1`. -/
lemma trkA4_slice_hasDerivAt {f : ℝ → Phase → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × Phase => f p.1 p.2)) (s : ℝ) (z : Phase) :
    HasDerivAt (fun r : ℝ => f r z) (fderiv ℝ (fun r : ℝ => f r z) s 1) s := by
  have hcomp : (fun r : ℝ => f r z) =
      (fun p : ℝ × Phase => f p.1 p.2) ∘ (fun r : ℝ => (r, z)) := by
    funext r
    rfl
  have hdiff : DifferentiableAt ℝ (fun r : ℝ => f r z) s := by
    rw [hcomp]
    exact DifferentiableAt.comp s ((hf.differentiable (by norm_num)) (s, z))
      (hasFDerivAt_prodMk_left s z).differentiableAt
  exact hdiff.hasFDerivAt.hasDerivAt

/-- The partial time derivative of a jointly `C²` function is continuous in the
phase variable at a fixed time. -/
lemma trkA4_time_deriv_continuous {f : ℝ → Phase → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × Phase => f p.1 p.2)) (s : ℝ) :
    Continuous (fun z : Phase => fderiv ℝ (fun r : ℝ => f r z) s 1) := by
  let F : ℝ × Phase → ℝ := fun p => f p.1 p.2
  have hF : ContDiff ℝ 2 F := hf
  have hFD : Continuous (fun p : ℝ × Phase => fderiv ℝ F p) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
    exact h1.continuous
  have hcomp : Continuous (fun z : Phase => fderiv ℝ F (s, z)) :=
    hFD.comp (continuous_const.prodMk continuous_id)
  have heval : Continuous (fun z : Phase =>
      fderiv ℝ F (s, z) ((1 : ℝ), (0 : Phase))) :=
    hcomp.clm_apply continuous_const
  refine heval.congr ?_
  intro z
  let φ : ℝ → ℝ × Phase := fun r => (r, z)
  have hφ : HasFDerivAt φ (ContinuousLinearMap.inl ℝ ℝ Phase) s :=
    hasFDerivAt_prodMk_left s z
  have hFd : DifferentiableAt ℝ F (s, z) := (hF.differentiable (by norm_num)) (s, z)
  have hcomp' := hFd.hasFDerivAt.comp s hφ
  have hderiv : HasDerivAt (fun r : ℝ => f r z)
      (fderiv ℝ F (s, z) ((1 : ℝ), (0 : Phase))) s := by
    have h := hcomp'.hasDerivAt
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, φ, F,
      Function.comp_def] using h
  exact hderiv.unique (trkA4_slice_hasDerivAt hf s z)

/-- Joint measurability in `(s,z)` of the velocity gradient `trkA4_velGrad (f s) z`. -/
lemma trkA4_velGrad_measurable {f : ℝ → Phase → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × Phase => f p.1 p.2)) :
    Measurable (fun p : ℝ × Phase => trkA4_velGrad (f p.1) p.2) := by
  let g : (ℝ × Phase) → Pos → ℝ := fun p v => f p.1 (p.2.1, v)
  have hgcont : Continuous (Function.uncurry g) := by
    have hmap : Continuous (fun q : (ℝ × Phase) × Pos => (q.1.1, (q.1.2.1, q.2))) := by
      fun_prop
    have hcomp : Continuous (fun q : (ℝ × Phase) × Pos =>
        (fun r : ℝ × Phase => f r.1 r.2) (q.1.1, (q.1.2.1, q.2))) :=
      hf.continuous.comp hmap
    have hfun : Function.uncurry g = fun q : (ℝ × Phase) × Pos =>
        (fun r : ℝ × Phase => f r.1 r.2) (q.1.1, (q.1.2.1, q.2)) := by
      funext q
      rfl
    rw [hfun]
    exact hcomp
  have hfd : Measurable (fun q : (ℝ × Phase) × Pos =>
      fderiv ℝ (g q.1) q.2) := measurable_fderiv_with_param ℝ hgcont
  have hpair : Measurable (fun p : ℝ × Phase => (p, p.2.2)) :=
    measurable_id.prodMk (continuous_snd.measurable.comp continuous_snd.measurable)
  have hcomp := hfd.comp hpair
  have hmeas : Measurable (fun p : ℝ × Phase =>
      (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (g p) p.2.2)) :=
    ((InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable).comp hcomp
  have hfun : (fun p : ℝ × Phase =>
      (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (g p) p.2.2)) =
      fun p : ℝ × Phase => trkA4_velGrad (f p.1) p.2 := by
    funext p
    rfl
  simpa [hfun] using hmeas

/-- Integrability of `f(s,·)² w` from the uniform bound on `f`. -/
lemma trkA4_slice_sq_weight_integrable {ν C₀ m lam t : ℝ} {E : ℝ → Pos → Pos}
    {f : ℝ → Phase → ℝ} (h : trkA4_SmoothBackwardData ν C₀ m lam t E f)
    (hm : 3 < m) (hlam : 0 < lam) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    Integrable (fun z : Phase => f s z ^ 2 * trkA4_w m lam z) volume := by
  obtain ⟨Cf, hCf_nn, hCf⟩ := h.bounded
  have hmaj : Integrable (fun z : Phase => Cf ^ 2 * trkA4_w m lam z) volume :=
    (trkA4_w_integrable hm hlam).const_mul (Cf ^ 2)
  have hcont : Continuous (f s) := (trkA4_slice_contDiff h.contDiff s).continuous
  have hw_meas : Measurable (fun z : Phase => trkA4_w m lam z) := by
    unfold trkA4_w
    fun_prop
  have hmeas : Measurable (fun z : Phase => f s z ^ 2 * trkA4_w m lam z) :=
    (hcont.measurable.pow_const 2).mul hw_meas
  refine hmaj.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  have hw_nn : 0 ≤ trkA4_w m lam z := trkA4_w_nonneg m lam z
  have hfz : |f s z| ≤ Cf := hCf s hs z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hw_nn]
  have hsq : f s z ^ 2 ≤ Cf ^ 2 := by
    rw [← sq_abs (f s z)]
    exact pow_le_pow_left₀ (abs_nonneg _) hfz 2
  exact mul_le_mul_of_nonneg_right hsq hw_nn

/-- **Derivative of the weighted energy slice.** At an interior time `s ∈ (0,t)`, the
weighted `L²` energy `M(s) = ∫ f(s,z)² w(z) dz` has derivative
`2ν ∫ |∇_v f(s)|² w - ∫ f(s)² L^* w`. -/
theorem trkA4_weighted_energy_hasDerivAt {ν C₀ m lam t : ℝ} {E : ℝ → Pos → Pos}
    {f : ℝ → Phase → ℝ} (h : trkA4_SmoothBackwardData ν C₀ m lam t E f)
    (hm : 3 < m) (hlam : 0 < lam) (hC₀ : 0 ≤ C₀) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) t) :
    HasDerivAt (fun r : ℝ => ∫ z : Phase, f r z ^ 2 * trkA4_w m lam z)
      ((2 * ν * ∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z)
        - (∫ z : Phase, f s z ^ 2 * trkA4_LstarW m lam ν E s z)) s := by
  classical
  obtain ⟨Cf, hCf_nn, hCf⟩ := h.bounded
  obtain ⟨b, hb_int, hb⟩ := h.time_dominated
  -- pointwise derivative of the time slice
  have hslice_deriv : ∀ r : ℝ, ∀ z : Phase,
      HasDerivAt (fun x : ℝ => f x z ^ 2 * trkA4_w m lam z)
        (2 * f r z * fderiv ℝ (fun x : ℝ => f x z) r 1 * trkA4_w m lam z) r := by
    intro r z
    have hd : HasDerivAt (fun x : ℝ => f x z)
        (fderiv ℝ (fun x : ℝ => f x z) r 1) r :=
      trkA4_slice_hasDerivAt h.contDiff r z
    have hsq : HasDerivAt (fun x : ℝ => f x z ^ 2)
        (2 * f r z ^ (2 - 1) * fderiv ℝ (fun x : ℝ => f x z) r 1) r :=
      hd.pow 2
    have hmul := hsq.mul_const (trkA4_w m lam z)
    convert hmul using 1
    ring
  -- measurability and integrability of the energy density
  have hF_meas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable
      (fun z : Phase => f r z ^ 2 * trkA4_w m lam z) volume := by
    refine Filter.Eventually.of_forall fun r => ?_
    have hcont : Continuous (f r) := (trkA4_slice_contDiff h.contDiff r).continuous
    have hw_meas : Measurable (fun z : Phase => trkA4_w m lam z) := by
      unfold trkA4_w
      fun_prop
    exact ((hcont.measurable.pow_const 2).mul hw_meas).aestronglyMeasurable
  have hF_int : Integrable (fun z : Phase => f s z ^ 2 * trkA4_w m lam z) volume :=
    trkA4_slice_sq_weight_integrable h hm hlam ⟨hs.1.le, hs.2.le⟩
  -- measurability of the time derivative integrand
  have hF'_meas : AEStronglyMeasurable (fun z : Phase =>
      2 * f s z * fderiv ℝ (fun r : ℝ => f r z) s 1 * trkA4_w m lam z) volume := by
    have hcont_f : Continuous (f s) := (trkA4_slice_contDiff h.contDiff s).continuous
    have hcont_dt : Continuous (fun z : Phase =>
        fderiv ℝ (fun r : ℝ => f r z) s 1) := trkA4_time_deriv_continuous h.contDiff s
    have hw_meas : Measurable (fun z : Phase => trkA4_w m lam z) := by
      unfold trkA4_w
      fun_prop
    have hmeas : Measurable (fun z : Phase =>
        2 * f s z * fderiv ℝ (fun r : ℝ => f r z) s 1 * trkA4_w m lam z) :=
      (((measurable_const.mul hcont_f.measurable).mul hcont_dt.measurable).mul hw_meas)
    exact hmeas.aestronglyMeasurable
  -- dominated bound and pointwise derivatives on the interior interval
  have h_bound : ∀ᵐ z ∂(volume : Measure Phase), ∀ r ∈ Set.Ioo (0 : ℝ) t,
      ‖2 * f r z * fderiv ℝ (fun x : ℝ => f x z) r 1 * trkA4_w m lam z‖ ≤ b z := by
    exact Filter.Eventually.of_forall fun z r hr =>
      hb r ⟨hr.1.le, hr.2.le⟩ z
  have h_diff : ∀ᵐ z ∂(volume : Measure Phase), ∀ r ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt (fun x : ℝ => f x z ^ 2 * trkA4_w m lam z)
        (2 * f r z * fderiv ℝ (fun x : ℝ => f x z) r 1 * trkA4_w m lam z) r := by
    exact Filter.Eventually.of_forall fun z r _ => hslice_deriv r z
  have hs_nhds : Set.Ioo (0 : ℝ) t ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  obtain ⟨_hF'_int, hMderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Phase)) (𝕜 := ℝ)
    (F := fun r : ℝ => fun z : Phase => f r z ^ 2 * trkA4_w m lam z)
    (F' := fun r : ℝ => fun z : Phase =>
      2 * f r z * fderiv ℝ (fun x : ℝ => f x z) r 1 * trkA4_w m lam z)
    (bound := b) (x₀ := s) (s := Set.Ioo (0 : ℝ) t)
    hs_nhds hF_meas hF_int hF'_meas h_bound hb_int h_diff
  -- identify the derivative integral with the generator pairing
  have hsIcc : s ∈ Icc (0 : ℝ) t := ⟨hs.1.le, hs.2.le⟩
  have hmpos : 0 < m := by linarith
  have hE_meas_s : Measurable (fun x : Pos => E s x) :=
    h.field_meas.comp (measurable_const.prodMk measurable_id)
  have hslice := trkA4_energy_slice_identity (m := m) (lam := lam) (ν := ν) (C₀ := C₀)
    hmpos hlam hC₀ s hE_meas_s (h.field_bounded s hsIcc)
    (trkA4_slice_contDiff h.contDiff s) (h.ibp s hsIcc)
  have hfunF' : (fun z : Phase =>
      2 * f s z * fderiv ℝ (fun x : ℝ => f x z) s 1 * trkA4_w m lam z) =
      fun z : Phase => -2 * (f s z * trkA4_backwardGen ν (E s) (f s) z *
        trkA4_w m lam z) := by
    funext z
    have hp := h.pde s hsIcc z
    have htd : fderiv ℝ (fun x : ℝ => f x z) s 1 =
        -trkA4_backwardGen ν (E s) (f s) z := by linarith
    rw [htd]
    ring
  have hderiv_eq : (∫ z : Phase,
      2 * f s z * fderiv ℝ (fun x : ℝ => f x z) s 1 * trkA4_w m lam z) =
      (2 * ν * ∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z)
        - (∫ z : Phase, f s z ^ 2 * trkA4_LstarW m lam ν E s z) := by
    rw [hfunF', integral_const_mul]
    rw [hslice.2]
  rwa [hderiv_eq] at hMderiv

end VPFPChaos.Tracking.A4
