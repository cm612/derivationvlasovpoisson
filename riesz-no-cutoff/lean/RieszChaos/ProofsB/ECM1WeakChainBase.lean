module

public import RieszChaos.Proofs.KernelP13
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped Topology Interval InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs


structure WKernel (μ : Measure Phase) (Kx : ℝ → Phase → Phase → ℝ) : Prop where
  cont : Continuous (fun p : ℝ × (Phase × Phase) => Kx p.1 p.2.1 p.2.2)
  bd : ∃ C, 0 ≤ C ∧ ∀ r z w, |Kx r z w| ≤ C
  diff : ∀ r, ContDiff ℝ 1 (fun q : Phase × Phase => Kx r q.1 q.2)
  dbd : ∃ C, 0 ≤ C ∧ ∀ r (p : Phase × Phase),
    ‖fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) p‖ ≤ C
  centred : ∀ r, IsSeparatelyCentredKernel μ (Kx r)

lemma wk_global_of_smooth {μ : Measure Phase} {a b : ℝ} {K : ℝ → Phase → Phase → ℝ}
    (hab : a ≤ b) (hK : SmoothKernelFamily μ (Icc a b) K) :
    WKernel μ (fun r => K (kpProj a b r)) := by
  have hmem : ∀ r, kpProj a b r ∈ Icc a b := fun r => kpProj_mem hab r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun p : ℝ × (Phase × Phase) => (kpProj a b p.1, p.2)) :=
      ((kpProj_continuous a b).comp continuous_fst).prodMk continuous_snd
    exact hK.cont.comp_continuous hc (fun p => ⟨hmem p.1, mem_univ _⟩)
  · obtain ⟨C, hC0, hC⟩ := hK.bdd
    exact ⟨C, hC0, fun r z w => hC _ (hmem r) z w⟩
  · intro r; exact hK.diff _ (hmem r)
  · obtain ⟨C, hC0, hC⟩ := hK.dbdd
    exact ⟨C, hC0, fun r p => hC _ (hmem r) p⟩
  · intro r; exact hK.centred _ (hmem r)

/-! ## Measurability and dominated-differentiation helpers (no joint time continuity) -/

lemma wk_intervalIntegral_eq_integral_indicator_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : ℝ → E) (s t : ℝ) :
    ∫ r in s..t, g r = (∫ r, (Ioc s t).indicator g r) - ∫ r, (Ioc t s).indicator g r := by
  rcases le_total s t with h | h
  · have hempty : Ioc t s = ∅ := by
      ext r; simp only [mem_Ioc, mem_empty_iff_false, iff_false]
      intro hr; linarith
    rw [hempty, indicator_empty, integral_zero, sub_zero]
    rw [intervalIntegral.integral_of_le h]
    exact (integral_indicator measurableSet_Ioc).symm
  · have hempty : Ioc s t = ∅ := by
      ext r; simp only [mem_Ioc, mem_empty_iff_false, iff_false]
      intro hr; linarith
    rw [hempty, indicator_empty, integral_zero, zero_sub]
    rw [intervalIntegral.integral_symm t s, intervalIntegral.integral_of_le h]
    rw [integral_indicator measurableSet_Ioc]

lemma wk_abs_le_max_of_mem_uIcc {s t r : ℝ} (h : r ∈ Set.uIcc s t) :
    |r| ≤ max |s| |t| := by
  rw [Set.mem_uIcc] at h
  rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [abs_le]; constructor
    · linarith [neg_abs_le s, le_abs_self s, abs_nonneg t, abs_nonneg s, le_max_left |s| |t|]
    · linarith [le_abs_self t, abs_nonneg t, le_max_right |s| |t|]
  · rw [abs_le]; constructor
    · linarith [neg_abs_le t, le_abs_self t, abs_nonneg s, abs_nonneg t, le_max_right |s| |t|]
    · linarith [le_abs_self s, abs_nonneg s, le_max_left |s| |t|]

lemma wk_stronglyMeasurable_intervalIntegral_param {X E : Type*} [MeasurableSpace X]
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [OpensMeasurableSpace E]
    {f : (X × ℝ) × ℝ → E} (hf : Measurable f) (s : ℝ) :
    StronglyMeasurable (fun q : X × ℝ => ∫ r in s..q.2, f ((q.1, q.2), r)) := by
  let G1 : (X × ℝ) → ℝ → E := fun q r =>
    if r ∈ Ioc s q.2 then f ((q.1, q.2), r) else 0
  let G2 : (X × ℝ) → ℝ → E := fun q r =>
    if r ∈ Ioc q.2 s then f ((q.1, q.2), r) else 0
  have hmeas1 : Measurable (fun p : ((X × ℝ) × ℝ) => G1 p.1 p.2) := by
    have hfc : Measurable fun p : ((X × ℝ) × ℝ) => f ((p.1.1, p.1.2), p.2) := by
      have hproj1 : Measurable fun p : ((X × ℝ) × ℝ) => p.1.1 :=
        measurable_fst.comp measurable_fst
      have hproj2 : Measurable fun p : ((X × ℝ) × ℝ) => p.1.2 :=
        measurable_snd.comp measurable_fst
      exact hf.comp ((hproj1.prodMk hproj2).prodMk measurable_snd)
    refine Measurable.ite ?_ hfc measurable_const
    have h1 : MeasurableSet {p : ((X × ℝ) × ℝ) | s < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h2 : MeasurableSet {p : ((X × ℝ) × ℝ) | p.2 ≤ p.1.2} :=
      measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)
    exact h1.inter h2
  have hmeas2 : Measurable (fun p : ((X × ℝ) × ℝ) => G2 p.1 p.2) := by
    have hfc : Measurable fun p : ((X × ℝ) × ℝ) => f ((p.1.1, p.1.2), p.2) := by
      have hproj1 : Measurable fun p : ((X × ℝ) × ℝ) => p.1.1 :=
        measurable_fst.comp measurable_fst
      have hproj2 : Measurable fun p : ((X × ℝ) × ℝ) => p.1.2 :=
        measurable_snd.comp measurable_fst
      exact hf.comp ((hproj1.prodMk hproj2).prodMk measurable_snd)
    refine Measurable.ite ?_ hfc measurable_const
    have h1 : MeasurableSet {p : ((X × ℝ) × ℝ) | p.1.2 < p.2} :=
      measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd
    have h2 : MeasurableSet {p : ((X × ℝ) × ℝ) | p.2 ≤ s} :=
      measurableSet_le measurable_snd measurable_const
    exact h1.inter h2
  have hS1 : StronglyMeasurable (fun q : X × ℝ => ∫ r, G1 q r) :=
    hmeas1.stronglyMeasurable.integral_prod_right'
  have hS2 : StronglyMeasurable (fun q : X × ℝ => ∫ r, G2 q r) :=
    hmeas2.stronglyMeasurable.integral_prod_right'
  have heq : (fun q : X × ℝ => ∫ r in s..q.2, f ((q.1, q.2), r))
      = fun q => (∫ r, G1 q r) - ∫ r, G2 q r := by
    funext q
    simpa [G1, G2, Set.indicator] using
      wk_intervalIntegral_eq_integral_indicator_sub (fun r => f ((q.1, q.2), r)) s q.2
  rw [heq]
  exact hS1.sub hS2

lemma wk_measurable_fderiv_phase {Kx : ℝ → Phase → Phase → ℝ}
    (hcont : Continuous fun p : ℝ × (Phase × Phase) => Kx p.1 p.2.1 p.2.2) :
    Measurable (fun q : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun y : Phase × Phase => Kx q.1 y.1 y.2) q.2) :=
  measurable_fderiv_with_param ℝ (f := fun (r : ℝ) (y : Phase × Phase) => Kx r y.1 y.2) hcont

lemma wk_kp8_fderiv_intv_m {F : (Phase × Phase) → ℝ → ℝ}
    (hF : Continuous fun q : (Phase × Phase) × ℝ => F q.1 q.2)
    (hdiff : ∀ r x, DifferentiableAt ℝ (fun y => F y r) x)
    (a b : ℝ) {bound : ℝ → ℝ} (hbound_int : IntervalIntegrable bound volume a b)
    (hC : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ι a b →
      ∀ x : Phase × Phase, ‖fderiv ℝ (fun y => F y r) x‖ ≤ bound r)
    (x : Phase × Phase) :
    HasFDerivAt (fun y => ∫ r in a..b, F y r)
      (∫ r in a..b, fderiv ℝ (fun y => F y r) x) x := by
  have hFswap : Continuous fun q : ℝ × (Phase × Phase) => F q.2 q.1 :=
    hF.comp continuous_swap
  have hmeas : Measurable (fun q : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun y => F y q.1) q.2) :=
    measurable_fderiv_with_param ℝ (f := fun r y => F y r) hFswap
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict (Ι a b)) :=
    Filter.Eventually.of_forall fun y =>
      (((hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mono_measure
        Measure.restrict_le_self)
  have hF_int : IntervalIntegrable (F x) volume a b :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hF'_meas : AEStronglyMeasurable (fun r => fderiv ℝ (fun y => F y r) x)
      (volume.restrict (Ι a b)) :=
    (hmeas.comp (continuous_id.prodMk continuous_const).measurable).aestronglyMeasurable
  have h_diff : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ι a b →
      ∀ y ∈ (univ : Set (Phase × Phase)),
      HasFDerivAt (fun z => F z r) (fderiv ℝ (fun z => F z r) y) y :=
    Filter.Eventually.of_forall fun r _ y _ => (hdiff r y).hasFDerivAt
  have hC' : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ι a b →
      ∀ y ∈ (univ : Set (Phase × Phase)),
        ‖fderiv ℝ (fun z => F z t) y‖ ≤ bound t := by
    filter_upwards [hC] with t ht
    intro hmem y _
    exact ht hmem y
  simpa using intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (F := fun y r => F y r)
    (F' := fun y r => fderiv ℝ (fun z => F z r) y)
    (a := a) (b := b) (x₀ := x) (s := univ) (bound := bound)
    univ_mem hF_meas hF_int hF'_meas hC' hbound_int h_diff

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

lemma kp_cont_slice (hK : WKernel μ Kx) (r : ℝ) (z : Phase) :
    Continuous (fun w : Phase => Kx r z w) :=
  hK.cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

lemma kp_cont_sliceL (hK : WKernel μ Kx) (r : ℝ) (z : Phase) :
    Continuous (fun w : Phase => Kx r w z) :=
  hK.cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))

lemma kp_memLp (hK : WKernel μ Kx) (r : ℝ) (z : Phase) :
    MemLp (fun w => Kx r z w) 2 μ := by
  obtain ⟨C, _, hC⟩ := hK.bd
  exact MemLp.of_bound (kp_cont_slice hK r z).aestronglyMeasurable C
    (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hC r z w)

lemma kp_memLpL (hK : WKernel μ Kx) (r : ℝ) (z : Phase) :
    MemLp (fun w => Kx r w z) 2 μ := by
  obtain ⟨C, _, hC⟩ := hK.bd
  exact MemLp.of_bound (kp_cont_sliceL hK r z).aestronglyMeasurable C
    (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hC r w z)

/-- The section `w ↦ K r z w` as an element of `L²(μ)`. -/
noncomputable def kpSec (hK : WKernel μ Kx) (r : ℝ) (z : Phase) : Lp ℝ 2 μ :=
  MemLp.toLp (fun w => Kx r z w) (kp_memLp hK r z)

/-- The left section `w ↦ K r w z` as an element of `L²(μ)`. -/
noncomputable def kpSecL (hK : WKernel μ Kx) (r : ℝ) (z : Phase) : Lp ℝ 2 μ :=
  MemLp.toLp (fun w => Kx r w z) (kp_memLpL hK r z)

lemma kpSec_ae (hK : WKernel μ Kx) (r : ℝ) (z : Phase) :
    (kpSec hK r z : Phase → ℝ) =ᵐ[μ] fun w => Kx r z w :=
  MemLp.coeFn_toLp _

lemma kpSecL_ae (hK : WKernel μ Kx) (r : ℝ) (z : Phase) :
    (kpSecL hK r z : Phase → ℝ) =ᵐ[μ] fun w => Kx r w z :=
  MemLp.coeFn_toLp _

lemma kpSec_norm_le (hK : WKernel μ Kx) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ r z w, |Kx r z w| ≤ C) (r : ℝ) (z : Phase) : ‖kpSec hK r z‖ ≤ C := by
  have h := Lp.norm_le_of_ae_bound hC0 ((kpSec_ae hK r z).mono fun w hw => by
    rw [hw]; simpa [Real.norm_eq_abs] using hC r z w)
  have h1 : ((measureUnivNNReal μ : NNReal) : ℝ) = 1 := by simp [measureUnivNNReal]
  simpa [h1] using h

lemma kpSecL_norm_le (hK : WKernel μ Kx) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ r z w, |Kx r z w| ≤ C) (r : ℝ) (z : Phase) : ‖kpSecL hK r z‖ ≤ C := by
  have h := Lp.norm_le_of_ae_bound hC0 ((kpSecL_ae hK r z).mono fun w hw => by
    rw [hw]; simpa [Real.norm_eq_abs] using hC r w z)
  have h1 : ((measureUnivNNReal μ : NNReal) : ℝ) = 1 := by simp [measureUnivNNReal]
  simpa [h1] using h

/-- Continuity of Lp-valued maps from a uniform bound and pointwise continuity. -/
lemma kp_Lp_cont {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    {G : Y → Phase → ℝ} (hG : Continuous (fun p : Y × Phase => G p.1 p.2))
    {C : ℝ} (hC : ∀ y w, |G y w| ≤ C) {F : Y → Lp ℝ 2 μ}
    (hF : ∀ y, (F y : Phase → ℝ) =ᵐ[μ] G y) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun y0 => ?_
  show Tendsto F (𝓝 y0) (𝓝 (F y0))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ y, ‖F y - F y0‖ ^ 2 = ∫ w, (G y w - G y0 w) ^ 2 ∂μ := by
    intro y
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F y) (F y0), hF y, hF y0] with w h1 h2 h3
    rw [h1]
    simp only [Pi.sub_apply, h2, h3, RCLike.inner_apply, conj_trivial]
    ring
  have hc : ∀ y, Continuous fun w => G y w := fun y =>
    hG.comp (continuous_const.prodMk continuous_id)
  have hlim : Tendsto (fun y => ∫ w, (G y w - G y0 w) ^ 2 ∂μ) (𝓝 y0) (𝓝 0) := by
    have hmeas : ∀ᶠ y in 𝓝 y0, AEStronglyMeasurable (fun w => (G y w - G y0 w) ^ 2) μ :=
      Eventually.of_forall fun y => (((hc y).sub (hc y0)).pow 2).aestronglyMeasurable
    have hbd : ∀ᶠ y in 𝓝 y0, ∀ᵐ w ∂μ, ‖(G y w - G y0 w) ^ 2‖ ≤ (2 * C) ^ 2 :=
      Eventually.of_forall fun y => ae_of_all _ fun w => by
        have h1 := abs_le.1 (hC y w)
        have h2 := abs_le.1 (hC y0 w)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * C - (G y w - G y0 w))
          (by linarith : (0:ℝ) ≤ 2 * C + (G y w - G y0 w))]
    have hlim' : ∀ᵐ w ∂μ, Tendsto (fun y => (G y w - G y0 w) ^ 2) (𝓝 y0) (𝓝 ((0 : ℝ))) := by
      refine ae_of_all _ fun w => ?_
      have hw : Tendsto (fun y => G y w) (𝓝 y0) (𝓝 (G y0 w)) :=
        ((hG.comp (continuous_id.prodMk continuous_const)).continuousAt).tendsto
      have : Tendsto (fun y => (G y w - G y0 w) ^ 2) (𝓝 y0) (𝓝 ((G y0 w - G y0 w) ^ 2)) :=
        ((hw.sub_const (G y0 w))).pow 2
      simpa using this
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 y0)
      (F := fun y w => (G y w - G y0 w) ^ 2) (f := fun _ => (0 : ℝ))
      (fun _ => (2 * C) ^ 2) hmeas hbd (integrable_const _) hlim'
    simpa using this
  have h2 : Tendsto (fun y => Real.sqrt (∫ w, (G y w - G y0 w) ^ 2 ∂μ)) (𝓝 y0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hlim
    rw [Real.sqrt_zero] at this
    exact this
  refine Tendsto.congr' (Eventually.of_forall fun y => ?_) h2
  rw [← hsq y, Real.sqrt_sq (norm_nonneg _)]

lemma kp_sec_cont (hK : WKernel μ Kx) :
    Continuous (fun p : ℝ × Phase => kpSec hK p.1 p.2) := by
  obtain ⟨C, hC0, hC⟩ := hK.bd
  refine kp_Lp_cont (G := fun p w => Kx p.1 p.2 w)
    (hK.cont.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) (C := C)
    (fun p w => hC _ _ _) (fun p => kpSec_ae hK p.1 p.2)

lemma kpSecL_cont (hK : WKernel μ Kx) :
    Continuous (fun p : ℝ × Phase => kpSecL hK p.1 p.2) := by
  obtain ⟨C, hC0, hC⟩ := hK.bd
  refine kp_Lp_cont (G := fun p w => Kx p.1 w p.2)
    (hK.cont.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))) (C := C)
    (fun p w => hC _ _ _) (fun p => kpSecL_ae hK p.1 p.2)


/-! ==== KernelP5.lean ==== -/


set_option linter.unusedSectionVars false

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- The Lp-valued map `u ↦ [w ↦ G u w]` is Fréchet differentiable with derivative
`kpLpD`, provided `u ↦ G u w` has derivative `D u w` for each `w`, with the continuity and
bound hypotheses below. -/
theorem kp_Lp_hasFDerivAt {G : Phase → Phase → ℝ} {D : Phase → Phase → (Phase →L[ℝ] ℝ)}
    (hGc : Continuous (fun p : Phase × Phase => G p.1 p.2))
    (hDc : Continuous (fun p : Phase × Phase => D p.1 p.2))
    (hφ : ∀ w u, HasFDerivAt (fun u' => G u' w) (D u w) u)
    {C : ℝ} (hC : ∀ u w, ‖D u w‖ ≤ C) {Fz : Phase → Lp ℝ 2 μ}
    (hFz : ∀ u, (Fz u : Phase → ℝ) =ᵐ[μ] fun w => G u w) (z : Phase) :
    HasFDerivAt Fz (kpLpD (μ := μ) hDc hC z) z := by
  have hcontG : ∀ v : Phase, Continuous fun w => G v w := fun v =>
    hGc.comp (continuous_const.prodMk continuous_id)
  have hcontD : ∀ v h : Phase, Continuous fun w => D v w h := fun v h =>
    (hDc.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hcontR : ∀ h : Phase, Continuous fun w => G (z + h) w - G z w - D z w h := fun h =>
    ((hcontG _).sub (hcontG _)).sub (hcontD z h)
  -- the remainder as an a.e. identity
  have hRae : ∀ h : Phase, ∀ᵐ w ∂μ,
      ((Fz (z + h) - Fz z - kpLpD (μ := μ) hDc hC z h : Lp ℝ 2 μ) : Phase → ℝ) w
        = G (z + h) w - G z w - D z w h := by
    intro h
    filter_upwards [Lp.coeFn_sub (Fz (z + h)) (Fz z),
      Lp.coeFn_sub (Fz (z + h) - Fz z) (kpLpD (μ := μ) hDc hC z h), hFz (z + h), hFz z,
      MemLp.coeFn_toLp (kp_memLp_D (μ := μ) hDc hC z h)] with w e1 e2 e3 e4 e5
    have e6 : ((kpLpD (μ := μ) hDc hC z h : Lp ℝ 2 μ) : Phase → ℝ) w = D z w h := e5
    rw [e2, Pi.sub_apply, e1, Pi.sub_apply, e3, e4, e6]
  have hsq : ∀ h : Phase, ‖Fz (z + h) - Fz z - kpLpD (μ := μ) hDc hC z h‖ ^ 2
      = ∫ w, (G (z + h) w - G z w - D z w h) ^ 2 ∂μ := by
    intro h
    rw [kp_norm_sq_eq]
    apply integral_congr_ae
    filter_upwards [hRae h] with w hw
    rw [hw]
  -- pointwise convergence of the difference quotient
  have hpt : ∀ w, Tendsto (fun h : Phase => (G (z + h) w - G z w - D z w h) / ‖h‖)
      (𝓝[≠] (0 : Phase)) (𝓝 0) := by
    intro w
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont : ContinuousAt (fun u => D u w) z :=
      (hDc.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨δ, hδ, hδD⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (by linarith)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (0 : Phase) hδ),
      self_mem_nhdsWithin] with h hball hne
    have hhδ : ‖h‖ < δ := by rw [← dist_zero_right]; exact hball
    have hh : 0 < ‖h‖ := norm_pos_iff.2 hne
    have hb : ∀ θ ∈ Icc (0 : ℝ) 1, ‖D (z + θ • h) w - D z w‖ ≤ ε / 2 := by
      intro θ hθ
      have hd : dist (z + θ • h) z < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hθ.1]
        nlinarith [hθ.1, hθ.2, norm_nonneg h, hhδ]
      have := hδD hd
      rw [dist_eq_norm] at this
      exact this.le
    have hk := kp_pointwise (φ := fun u => G u w) (Dφ := fun u => D u w)
      (fun u => hφ w u) z h hb
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (norm_nonneg h), div_lt_iff₀ hh]
    nlinarith [hk, hh]
  -- uniform bound of the difference quotient
  have hbd : ∀ h : Phase, h ≠ 0 → ∀ w, |G (z + h) w - G z w - D z w h| ≤ (2 * C) * ‖h‖ := by
    intro h _ w
    exact kp_pointwise (φ := fun u => G u w) (Dφ := fun u => D u w)
      (fun u => hφ w u) z h (ε := 2 * C)
      (fun θ _ => (norm_sub_le _ _).trans (by linarith [hC (z + θ • h) w, hC z w]))
  have hDCT : Tendsto (fun h : Phase => ∫ w, ((G (z + h) w - G z w - D z w h) / ‖h‖) ^ 2 ∂μ)
      (𝓝[≠] (0 : Phase)) (𝓝 0) := by
    have hmeas : ∀ᶠ h in 𝓝[≠] (0 : Phase),
        AEStronglyMeasurable (fun w => ((G (z + h) w - G z w - D z w h) / ‖h‖) ^ 2) μ :=
      Eventually.of_forall fun h =>
        ((((hcontR h).div_const ‖h‖).pow 2)).aestronglyMeasurable
    have hbd' : ∀ᶠ h in 𝓝[≠] (0 : Phase), ∀ᵐ w ∂μ,
        ‖((G (z + h) w - G z w - D z w h) / ‖h‖) ^ 2‖ ≤ (2 * C) ^ 2 := by
      refine eventually_nhdsWithin_of_forall fun h hne => ae_of_all _ fun w => ?_
      have hne' : h ≠ 0 := hne
      have hpos : 0 < ‖h‖ := norm_pos_iff.2 hne'
      have habs : |(G (z + h) w - G z w - D z w h) / ‖h‖| ≤ 2 * C := by
        rw [abs_div, abs_of_nonneg hpos.le, div_le_iff₀ hpos]
        exact hbd h hne' w
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hlim' : ∀ᵐ w ∂μ, Tendsto (fun h : Phase =>
        ((G (z + h) w - G z w - D z w h) / ‖h‖) ^ 2) (𝓝[≠] (0 : Phase)) (𝓝 0) := by
      refine ae_of_all _ fun w => ?_
      have := (hpt w).pow 2
      simpa using this
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (l := 𝓝[≠] (0 : Phase))
      (F := fun h w => ((G (z + h) w - G z w - D z w h) / ‖h‖) ^ 2) (f := fun _ => (0 : ℝ))
      (fun _ => (2 * C) ^ 2) hmeas hbd' (integrable_const _) hlim'
    simpa using this
  -- the little-o estimate
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine isLittleO_iff.2 fun c hc => ?_
  have hev : ∀ᶠ h in 𝓝[≠] (0 : Phase),
      (∫ w, ((G (z + h) w - G z w - D z w h) / ‖h‖) ^ 2 ∂μ) < c ^ 2 :=
    (tendsto_order.1 hDCT).2 (c ^ 2) (by positivity)
  have hA : ∀ᶠ h in 𝓝 (0 : Phase), ∫ w, (G (z + h) w - G z w - D z w h) ^ 2 ∂μ
      ≤ c ^ 2 * ‖h‖ ^ 2 := by
    filter_upwards [eventually_nhdsWithin_iff.1 hev] with h hh
    by_cases h0 : h = 0
    · subst h0
      simp
    · have hne : h ∈ ({0} : Set Phase)ᶜ := by simpa using h0
      have h1 := hh hne
      have hpos : 0 < ‖h‖ ^ 2 := by
        have : 0 < ‖h‖ := norm_pos_iff.2 h0
        positivity
      have hid : ∫ w, ((G (z + h) w - G z w - D z w h) / ‖h‖) ^ 2 ∂μ
          = (∫ w, (G (z + h) w - G z w - D z w h) ^ 2 ∂μ) / ‖h‖ ^ 2 := by
        simp only [div_pow]
        rw [integral_div]
      rw [hid, div_lt_iff₀ hpos] at h1
      exact h1.le
  filter_upwards [hA] with h hh
  show ‖Fz (z + h) - Fz z - kpLpD (μ := μ) hDc hC z h‖ ≤ c * ‖h‖
  have hcn : 0 ≤ c * ‖h‖ := mul_nonneg hc.le (norm_nonneg h)
  refine (sq_le_sq₀ (norm_nonneg _) hcn).1 ?_
  rw [hsq h, mul_pow]
  exact hh

/-- The partial derivative of `u ↦ K r u w` as a map `Phase →L ℝ`. -/
noncomputable def kpDsec {Kx : ℝ → Phase → Phase → ℝ} (r : ℝ) (u w : Phase) :
    Phase →L[ℝ] ℝ :=
  (fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) (u, w)).comp
    (ContinuousLinearMap.inl ℝ Phase Phase)

/-- The partial derivative of `u ↦ K r w u` as a map `Phase →L ℝ`. -/
noncomputable def kpDsecL {Kx : ℝ → Phase → Phase → ℝ} (r : ℝ) (u w : Phase) :
    Phase →L[ℝ] ℝ :=
  (fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) (w, u)).comp
    (ContinuousLinearMap.inr ℝ Phase Phase)

variable {Kx : ℝ → Phase → Phase → ℝ}

lemma kpDsec_cont (hK : WKernel μ Kx) (r : ℝ) :
    Continuous (fun p : Phase × Phase => kpDsec (Kx := Kx) r p.1 p.2) := by
  have h1 : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) p) :=
    (hK.diff r).continuous_fderiv one_ne_zero
  exact h1.clm_comp continuous_const

lemma kpDsecL_cont (hK : WKernel μ Kx) (r : ℝ) :
    Continuous (fun p : Phase × Phase => kpDsecL (Kx := Kx) r p.1 p.2) := by
  have h1 : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) (p.2, p.1)) :=
    ((hK.diff r).continuous_fderiv one_ne_zero).comp continuous_swap
  exact h1.clm_comp continuous_const

lemma kpDsec_bound (hK : WKernel μ Kx) (r : ℝ) (u w : Phase) :
    ‖kpDsec (Kx := Kx) r u w‖ ≤ hK.dbd.choose * ‖ContinuousLinearMap.inl ℝ Phase Phase‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hK.dbd.choose_spec.2 r (u, w)) (norm_nonneg _))

lemma kpDsecL_bound (hK : WKernel μ Kx) (r : ℝ) (u w : Phase) :
    ‖kpDsecL (Kx := Kx) r u w‖ ≤ hK.dbd.choose * ‖ContinuousLinearMap.inr ℝ Phase Phase‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hK.dbd.choose_spec.2 r (w, u)) (norm_nonneg _))

/-- Derivative of `u ↦ Kx r u w` along the first slot. -/
lemma kpDsec_hasFDerivAt (hK : WKernel μ Kx) (r : ℝ) (w u : Phase) :
    HasFDerivAt (fun u' => Kx r u' w) (kpDsec (Kx := Kx) r u w) u := by
  have hF : HasFDerivAt (fun q : Phase × Phase => Kx r q.1 q.2) (fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) (u, w)) (u, w) :=
    ((hK.diff r).differentiable one_ne_zero (u, w)).hasFDerivAt
  exact hF.comp u (hasFDerivAt_prodMk_left u w)

/-- Derivative of `u ↦ Kx r w u` along the second slot. -/
lemma kpDsecL_hasFDerivAt (hK : WKernel μ Kx) (r : ℝ) (w u : Phase) :
    HasFDerivAt (fun u' => Kx r w u') (kpDsecL (Kx := Kx) r u w) u := by
  have hF : HasFDerivAt (fun q : Phase × Phase => Kx r q.1 q.2)
      (fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) (w, u)) (w, u) :=
    ((hK.diff r).differentiable one_ne_zero (w, u)).hasFDerivAt
  exact hF.comp u (hasFDerivAt_prodMk_right w u)

/-- The section `u ↦ kpSec r u` is `C¹`-differentiable with derivative `kpLpD`. -/
theorem kpSec_hasFDerivAt (hK : WKernel μ Kx) (r : ℝ) (z : Phase) :
    HasFDerivAt (fun u => kpSec hK r u)
      (kpLpD (μ := μ) (kpDsec_cont (μ := μ) hK r) (kpDsec_bound hK r) z) z :=
  kp_Lp_hasFDerivAt (G := fun u w => Kx r u w) (D := fun u w => kpDsec (Kx := Kx) r u w)
    (hK.cont.comp (continuous_const.prodMk continuous_id))
    (kpDsec_cont hK r) (fun w u => kpDsec_hasFDerivAt hK r w u)
    (kpDsec_bound hK r) (fun u => kpSec_ae hK r u) z


/-! ==== KernelP6.lean ==== -/


set_option linter.unusedSectionVars false

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

lemma kp_inner_sec (hK : WKernel μ Kx) (r : ℝ) (z : Phase) (g : Lp ℝ 2 μ) :
    inner ℝ (kpSec hK r z) g = ∫ w, Kx r z w * (g : Phase → ℝ) w ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kpSec_ae hK r z] with w hw
  rw [hw]
  simp [RCLike.inner_apply, mul_comm]

lemma kp_inner_secL (hK : WKernel μ Kx) (r : ℝ) (z : Phase) (g : Lp ℝ 2 μ) :
    inner ℝ (kpSecL hK r z) g = ∫ w, Kx r w z * (g : Phase → ℝ) w ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kpSecL_ae hK r z] with w hw
  rw [hw]
  simp [RCLike.inner_apply, mul_comm]

/-- Integrability of `z ↦ g z • kpSecL r z` as a Bochner integrand in `L²(μ)`. -/
lemma kp_integrable_smulL (hK : WKernel μ Kx) (r : ℝ) (g : Lp ℝ 2 μ) :
    Integrable (fun z => (g : Phase → ℝ) z • kpSecL hK r z) μ := by
  obtain ⟨C, hC0, hC⟩ := hK.bd
  have hgi : Integrable (g : Phase → ℝ) μ := (Lp.memLp g).integrable one_le_two
  refine Integrable.mono' (hgi.norm.const_mul C) ?_ ?_
  · exact (Lp.aestronglyMeasurable g).smul
      ((kpSecL_cont hK).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (kpSecL_norm_le hK hC0 hC r z) (abs_nonneg _)

variable {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}

/-- Pairing of `T_r g` with `h`: `⟪T_r g, h⟫ = ∫ z, ⟪kpSec r z, g⟫ h z`. -/
lemma kp_inner_T (hK : WKernel μ Kx) (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    (r : ℝ) (g h : Lp ℝ 2 μ) :
    inner ℝ (Tx r g) h = ∫ z, inner ℝ (kpSec hK r z) g * (h : Phase → ℝ) z ∂μ := by
  rw [L2.inner_def]
  have := integral_congr_ae (μ := μ) (f := fun z => inner ℝ ((Tx r g) z) (h z))
    (g := fun z => inner ℝ (kpSec hK r z) g * (h : Phase → ℝ) z) (by
      filter_upwards [hR r g] with z hz
      rw [kp_inner_sec, hz, RCLike.inner_apply, conj_trivial, mul_comm])
  simpa [RCLike.inner_apply, mul_comm] using this

/-- Integrability of `(z,w) ↦ f z * (Kx r w z * v w)` on the product measure. -/
lemma kp_integrable_prod (hK : WKernel μ Kx) (r : ℝ) (f v : Lp ℝ 2 μ) :
    Integrable (fun p : Phase × Phase => (f : Phase → ℝ) p.1 * (Kx r p.2 p.1 * (v : Phase → ℝ) p.2))
      (μ.prod μ) := by
  obtain ⟨C, hC0, hC⟩ := hK.bd
  have hfi : Integrable (f : Phase → ℝ) μ := (Lp.memLp f).integrable one_le_two
  have hvi : Integrable (v : Phase → ℝ) μ := (Lp.memLp v).integrable one_le_two
  have hKc : Continuous (fun p : Phase × Phase => Kx r p.2 p.1) :=
    hK.cont.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))
  refine Integrable.mono' ((hfi.norm.mul_prod hvi.norm).const_mul C) ?_ ?_
  · exact ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))).mul
      (hKc.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))))
  · refine ae_of_all _ fun p => ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hK' : |Kx r p.2 p.1| ≤ C := hC r p.2 p.1
    have hm : |Kx r p.2 p.1| * |(v : Phase → ℝ) p.2| ≤ C * |(v : Phase → ℝ) p.2| :=
      mul_le_mul_of_nonneg_right hK' (abs_nonneg _)
    calc |(f : Phase → ℝ) p.1| * (|Kx r p.2 p.1| * |(v : Phase → ℝ) p.2|)
        ≤ |(f : Phase → ℝ) p.1| * (C * |(v : Phase → ℝ) p.2|) :=
          mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ = C * (|(f : Phase → ℝ) p.1| * |(v : Phase → ℝ) p.2|) := by ring
      _ = C * (‖(f : Phase → ℝ) p.1‖ * ‖(v : Phase → ℝ) p.2‖) := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]

/-- Bochner expansion `T_r f = ∫ f z • kpSecL r z dμ(z)` in `L²(μ)`. -/
lemma kp_T_eq_integral (hK : WKernel μ Kx) (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    (r : ℝ) (f : Lp ℝ 2 μ) :
    Tx r f = ∫ z, (f : Phase → ℝ) z • kpSecL hK r z ∂μ := by
  apply ext_inner_left ℝ
  intro v
  rw [← integral_inner (kp_integrable_smulL hK r f) v]
  have h1 : ∀ z, inner ℝ v ((f : Phase → ℝ) z • kpSecL hK r z)
      = (f : Phase → ℝ) z * ∫ w, Kx r w z * (v : Phase → ℝ) w ∂μ := by
    intro z
    rw [real_inner_smul_right, real_inner_comm, kp_inner_secL]
  simp_rw [h1]
  rw [real_inner_comm, L2.inner_def]
  have h2 : ∫ w, inner ℝ ((Tx r f) w) (v w) ∂μ = ∫ w, (∫ z, Kx r w z * (f : Phase → ℝ) z ∂μ)
      * (v : Phase → ℝ) w ∂μ := by
    apply integral_congr_ae
    filter_upwards [hR r f] with w hw
    rw [hw]
    simp [RCLike.inner_apply, mul_comm]
  rw [h2]
  have hswap := integral_integral_swap (μ := μ) (ν := μ)
    (f := fun z w => (f : Phase → ℝ) z * (Kx r w z * (v : Phase → ℝ) w))
    (kp_integrable_prod hK r f v)
  calc ∫ w, (∫ z, Kx r w z * (f : Phase → ℝ) z ∂μ) * (v : Phase → ℝ) w ∂μ
      = ∫ w, ∫ z, (f : Phase → ℝ) z * (Kx r w z * (v : Phase → ℝ) w) ∂μ ∂μ := by
        apply integral_congr_ae
        filter_upwards with w
        rw [← integral_mul_const]
        congr 1
        ext z
        ring
    _ = ∫ z, ∫ w, (f : Phase → ℝ) z * (Kx r w z * (v : Phase → ℝ) w) ∂μ ∂μ := hswap.symm
    _ = ∫ z, (f : Phase → ℝ) z * ∫ w, Kx r w z * (v : Phase → ℝ) w ∂μ ∂μ := by
        apply integral_congr_ae
        filter_upwards with z
        rw [integral_const_mul]

/-- Pairing of `A (T_{r'} g)` with a kernel section, as an integral against `g`. -/
lemma kp_inner_sec_comp (hK : WKernel μ Kx)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (r r' : ℝ) (g : Lp ℝ 2 μ) (c : Lp ℝ 2 μ) :
    inner ℝ c (A (Tx r' g))
      = ∫ z', (g : Phase → ℝ) z' * inner ℝ c (A (kpSecL hK r' z')) ∂μ := by
  rw [kp_T_eq_integral hK hR r' g, ← ContinuousLinearMap.integral_comp_comm A
    (kp_integrable_smulL hK r' g),
    ← integral_inner (ContinuousLinearMap.integrable_comp A (kp_integrable_smulL hK r' g))]
  apply integral_congr_ae
  filter_upwards with z'
  rw [map_smul, real_inner_smul_right]


/-! ==== KernelP7.lean ==== -/


variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- `B r r' z z' = ⟪kpSec r z, U(r,r') (kpSecL r' z')⟫`. -/
noncomputable def kpB (hK : WKernel μ Kx) (Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (r r' : ℝ) (z z' : Phase) : ℝ :=
  inner ℝ (kpSec hK r z) (pr_U Tx r r' (kpSecL hK r' z'))

/-- `c(t,s;z,z') = -∫ₛᵗ K r z z' dr + ∫ₛᵗ ∫ₛʳ B r r' z z' dr' dr`. -/
noncomputable def kpC (hK : WKernel μ Kx) (Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (t s : ℝ) (z z' : Phase) : ℝ :=
  -(∫ r in s..t, Kx r z z') + ∫ r in s..t, ∫ r' in s..r, kpB hK Tx r r' z z'

/-- Parametric interval integrals with continuous endpoints are jointly continuous. -/
lemma kp7_cont_var {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : Y → ℝ → E}
    (hF : Continuous (fun q : Y × ℝ => F q.1 q.2)) {a b : Y → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun y => ∫ r in a y..b y, F y r) := by
  have hint : ∀ (y : Y) (c : ℝ), IntervalIntegrable (F y) volume (0 : ℝ) c := fun y c =>
    ((hF.comp (f := fun r : ℝ => (y, r)) (by fun_prop))).intervalIntegrable _ _
  have e : (fun y => ∫ r in a y..b y, F y r) =
      fun y => (∫ r in (0 : ℝ)..b y, F y r) - ∫ r in (0 : ℝ)..a y, F y r := by
    funext y
    rw [intervalIntegral.integral_interval_sub_left (hint y (b y)) (hint y (a y))]
  rw [e]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0 : ℝ)) (f := F) (s := b) hF hb).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0 : ℝ)) (f := F) (s := a) hF ha)

/-- Joint continuity of `kpB` in `(r,r',z,z')`. -/
lemma kpB_continuous (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    Continuous (fun p : ℝ × ℝ × Phase × Phase => kpB hK Tx p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hU : Continuous (fun p : ℝ × ℝ × Phase × Phase => pr_U Tx p.1 p.2.1) :=
    (kp_pr_U_cont hTc hM).comp
      (f := fun p : ℝ × ℝ × Phase × Phase => (p.1, p.2.1)) (by fun_prop)
  have hS : Continuous (fun p : ℝ × ℝ × Phase × Phase => kpSec hK p.1 p.2.2.1) :=
    (kp_sec_cont hK).comp (f := fun p : ℝ × ℝ × Phase × Phase => (p.1, p.2.2.1)) (by fun_prop)
  have hL : Continuous (fun p : ℝ × ℝ × Phase × Phase => kpSecL hK p.2.1 p.2.2.2) :=
    (kpSecL_cont hK).comp (f := fun p : ℝ × ℝ × Phase × Phase => (p.2.1, p.2.2.2))
      (by fun_prop)
  exact hS.inner (hU.clm_apply hL)

/-- Joint continuity of `kpC` in `(t,s,z,z')`. -/
lemma kpC_continuous (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    Continuous (fun p : ℝ × ℝ × Phase × Phase => kpC hK Tx p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hBc := kpB_continuous hK hTc hM
  -- integrand of the inner primitive, as a function of `((y,r),r')`
  have hBq : Continuous (fun q : ((ℝ × ℝ × Phase × Phase) × ℝ) × ℝ =>
      kpB hK Tx q.1.2 q.2 q.1.1.2.2.1 q.1.1.2.2.2) :=
    hBc.comp (f := fun q : ((ℝ × ℝ × Phase × Phase) × ℝ) × ℝ =>
      (q.1.2, q.2, q.1.1.2.2.1, q.1.1.2.2.2)) (by fun_prop)
  -- inner primitive `((y,r)) ↦ ∫ r' in s y..r, B r r' z z'`
  have hin : Continuous (fun q : (ℝ × ℝ × Phase × Phase) × ℝ =>
      ∫ r' in q.1.2.1..q.2, kpB hK Tx q.2 r' q.1.2.2.1 q.1.2.2.2) :=
    kp7_cont_var (F := fun q r' => kpB hK Tx q.2 r' q.1.2.2.1 q.1.2.2.2)
      hBq (a := fun q : (ℝ × ℝ × Phase × Phase) × ℝ => q.1.2.1)
      (b := fun q : (ℝ × ℝ × Phase × Phase) × ℝ => q.2) (by fun_prop) (by fun_prop)
  have hout : Continuous (fun y : ℝ × ℝ × Phase × Phase =>
      ∫ r in y.2.1..y.1, ∫ r' in y.2.1..r, kpB hK Tx r r' y.2.2.1 y.2.2.2) :=
    kp7_cont_var (F := fun (y : ℝ × ℝ × Phase × Phase) (r : ℝ) => ∫ r' in y.2.1..r, kpB hK Tx r r' y.2.2.1 y.2.2.2)
      hin (a := fun y : ℝ × ℝ × Phase × Phase => y.2.1) (b := fun y : ℝ × ℝ × Phase × Phase => y.1) (by fun_prop) (by fun_prop)
  have hKc : Continuous (fun q : (ℝ × ℝ × Phase × Phase) × ℝ =>
      Kx q.2 q.1.2.2.1 q.1.2.2.2) :=
    hK.cont.comp (f := fun q : (ℝ × ℝ × Phase × Phase) × ℝ =>
      (q.2, q.1.2.2.1, q.1.2.2.2)) (by fun_prop)
  have hK1 : Continuous (fun y : ℝ × ℝ × Phase × Phase =>
      ∫ r in y.2.1..y.1, Kx r y.2.2.1 y.2.2.2) :=
    kp7_cont_var (F := fun (y : ℝ × ℝ × Phase × Phase) (r : ℝ) => Kx r y.2.2.1 y.2.2.2) hKc
      (a := fun y : ℝ × ℝ × Phase × Phase => y.2.1) (b := fun y : ℝ × ℝ × Phase × Phase => y.1) (by fun_prop) (by fun_prop)
  exact hK1.neg.add hout

/-! ### Derivatives of the sections (joint continuity in parameters) -/

section Sections

variable {Y : Type*} [TopologicalSpace Y]

lemma kp7_sub_sq {g1 g2 : Phase → ℝ} (h1 : MemLp g1 2 μ) (h2 : MemLp g2 2 μ) :
    ‖h1.toLp g1 - h2.toLp g2‖ ^ 2 = ∫ w, (g1 w - g2 w) ^ 2 ∂μ := by
  rw [kp_norm_sq_eq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (h1.toLp g1) (h2.toLp g2), MemLp.coeFn_toLp h1,
    MemLp.coeFn_toLp h2] with w e1 e2 e3
  rw [e1, Pi.sub_apply, e2, e3]

lemma kp7_int_of_bdd {f : Phase → ℝ} (hf : Continuous f) {K : ℝ} (hK : ∀ w, |f w| ≤ K) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs]; exact hK w)

/-- Operator-norm estimate for the difference of two `kpLpD` operators. -/
lemma kp7_LpD_diff {D D' : Phase → Phase → (Phase →L[ℝ] ℝ)}
    (hDc : Continuous (fun p : Phase × Phase => D p.1 p.2))
    (hDc' : Continuous (fun p : Phase × Phase => D' p.1 p.2))
    {C C' : ℝ} (hC : ∀ u w, ‖D u w‖ ≤ C) (hC' : ∀ u w, ‖D' u w‖ ≤ C') (u u' : Phase) :
    ‖kpLpD (μ := μ) hDc hC u - kpLpD (μ := μ) hDc' hC' u'‖
      ≤ Real.sqrt (∫ w, ‖D u w - D' u' w‖ ^ 2 ∂μ) := by
  have hcont : Continuous (fun w => ‖D u w - D' u' w‖ ^ 2) :=
    ((((hDc.comp (continuous_const.prodMk continuous_id)).sub
      (hDc'.comp (continuous_const.prodMk continuous_id))).norm).pow 2)
  have hb : ∀ w, ‖D u w - D' u' w‖ ^ 2 ≤ (C + C') ^ 2 := by
    intro w
    have h1 : ‖D u w - D' u' w‖ ≤ C + C' :=
      (norm_sub_le _ _).trans (add_le_add (hC u w) (hC' u' w))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hI : 0 ≤ ∫ w, ‖D u w - D' u' w‖ ^ 2 ∂μ := integral_nonneg fun w => sq_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun h => ?_
  have hsq : ‖(kpLpD (μ := μ) hDc hC u - kpLpD (μ := μ) hDc' hC' u') h‖ ^ 2
      ≤ (Real.sqrt (∫ w, ‖D u w - D' u' w‖ ^ 2 ∂μ) * ‖h‖) ^ 2 := by
    have hsub : (kpLpD (μ := μ) hDc hC u - kpLpD (μ := μ) hDc' hC' u') h
        = kpLpD (μ := μ) hDc hC u h - kpLpD (μ := μ) hDc' hC' u' h := rfl
    rw [hsub, mul_pow, Real.sq_sqrt hI]
    have e := kp7_sub_sq (μ := μ) (g1 := fun w => D u w h) (g2 := fun w => D' u' w h)
      (kp_memLp_D hDc hC u h) (kp_memLp_D hDc' hC' u' h)
    rw [kpLpD_apply hDc hC u h, kpLpD_apply hDc' hC' u' h, e, ← integral_mul_const]
    refine integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) ?_
      (ae_of_all _ fun w => ?_)
    · refine kp7_int_of_bdd (hcont.mul continuous_const) (K := (C + C') ^ 2 * ‖h‖ ^ 2) ?_
      intro w
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hb w) (by positivity)
    · have h1 : ‖(D u w - D' u' w) h‖ ≤ ‖D u w - D' u' w‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 : |D u w h - D' u' w h| ≤ ‖D u w - D' u' w‖ * ‖h‖ := by
        rw [← Real.norm_eq_abs]; exact h1
      have h3 : (D u w h - D' u' w h) ^ 2 ≤ (‖D u w - D' u' w‖ * ‖h‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [mul_pow] at h3
      exact h3
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).1 hsq


/-- Joint continuity of the family of derivative operators `(y,z) ↦ kpLpD (D y) z`. -/
lemma kp7_LpD_cont [FirstCountableTopology Y] {D : Y → Phase → Phase → (Phase →L[ℝ] ℝ)}
    {C : ℝ} (hDj : Continuous (fun q : Y × Phase × Phase => D q.1 q.2.1 q.2.2))
    (hDy : ∀ y : Y, Continuous (fun p : Phase × Phase => D y p.1 p.2))
    (hC : ∀ y u w, ‖D y u w‖ ≤ C) :
    Continuous (fun q : Y × Phase => kpLpD (μ := μ) (hDy q.1) (hC q.1) q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y0, u0⟩
  have hqw : ∀ w : Phase, Continuous (fun q : Y × Phase =>
      ‖D q.1 q.2 w - D y0 u0 w‖ ^ 2) := fun w => by
    have h1 : Continuous (fun q : Y × Phase => D q.1 q.2 w) :=
      hDj.comp (f := fun q : Y × Phase => (q.1, q.2, w)) (by fun_prop)
    exact ((h1.sub continuous_const).norm).pow 2
  have hwq : ∀ q : Y × Phase, Continuous (fun w : Phase =>
      ‖D q.1 q.2 w - D y0 u0 w‖ ^ 2) := fun q => by
    have h1 : Continuous (fun w : Phase => D q.1 q.2 w) :=
      (hDj.comp (f := fun w : Phase => (q.1, q.2, w)) (by fun_prop))
    have h2 : Continuous (fun w : Phase => D y0 u0 w) :=
      (hDj.comp (f := fun w : Phase => (y0, u0, w)) (by fun_prop))
    exact ((h1.sub h2).norm).pow 2
  have hI : Tendsto (fun q : Y × Phase => ∫ w, ‖D q.1 q.2 w - D y0 u0 w‖ ^ 2 ∂μ)
      (𝓝 (y0, u0)) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 (y0, u0))
      (F := fun (q : Y × Phase) (w : Phase) => ‖D q.1 q.2 w - D y0 u0 w‖ ^ 2)
      (f := fun _ => (0 : ℝ))
      (fun _ => (2 * C) ^ 2)
      (Eventually.of_forall fun q => (hwq q).aestronglyMeasurable)
      (Eventually.of_forall fun (q : Y × Phase) => ae_of_all _ fun w => by
        have h1 : ‖D q.1 q.2 w - D y0 u0 w‖ ≤ 2 * C := by
          have := norm_sub_le (D q.1 q.2 w) (D y0 u0 w)
          linarith [hC q.1 q.2 w, hC y0 u0 w]
        show ‖‖D q.1 q.2 w - D y0 u0 w‖ ^ 2‖ ≤ (2 * C) ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (integrable_const _)
      (ae_of_all _ fun w => by
        have h := (hqw w).tendsto (y0, u0)
        simpa using h)
    simpa using this
  have hsqrt : Tendsto (fun q : Y × Phase => Real.sqrt (∫ w, ‖D q.1 q.2 w - D y0 u0 w‖ ^ 2 ∂μ))
      (𝓝 (y0, u0)) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hI
    rw [Real.sqrt_zero] at h
    exact h
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun q : Y × Phase => norm_nonneg _)
    (fun q : Y × Phase => kp7_LpD_diff (μ := μ) (hDy q.1) (hDy y0) (hC q.1) (hC y0) q.2 u0)
    hsqrt

/-- The left-section derivative: `u ↦ kpSecL r u` has derivative `kpLpD` of `kpDsecL`. -/
theorem kpSecL_hasFDerivAt' {Kx : ℝ → Phase → Phase → ℝ} (hK : WKernel μ Kx) (r : ℝ)
    (z : Phase) :
    HasFDerivAt (fun u => kpSecL hK r u)
      (kpLpD (μ := μ) (kpDsecL_cont (μ := μ) hK r) (kpDsecL_bound hK r) z) z :=
  kp_Lp_hasFDerivAt (G := fun u w => Kx r w u) (D := fun u w => kpDsecL (Kx := Kx) r u w)
    (hK.cont.comp (f := fun p : Phase × Phase => (r, (p.2, p.1))) (by fun_prop))
    (kpDsecL_cont hK r) (fun w u => kpDsecL_hasFDerivAt hK r w u)
    (kpDsecL_bound hK r) (fun u => kpSecL_ae hK r u) z

lemma kp7_LpD_opnorm {D : Phase → Phase → (Phase →L[ℝ] ℝ)}
    (hDc : Continuous (fun p : Phase × Phase => D p.1 p.2)) {C : ℝ}
    (hC : ∀ u w, ‖D u w‖ ≤ C) (z : Phase) : ‖kpLpD (μ := μ) hDc hC z‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC z z))
    (fun h => kpLpD_bound hDc hC z h)

/-- Derivative of `u ↦ kpB r r' u` in the phase pair. -/
noncomputable def kpBd (hK : WKernel μ Kx) (Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (r r' : ℝ) (x : Phase × Phase) : Phase × Phase →L[ℝ] ℝ :=
  (innerSL ℝ (pr_U Tx r r' (kpSecL hK r' x.2))).comp
      ((kpLpD (μ := μ) (kpDsec_cont hK r) (kpDsec_bound hK r) x.1).comp
        (ContinuousLinearMap.fst ℝ Phase Phase)) +
  (innerSL ℝ (kpSec hK r x.1)).comp
      ((pr_U Tx r r').comp
        ((kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2).comp
          (ContinuousLinearMap.snd ℝ Phase Phase)))

theorem kpB_hasFDerivAt (hK : WKernel μ Kx) (Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (r r' : ℝ) (x : Phase × Phase) :
    HasFDerivAt (fun y : Phase × Phase => kpB hK Tx r r' y.1 y.2) (kpBd hK Tx r r' x) x := by
  have hf : HasFDerivAt (fun y : Phase × Phase => kpSec hK r y.1)
      ((kpLpD (μ := μ) (kpDsec_cont hK r) (kpDsec_bound hK r) x.1).comp
        (ContinuousLinearMap.fst ℝ Phase Phase)) x :=
    (kpSec_hasFDerivAt hK r x.1).comp x hasFDerivAt_fst
  have hg : HasFDerivAt (fun y : Phase × Phase => pr_U Tx r r' (kpSecL hK r' y.2))
      ((pr_U Tx r r').comp
        ((kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2).comp
          (ContinuousLinearMap.snd ℝ Phase Phase))) x :=
    (ContinuousLinearMap.hasFDerivAt (pr_U Tx r r')).comp x
      ((kpSecL_hasFDerivAt' hK r' x.2).comp x hasFDerivAt_snd)
  refine (hf.inner ℝ hg).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [kpBd, fderivInnerCLM_apply]
  rw [add_comm]
  congr 1
  exact real_inner_comm _ _



/-- Continuity in the phase pair of `kpBd r r'` at fixed times `r, r'`. -/
lemma kpBd_cont_fixed (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (r r' : ℝ) :
    Continuous (fun x : Phase × Phase => kpBd hK Tx r r' x) := by
  have hL : Continuous (fun x : Phase × Phase => kpSecL hK r' x.2) :=
    (kpSecL_cont hK).comp ((continuous_const (y := r')).prodMk continuous_snd)
  have hS : Continuous (fun x : Phase × Phase => kpSec hK r x.1) :=
    (kp_sec_cont hK).comp ((continuous_const (y := r)).prodMk continuous_fst)
  have hD : Continuous (fun x : Phase × Phase =>
      kpLpD (μ := μ) (kpDsec_cont hK r) (kpDsec_bound hK r) x.1) := by
    have hDj : Continuous (fun q : Unit × Phase × Phase =>
        kpDsec (Kx := Kx) r q.2.1 q.2.2) :=
      (kpDsec_cont hK r).comp continuous_snd
    have hLp := kp7_LpD_cont (μ := μ) (Y := Unit)
      (D := fun _ : Unit => kpDsec (Kx := Kx) r) hDj
      (fun _ => kpDsec_cont hK r) (fun _ => kpDsec_bound hK r)
    exact hLp.comp ((continuous_const (y := ())).prodMk continuous_fst)
  have hDL : Continuous (fun x : Phase × Phase =>
      kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2) := by
    have hDj : Continuous (fun q : Unit × Phase × Phase =>
        kpDsecL (Kx := Kx) r' q.2.1 q.2.2) :=
      (kpDsecL_cont hK r').comp continuous_snd
    have hLp := kp7_LpD_cont (μ := μ) (Y := Unit)
      (D := fun _ : Unit => kpDsecL (Kx := Kx) r') hDj
      (fun _ => kpDsecL_cont hK r') (fun _ => kpDsecL_bound hK r')
    exact hLp.comp ((continuous_const (y := ())).prodMk continuous_snd)
  have h1 : Continuous (fun x : Phase × Phase =>
      (innerSL ℝ (pr_U Tx r r' (kpSecL hK r' x.2))).comp
        ((kpLpD (μ := μ) (kpDsec_cont hK r) (kpDsec_bound hK r) x.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase))) :=
    ((innerSL ℝ).continuous.comp ((continuous_const (y := pr_U Tx r r')).clm_apply hL)).clm_comp
      (hD.clm_comp continuous_const)
  have h2 : Continuous (fun x : Phase × Phase =>
      (innerSL ℝ (kpSec hK r x.1)).comp
        ((pr_U Tx r r').comp
          ((kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2).comp
            (ContinuousLinearMap.snd ℝ Phase Phase)))) :=
    ((innerSL ℝ).continuous.comp hS).clm_comp
      ((continuous_const (y := pr_U Tx r r')).clm_comp (hDL.clm_comp continuous_const))
  exact h1.add h2

lemma wk_meas_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β} {g : γ → α} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z => f (g z)) := hf.comp hg

/-- Joint measurability of the phase derivative `(r,r',x) ↦ kpBd r r' x`. -/
lemma kpBd_measurable_joint (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    Measurable (fun p : (ℝ × ℝ) × (Phase × Phase) =>
      kpBd hK Tx p.1.1 p.1.2 p.2) := by
  have hBcont : Continuous (fun q : ((ℝ × ℝ) × (Phase × Phase)) =>
      kpB hK Tx q.1.1 q.1.2 q.2.1 q.2.2) :=
    (kpB_continuous hK hTc hM).comp (f := fun q : (ℝ × ℝ) × (Phase × Phase) =>
      (q.1.1, q.1.2, q.2.1, q.2.2)) (by fun_prop)
  have hm := measurable_fderiv_with_param ℝ
    (f := fun rr : ℝ × ℝ => fun y : Phase × Phase => kpB hK Tx rr.1 rr.2 y.1 y.2) hBcont
  have heq : (fun p : (ℝ × ℝ) × (Phase × Phase) =>
      fderiv ℝ (fun y : Phase × Phase => kpB hK Tx p.1.1 p.1.2 y.1 y.2) p.2)
      = fun p => kpBd hK Tx p.1.1 p.1.2 p.2 := by
    funext p
    exact (kpB_hasFDerivAt hK Tx p.1.1 p.1.2 p.2).fderiv
  rwa [heq] at hm

lemma kpBd_measurable_reindex (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    Measurable (fun p : ((Phase × Phase) × ℝ) × ℝ =>
      kpBd hK Tx p.1.2 p.2 p.1.1) := by
  have hm : Measurable (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      (kpBd hK Tx q.1.1 q.1.2 q.2 : (Phase × Phase) →L[ℝ] ℝ)) :=
    kpBd_measurable_joint hK hTc hM
  have hmap : Measurable (fun p : ((Phase × Phase) × ℝ) × ℝ =>
      ((p.1.2, p.2), p.1.1)) := by
    have h1 : Measurable fun p : ((Phase × Phase) × ℝ) × ℝ => p.1.2 :=
      measurable_snd.comp measurable_fst
    have h2 : Measurable fun p : ((Phase × Phase) × ℝ) × ℝ => p.2 := measurable_snd
    have h3 : Measurable fun p : ((Phase × Phase) × ℝ) × ℝ => p.1.1 :=
      measurable_fst.comp measurable_fst
    exact (h1.prodMk h2).prodMk h3
  simpa only [Function.comp_apply] using wk_meas_comp hm hmap

/-- Norm bound for the phase derivative of `kpB`. -/
lemma kpBd_norm_le (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (r r' : ℝ) (x : Phase × Phase) :
    ‖kpBd hK Tx r r' x‖ ≤
      (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |r - r'|) * hK.bd.choose) *
        (hK.dbd.choose * ‖(ContinuousLinearMap.inl ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖)
      + hK.bd.choose * ((‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |r - r'|)) *
        (hK.dbd.choose * ‖(ContinuousLinearMap.inr ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖)) := by
  obtain ⟨hC0, hC⟩ := hK.bd.choose_spec
  have hE : 0 ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |r - r'|) := by positivity
  have hU : ‖pr_U Tx r r'‖ ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |r - r'|) :=
    RieszChaos.ProofsB.pr_U_norm_le hTc hM r' r
  have hb : ‖pr_U Tx r r' (kpSecL hK r' x.2)‖ ≤
      (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |r - r'|)) * hK.bd.choose :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hU
      (kpSecL_norm_le hK hC0 hC r' x.2) (norm_nonneg _) hE)
  have hs : ‖kpSec hK r x.1‖ ≤ hK.bd.choose := kpSec_norm_le hK hC0 hC r x.1
  have hf : ‖(kpLpD (μ := μ) (kpDsec_cont hK r) (kpDsec_bound hK r) x.1).comp
      (ContinuousLinearMap.fst ℝ Phase Phase)‖ ≤ hK.dbd.choose *
        ‖(ContinuousLinearMap.inl ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      have := mul_le_mul (kp7_LpD_opnorm (μ := μ) (kpDsec_cont hK r) (kpDsec_bound hK r) x.1)
        (ContinuousLinearMap.norm_fst_le (𝕜 := ℝ) (E := Phase) (F := Phase)) (norm_nonneg _)
        (mul_nonneg hK.dbd.choose_spec.1 (norm_nonneg _))
      simpa using this)
  have hg : ‖(kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2).comp
      (ContinuousLinearMap.snd ℝ Phase Phase)‖ ≤ hK.dbd.choose *
        ‖(ContinuousLinearMap.inr ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      have := mul_le_mul (kp7_LpD_opnorm (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2)
        (ContinuousLinearMap.norm_snd_le (𝕜 := ℝ) (E := Phase) (F := Phase)) (norm_nonneg _)
        (mul_nonneg hK.dbd.choose_spec.1 (norm_nonneg _))
      simpa using this)
  have hgU : ‖(pr_U Tx r r').comp ((kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r')
      x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))‖ ≤
      (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |r - r'|)) * (hK.dbd.choose *
        ‖(ContinuousLinearMap.inr ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hU hg (norm_nonneg _) hE)
  unfold kpBd
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact mul_le_mul hb hf (norm_nonneg _) (mul_nonneg hE hC0)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact mul_le_mul hs hgU (norm_nonneg _) hC0

end Sections

end RieszChaos.ProofsB.M6
