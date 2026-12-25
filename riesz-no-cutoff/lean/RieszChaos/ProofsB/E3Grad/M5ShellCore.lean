module

public import RieszChaos.ProofsB.E3Grad.M5ShellBase
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma regRaw_clamped_continuous (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {R a0 b0 : ℝ} (hR : 0 < R)
    (ha0 : 0 ≤ a0) (hab : a0 ≤ b0) (hbT : b0 ≤ T0) :
    Continuous (fun q : ℝ × (Phase × Phase) =>
      regRawPulledBackKernel χ R f Φ (kpProj a0 b0 q.1) q.2.1 q.2.2) := by
  have hcont := regRaw_continuousOn_joint hb hΦ (R := R) hR
  let ψ : ℝ × (Phase × Phase) → ℝ × (Phase × Phase) :=
    fun q => (kpProj a0 b0 q.1, q.2)
  have hψ : Continuous ψ :=
    ((kpProj_continuous a0 b0).comp continuous_fst).prodMk continuous_snd
  have hcomp := hcont.comp (s := Set.univ) hψ.continuousOn (by
    intro q _
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · change 0 ≤ kpProj a0 b0 q.1
      exact le_trans ha0 (kpProj_mem hab q.1).1
    · change kpProj a0 b0 q.1 ≤ T0
      exact le_trans (kpProj_mem hab q.1).2 hbT)
  simpa [Function.comp_def, ψ] using continuousOn_univ.mp hcomp


set_option maxHeartbeats 790000 in
lemma rawGradKernel_clamped_measurable (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hab : a0 ≤ b0)
    (hbT : b0 ≤ T0) {d : ℝ} (hd : 0 < d) :
    Measurable (fun q : ℝ × (Phase × Phase) =>
      rawGradKernel χ d f Φ (kpProj a0 b0 q.1) q.2.1 q.2.2) := by
  have hc := regRaw_clamped_continuous hb hΦ (R := d) hd ha0 hab hbT
  let f1 : (ℝ × Phase) → Phase → ℝ := fun p w =>
    regRawPulledBackKernel χ d f Φ (kpProj a0 b0 p.1) w p.2
  have hf1 : Continuous f1.uncurry := by
    change Continuous (fun r : (ℝ × Phase) × Phase =>
      regRawPulledBackKernel χ d f Φ (kpProj a0 b0 r.1.1) r.2 r.1.2)
    have hmap : Continuous (fun r : (ℝ × Phase) × Phase =>
        ((r.1.1, (r.2, r.1.2)) : ℝ × (Phase × Phase))) := by
      have h1 : Continuous (fun r : (ℝ × Phase) × Phase => r.1.1) :=
        continuous_fst.comp continuous_fst
      have h2 : Continuous (fun r : (ℝ × Phase) × Phase => r.2) := continuous_snd
      have h3 : Continuous (fun r : (ℝ × Phase) × Phase => r.1.2) :=
        continuous_snd.comp continuous_fst
      exact h1.prodMk (h2.prodMk h3)
    have h := hc.comp hmap
    simpa [Function.comp_def] using h
  have hm1 := measurable_fderiv_with_param (𝕜 := ℝ) (f := f1) hf1
  let φ1 : ℝ × (Phase × Phase) → (ℝ × Phase) × Phase :=
    fun q => ((q.1, q.2.2), q.2.1)
  have hφ1 : Continuous φ1 := by
    have h1 : Continuous (fun q : ℝ × (Phase × Phase) => q.1) := continuous_fst
    have h2 : Continuous (fun q : ℝ × (Phase × Phase) => q.2.2) :=
      continuous_snd.comp continuous_snd
    have h3 : Continuous (fun q : ℝ × (Phase × Phase) => q.2.1) :=
      continuous_fst.comp continuous_snd
    exact (h1.prodMk h2).prodMk h3
  have hmeas1 := continuous_norm.measurable.comp (hm1.comp hφ1.measurable)
  let f2 : (ℝ × Phase) → Phase → ℝ := fun p w =>
    regRawPulledBackKernel χ d f Φ (kpProj a0 b0 p.1) p.2 w
  have hf2 : Continuous f2.uncurry := by
    change Continuous (fun r : (ℝ × Phase) × Phase =>
      regRawPulledBackKernel χ d f Φ (kpProj a0 b0 r.1.1) r.1.2 r.2)
    have hmap : Continuous (fun r : (ℝ × Phase) × Phase =>
        ((r.1.1, (r.1.2, r.2)) : ℝ × (Phase × Phase))) := by
      have h1 : Continuous (fun r : (ℝ × Phase) × Phase => r.1.1) :=
        continuous_fst.comp continuous_fst
      have h2 : Continuous (fun r : (ℝ × Phase) × Phase => r.2) := continuous_snd
      have h3 : Continuous (fun r : (ℝ × Phase) × Phase => r.1.2) :=
        continuous_snd.comp continuous_fst
      exact h1.prodMk (h3.prodMk h2)
    have h := hc.comp hmap
    simpa [Function.comp_def] using h
  have hm2 := measurable_fderiv_with_param (𝕜 := ℝ) (f := f2) hf2
  let φ2 : ℝ × (Phase × Phase) → (ℝ × Phase) × Phase :=
    fun q => ((q.1, q.2.2), q.2.1)
  have hφ2 : Continuous φ2 := by
    have h1 : Continuous (fun q : ℝ × (Phase × Phase) => q.1) := continuous_fst
    have h2 : Continuous (fun q : ℝ × (Phase × Phase) => q.2.2) :=
      continuous_snd.comp continuous_snd
    have h3 : Continuous (fun q : ℝ × (Phase × Phase) => q.2.1) :=
      continuous_fst.comp continuous_snd
    exact (h1.prodMk h2).prodMk h3
  have hmeas2 := continuous_norm.measurable.comp (hm2.comp hφ2.measurable)
  have hsum : Measurable (fun q : ℝ × (Phase × Phase) =>
      ‖fderiv ℝ (f1 ((q.1, q.2.2) : ℝ × Phase)) q.2.1‖ +
      ‖fderiv ℝ (f2 ((q.1, q.2.2) : ℝ × Phase)) q.2.1‖) := by
    have h := hmeas1.add hmeas2
    convert h using 1
    funext q
    simp [Function.comp_def, φ1, φ2]
  have hfun : (fun q : ℝ × (Phase × Phase) =>
      ‖fderiv ℝ (f1 ((q.1, q.2.2) : ℝ × Phase)) q.2.1‖ +
      ‖fderiv ℝ (f2 ((q.1, q.2.2) : ℝ × Phase)) q.2.1‖) =
      fun q : ℝ × (Phase × Phase) =>
        rawGradKernel χ d f Φ (kpProj a0 b0 q.1) q.2.1 q.2.2 := by
    funext q
    simp only [rawGradKernel, f1, f2]
  rwa [hfun] at hsum


lemma rawGradKernel_fixed_measurable (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd : 0 < d) {v : ℝ}
    (hv : v ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase => rawGradKernel χ d f Φ v p.1 p.2) := by
  have hv0 : 0 ≤ v := hv.1
  have hvb : v ≤ T0 := hv.2
  have hcl := rawGradKernel_clamped_measurable hb hΦ (a0 := v) (b0 := v) hv0 le_rfl hvb hd
  have hmap : Measurable (fun p : Phase × Phase =>
      ((v, p.1, p.2) : ℝ × (Phase × Phase))) :=
    (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hcomp := hcl.comp hmap
  have hfun : ((fun q : ℝ × (Phase × Phase) =>
        rawGradKernel χ d f Φ (kpProj v v q.1) q.2.1 q.2.2) ∘
      fun p : Phase × Phase => ((v, p.1, p.2) : ℝ × (Phase × Phase))) =
      fun p : Phase × Phase => rawGradKernel χ d f Φ v p.1 p.2 := by
    funext p
    have hkv : kpProj v v v = v := kpProj_of_mem ⟨le_rfl, le_rfl⟩
    simp [hkv]
  rwa [hfun] at hcomp

lemma rawGradShell_fixed_measurable (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd : 0 < d) {v : ℝ}
    (hv : v ∈ softTimeInterval T0) (a : ℝ) :
    Measurable (Function.uncurry (fun z z' => rawGradShell χ d f Φ a v z z')) := by
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  have hK := rawGradKernel_fixed_measurable hb hΦ hd hv
  have hS : MeasurableSet (shellSet Φ a v) := measurableSet_shellSet_soft hframe hv a
  have h := hK.indicator hS
  have hfun : Set.indicator (shellSet Φ a v)
      (fun q : Phase × Phase => rawGradKernel χ d f Φ v q.1 q.2) =
      Function.uncurry (fun z z' => rawGradShell χ d f Φ a v z z') := by
    funext p
    rfl
  rwa [hfun] at h

lemma rawGradShell_clamped_measurable (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd : 0 < d)
    {a a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hab : a0 ≤ b0) (hbT : b0 ≤ T0) :
    Measurable (fun q : ℝ × (Phase × Phase) =>
      rawGradShell χ d f Φ a (kpProj a0 b0 q.1) q.2.1 q.2.2) := by
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  have hK := rawGradKernel_clamped_measurable hb hΦ ha0 hab hbT hd
  have hS0 := shellSet_joint_measurable hframe a a0 b0 ha0 hbT
  have hφ : Measurable (fun q : ℝ × (Phase × Phase) =>
      ((kpProj a0 b0 q.1, q.2) : ℝ × (Phase × Phase))) := by
    have h1 : Measurable (fun q : ℝ × (Phase × Phase) => kpProj a0 b0 q.1) :=
      (kpProj_continuous a0 b0).measurable.comp measurable_fst
    exact h1.prodMk measurable_snd
  have hS : MeasurableSet {q : ℝ × (Phase × Phase) |
      q.2 ∈ shellSet Φ a (kpProj a0 b0 q.1)} := by
    have hp := hS0.preimage hφ
    have heq : (fun q : ℝ × (Phase × Phase) =>
        ((kpProj a0 b0 q.1, q.2) : ℝ × (Phase × Phase))) ⁻¹'
          {r : ℝ × (Phase × Phase) | r.1 ∈ Set.Icc a0 b0 ∧
            r.2 ∈ shellSet Φ a r.1} =
          {q : ℝ × (Phase × Phase) | q.2 ∈ shellSet Φ a (kpProj a0 b0 q.1)} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h; exact h.2
      · intro h
        exact ⟨kpProj_mem hab q.1, h⟩
    rwa [heq] at hp
  have h := hK.indicator hS
  have hfun : Set.indicator
        {q : ℝ × (Phase × Phase) | q.2 ∈ shellSet Φ a (kpProj a0 b0 q.1)}
        (fun q : ℝ × (Phase × Phase) =>
          rawGradKernel χ d f Φ (kpProj a0 b0 q.1) q.2.1 q.2.2) =
      fun q : ℝ × (Phase × Phase) =>
        rawGradShell χ d f Φ a (kpProj a0 b0 q.1) q.2.1 q.2.2 := by
    funext q
    rfl
  rwa [hfun] at h


set_option maxHeartbeats 790000 in
/-- Visit-bound data for the shell sets: a uniform time scale `u0` and
constant `CV` such that the (two-time) intersection of equal-radius shells at
times closer than `u0` is bounded by `CV * visitBound a |s'-s|`. -/
lemma shell_visit_bound_data (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ (u0 CV : ℝ), 0 < u0 ∧ 0 ≤ CV ∧
      ∀ (a : ℝ), 0 < a → a ≤ 1 →
        ∀ s ∈ softTimeInterval T0, ∀ s' ∈ softTimeInterval T0,
          |s' - s| ≤ u0 →
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
              (shellSet Φ a s ∩ shellSet Φ a s') ≤
            ENNReal.ofReal (CV * visitBound a |s' - s|) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨L, hL0, hTaylor⟩ := svb_trajectory_position_taylor hf hframe
  obtain ⟨Cb, Cc, Cr, hCb0, hCc0, hCr0, hCb, hCc, hCr⟩ :=
    SoftGrad.fixed_z_visit_bounds hf hframe L hL0 hTaylor
  refine ⟨1 / (L + 1), max Cb Cr, by positivity, le_trans hCb0 (le_max_left _ _), ?_⟩
  intro a ha ha1 s hs s' hs' hdist
  set u : ℝ := |s' - s| with hudef
  have hLdata : L * u ^ 2 ≤ 1 := by
    have hL1 : 0 < L + 1 := by linarith
    have hu_nonneg : 0 ≤ u := abs_nonneg _
    have hu_le : u ≤ 1 / (L + 1) := by simpa [u] using hdist
    have hsq : u ^ 2 ≤ (1 / (L + 1)) ^ 2 := by
      have hle := pow_le_pow_left₀ hu_nonneg hu_le 2
      simpa using hle
    have hmul : L * u ^ 2 ≤ L * (1 / (L + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hL0
    have hcalc : L * (1 / (L + 1)) ^ 2 ≤ 1 := by
      have hden : (0 : ℝ) < (L + 1) ^ 2 := by positivity
      have hrew : L * (1 / (L + 1)) ^ 2 = L / (L + 1) ^ 2 := by
        field_simp [show L + 1 ≠ 0 by linarith]
      rw [hrew, div_le_iff₀ hden]
      nlinarith [sq_nonneg L, hL0]
    exact hmul.trans hcalc
  have hone : ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      (shellSet Φ a s) ≤ ENNReal.ofReal (Cb * a ^ 3) := by
    have hsub : shellSet Φ a s ⊆ ballSet Φ a s := fun p hp => hp.2
    exact (measure_mono hsub).trans (prod_ballSet_le hframe hCb s hs a ha)
  have hCbelow : Cb ≤ max Cb Cr := le_max_left _ _
  have hCrbelow : Cr ≤ max Cb Cr := le_max_right _ _
  by_cases hss : s = s'
  · subst hss
    have hrew : u = 0 := by simp [u]
    rw [hrew, visitBound_zero, Set.inter_self]
    refine hone.trans (ENNReal.ofReal_le_ofReal ?_)
    have hnn : 0 ≤ a ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_right hCbelow hnn
  · have hune : u ≠ 0 := by
      have : s' - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hss)
      simpa [u] using this
    rw [visitBound_of_ne hune]
    have hratio : ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
        (shellSet Φ a s ∩ shellSet Φ a s') ≤
        ENNReal.ofReal (Cr * (a ^ 6 / u ^ 3)) := by
      have hsub : shellSet Φ a s ∩ shellSet Φ a s' ⊆
          ballSet Φ a s ∩ ballSet Φ a s' :=
        Set.inter_subset_inter (fun p hp => hp.2) (fun p hp => hp.2)
      have hball := prod_ballSet_inter_le_ratio hframe L hCr s hs s' hs' hss
        (by simpa [u] using hLdata) a ha ha1 a ha ha1
      have hmono := measure_mono (μ := (vlasovMeasure f 0).prod (vlasovMeasure f 0)) hsub
      refine hmono.trans (hball.trans (ENNReal.ofReal_le_ofReal ?_))
      have hrew : a ^ 3 * a ^ 3 / |s' - s| ^ 3 = a ^ 6 / u ^ 3 := by
        rw [hudef, abs_sub_comm s' s]
        ring
      rw [hrew]
    have hmin_bound : ∀ {X : ENNReal}, X ≤ ENNReal.ofReal (Cb * a ^ 3) →
        X ≤ ENNReal.ofReal (Cr * (a ^ 6 / u ^ 3)) →
        X ≤ ENNReal.ofReal (max Cb Cr * min (a ^ 3) (a ^ 6 / u ^ 3)) := by
      intro X h1 h2
      rcases le_total (a ^ 3) (a ^ 6 / u ^ 3) with hle | hle
      · rw [min_eq_left hle]
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_right hCbelow (by positivity)
      · rw [min_eq_right hle]
        refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_right hCrbelow (by positivity)
    have hone_inter : ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
        (shellSet Φ a s ∩ shellSet Φ a s') ≤ ENNReal.ofReal (Cb * a ^ 3) := by
      have hsub : shellSet Φ a s ∩ shellSet Φ a s' ⊆ shellSet Φ a s :=
        Set.inter_subset_left
      exact (measure_mono hsub).trans hone
    exact hmin_bound hone_inter hratio


lemma sq_intervalIntegral_le_of_aemeasurable {f : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hC0 : 0 ≤ C)
    (hmeas : AEStronglyMeasurable f (volume.restrict (Set.uIoc a b)))
    (hbound : ∀ᵐ v ∂(volume.restrict (Set.uIoc a b)), |f v| ≤ C) :
    (∫ v in a..b, f v) ^ 2 ≤ (b - a) * ∫ v in a..b, (f v) ^ 2 := by
  have hvol : Set.uIoc a b = Set.Ioc a b := Set.uIoc_of_le hab
  haveI hfin : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := by
    constructor
    rw [Measure.restrict_apply_univ, hvol, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  set μ0 := volume.restrict (Set.uIoc a b) with hμ0
  have hint_eq : ∀ g : ℝ → ℝ, ∫ v in a..b, g v = ∫ v, g v ∂μ0 := by
    intro g
    rw [intervalIntegral.integral_of_le hab]
    rw [hμ0, hvol]
  have hmabs : AEStronglyMeasurable (fun v : ℝ => |f v|) μ0 := by
    simpa [Real.norm_eq_abs] using hmeas.norm
  have hmem_abs : MemLp (fun v : ℝ => |f v|) (ENNReal.ofReal 2) μ0 := by
    refine MemLp.of_bound hmabs C ?_
    filter_upwards [hbound] with v hv
    simpa [Real.norm_eq_abs] using hv
  have hone_mem : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ0 := by
    refine MemLp.of_bound aestronglyMeasurable_const 1 ?_
    filter_upwards with v
    simp
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ0)
    (p := (2 : ℝ)) (q := (2 : ℝ)) hpq
    (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ => zero_le_one) hmem_abs hone_mem
  have hleft : ∫ v : ℝ, |f v| * (1 : ℝ) ∂μ0 = ∫ v : ℝ, |f v| ∂μ0 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    ring
  have hsq_abs : ∫ v : ℝ, |f v| ^ (2 : ℝ) ∂μ0 =
      ∫ v : ℝ, (f v) ^ 2 ∂μ0 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp [sq_abs]
  have hone_int : ∫ v : ℝ, (1 : ℝ) ^ 2 ∂μ0 = b - a := by
    simp only [one_pow, integral_const, smul_eq_mul, mul_one, Measure.real]
    rw [hμ0, hvol, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hone_int' : ∫ v : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μ0 = b - a := by
    simpa using hone_int
  rw [hleft, hsq_abs, hone_int', ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hholder
  have hAbsInt : |∫ v : ℝ, f v ∂μ0| ≤ ∫ v : ℝ, |f v| ∂μ0 :=
    abs_integral_le_integral_abs
  have hnonneg_int : 0 ≤ ∫ v : ℝ, |f v| ∂μ0 := integral_nonneg fun v => abs_nonneg _
  have hsq1 : (∫ v : ℝ, f v ∂μ0) ^ 2 ≤ (∫ v : ℝ, |f v| ∂μ0) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hAbsInt 2
  have hRHS : 0 ≤ Real.sqrt (∫ v : ℝ, (f v) ^ 2 ∂μ0) * Real.sqrt (b - a) := by
    have : 0 ≤ ∫ v : ℝ, (f v) ^ 2 ∂μ0 := integral_nonneg fun v => sq_nonneg _
    positivity
  have hsq2 : (∫ v : ℝ, |f v| ∂μ0) ^ 2 ≤
      (Real.sqrt (∫ v : ℝ, (f v) ^ 2 ∂μ0) * Real.sqrt (b - a)) ^ 2 :=
    pow_le_pow_left₀ hnonneg_int hholder 2
  have hsqrt_sq : (Real.sqrt (∫ v : ℝ, (f v) ^ 2 ∂μ0) * Real.sqrt (b - a)) ^ 2 =
      (∫ v : ℝ, (f v) ^ 2 ∂μ0) * (b - a) := by
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun v => sq_nonneg _),
      Real.sq_sqrt (sub_nonneg.mpr hab)]
  have hmain : (∫ v : ℝ, f v ∂μ0) ^ 2 ≤ (b - a) * ∫ v : ℝ, (f v) ^ 2 ∂μ0 := by
    calc (∫ v : ℝ, f v ∂μ0) ^ 2 ≤ (∫ v : ℝ, |f v| ∂μ0) ^ 2 := hsq1
      _ ≤ (Real.sqrt (∫ v : ℝ, (f v) ^ 2 ∂μ0) * Real.sqrt (b - a)) ^ 2 := hsq2
      _ = (∫ v : ℝ, (f v) ^ 2 ∂μ0) * (b - a) := hsqrt_sq
      _ = (b - a) * ∫ v : ℝ, (f v) ^ 2 ∂μ0 := by ring
  simpa [hint_eq] using hmain



end RieszChaos.ProofsB.E3
