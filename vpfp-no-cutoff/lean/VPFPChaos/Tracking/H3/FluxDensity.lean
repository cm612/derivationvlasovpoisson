module

public import VPFPChaos.Tracking.Interface.H3
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# M6: canonical weighted flux densities by Radon--Nikodym

Measure-theoretic core of the H3 flux representative.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M6

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- If `volume.withDensity f ≤ volume.withDensity g` and `g` has finite integral,
then `f ≤ᵐ g`. -/
lemma trkH3_flux_ae_le_of_withDensity_le
    {X : Type*} [MeasureSpace X]
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfin : (∫⁻ x, g x ∂(volume : Measure X)) ≠ ⊤)
    (hle : (volume : Measure X).withDensity f ≤ (volume : Measure X).withDensity g) :
    f ≤ᵐ[volume] g := by
  classical
  rw [Filter.EventuallyLE, ae_iff]
  let S : Set X := {x | g x < f x}
  have hSm : MeasurableSet S := measurableSet_lt hg hf
  have hgoal : {x : X | ¬ f x ≤ g x} = S := by ext x; simp [S, not_le]
  rw [hgoal]
  by_contra hSne
  have hleS : (∫⁻ x in S, f x ∂(volume : Measure X)) ≤
      ∫⁻ x in S, g x ∂(volume : Measure X) := by
    have h := (Measure.le_iff.mp hle) S hSm
    rwa [withDensity_apply f hSm, withDensity_apply g hSm] at h
  have hgSfin : (∫⁻ x in S, g x ∂(volume : Measure X)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral S g)
  have hdiff_meas : Measurable (fun x => f x - g x) := by measurability
  have hsplit : (∫⁻ x in S, f x ∂(volume : Measure X)) =
      (∫⁻ x in S, g x ∂(volume : Measure X)) +
        ∫⁻ x in S, (f x - g x) ∂(volume : Measure X) := by
    rw [← lintegral_add_left hg]
    refine setLIntegral_congr_fun hSm fun x hx => ?_
    have hlt : g x < f x := hx
    exact (add_tsub_cancel_of_le hlt.le).symm
  have hzero : (∫⁻ x in S, (f x - g x) ∂(volume : Measure X)) = 0 := by
    have hleS' : (∫⁻ x in S, g x ∂(volume : Measure X)) +
        (∫⁻ x in S, (f x - g x) ∂(volume : Measure X)) ≤
        (∫⁻ x in S, g x ∂(volume : Measure X)) := by
      rw [← hsplit]; exact hleS
    have hleS'' : (∫⁻ x in S, g x ∂(volume : Measure X)) +
        (∫⁻ x in S, (f x - g x) ∂(volume : Measure X)) ≤
        (∫⁻ x in S, g x ∂(volume : Measure X)) + 0 := by
      simpa using hleS'
    have h := (ENNReal.add_le_add_iff_left hgSfin).mp hleS''
    exact le_antisymm (by simpa using h) (by simp)
  have hae0 : ∀ᵐ x ∂((volume : Measure X).restrict S), f x - g x = 0 :=
    (lintegral_eq_zero_iff (μ := (volume : Measure X).restrict S) hdiff_meas).mp hzero
  rw [ae_iff] at hae0
  have hsub : S ⊆ {x : X | ¬ (f x - g x = 0)} := by
    intro x hx
    refine mem_ofPred.mpr ?_
    intro h0
    have hle' : f x ≤ g x := tsub_eq_zero_iff_le.mp h0
    exact (not_lt_of_ge hle') hx
  have hnull : ((volume : Measure X).restrict S) S = 0 :=
    measure_mono_null hsub hae0
  rw [Measure.restrict_apply hSm, inter_self] at hnull
  exact hSne hnull

/-- Scalar Radon--Nikodym density of a bounded scalar pushforward. -/
lemma trkH3_flux_scalar_density_exists
    {Ω X : Type*} [MeasurableSpace Ω] [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : Ω → X} (hφ : Measurable φ)
    {h : X → ℝ} (hh_nn : ∀ z, 0 ≤ h z) (hh_meas : Measurable h)
    (hdens : μ.map φ = (volume : Measure X).withDensity (fun z => ENNReal.ofReal (h z)))
    {f : Ω → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ᵐ ω ∂μ, |f ω| ≤ M) :
    ∃ j : X → ℝ, Measurable j ∧
      (∀ᵐ z ∂(volume : Measure X), |j z| ≤ M * h z) ∧
      (∀ g : X → ℝ, Measurable g → (∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ z, |g z| ≤ Cg) →
        ∫ z, j z * g z ∂(volume : Measure X) = ∫ ω, f ω * g (φ ω) ∂μ) := by
  classical
  let fp : Ω → ℝ := fun ω => max (f ω) 0
  let fn : Ω → ℝ := fun ω => max (-(f ω)) 0
  have hfp_meas : Measurable fp := hf_meas.max measurable_const
  have hfn_meas : Measurable fn := hf_meas.neg.max measurable_const
  have hfp_nn : ∀ ω, 0 ≤ fp ω := fun ω => le_max_right _ _
  have hfn_nn : ∀ ω, 0 ≤ fn ω := fun ω => le_max_right _ _
  have hfp_bd : ∀ᵐ ω ∂μ, fp ω ≤ M := by
    filter_upwards [hf_bound] with ω hω
    exact max_le (le_trans (le_abs_self _) hω) hM
  have hfn_bd : ∀ᵐ ω ∂μ, fn ω ≤ M := by
    filter_upwards [hf_bound] with ω hω
    exact max_le (by have := neg_abs_le (f ω); linarith) hM
  let νp : Measure X := (μ.withDensity (fun ω => ENNReal.ofReal (fp ω))).map φ
  let νn : Measure X := (μ.withDensity (fun ω => ENNReal.ofReal (fn ω))).map φ
  have hdom : ∀ (f0 : Ω → ℝ), Measurable f0 → (∀ᵐ ω ∂μ, f0 ω ≤ M) →
      ((μ.withDensity (fun ω => ENNReal.ofReal (f0 ω))).map φ) ≤
        (volume : Measure X).withDensity (fun z => ENNReal.ofReal (M * h z)) := by
    intro f0 hf0m hf0bd
    rw [Measure.le_iff]
    intro s hs
    rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs),
      withDensity_apply _ hs]
    have h1 : (∫⁻ ω in φ ⁻¹' s, ENNReal.ofReal (f0 ω) ∂μ) ≤
        ∫⁻ ω in φ ⁻¹' s, ENNReal.ofReal M ∂μ := by
      refine lintegral_mono_ae (μ := μ.restrict (φ ⁻¹' s)) ?_
      filter_upwards [ae_restrict_of_ae hf0bd] with ω hω
      exact ENNReal.ofReal_le_ofReal hω
    have h2 : (∫⁻ ω in φ ⁻¹' s, ENNReal.ofReal M ∂μ) =
        ENNReal.ofReal M * (μ.map φ) s := by
      rw [Measure.map_apply hφ hs, setLIntegral_const]
    refine h1.trans ?_
    rw [h2, hdens, withDensity_apply _ hs]
    have h3 : (∫⁻ z in s, ENNReal.ofReal (M * h z) ∂(volume : Measure X)) =
        ENNReal.ofReal M * ∫⁻ z in s, ENNReal.ofReal (h z) ∂(volume : Measure X) := by
      change (∫⁻ z, ENNReal.ofReal (M * h z) ∂((volume : Measure X).restrict s)) =
        ENNReal.ofReal M *
          (∫⁻ z, ENNReal.ofReal (h z) ∂((volume : Measure X).restrict s))
      rw [← lintegral_const_mul (μ := (volume : Measure X).restrict s)
        (f := fun z => ENNReal.ofReal (h z)) (ENNReal.ofReal M)
        (ENNReal.measurable_ofReal.comp hh_meas)]
      refine lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_mul hM]
    rw [h3]
  have hle_p := hdom fp hfp_meas hfp_bd
  have hle_n := hdom fn hfn_meas hfn_bd
  have hh_fin : (∫⁻ z, ENNReal.ofReal (h z) ∂(volume : Measure X)) ≠ ⊤ := by
    have h := congrArg (fun η : Measure X => η Set.univ) hdens
    rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ] at h
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [← h]
    exact (measure_lt_top μ Set.univ).ne
  have hMfin : (∫⁻ z, ENNReal.ofReal (M * h z) ∂(volume : Measure X)) ≠ ⊤ := by
    have h : (∫⁻ z, ENNReal.ofReal (M * h z) ∂(volume : Measure X)) =
        ENNReal.ofReal M * ∫⁻ z, ENNReal.ofReal (h z) ∂(volume : Measure X) := by
      rw [← lintegral_const_mul (μ := (volume : Measure X))
        (f := fun z => ENNReal.ofReal (h z)) (ENNReal.ofReal M)
        (ENNReal.measurable_ofReal.comp hh_meas)]
      refine lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_mul hM]
    rw [h]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh_fin
  haveI hfinR : IsFiniteMeasure ((volume : Measure X).withDensity
      (fun z => ENNReal.ofReal (M * h z))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_top_iff_ne_top.mpr hMfin
  haveI hfinp : IsFiniteMeasure νp := isFiniteMeasure_of_le _ hle_p
  haveI hfinn : IsFiniteMeasure νn := isFiniteMeasure_of_le _ hle_n
  have hacp : νp ≪ (volume : Measure X) :=
    (hle_p.absolutelyContinuous).trans
      (withDensity_absolutelyContinuous _ _)
  have hacn : νn ≪ (volume : Measure X) :=
    (hle_n.absolutelyContinuous).trans
      (withDensity_absolutelyContinuous _ _)
  have hjp_le : νp.rnDeriv (volume : Measure X) ≤ᵐ[volume]
      (fun z => ENNReal.ofReal (M * h z)) := by
    refine trkH3_flux_ae_le_of_withDensity_le (Measure.measurable_rnDeriv _ _)
      (ENNReal.measurable_ofReal.comp ((measurable_const.mul hh_meas))) hMfin ?_
    rw [Measure.withDensity_rnDeriv_eq νp (volume : Measure X) hacp]
    exact hle_p
  have hjn_le : νn.rnDeriv (volume : Measure X) ≤ᵐ[volume]
      (fun z => ENNReal.ofReal (M * h z)) := by
    refine trkH3_flux_ae_le_of_withDensity_le (Measure.measurable_rnDeriv _ _)
      (ENNReal.measurable_ofReal.comp ((measurable_const.mul hh_meas))) hMfin ?_
    rw [Measure.withDensity_rnDeriv_eq νn (volume : Measure X) hacn]
    exact hle_n
  have hh_integrable : Integrable h (volume : Measure X) :=
    ⟨hh_meas.aestronglyMeasurable,
      (MeasureTheory.hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hh_nn)).2
        (lt_top_iff_ne_top.mpr hh_fin)⟩
  let j : X → ℝ := fun z =>
    (νp.rnDeriv (volume : Measure X) z).toReal -
      (νn.rnDeriv (volume : Measure X) z).toReal
  have hj_meas : Measurable j := by
    unfold j
    exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal)
  have hj_bound : ∀ᵐ z ∂(volume : Measure X), |j z| ≤ M * h z := by
    filter_upwards [hjp_le, hjn_le, Measure.rnDeriv_lt_top νp (volume : Measure X),
      Measure.rnDeriv_lt_top νn (volume : Measure X)] with z hzp hzn htp htn
    have hnn : 0 ≤ M * h z := mul_nonneg hM (hh_nn z)
    have hzp' : (νp.rnDeriv (volume : Measure X) z).toReal ≤ M * h z := by
      calc (νp.rnDeriv (volume : Measure X) z).toReal
          ≤ (ENNReal.ofReal (M * h z)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hzp
        _ = M * h z := ENNReal.toReal_ofReal hnn
    have hzn' : (νn.rnDeriv (volume : Measure X) z).toReal ≤ M * h z := by
      calc (νn.rnDeriv (volume : Measure X) z).toReal
          ≤ (ENNReal.ofReal (M * h z)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hzn
        _ = M * h z := ENNReal.toReal_ofReal hnn
    have hp0 : 0 ≤ (νp.rnDeriv (volume : Measure X) z).toReal := ENNReal.toReal_nonneg
    have hn0 : 0 ≤ (νn.rnDeriv (volume : Measure X) z).toReal := ENNReal.toReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  refine ⟨j, hj_meas, hj_bound, ?_⟩
  intro g hg_meas hg_bd
  obtain ⟨Cg, hCg0, hgbd⟩ := hg_bd
  have hfp_int : Integrable fp μ := by
    refine Integrable.mono' (integrable_const M) hfp_meas.aestronglyMeasurable ?_
    filter_upwards [hfp_bd] with ω hω
    rw [Real.norm_of_nonneg (hfp_nn ω)]
    exact hω
  have hfn_int : Integrable fn μ := by
    refine Integrable.mono' (integrable_const M) hfn_meas.aestronglyMeasurable ?_
    filter_upwards [hfn_bd] with ω hω
    rw [Real.norm_of_nonneg (hfn_nn ω)]
    exact hω
  have hgf_meas : Measurable (fun ω => g (φ ω)) := hg_meas.comp hφ
  have hfg_int : Integrable (fun ω => fp ω * g (φ ω)) μ := by
    refine Integrable.mono' (integrable_const (M * Cg))
      (hfp_meas.mul hgf_meas).aestronglyMeasurable ?_
    filter_upwards [hfp_bd] with ω hω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfp_nn ω)]
    exact mul_le_mul hω (hgbd (φ ω)) (abs_nonneg _) hM
  have hng_int : Integrable (fun ω => fn ω * g (φ ω)) μ := by
    refine Integrable.mono' (integrable_const (M * Cg))
      (hfn_meas.mul hgf_meas).aestronglyMeasurable ?_
    filter_upwards [hfn_bd] with ω hω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfn_nn ω)]
    exact mul_le_mul hω (hgbd (φ ω)) (abs_nonneg _) hM
  have hMh_int : Integrable (fun z => M * h z) (volume : Measure X) :=
    hh_integrable.const_mul M
  have hjp_g_int : Integrable (fun z => (νp.rnDeriv (volume : Measure X) z).toReal * g z)
      (volume : Measure X) := by
    refine Integrable.mono' (hMh_int.mul_const Cg) ?_ ?_
    · exact (((Measure.measurable_rnDeriv _ _).ennreal_toReal).mul hg_meas).aestronglyMeasurable
    · filter_upwards [hjp_le, Measure.rnDeriv_lt_top νp (volume : Measure X)] with z hzp htp
      have hzp' : (νp.rnDeriv (volume : Measure X) z).toReal ≤ M * h z := by
        calc (νp.rnDeriv (volume : Measure X) z).toReal
            ≤ (ENNReal.ofReal (M * h z)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hzp
          _ = M * h z := ENNReal.toReal_ofReal (mul_nonneg hM (hh_nn z))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul hzp' (hgbd z) (abs_nonneg _) (mul_nonneg hM (hh_nn z))
  have hjn_g_int : Integrable (fun z => (νn.rnDeriv (volume : Measure X) z).toReal * g z)
      (volume : Measure X) := by
    refine Integrable.mono' (hMh_int.mul_const Cg) ?_ ?_
    · exact (((Measure.measurable_rnDeriv _ _).ennreal_toReal).mul hg_meas).aestronglyMeasurable
    · filter_upwards [hjn_le, Measure.rnDeriv_lt_top νn (volume : Measure X)] with z hzn htn
      have hzn' : (νn.rnDeriv (volume : Measure X) z).toReal ≤ M * h z := by
        calc (νn.rnDeriv (volume : Measure X) z).toReal
            ≤ (ENNReal.ofReal (M * h z)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hzn
          _ = M * h z := ENNReal.toReal_ofReal (mul_nonneg hM (hh_nn z))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul hzn' (hgbd z) (abs_nonneg _) (mul_nonneg hM (hh_nn z))
  have hpair_p : ∫ z, (νp.rnDeriv (volume : Measure X) z).toReal * g z ∂(volume : Measure X)
      = ∫ ω, fp ω * g (φ ω) ∂μ := by
    rw [integral_toReal_rnDeriv_mul hacp]
    have h1 : ∫ z, g z ∂νp = ∫ ω, g (φ ω)
        ∂(μ.withDensity (fun ω => ENNReal.ofReal (fp ω))) := by
      exact integral_map hφ.aemeasurable hg_meas.aestronglyMeasurable
    rw [h1]
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun ω => ENNReal.ofReal (fp ω))
      (ENNReal.measurable_ofReal.comp hfp_meas)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun ω => g (φ ω))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    change (ENNReal.ofReal (fp ω)).toReal * g (φ ω) = fp ω * g (φ ω)
    rw [ENNReal.toReal_ofReal (hfp_nn ω)]
  have hpair_n : ∫ z, (νn.rnDeriv (volume : Measure X) z).toReal * g z ∂(volume : Measure X)
      = ∫ ω, fn ω * g (φ ω) ∂μ := by
    rw [integral_toReal_rnDeriv_mul hacn]
    have h1 : ∫ z, g z ∂νn = ∫ ω, g (φ ω)
        ∂(μ.withDensity (fun ω => ENNReal.ofReal (fn ω))) := by
      exact integral_map hφ.aemeasurable hg_meas.aestronglyMeasurable
    rw [h1]
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun ω => ENNReal.ofReal (fn ω))
      (ENNReal.measurable_ofReal.comp hfn_meas)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun ω => g (φ ω))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    change (ENNReal.ofReal (fn ω)).toReal * g (φ ω) = fn ω * g (φ ω)
    rw [ENNReal.toReal_ofReal (hfn_nn ω)]
  have hdiff_f : ∀ ω, fp ω - fn ω = f ω := by
    intro ω
    change max (f ω) 0 - max (-(f ω)) 0 = f ω
    rcases le_total 0 (f ω) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hfg_eq : (fun ω => f ω * g (φ ω)) =
      fun ω => fp ω * g (φ ω) - fn ω * g (φ ω) := by
    funext ω
    have h := hdiff_f ω
    calc f ω * g (φ ω) = (fp ω - fn ω) * g (φ ω) := by rw [h]
      _ = fp ω * g (φ ω) - fn ω * g (φ ω) := by ring
  have hfg_int' : Integrable (fun ω => f ω * g (φ ω)) μ := by
    rw [hfg_eq]
    exact hfg_int.sub hng_int
  calc ∫ z, j z * g z ∂(volume : Measure X)
      = ∫ z, ((νp.rnDeriv (volume : Measure X) z).toReal * g z -
          (νn.rnDeriv (volume : Measure X) z).toReal * g z) ∂(volume : Measure X) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only [j]; ring
    _ = (∫ z, (νp.rnDeriv (volume : Measure X) z).toReal * g z ∂(volume : Measure X)) -
          ∫ z, (νn.rnDeriv (volume : Measure X) z).toReal * g z ∂(volume : Measure X) :=
        integral_sub hjp_g_int hjn_g_int
    _ = (∫ ω, fp ω * g (φ ω) ∂μ) - ∫ ω, fn ω * g (φ ω) ∂μ := by
        rw [hpair_p, hpair_n]
    _ = ∫ ω, (fp ω * g (φ ω) - fn ω * g (φ ω)) ∂μ := by
        rw [integral_sub hfg_int hng_int]
    _ = ∫ ω, f ω * g (φ ω) ∂μ := by
        rw [← hfg_eq]

/-- A finite pushforward density is integrable and has finite lower Lebesgue
integral. -/
lemma trkH3_flux_density_integrable_and_fin
    {Ω X : Type*} [MeasurableSpace Ω] [MeasureSpace X]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : Ω → X} (hφ : Measurable φ)
    {h : X → ℝ} (hh_nn : ∀ z, 0 ≤ h z) (hh_meas : Measurable h)
    (hdens : μ.map φ = (volume : Measure X).withDensity (fun z => ENNReal.ofReal (h z))) :
    (∫⁻ z, ENNReal.ofReal (h z) ∂(volume : Measure X)) ≠ ⊤ ∧
      Integrable h (volume : Measure X) := by
  have hfin : (∫⁻ z, ENNReal.ofReal (h z) ∂(volume : Measure X)) ≠ ⊤ := by
    have h := congrArg (fun η : Measure X => η Set.univ) hdens
    rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ] at h
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [← h]
    exact (measure_lt_top μ Set.univ).ne
  refine ⟨hfin, ?_⟩
  exact ⟨hh_meas.aestronglyMeasurable,
    (MeasureTheory.hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall hh_nn)).2 (lt_top_iff_ne_top.mpr hfin)⟩

end VPFPChaos.Tracking.M6
