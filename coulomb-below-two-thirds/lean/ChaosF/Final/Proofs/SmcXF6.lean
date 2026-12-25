module

public import ChaosF.Setting.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import ChaosF.Final.Proofs.SmcXDefs
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Part F, flux correction (F6, core entropy step): excess mass of a density above twice a reference density.

`smx_core`: if `μ` is a finite measure on `Pos` with `H(μ | r·dx) = klDiv μ (volume.withDensity r) ≤ c`, then
`∫_{2 r < ρ} ρ dx ≤ 6 c`, where `ρ = dμ/dx`. This is the pointwise inequality `u ≤ 6 (u log u - u + 1)` for `u ≥ 2`,
integrated against the reference measure. -/

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal

/-- `u ≤ 6 klFun u` for `u ≥ 2` (`klFun u = u log u - u + 1`). -/
lemma smx_klFun_ge {u : ℝ} (hu : 2 ≤ u) : u ≤ 6 * klFun u := by
  have hu0 : 0 < u := by linarith
  have hlog : Real.log 2 + 1 - 2 / u ≤ Real.log u := by
    have h := Real.one_sub_inv_le_log_of_pos (x := u / 2) (by positivity)
    rw [Real.log_div hu0.ne' (by norm_num)] at h
    have e : (u / 2)⁻¹ = 2 / u := by field_simp
    rw [e] at h
    linarith
  have hlog' : u * (Real.log 2 + 1 - 2 / u) ≤ u * Real.log u := mul_le_mul_of_nonneg_left hlog hu0.le
  have e2 : u * (Real.log 2 + 1 - 2 / u) = u * Real.log 2 + u - 2 := by field_simp
  have hl2 := Real.log_two_gt_d9
  have hk : klFun u = u * Real.log u - u + 1 := by unfold klFun; ring
  rw [hk]
  nlinarith

/-- Core entropy estimate: the excess of `μ` over `2 r` has mass at most `6 H(μ | r dx)`. -/
theorem smx_core (μ : Measure Pos) [IsFiniteMeasure μ] (r : Pos → ℝ≥0∞) (hr : Measurable r) (c : ℝ≥0∞)
    [IsFiniteMeasure (volume.withDensity r)] (hK : klDiv μ (volume.withDensity r) ≤ c) :
    ∫⁻ x in {x : Pos | 2 * r x < μ.rnDeriv volume x}, μ.rnDeriv volume x ≤ 6 * c := by
  by_cases hc : c = ⊤
  · rw [hc, ENNReal.mul_top (by norm_num)]; exact le_top
  set ν := volume.withDensity r with hν_def
  have hfin : klDiv μ ν ≠ ⊤ := ne_top_of_le_ne_top hc hK
  obtain ⟨hac, -⟩ := klDiv_ne_top_iff.1 hfin
  have hKeq : klDiv μ ν = ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν :=
    klDiv_eq_lintegral_klFun_of_ac hac
  -- density of `ν` with respect to Lebesgue measure is `r`
  have hνrn : ν.rnDeriv volume =ᵐ[volume] r := Measure.rnDeriv_withDensity volume hr
  -- `dμ/dx = dμ/dν * r` almost everywhere
  have hmul : μ.rnDeriv ν * ν.rnDeriv volume =ᵐ[volume] μ.rnDeriv volume :=
    Measure.rnDeriv_mul_rnDeriv hac
  have hprod : ∀ᵐ x ∂(volume : Measure Pos), μ.rnDeriv volume x = μ.rnDeriv ν x * r x := by
    filter_upwards [hmul, hνrn] with x h1 h2
    simp only [Pi.mul_apply] at h1
    rw [← h1, h2]
  have hfin : ∀ᵐ x ∂(volume : Measure Pos), μ.rnDeriv volume x ≠ ⊤ := Measure.rnDeriv_ne_top μ volume
  -- pointwise bound on the excess set
  have hpt : ∀ᵐ x ∂(volume : Measure Pos),
      x ∈ {x : Pos | 2 * r x < μ.rnDeriv volume x} →
        μ.rnDeriv volume x ≤ 6 * (ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) * r x) := by
    filter_upwards [hprod, hfin] with x hx1 hx2 hxmem
    change 2 * r x < μ.rnDeriv volume x at hxmem
    rw [hx1] at hxmem ⊢
    rw [hx1] at hx2
    have hr0 : r x ≠ 0 := by intro h0; simp [h0] at hxmem
    have hqtop : μ.rnDeriv ν x ≠ ⊤ := by
      intro hq; rw [hq, ENNReal.top_mul hr0] at hx2; exact hx2 rfl
    have h2 : (2 : ℝ≥0∞) < μ.rnDeriv ν x := by
      by_contra hle
      rw [not_lt] at hle
      have : μ.rnDeriv ν x * r x ≤ 2 * r x := by gcongr
      exact absurd hxmem (not_lt.2 this)
    set q := μ.rnDeriv ν x with hq
    have hqreal : q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hqtop).symm
    have hu : (2 : ℝ) ≤ q.toReal := by
      have h := ENNReal.toReal_mono hqtop h2.le
      simpa using h
    have hkl := smx_klFun_ge hu
    have hq6 : q ≤ 6 * ENNReal.ofReal (klFun q.toReal) := by
      calc q = ENNReal.ofReal q.toReal := hqreal
        _ ≤ ENNReal.ofReal (6 * klFun q.toReal) := ENNReal.ofReal_le_ofReal hkl
        _ = 6 * ENNReal.ofReal (klFun q.toReal) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; simp
    calc q * r x ≤ (6 * ENNReal.ofReal (klFun q.toReal)) * r x := by gcongr
      _ = 6 * (ENNReal.ofReal (klFun q.toReal) * r x) := by ring
  -- integrate
  have hS : MeasurableSet {x : Pos | 2 * r x < μ.rnDeriv volume x} :=
    measurableSet_lt (measurable_const.mul hr) (Measure.measurable_rnDeriv μ volume)
  have hmeas : Measurable (fun x => ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal)) :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp (Measure.measurable_rnDeriv μ ν).ennreal_toReal)
  have hlw : ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν =
      ∫⁻ x, (r * fun x => ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal)) x ∂volume :=
    lintegral_withDensity_eq_lintegral_mul volume hr hmeas
  calc ∫⁻ x in {x : Pos | 2 * r x < μ.rnDeriv volume x}, μ.rnDeriv volume x
      ≤ ∫⁻ x in {x : Pos | 2 * r x < μ.rnDeriv volume x},
          6 * (ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) * r x) := setLIntegral_mono_ae' hS hpt
    _ ≤ ∫⁻ x, 6 * (ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) * r x) := setLIntegral_le_lintegral _ _
    _ = 6 * ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν := by
        rw [lintegral_const_mul' _ _ (by norm_num), hlw]
        congr 1
        exact lintegral_congr fun x => by simp [mul_comm]
    _ ≤ 6 * c := by rw [← hKeq]; gcongr


/-- Pushing a density on `Phase = Pos × Pos` forward along the first coordinate (Fubini). -/
lemma smx_fst_withDensity (g : Pos × Pos → ℝ≥0∞) (hg : Measurable g) :
    (volume.withDensity g).map Prod.fst = volume.withDensity (fun x : Pos => ∫⁻ v, g (x, v)) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_fst hs), Measure.volume_eq_prod,
    lintegral_prod _ (hg.indicator (measurable_fst hs)).aemeasurable]
  rw [← lintegral_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ s
  · simp [hx, Set.indicator]
  · simp [hx, Set.indicator]


/-- F6 (first half), from the entropy bound `klDiv (g_N(t)) (f_t dz) <= c` of the one-particle marginal:
`int_{2 rho_t < rho_N} rho_N <= 6 c`, with `rho_t(x) = int f_t(x,v) dv`. -/
theorem smx_F6_excess (K : Pos → Pos) (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f)
    (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : t ∈ Icc 0 T) (c : ℝ≥0∞)
    [IsFiniteMeasure (General.firstMarginal (N := N) K f t (by omega))]
    (hMarg : klDiv (General.firstMarginal (N := N) K f t (by omega))
      (volume.withDensity (fun z => ENNReal.ofReal (f t z))) ≤ c) :
    ∫⁻ x in {x : Pos | 2 * smx_rhot f t x < smx_rhoN K f N hN t x}, smx_rhoN K f N hN t x ≤ 6 * c := by
  have hN0 : 0 < N := by omega
  have htp : t ∈ paddedWindow T pad := by
    obtain ⟨h0, h1⟩ := ht
    have hT := hf.T_pos
    have hp := hf.pad_pos
    unfold paddedWindow
    constructor <;> linarith
  have hcont : Continuous (fun z : Phase => f t z) := by
    have hc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
      hf.smooth.continuousOn
    have hmap : MapsTo (fun z : Phase => (t, z)) univ (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
      fun z _ => ⟨htp, mem_univ _⟩
    exact continuousOn_univ.1 (hc.comp (continuousOn_const.prodMk continuousOn_id) hmap)
  have hint : Integrable (f t) (volume : Measure Phase) := (hf.probability t htp).1
  have hFm : Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
    ENNReal.measurable_ofReal.comp hcont.measurable
  have hint2 : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hint
  have hintx : Integrable (fun x : Pos => ∫ v, f t (x, v)) (volume : Measure Pos) :=
    Integrable.integral_prod_left hint2
  have hrfin : IsFiniteMeasure (volume.withDensity (fun x : Pos => ENNReal.ofReal (∫ v, f t (x, v)))) :=
    isFiniteMeasure_withDensity_ofReal hintx.hasFiniteIntegral
  have hr_meas : Measurable (fun x : Pos => ENNReal.ofReal (∫ v, f t (x, v))) :=
    ENNReal.measurable_ofReal.comp
      (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))
        hcont.measurable.stronglyMeasurable).measurable
  have hae : (fun x : Pos => ∫⁻ v, ENNReal.ofReal (f t (x, v))) =ᵐ[volume]
      (fun x : Pos => ENNReal.ofReal (∫ v, f t (x, v))) := by
    filter_upwards [Integrable.prod_right_ae hint2] with x hx
    exact (ofReal_integral_eq_lintegral_ofReal hx
      (ae_of_all _ (fun v => (hf.positive t htp (x, v)).le))).symm
  have : IsFiniteMeasure (volume.withDensity (fun z => ENNReal.ofReal (f t z))) :=
    isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  have hA := InformationTheory.klDiv_map_le (General.firstMarginal (N := N) K f t hN0)
    (volume.withDensity (fun z => ENNReal.ofReal (f t z))) measurable_fst
  rw [smx_fst_withDensity _ hFm, withDensity_congr_ae hae] at hA
  have hKL : klDiv ((General.firstMarginal (N := N) K f t hN0).map Prod.fst)
      (volume.withDensity (fun x : Pos => ENNReal.ofReal (∫ v, f t (x, v)))) ≤ c := hA.trans hMarg
  exact smx_core _ _ hr_meas c hKL

end ChaosF.Proofs.SmcX
