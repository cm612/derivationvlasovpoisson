module

public import RieszChaos.ProofsB.Lead.CrfF

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace RealInnerProductSpace
namespace RieszChaos.ProofsB

lemma crf_crsGood_meas (ρ : ℝ) : MeasurableSet (crsGood ρ) := by
  have h1 : Measurable (fun p : CrsVar => ‖p.2.2‖) := measurable_snd.snd.norm
  have h2 : Measurable (fun p : CrsVar => ‖p.2.2 + (p.1.2 - p.2.1)‖) :=
    (measurable_snd.snd.add ((measurable_fst.snd).sub (measurable_snd.fst))).norm
  exact (measurableSet_lt measurable_const h1).inter
    ((measurableSet_lt h1 measurable_const).inter (measurableSet_lt measurable_const h2))

lemma crf_integrable {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f)
    {B : ℝ} (hB0 : 0 ≤ B) (hBb : ∀ r ∈ softTimeInterval T0, ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    {r : ℝ} (hr : r ∈ softTimeInterval T0) (hfin : ∫⁻ p, crfG p ∂(crfP f r) ≠ ∞) :
    Integrable (crsFree f r) := by
  have hm := crf_meas_free hb hr
  refine (integrable_norm_iff hm.aestronglyMeasurable).1 ⟨hm.norm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => norm_nonneg _)]
  have h := crf_lint_abs hb hB0 hBb hr MeasurableSet.univ
  rw [Measure.restrict_univ, Measure.restrict_univ] at h
  exact lt_of_le_of_lt h (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hfin))

lemma crf_abs_real {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f)
    {B : ℝ} (hB0 : 0 ≤ B) (hBb : ∀ r ∈ softTimeInterval T0, ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    {r : ℝ} (hr : r ∈ softTimeInterval T0) {S : Set CrsVar} (hS : MeasurableSet S)
    (hfin : ∫⁻ p in S, crfG p ∂(crfP f r) ≠ ∞) :
    ∫ p in S, ‖crsFree f r p‖ ≤ 4 * B ^ 2 * (∫⁻ p in S, crfG p ∂(crfP f r)).toReal := by
  have hm := crf_meas_free hb hr
  have hnn : 0 ≤ᵐ[volume.restrict S] (fun p => ‖crsFree f r p‖) := ae_of_all _ fun p => norm_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.norm.aestronglyMeasurable]
  have hY := crf_lint_abs hb hB0 hBb hr hS
  calc (∫⁻ p in S, ENNReal.ofReal ‖crsFree f r p‖).toReal
      ≤ (ENNReal.ofReal (4 * B ^ 2) * ∫⁻ p in S, crfG p ∂(crfP f r)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hY
    _ = 4 * B ^ 2 * (∫⁻ p in S, crfG p ∂(crfP f r)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

lemma crf_tail_real {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f)
    {B : ℝ} (hB0 : 0 ≤ B) (hBb : ∀ r ∈ softTimeInterval T0, ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    {r K : ℝ} (hr : r ∈ softTimeInterval T0) (hK0 : 0 ≤ K)
    (hPr : ∀ a b : ℝ, 0 < a → 0 < b → crfP f r {ω : CrsVar | ‖ω.2.2‖ ≤ a ∧
      ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ ≤ b} ≤ ENNReal.ofReal (K * min (min (a ^ 3) (b ^ 3))
        (a ^ 3 * b ^ 3 / 1 ^ 3)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ p in (crsGood ρ)ᶜ, ‖crsFree f r p‖ ≤ 4 * B ^ 2 * (33 * K * ρ) := by
  have hS : MeasurableSet (crsGood ρ)ᶜ := (crf_crsGood_meas ρ).compl
  have ht := crf_tail_bound (T0 := T0) hK0 hPr hρ
  have hfin : ∫⁻ p in (crsGood ρ)ᶜ, crfG p ∂(crfP f r) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  refine (crf_abs_real hb hB0 hBb hr hS hfin).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

lemma crf_total_real {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f)
    {B : ℝ} (hB0 : 0 ≤ B) (hBb : ∀ r ∈ softTimeInterval T0, ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    {r K : ℝ} (hr : r ∈ softTimeInterval T0) (hK0 : 0 ≤ K)
    (hPr : ∀ a b : ℝ, 0 < a → 0 < b → crfP f r {ω : CrsVar | ‖ω.2.2‖ ≤ a ∧
      ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ ≤ b} ≤ ENNReal.ofReal (K * min (min (a ^ 3) (b ^ 3))
        (a ^ 3 * b ^ 3 / 1 ^ 3))) :
    ∫ p, ‖crsFree f r p‖ ≤ 4 * B ^ 2 * (15 * K) := by
  have ht := crf_total (T0 := T0) hK0 hPr
  have hfin : ∫⁻ p, crfG p ∂(crfP f r) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  have h := crf_abs_real hb hB0 hBb hr MeasurableSet.univ (by rwa [Measure.restrict_univ])
  rw [Measure.restrict_univ, Measure.restrict_univ] at h
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal (by positivity), div_one] at this
  exact this

end RieszChaos.ProofsB
