module

public import RieszChaos.Proofs.BeKernel
public import RieszChaos.Proofs.SchurOperator

/-!
# Kernel integrability for the static error (static error, step C5/C6 helpers)

For the one-particle measure `μ_s = f_s dz` and the truncated Riesz kernels `K^s = bkKs`,
`K^b = bkKb`, this file records: the probability property of `μ_s`; the uniform row bound of the
full kernel `K`; real-valued forms of the uniform row bounds of `K^s` and `K^b`; the column bounds
from the oddness of `K`; and integrability on `μ_s ⊗ μ_s` from uniform row bounds.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace RieszChaos.Proofs

/-- The truncated kernel `K^s` is measurable. -/
theorem be_measurable_bkKs (α δ : ℝ) : Measurable (bkKs α δ) := by
  unfold bkKs
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (pr_rieszKernel_measurable α) measurable_const

/-- The truncated kernel `K^b` is measurable. -/
theorem be_measurable_bkKb (α δ : ℝ) : Measurable (bkKb α δ) := by
  unfold bkKb
  exact Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    (pr_rieszKernel_measurable α) measurable_const

/-- `K^s` is odd in the norm: `‖K^s(-u)‖ = ‖K^s(u)‖`. -/
theorem be_bkKs_norm_neg (α δ : ℝ) (u : Pos) : ‖bkKs α δ (-u)‖ = ‖bkKs α δ u‖ := by
  unfold bkKs
  by_cases hu : ‖u‖ ≤ δ
  · have hu' : ‖-u‖ ≤ δ := by rwa [norm_neg]
    rw [if_pos hu, if_pos hu', pr_norm_riesz_neg]
  · have hu' : ¬ ‖-u‖ ≤ δ := by rwa [norm_neg]
    rw [if_neg hu, if_neg hu']

/-- The norm of the truncated kernel is symmetric in its two arguments. -/
theorem be_bkKs_norm_comm (α δ : ℝ) (x y : Pos) :
    ‖bkKs α δ (x - y)‖ = ‖bkKs α δ (y - x)‖ := by
  rw [← be_bkKs_norm_neg α δ (y - x), neg_sub]

/-- `K^b` has the same norm symmetry. -/
theorem be_bkKb_norm_comm (α δ : ℝ) (x y : Pos) :
    ‖bkKb α δ (x - y)‖ = ‖bkKb α δ (y - x)‖ := by
  unfold bkKb
  have e := pr_norm_riesz_neg α (x - y)
  rw [neg_sub] at e
  by_cases hu : δ < ‖x - y‖
  · have hu' : δ < ‖y - x‖ := by rw [norm_sub_rev]; exact hu
    rw [if_pos hu, if_pos hu', e]
  · have hu' : ¬ δ < ‖y - x‖ := by rw [norm_sub_rev]; exact hu
    rw [if_neg hu, if_neg hu']

/-- Real form of a lower Lebesgue bound: if `∫⁻ ofReal G ≤ M` with `M < ∞` and `G ≥ 0`, then `G` is
integrable and `∫ G ≤ M.toReal`. -/
theorem be_integral_le_of_lintegral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {G : Y → ℝ}
    (hG0 : ∀ y, 0 ≤ G y) (hGm : AEStronglyMeasurable G μ) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∫⁻ y, ENNReal.ofReal (G y) ∂μ ≤ M) :
    Integrable G μ ∧ ∫ y, G y ∂μ ≤ M.toReal := by
  have hfin : HasFiniteIntegral G μ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hG0)).2
      (lt_of_le_of_lt h hM.lt_top)
  refine ⟨⟨hGm, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hG0) hGm]
  exact ENNReal.toReal_mono hM h

/-- A vector-valued function whose norm is integrable and which is measurable is integrable. -/
theorem be_integrable_of_norm {Y E : Type*} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup E]
    {F : Y → E} (hF : AEStronglyMeasurable F μ) (hI : Integrable (fun y => ‖F y‖) μ) :
    Integrable F μ :=
  hI.mono' hF (Filter.Eventually.of_forall fun y => le_rfl)

/-- The one-particle measure `f_s dz` is a probability measure on `s ∈ [0, T+1]`. -/
theorem be_prob_vlasov {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) : IsProbabilityMeasure (vlasovMeasure f s) := by
  constructor
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (f s) (volume : Measure Phase) := h.classical.integrable s hs
  have hnn : 0 ≤ᵐ[volume] f s := by
    filter_upwards with z
    exact le_of_lt (h.positive s hs z)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, pr_mass_one h.toC2 s hs]
  simp

/-- Uniform row bound of the full Riesz kernel against `f_s dz`, in `ℝ≥0∞`. -/
theorem be_full_row {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    (hα : IsRieszExponent α) :
    ∃ CK : ℝ≥0∞, CK ≠ ⊤ ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(vlasovMeasure f s) ≤ CK := by
  obtain ⟨c, hc, hw⟩ := bk_weight h
  refine ⟨c * ((∫⁻ y, ENNReal.ofReal (pr_q α y)) + ∫⁻ y, ENNReal.ofReal (bkA y)), ?_, ?_⟩
  · refine ENNReal.mul_ne_top hc.ne (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    · exact (pr_q_integrable hα).lintegral_lt_top.ne
    · exact bkA_integral_lt_top.ne
  · intro s hs x
    have hm : Measurable (fun u : Pos => ENNReal.ofReal ‖rieszKernel α u‖) :=
      (pr_rieszKernel_measurable α).norm.ennreal_ofReal
    refine (hw s hs _ hm x).trans ?_
    gcongr
    have := pr_row_yintegral hα zero_le_one x
    simpa [bkA] using this

/-- Real form of the short-range row bound: `∫ |K^s(x - w)| dμ_s(w) ≤ A δ` uniformly. -/
theorem be_Ks_row_real {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun w : Phase => ‖bkKs α δ (x - w.1)‖) (vlasovMeasure f s) ∧
      ∫ w, ‖bkKs α δ (x - w.1)‖ ∂(vlasovMeasure f s) ≤ A * δ := by
  obtain ⟨K, hK, hw⟩ := bk_Ks_row h hα hα2
  refine ⟨K.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro δ hδ hδ1 s hs x
  have hM : K * ENNReal.ofReal δ ≠ ⊤ := ENNReal.mul_ne_top hK.ne ENNReal.ofReal_ne_top
  have hgm : AEStronglyMeasurable (fun w : Phase => ‖bkKs α δ (x - w.1)‖)
      (vlasovMeasure f s) :=
    (((be_measurable_bkKs α δ).comp (measurable_const.sub measurable_fst)).norm).aestronglyMeasurable
  have e : (K * ENNReal.ofReal δ).toReal = K.toReal * δ := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]
  obtain ⟨h1, h2⟩ := be_integral_le_of_lintegral (fun w => norm_nonneg _) hgm hM
    (hw δ hδ hδ1 s hs x)
  exact ⟨h1, by rw [e] at h2; exact h2⟩

/-- Real form of the long-range row bound: `∫ |K^b(x - w)|² dμ_s(w) ≤ B / δ` uniformly. -/
theorem be_Kb_row_real {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun w : Phase => ‖bkKb α δ (x - w.1)‖ ^ 2) (vlasovMeasure f s) ∧
      ∫ w, ‖bkKb α δ (x - w.1)‖ ^ 2 ∂(vlasovMeasure f s) ≤ B * δ⁻¹ := by
  obtain ⟨K, hK, hw⟩ := bk_Kb_row h hα hα2
  refine ⟨K.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro δ hδ hδ1 s hs x
  have hM : K * ENNReal.ofReal δ⁻¹ ≠ ⊤ := ENNReal.mul_ne_top hK.ne ENNReal.ofReal_ne_top
  have hgm : AEStronglyMeasurable (fun w : Phase => ‖bkKb α δ (x - w.1)‖ ^ 2)
      (vlasovMeasure f s) :=
    ((((be_measurable_bkKb α δ).comp (measurable_const.sub measurable_fst)).norm).pow_const 2
      ).aestronglyMeasurable
  have e : (K * ENNReal.ofReal δ⁻¹).toReal = K.toReal * δ⁻¹ := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hδ.le)]
  obtain ⟨h1, h2⟩ := be_integral_le_of_lintegral (fun w => sq_nonneg _) hgm hM
    (hw δ hδ hδ1 s hs x)
  exact ⟨h1, by rw [e] at h2; exact h2⟩

/-- Integrability on `μ ⊗ μ` of a jointly measurable function with a uniform row bound
`∫⁻ ‖G(x,·)‖ dμ ≤ M` (Tonelli). -/
theorem be_integrable_prod_of_row {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure Phase}
    [IsProbabilityMeasure μ] {G : Phase → Phase → E}
    (hGm : Measurable (fun p : Phase × Phase => G p.1 p.2)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ x : Phase, ∫⁻ y, ENNReal.ofReal ‖G x y‖ ∂μ ≤ M) :
    Integrable (fun p : Phase × Phase => G p.1 p.2) (μ.prod μ) := by
  refine ⟨hGm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_prod _
    ((hGm.norm.ennreal_ofReal).aemeasurable)]
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal ‖G x y‖ ∂μ ∂μ ≤ ∫⁻ _x, M ∂μ := lintegral_mono h
    _ = M := by simp
    _ < ⊤ := hM.lt_top

/-- Integrability on `μ ⊗ μ` of `K^s(x - y)` for the uniform short-range row bound. -/
theorem be_Ks_prod {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    Integrable (fun p : Phase × Phase => bkKs α δ (p.1.1 - p.2.1))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
  haveI := be_prob_vlasov h hs
  obtain ⟨K, hK, hw⟩ := bk_Ks_row h hα hα2
  refine be_integrable_prod_of_row (G := fun x y => bkKs α δ (x.1 - y.1)) ?_
    (M := K * ENNReal.ofReal δ) (ENNReal.mul_ne_top hK.ne ENNReal.ofReal_ne_top) ?_
  · exact (be_measurable_bkKs α δ).comp ((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd))
  · intro x
    exact hw δ hδ hδ1 s hs x.1

end RieszChaos.Proofs
