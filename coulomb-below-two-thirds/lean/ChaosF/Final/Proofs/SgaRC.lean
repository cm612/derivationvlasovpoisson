module

public import ChaosF.Final.Proofs.SgaRB
public import ChaosF.Final.Proofs.WeaC3

/-! # Job A-R: initial-law moments for `sga_R2` (prefix `sga_`)

The one-particle law `mu0 = volume.withDensity (ofReal ∘ f 0)` is a probability measure, and for a coordinate
average `N^{-1} sum_i g(Z i)` under `productLaw f 0 N = Measure.pi (fun _ => mu0)` the integral equals
`int g f_0`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set
open scoped ENNReal

theorem sga_mu0_prob {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hT : 0 < T)
    (hpad : 0 < pad) : IsProbabilityMeasure (volume.withDensity (fun z => ENNReal.ofReal (f 0 z))) := by
  have hw0 : (0 : ℝ) ∈ paddedWindow T pad := sga_win_mem hT hpad 0 ⟨le_rfl, hT.le⟩
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hf.probability 0 hw0).1
      (Filter.Eventually.of_forall fun z => (hf.positive 0 hw0 z).le), (hf.probability 0 hw0).2,
    ENNReal.ofReal_one]

theorem sga_mu0_int {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hT : 0 < T)
    (hpad : 0 < pad) (g : Phase → ℝ) (hg : Measurable g) (hgb : ∀ z : Phase, |g z| ≤ (1 + ‖z.2‖) ^ 2) :
    Integrable g (volume.withDensity (fun z => ENNReal.ofReal (f 0 z))) ∧
      ∫ z, g z ∂(volume.withDensity (fun z => ENNReal.ofReal (f 0 z))) = ∫ z, g z * f 0 z := by
  have hw0 : (0 : ℝ) ∈ paddedWindow T pad := sga_win_mem hT hpad 0 ⟨le_rfl, hT.le⟩
  have hcont : Continuous (f 0) := wc3_cont_f hf hw0
  have hfm : Measurable (fun z : Phase => ENNReal.ofReal (f 0 z)) :=
    (ENNReal.measurable_ofReal.comp hcont.measurable)
  have hlt : ∀ᵐ z ∂(volume : Measure Phase), ENNReal.ofReal (f 0 z) < ∞ :=
    Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  have hpos : ∀ z : Phase, (ENNReal.ofReal (f 0 z)).toReal = f 0 z := fun z =>
    ENNReal.toReal_ofReal (hf.positive 0 hw0 z).le
  have hiff := integrable_withDensity_iff_integrable_smul₀' hfm.aemeasurable hlt (g := g)
  have hI := (sga_mom hf hw0 g hg hgb).1
  refine ⟨hiff.2 ?_, ?_⟩
  · simp_rw [hpos, smul_eq_mul]
    exact hI.congr (ae_of_all _ fun z => mul_comm _ _)
  · rw [integral_withDensity_eq_integral_toReal_smul₀ hfm.aemeasurable hlt g]
    simp_rw [hpos, smul_eq_mul, mul_comm]

theorem sga_pi_avg {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hT : 0 < T)
    (hpad : 0 < pad) {N : ℕ} (hN : 1 ≤ N) (g : Phase → ℝ) (hg : Measurable g)
    (hgb : ∀ z : Phase, |g z| ≤ (1 + ‖z.2‖) ^ 2) :
    Integrable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i, g (Z i)) (productLaw f 0 N) ∧
      ∫ Z : Config N, (N : ℝ)⁻¹ * ∑ i, g (Z i) ∂(productLaw f 0 N) = ∫ z, g z * f 0 z := by
  haveI := sga_mu0_prob hf hT hpad
  obtain ⟨hgi, hgint⟩ := sga_mu0_int hf hT hpad g hg hgb
  set μ0 := volume.withDensity (fun z => ENNReal.ofReal (f 0 z)) with hμ0
  have hpi : productLaw f 0 N = Measure.pi (fun _ : Fin N => μ0) := rfl
  have hmp : ∀ i : Fin N, MeasurePreserving (fun Z : Config N => Z i) (productLaw f 0 N) μ0 := fun i => by
    rw [hpi]
    exact measurePreserving_eval (fun _ : Fin N => μ0) i
  have hcoord : ∀ i : Fin N, ∫ Z : Config N, g (Z i) ∂(productLaw f 0 N) = ∫ z, g z ∂μ0 := by
    intro i
    have h := integral_map (μ := productLaw f 0 N) (hmp i).measurable.aemeasurable hg.aestronglyMeasurable
    rw [(hmp i).map_eq] at h
    exact h.symm
  have hcoordI : ∀ i : Fin N, Integrable (fun Z : Config N => g (Z i)) (productLaw f 0 N) :=
    fun i => (hmp i).integrable_comp_of_integrable hgi
  refine ⟨(MeasureTheory.integrable_finsetSum _ fun i _ => hcoordI i).const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ => hcoordI i]
  simp_rw [hcoord]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hgint]
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [← hgint]
  field_simp

/-- `(N^{-1} sum a_i)^2 <= N^{-1} sum a_i^2`. -/
theorem sga_avg_sq_le {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ) :
    ((N : ℝ)⁻¹ * ∑ i, a i) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i, a i ^ 2 := by
  have hN0 : (0 : ℝ) < N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h2 : (∑ i, a i) ^ 2 ≤ (N : ℝ) * ∑ i, a i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := a)
    simpa using this
  calc ((N : ℝ)⁻¹ * ∑ i, a i) ^ 2 = (N : ℝ)⁻¹ ^ 2 * (∑ i, a i) ^ 2 := by ring
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ i, a i ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (N : ℝ)⁻¹ * ∑ i, a i ^ 2 := by field_simp

end ChaosF
