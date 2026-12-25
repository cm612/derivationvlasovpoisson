module

public import RieszChaos.ProofsB.VarSup.Resample
public import RieszChaos.ProofsB.VarSup.Block

/-! # Conditional affinity bounds under a fixed product law -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Function
open scoped ENNReal

abbrev VarSupParameters (ell : ℕ → ℕ) := ∀ j, ParameterSpace (ell j)

noncomputable def varSupLaw (ell : ℕ → ℕ) (D : ℝ) : Measure (VarSupParameters ell) :=
  Measure.infinitePi fun j => uniformParameterMeasure (varSupAmplitude D j) (ell j)

def VarSupBox (ell : ℕ → ℕ) (D : ℝ) (p : VarSupParameters ell) : Prop :=
  ∀ j, p j ∈ parameterBox (varSupAmplitude D j) (ell j)

theorem varSup_law_prob (ell : ℕ → ℕ) (D : ℝ) : IsProbabilityMeasure (varSupLaw ell D) := by
  let _ (j : ℕ) : IsProbabilityMeasure (uniformParameterMeasure (varSupAmplitude D j) (ell j)) :=
    isProbabilityMeasure_uniformParameterMeasure (varSup_amplitude_pos D j)
  unfold varSupLaw
  infer_instance

theorem varSup_law_box (ell : ℕ → ℕ) (D : ℝ) :
    ∀ᵐ p ∂varSupLaw ell D, VarSupBox ell D p := by
  let _ (j : ℕ) : IsProbabilityMeasure (uniformParameterMeasure (varSupAmplitude D j) (ell j)) :=
    isProbabilityMeasure_uniformParameterMeasure (varSup_amplitude_pos D j)
  apply ae_all_iff.mpr
  intro j
  have hm : MeasurePreserving (fun p : VarSupParameters ell => p j)
      (varSupLaw ell D) (uniformParameterMeasure (varSupAmplitude D j) (ell j)) :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval _ _⟩
  exact hm.quasiMeasurePreserving.ae (ae_mem_parameterBox (varSup_amplitude_pos D j))

theorem varSup_law_bound (ell : ℕ → ℕ) (D : ℝ) (j : ℕ) (F : VarSupParameters ell → ℝ)
    (hF : Measurable F) (b : ℝ≥0∞)
    (h : ∀ p, VarSupBox ell D p →
      (∫⁻ η, ENNReal.ofReal (F (update p j η)) ∂uniformParameterMeasure (varSupAmplitude D j) (ell j)) ≤ b) :
    (∫⁻ p, ENNReal.ofReal (F p) ∂varSupLaw ell D) ≤ b := by
  let m (k : ℕ) := uniformParameterMeasure (varSupAmplitude D k) (ell k)
  let _ (k : ℕ) : IsProbabilityMeasure (m k) :=
    isProbabilityMeasure_uniformParameterMeasure (varSup_amplitude_pos D k)
  let μ := varSupLaw ell D
  let := varSup_law_prob ell D
  have hu := varSup_update m j
  let G (p : VarSupParameters ell × ParameterSpace (ell j)) := ENNReal.ofReal (F (update p.1 j p.2))
  have hm : Measurable G := hF.ennreal_ofReal.comp hu.measurable
  calc
    _ = ∫⁻ p, G p ∂μ.prod (m j) := by
      have he := lintegral_map (μ := (Measure.infinitePi m).prod (m j)) hF.ennreal_ofReal hu.measurable
      rw [hu.map_eq] at he
      exact he
    _ = ∫⁻ p, ∫⁻ η, G (p,η) ∂m j ∂μ := lintegral_prod _ hm.aemeasurable
    _ ≤ ∫⁻ _p, b ∂μ := lintegral_mono_ae ((varSup_law_box ell D).mono h)
    _ = b := by rw [lintegral_const,measure_univ,mul_one]

end RieszChaos.ProofsB
