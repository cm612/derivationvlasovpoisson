module
public import RieszChaos.Proofs.PosteriorMomentTests
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set
open scoped ENNReal

/-- Transfer an exponential test from a Gaussian to a positive density with
a uniformly accurate local quadratic log density. -/
theorem local_test_transfer {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    (D : Set X) (hD : MeasurableSet D) (f q v : X → ℝ≥0∞)
    (hq : Measurable q) (hv : Measurable v)
    (w E δ A : ℝ≥0∞) (hE : E ≠ ⊤) (hδ : δ ≠ 0) (hδtop : δ ≠ ⊤)
    (hupper : ∀ x ∈ D, f x ≤ E*q x)
    (hlower : ∀ x ∈ D, q x ≤ E*f x)
    (hν : μ.withDensity q = w • ν)
    (hmass : δ ≤ ν D) (hmom : (∫⁻ x, v x ∂ν) ≤ A) :
    (∫⁻ x in D, f x*v x ∂μ) ≤
      E*E*δ⁻¹*A*(∫⁻ x in D, f x ∂μ) := by
  have h1 : w*δ ≤ E*(∫⁻ x in D, f x ∂μ) := by
    calc
      _ ≤ w*ν D := by gcongr
      _ = μ.withDensity q D := by rw [hν,Measure.smul_apply,smul_eq_mul]
      _ = ∫⁻ x in D, q x ∂μ := withDensity_apply _ hD
      _ ≤ ∫⁻ x in D, E*f x ∂μ := setLIntegral_mono' hD hlower
      _ = _ := lintegral_const_mul' _ _ hE
  have hw : w ≤ E*(∫⁻ x in D, f x ∂μ)*δ⁻¹ := by
    calc
      w = w*δ*δ⁻¹ := by rw [mul_assoc,ENNReal.mul_inv_cancel hδ hδtop,mul_one]
      _ ≤ _ := by gcongr
  calc
    _ ≤ ∫⁻ x in D, E*(q x*v x) ∂μ := by
      apply setLIntegral_mono' hD
      intro x hx
      rw [←mul_assoc]
      gcongr
      exact hupper x hx
    _ = E*(∫⁻ x in D, q x*v x ∂μ) := lintegral_const_mul' _ _ hE
    _ ≤ E*(∫⁻ x, q x*v x ∂μ) := by gcongr; exact Measure.restrict_le_self
    _ = E*(∫⁻ x, v x ∂(μ.withDensity q)) := by rw [lintegral_withDensity_eq_lintegral_mul _ hq hv]; rfl
    _ = E*(w*(∫⁻ x, v x ∂ν)) := by rw [hν,lintegral_smul_measure,smul_eq_mul]
    _ ≤ E*((E*(∫⁻ x in D, f x ∂μ)*δ⁻¹)*A) := by gcongr
    _ = _ := by ac_rfl

theorem exp_log_local_comparison {X : Type*} (D : Set X) (l Q : X → ℝ) (ε : ℝ)
    (h : ∀ x ∈ D, |l x-Q x|≤ε) :
    (∀ x ∈ D, ENNReal.ofReal (Real.exp (l x)) ≤ ENNReal.ofReal (Real.exp ε)*ENNReal.ofReal (Real.exp (Q x))) ∧
    (∀ x ∈ D, ENNReal.ofReal (Real.exp (Q x)) ≤ ENNReal.ofReal (Real.exp ε)*ENNReal.ofReal (Real.exp (l x))) := by
  constructor <;> intro x hx <;> rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add] <;>
    apply ENNReal.ofReal_le_ofReal <;> apply Real.exp_le_exp.mpr <;>
    have hh := abs_le.mp (h x hx) <;> linarith

/-- Cauchy–Schwarz with two opposite exponential tests, for nonnormalized
densities on any measure space. -/
theorem density_test_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ≥0∞) (φ : X → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hφ : Measurable φ) :
    (∫⁻ x, (f x)^((1:ℝ)/2)*(g x)^((1:ℝ)/2) ∂μ) ≤
      (∫⁻ x, f x*ENNReal.ofReal (Real.exp (φ x)) ∂μ)^((1:ℝ)/2)*
      (∫⁻ x, g x*ENNReal.ofReal (Real.exp (-φ x)) ∂μ)^((1:ℝ)/2) := by
  let F := fun x => (f x*ENNReal.ofReal (Real.exp (φ x)))^((1:ℝ)/2)
  let G := fun x => (g x*ENNReal.ofReal (Real.exp (-φ x)))^((1:ℝ)/2)
  have hF : Measurable F := (hf.mul (ENNReal.measurable_ofReal.comp hφ.exp)).pow_const _
  have hG : Measurable G := (hg.mul (ENNReal.measurable_ofReal.comp hφ.neg.exp)).pow_const _
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (Real.HolderConjugate.two_two) hF.aemeasurable hG.aemeasurable
  have hFG (x : X) : F x*G x = (f x)^((1:ℝ)/2)*(g x)^((1:ℝ)/2) := by
    dsimp [F,G]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0≤(1:ℝ)/2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0≤(1:ℝ)/2)]
    rw [show f x^((1:ℝ)/2)*ENNReal.ofReal (Real.exp (φ x))^((1:ℝ)/2)*
      (g x^((1:ℝ)/2)*ENNReal.ofReal (Real.exp (-φ x))^((1:ℝ)/2)) =
      f x^((1:ℝ)/2)*g x^((1:ℝ)/2)*
      (ENNReal.ofReal (Real.exp (φ x))^((1:ℝ)/2)*ENNReal.ofReal (Real.exp (-φ x))^((1:ℝ)/2)) by ac_rfl]
    have he : ENNReal.ofReal (Real.exp (φ x))^((1:ℝ)/2)*ENNReal.ofReal (Real.exp (-φ x))^((1:ℝ)/2)=1 := by
      rw [←ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0≤(1:ℝ)/2),
        ←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add,add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one,ENNReal.one_rpow]
    rw [he,mul_one]
  have hF2 (x : X) : F x ^ (2:ℝ) = f x*ENNReal.ofReal (Real.exp (φ x)) := by
    dsimp [F]; rw [←ENNReal.rpow_mul]; norm_num
  have hG2 (x : X) : G x ^ (2:ℝ) = g x*ENNReal.ofReal (Real.exp (-φ x)) := by
    dsimp [G]; rw [←ENNReal.rpow_mul]; norm_num
  change (∫⁻ x, F x*G x ∂μ) ≤ _ at h
  simpa only [hFG,hF2,hG2] using h
end RieszChaos.Proofs
