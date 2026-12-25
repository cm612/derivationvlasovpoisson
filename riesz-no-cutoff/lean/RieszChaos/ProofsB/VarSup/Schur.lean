module

public import RieszChaos.ProofsB.VarSup.Square

/-! # Schur's inequality for composing a nonnegative kernel -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Function
open scoped ENNReal

private theorem varSup_schur_row {X : Type} [MeasurableSpace X] (μ : Measure X)
    (p q : X → ℝ≥0∞) (hp : Measurable p) (hq : Measurable q) :
    (∫⁻ x, p x * q x ∂μ)^2 ≤ (∫⁻ x, p x ∂μ) * (∫⁻ x, p x * q x ^ 2 ∂μ) := by
  let f (x : X) := p x ^ (1/2 : ℝ)
  have hf : Measurable f := hp.pow_const _
  have hs (u : ℝ≥0∞) : (u ^ (1/2 : ℝ)) ^ (2 : ℕ) = u := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have h₁ : (∫⁻ x, (f * (f*q)) x ∂μ) = ∫⁻ x, p x * q x ∂μ := by
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, ← mul_assoc, ← sq, f, hs]
  have h₂ : (∫⁻ x, f x ^ (2:ℝ) ∂μ) = ∫⁻ x, p x ∂μ := by
    simp only [ENNReal.rpow_two, f, hs]
  have h₃ : (∫⁻ x, (f*q) x ^ (2:ℝ) ∂μ) = ∫⁻ x, p x * q x ^ 2 ∂μ := by
    simp only [Pi.mul_apply, ENNReal.rpow_two, mul_pow, f, hs]
  have hh : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hh hf.aemeasurable (hf.mul hq).aemeasurable
  rw [h₁, h₂, h₃] at hc
  exact (pow_le_pow_left hc 2).trans_eq (by rw [mul_pow, hs, hs])

theorem varSup_schur {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (P Q : X → X → ℝ≥0∞) (hp : Measurable (Function.uncurry P))
    (hq : Measurable (Function.uncurry Q)) (hs : ∀ x y, P x y = P y x) (R : ℝ≥0∞)
    (hr : ∀ x, (∫⁻ y, P x y ∂μ) ≤ R) :
    (∫⁻ p : X × X, (∫⁻ y, P p.1 y * Q y p.2 ∂μ)^2 ∂μ.prod μ) ≤
      R^2 * (∫⁻ p : X × X, Q p.1 p.2 ^ 2 ∂μ.prod μ) := by
  let f (p : (X × X) × X) := P p.1.1 p.2 * Q p.2 p.1.2 ^ 2
  have hf : Measurable f :=
    (hp.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((hq.comp (measurable_snd.prodMk measurable_fst.snd)).pow_const _)
  refine (lintegral_mono fun (p : X × X) => (varSup_schur_row μ (P p.1) (fun y => Q y p.2)
    hp.of_uncurry_left hq.of_uncurry_right).trans (mul_le_mul_left (hr p.1) _)).trans ?_
  change (∫⁻ p, R * (∫⁻ y, f (p,y) ∂μ) ∂μ.prod μ) ≤ _
  rw [lintegral_const_mul _ hf.lintegral_prod_right', lintegral_lintegral_swap hf.aemeasurable, sq, mul_assoc]
  apply mul_le_mul_right
  have hcol (y : X) : (∫⁻ x, P x y ∂μ) ≤ R := by
    simp_rw [hs _ y]
    exact hr y
  have haux : (∫⁻ y, ∫⁻ p : X × X, f (p,y) ∂μ.prod μ ∂μ) ≤
      ∫⁻ y, R * (∫⁻ z, Q y z ^ 2 ∂μ) ∂μ := by
    refine lintegral_mono fun y => ?_
    exact (lintegral_prod_mul (f := fun x => P x y) (g := fun z => Q y z ^ 2)
      (hp.of_uncurry_right (y:=y)).aemeasurable
      ((hq.of_uncurry_left (x:=y)).pow_const _).aemeasurable).trans_le (mul_le_mul_left (hcol y) _)
  refine haux.trans_eq ?_
  have hQ : Measurable (fun p : X × X => Q p.1 p.2 ^ (2:ℕ)) := hq.pow_const _
  rw [lintegral_const_mul _ hQ.lintegral_prod_right', ← lintegral_prod _ hQ.aemeasurable]

end RieszChaos.ProofsB
