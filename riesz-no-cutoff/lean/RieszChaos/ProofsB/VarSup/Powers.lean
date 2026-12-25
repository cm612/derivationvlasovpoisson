module

public import RieszChaos.ProofsB.VarSup.Schur
public import RieszChaos.ProofsB.VarSup.Square

/-! # Iteration of the Schur estimate from the second kernel power -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- Kernel powers indexed by predecessor, so that index zero is the original kernel. -/
noncomputable def varSupPower {X : Type} [MeasurableSpace X] (μ : Measure X)
    (P : X → X → ℝ≥0∞) : ℕ → X → X → ℝ≥0∞
  | 0 => P
  | n + 1 => fun x z => ∫⁻ y, P x y * varSupPower μ P n y z ∂μ

theorem varSupPower_meas {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (P : X → X → ℝ≥0∞) (hp : Measurable (Function.uncurry P))
    (n : ℕ) : Measurable (Function.uncurry (varSupPower μ P n)) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
      have h : Measurable (fun p : (X × X) × X => P p.1.1 p.2 * varSupPower μ P n p.2 p.1.2) :=
        (hp.comp (measurable_fst.fst.prodMk measurable_snd)).mul
          (ih.comp (measurable_snd.prodMk measurable_fst.snd))
      exact h.lintegral_prod_right'

theorem varSupPower_bound {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (P : X → X → ℝ≥0∞) (hp : Measurable (Function.uncurry P))
    (hs : ∀ x y, P x y = P y x) (R : ℝ≥0∞)
    (hr : ∀ x, (∫⁻ y, P x y ∂μ) ≤ R) (n : ℕ) :
    (∫⁻ p : X × X, varSupPower μ P (n+1) p.1 p.2 ^ 2 ∂μ.prod μ) ≤
      (R^2)^n * (∫⁻ p : X × X, varSupSquare μ P p.1 p.2 ^ 2 ∂μ.prod μ) := by
  induction n with
  | zero => simp [varSupPower, varSupSquare]
  | succ n ih =>
      have h := varSup_schur μ P (varSupPower μ P (n+1)) hp
        (varSupPower_meas μ P hp (n+1)) hs R hr
      exact h.trans ((mul_le_mul_right ih (R^2)).trans_eq (by rw [pow_succ' (R^2) n, mul_assoc]))

end RieszChaos.ProofsB
