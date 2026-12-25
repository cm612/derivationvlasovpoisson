module

public import RieszChaos.ProofsB.VarSup.Powers

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- Convolution adds the degrees of two nonnegative kernel powers. -/
theorem varSupPower_mul {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (P : X → X → ℝ≥0∞) (hp : Measurable (Function.uncurry P))
    (n m : ℕ) (x z : X) :
    (∫⁻ y, varSupPower μ P n x y * varSupPower μ P m y z ∂μ) =
      varSupPower μ P (n+m+1) x z := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    let A := varSupPower μ P n
    let B := varSupPower μ P m
    have hA := varSupPower_meas μ P hp n
    have hB := varSupPower_meas μ P hp m
    have hswap : Measurable (fun p : X × X => P x p.2 * A p.2 p.1 * B p.1 z) :=
      (((hp.comp (measurable_const.prodMk measurable_id)).comp measurable_snd).mul
        (hA.comp (measurable_snd.prodMk measurable_fst))).mul
        (hB.comp (measurable_fst.prodMk measurable_const))
    calc
      _ = ∫⁻ y, (∫⁻ u, P x u * A u y ∂μ) * B y z ∂μ := rfl
      _ = ∫⁻ y, ∫⁻ u, P x u * A u y * B y z ∂μ ∂μ := by
        refine lintegral_congr fun y => ?_
        have hPy : Measurable (P x) := hp.of_uncurry_left
        have hAy : Measurable (fun u => A u y) :=
          hA.comp (measurable_id.prodMk measurable_const)
        exact (lintegral_mul_const (B y z) (hPy.mul hAy)).symm
      _ = ∫⁻ u, ∫⁻ y, P x u * A u y * B y z ∂μ ∂μ :=
        lintegral_lintegral_swap hswap.aemeasurable
      _ = ∫⁻ u, P x u * (∫⁻ y, A u y * B y z ∂μ) ∂μ := by
        refine lintegral_congr fun u => ?_
        simp only [mul_assoc]
        exact lintegral_const_mul _ ((hA.comp (measurable_const.prodMk measurable_id)).mul
          (hB.comp (measurable_id.prodMk measurable_const)))
      _ = ∫⁻ u, P x u * varSupPower μ P (n+m+1) u z ∂μ :=
        lintegral_congr fun u => congrArg (fun w => P x u * w) (ih u)
      _ = _ := by rw [Nat.succ_add]; rfl

/-- Powers of a symmetric kernel are symmetric. -/
theorem varSupPower_symm {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (P : X → X → ℝ≥0∞) (hp : Measurable (Function.uncurry P))
    (hs : ∀ x y, P x y = P y x) (n : ℕ) (x z : X) :
    varSupPower μ P n x z = varSupPower μ P n z x := by
  induction n generalizing x z with
  | zero => exact hs x z
  | succ n ih =>
    calc
      _ = ∫⁻ y, P x y * varSupPower μ P n y z ∂μ := rfl
      _ = ∫⁻ y, varSupPower μ P n z y * varSupPower μ P 0 y x ∂μ := by
        refine lintegral_congr fun y => ?_
        change P x y * varSupPower μ P n y z = varSupPower μ P n z y * P y x
        rw [hs x y, ih y z, mul_comm]
      _ = _ := varSupPower_mul μ P hp n 0 z x

end RieszChaos.ProofsB
