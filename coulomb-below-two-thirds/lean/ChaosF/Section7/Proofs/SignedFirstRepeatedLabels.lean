module

public import ChaosF.Section7.Proofs.SignedTripleRepeatedCosts

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

/-- Put the four integrated linear costs back in the original label
order `i,j,k`. The tuple-to-impulse placement is not changed. -/
theorem signed_first_repeated_labels {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (J H X : α → α → ℝ≥0∞) (hJ : Measurable (Function.uncurry J))
    (hH : Measurable (Function.uncurry H)) (hX : Measurable (Function.uncurry X))
    (a b c d : ℝ≥0∞)
    (h₁ : (∫⁻ Z : Fin 3 → α, H (Z 0) (Z 1)*(J (Z 0) (Z 2)*X (Z 0) (Z 2))
      ∂(Measure.pi fun _ : Fin 3 => μ)) ≤ a)
    (h₂ : (∫⁻ Z : Fin 3 → α, J (Z 0) (Z 1)*(H (Z 0) (Z 2)*X (Z 0) (Z 2))
      ∂(Measure.pi fun _ : Fin 3 => μ)) ≤ b)
    (h₃ : (∫⁻ Z : Fin 3 → α, H (Z 0) (Z 1)*(J (Z 0) (Z 2)*X (Z 1) (Z 2))
      ∂(Measure.pi fun _ : Fin 3 => μ)) ≤ c)
    (h₄ : (∫⁻ Z : Fin 3 → α, (H (Z 1) (Z 0)*X (Z 0) (Z 1))*J (Z 1) (Z 2)
      ∂(Measure.pi fun _ : Fin 3 => μ)) ≤ d) :
    let ν := Measure.pi fun _ : Fin 3 => μ
    (∫⁻ Z, J (Z 0) (Z 1)*H (Z 0) (Z 2)*X (Z 0) (Z 1) ∂ν) ≤ a ∧
    (∫⁻ Z, J (Z 0) (Z 1)*H (Z 0) (Z 2)*X (Z 0) (Z 2) ∂ν) ≤ b ∧
    (∫⁻ Z, J (Z 0) (Z 1)*H (Z 0) (Z 2)*X (Z 2) (Z 1) ∂ν) ≤ c ∧
    (∫⁻ Z, J (Z 0) (Z 1)*H (Z 0) (Z 2)*X (Z 2) (Z 0) ∂ν) ≤ d := by
  let ν := Measure.pi fun _ : Fin 3 => μ
  let J' := fun Z : Fin 3 → α => J (Z 0) (Z 1)
  let H' := fun Z : Fin 3 → α => H (Z 0) (Z 2)
  let X' := fun (i j : Fin 3) (Z : Fin 3 → α) => X (Z i) (Z j)
  have hm (F : α → α → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) (i j : Fin 3) :
      Measurable (fun Z : Fin 3 → α => F (Z i) (Z j)) := by
    change Measurable (Function.uncurry F ∘ fun Z : Fin 3 → α => (Z i,Z j))
    exact hF.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hperm (e : Fin 3 ≃ Fin 3) (F : (Fin 3 → α) → ℝ≥0∞) (hFm : Measurable F) :
      (∫⁻ Z, F Z ∂ν) = ∫⁻ Z, F (Z ∘ e) ∂ν := by
    let E := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => α) e.symm
    have hE : MeasurePreserving E ν ν := measurePreserving_piCongrLeft (fun _ : Fin 3 => μ) e.symm
    have he (Z : Fin 3 → α) (i : Fin 3) : E Z i = Z (e i) := by
      have hh := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin 3 => α) e.symm Z (e i)
      simpa using hh
    rw [← hE.lintegral_comp hFm]
    apply lintegral_congr
    intro Z
    congr 1
    funext i
    exact he Z i
  have hprod (i j) : Measurable (fun Z => J' Z*H' Z*X' i j Z) :=
    ((hm J hJ 0 1).mul (hm H hH 0 2)).mul (hm X hX i j)
  let e := Equiv.swap (1:Fin 3) 2
  let e' := (Equiv.swap (0:Fin 3) 1).trans (Equiv.swap (0:Fin 3) 2)
  have he₀ : e 0=0 := by decide
  have he₁ : e 1=2 := by decide
  have he₂ : e 2=1 := by decide
  have he'₀ : e' 0=1 := by decide
  have he'₁ : e' 1=2 := by decide
  have he'₂ : e' 2=0 := by decide
  refine ⟨?_,?_,?_,?_⟩
  · change (∫⁻ Z, J' Z*H' Z*X' 0 1 Z ∂ν) ≤ a
    rw [hperm e _ (hprod 0 1)]
    simpa only [J',H',X',Function.comp_apply,he₀,he₁,he₂,mul_assoc,mul_left_comm] using h₁
  · simpa only [mul_assoc] using h₂
  · change (∫⁻ Z, J' Z*H' Z*X' 2 1 Z ∂ν) ≤ c
    rw [hperm e _ (hprod 2 1)]
    simpa only [J',H',X',Function.comp_apply,he₀,he₁,he₂,mul_assoc,mul_left_comm] using h₃
  · change (∫⁻ Z, J' Z*H' Z*X' 2 0 Z ∂ν) ≤ d
    rw [hperm e' _ (hprod 2 0)]
    refine (le_of_eq (lintegral_congr (fun Z => ?_))).trans h₄
    simp only [J',H',X',Function.comp_apply,he'₀,he'₁,he'₂]
    ac_rfl

end ChaosF.S7
