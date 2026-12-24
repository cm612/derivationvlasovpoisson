module
public import ChaosF.Section6.Proofs.FrozenMeanWeightedJets

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory Filter

/-- Integrable bounds for the change of force and its first spatial jet
become bounds for the change of time-integrated correction.  Both
coefficients are integrated with identical measures and time weights. -/
theorem frozen_correction_compare {X Y Ω : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Set X) (hS : IsOpen S)
    (f g : X → Ω → Y) (K L : Ω → ℝ) (hK : Integrable K μ) (hL : Integrable L μ)
    (ig : ∀ x∈S, Integrable (g x) μ)
    (j0 : ∀ x∈S, AEStronglyMeasurable (fun u => f x u-g x u) μ)
    (j1 : ∀ x∈S, AEStronglyMeasurable (fun u => fderiv ℝ (f · u) x-fderiv ℝ (g · u) x) μ)
    (hjet : ∀ᵐ u ∂μ, ∀ x∈S,
      ContDiffAt ℝ 1 (f · u) x ∧ ContDiffAt ℝ 1 (g · u) x)
    (hb : ∀ᵐ u ∂μ, ∀ x∈S,
      ‖f x u-g x u‖≤K u ∧ ‖fderiv ℝ (f · u) x-fderiv ℝ (g · u) x‖≤L u) :
    let F := fun x => ∫ u, f x u ∂μ
    let G := fun x => ∫ u, g x u ∂μ
    ∀ x∈S, DifferentiableAt ℝ (F-G) x ∧
      ‖F x-G x‖ ≤ (∫ u, K u ∂μ) ∧
      ‖fderiv ℝ (F-G) x‖ ≤ ∫ u, L u ∂μ := by
  let D := fun x u => f x u-g x u
  let P := fun x u => fderiv ℝ (f · u) x-fderiv ℝ (g · u) x
  have hI (x : X) (hx : x∈S) : Integrable (D x) μ :=
    hK.mono' (j0 x hx) (hb.mono fun u hu => (hu x hx).1)
  have he (x : X) (hx : x∈S) :
      (∫ u, D x u ∂μ) = (∫ u, f x u ∂μ)-(∫ u, g x u ∂μ) := by
    have hf : Integrable (f x) μ := by
      convert (hI x hx).add (ig x hx) using 1
      funext u
      exact (sub_add_cancel _ _).symm
    exact integral_sub hf (ig x hx)
  dsimp only
  intro x hx
  have hD : HasFDerivAt (fun y => ∫ u, D y u ∂μ) (∫ u, P x u ∂μ) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=D) (F':=P) (bound:=L) (s:=S)
      (hS.mem_nhds hx)
    · filter_upwards [hS.mem_nhds hx] with y hy using j0 y hy
    · exact hI x hx
    · exact j1 x hx
    · exact hb.mono fun u hu y hy => (hu y hy).2
    · exact hL
    · exact hjet.mono fun u hu y hy =>
        (hu y hy).1.differentiableAt_one.hasFDerivAt.sub
          (hu y hy).2.differentiableAt_one.hasFDerivAt
  have ht : (fun y => ∫ u, D y u ∂μ) =ᶠ[nhds x]
      ((fun y => ∫ u, f y u ∂μ)-(fun y => ∫ u, g y u ∂μ)) := by
    filter_upwards [hS.mem_nhds hx] with y hy using he y hy
  have hd := hD.congr_of_eventuallyEq ht.symm
  refine ⟨hd.differentiableAt,?_,?_⟩
  · rw [←he x hx]
    exact norm_integral_le_of_norm_le hK (hb.mono fun u hu => (hu x hx).1)
  · rw [hd.fderiv]
    exact norm_integral_le_of_norm_le hL (hb.mono fun u hu => (hu x hx).2)

end ChaosF.S6
