module

public import RieszChaos.ProofsB.InfoGram.FiniteGridTransfer

/-! # Transfer mixed log jets to the actual globally indexed ensemble -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

theorem fixed_oscillatory_regular_transfer {ell m : ℕ} {T a D C₀ : ℝ}
    (ha : 0<a) (hD : 1≤D) (hC₀ : 0≤C₀)
    (f g : ParameterSpace ell→ℝ→Phase→ℝ)
    (hg : ∀ η t z,0<g η t z)
    (hEq : ∀ t∈fixedTimeInterval T,
      EqOn (fun η=>g η t) (fun η=>f η t) (doubledParameterBox a ell))
    (hT : 0≤T)
    (h₀ : paramLogDerivativeBound (fun η=>f η 0) a m C₀)
    (hJ : ∀ t∈fixedTimeInterval T,W1ParameterLogJets (fun η=>f η t) a (D*(m:ℝ)^9)) :
    ∀ N s choice,1≤N→s∈fixedTimeInterval T→PosteriorDerivativeBounds
      ⟨fun η=>g η 0,fun n t η=>fixedQ choice (g η) n t⟩ a N s m (C₀+6*D^3) := by
  intro N s choice hN hs
  have hInit := (infoGram_active_derivative_transfer _ _ (hEq 0 ⟨le_rfl,hT⟩) h₀).1
  have hJets : W1ParameterLogJets (fun η=>g η s) a (D*(m:ℝ)^9) := by
    intro z
    have hf := hJ s hs z
    have e : EqOn (fun η=>Real.log (g η s z)) (fun η=>Real.log (f η s z)) (doubledParameterBox a ell) :=
      fun p hp=>congrArg (fun v : Phase→ℝ=>Real.log (v z)) (hEq s hs hp)
    refine ⟨hf.1.congr e,?_⟩
    intro j hj hj₃ η hη
    rw [iteratedFDerivWithin_congr e hη j]
    exact hf.2 j hj hj₃ η hη
  exact w1_perturb_posterior_from_jets ha hC₀ hD s (fun η _=>hg η s) hInit hJets choice N hN

end RieszChaos.ProofsB
