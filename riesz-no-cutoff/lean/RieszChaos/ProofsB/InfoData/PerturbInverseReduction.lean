module
public import RieszChaos.ProofsB.InfoData.PerturbParameterReduction
public import RieszChaos.ProofsB.InfoData.PerturbLogFromInverse

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

/-- Remaining nonlinear inverse-flow parameter jet obligation, on the same
actual common-time classical solution family. -/
def W1InverseParameterJetUpgrade (M : ℕ) (C : ℕ→ℝ) : Prop :=
    ∀ τ K D : ℝ,0<τ→0<K→0<D→∀ L : ℝ,1≤L→∃ K_L : ℝ,1≤K_L ∧
    ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      ∀ (f : ParameterSpace ell→ℝ→Phase→ℝ) (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase),
        (∀ η∈doubledParameterBox a ell,
          f η 0=w1PerturbDatum L B h η ∧ IsFixedClassicalVlasovOn 2 (τ/L) (f η) ∧
          CoulombCutoff.IsVlasovCharacteristic 1 (f η) (φ η) ∧
          (∀ t∈fixedTimeInterval (τ/L),∀ z,f η t z=w1PerturbDatum L B h η (φ η 0 t z)) ∧
          (∀ t z,0<f η t z) ∧ (∀ t,∫ z,f η t z=1) ∧
          Continuous (fun p : ℝ×Pos=>CoulombCutoff.selfField 1 (f η) p.1 p.2) ∧
          (∀ t,Differentiable ℝ (CoulombCutoff.selfField 1 (f η) t)) ∧
          Continuous (fun p : ℝ×Pos=>fderiv ℝ (CoulombCutoff.selfField 1 (f η) p.1) p.2) ∧
          ∀ t x,|spatialDensity (f η) t x|≤K ∧ ‖rieszField 2 (f η) t x‖≤K ∧
            ‖fderiv ℝ (rieszField 2 (f η) t) x‖≤K*L) →
        (∀ η∈doubledParameterBox a ell,∀ ξ∈doubledParameterBox a ell,∀ t∈fixedTimeInterval (τ/L),
          (∀ z,|Real.log (f η t z)-Real.log (f ξ t z)|≤D*(m:ℝ)^3*‖η-ξ‖) ∧
          (∀ z,‖φ η 0 t z-φ ξ 0 t z‖≤D*(m:ℝ)^3*‖η-ξ‖) ∧
          ∀ x,‖rieszField 2 (f η) t x-rieszField 2 (f ξ) t x‖≤D*(m:ℝ)^3*‖η-ξ‖) →
        ∀ t∈fixedTimeInterval (τ/L),
          (∀ z,ContDiffOn ℝ 3 (fun η=>φ η 0 t z) (doubledParameterBox a ell)) ∧
          (∀ z,∀ j : ℕ,1≤j→j≤3→∀ η∈doubledParameterBox a ell,
            ‖iteratedFDerivWithin ℝ j (fun ξ=>φ ξ 0 t z) (doubledParameterBox a ell) η‖≤(K_L*(m:ℝ)^9)^j)

/-- The log-density upgrade follows from the inverse-flow parameter upgrade,
using the checked anchored composition estimate. -/
theorem w1_parameter_upgrade_of_inverse_upgrade (M : ℕ) (C : ℕ→ℝ)
    (H : W1InverseParameterJetUpgrade M C) : W1ParameterJetUpgrade M C := by
  intro τ K D hτ hK hD L hL
  obtain ⟨D',hD',hup⟩ := H τ K D hτ hK hD L hL
  obtain ⟨K',hK',hlog⟩ := w1_param_log_from_inverse_jets M C L D' hD'
  refine ⟨K',hK',?_⟩
  intro m ell a B h hinput f φ hf hLip t ht
  obtain ⟨hc,hb⟩ := hup m ell a B h hinput f φ hf hLip t ht
  have Hlog := hlog m ell a B h hinput (fun η z=>φ η 0 t z) hc hb
  intro z
  obtain ⟨hcd,hbd⟩ := Hlog z
  have he : EqOn (fun η=>Real.log (f η t z))
      (fun η=>Real.log (w1PerturbDatum L B h η (φ η 0 t z))) (doubledParameterBox a ell) := by
    intro η hη
    change Real.log (f η t z) = Real.log (w1PerturbDatum L B h η (φ η 0 t z))
    rw [(hf η hη).2.2.2.1 t ht z]
  refine ⟨hcd.congr he,?_⟩
  intro j hj hj3 η hη
  rw [iteratedFDerivWithin_congr he hη j]
  exact hbd j hj hj3 η hη

theorem w1_perturb_parameter_regularity_of_inverse_upgrade (M : ℕ) (C : ℕ→ℝ)
    (H : W1InverseParameterJetUpgrade M C) : W1PerturbParameterRegularity M C :=
  w1_perturb_parameter_regularity_of_upgrade M C (w1_parameter_upgrade_of_inverse_upgrade M C H)

end RieszChaos.ProofsB
