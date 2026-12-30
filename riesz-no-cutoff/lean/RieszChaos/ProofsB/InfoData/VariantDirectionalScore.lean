module
public import RieszChaos.ProofsB.InfoData.VariantUniformParameterDerivative
public import RieszChaos.ProofsB.InfoData.VariantLogDerivativeLipschitz

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Topology

/-- The directional parameter score of the actual family is jointly
continuous in time and phase. The argument uses the proved nonlinear
parameter jets, not a separate assumed linearised-score regularity. -/
theorem w1_variant_directional_score_continuous {ell : ℕ} {T a D : ℝ}
    (ha : 0<a) (hD : 0≤D) (g : ParameterSpace ell→ℝ→Phase→ℝ)
    (η v : ParameterSpace ell) {r : ℝ} (hr : 0<r)
    (hη : ∀ s∈Icc (-r) r,η+s • v∈interior (doubledParameterBox a ell))
    (hp : ∀ ξ∈doubledParameterBox a ell,∀ t∈fixedTimeInterval T,∀ z,0<g ξ t z)
    (hc : ∀ ξ∈doubledParameterBox a ell,Continuous (fun p : (fixedTimeInterval T)×Phase=>g ξ p.1 p.2))
    (hJ : ∀ t∈fixedTimeInterval T,W1ParameterLogJets (fun ξ=>g ξ t) a D) :
    Continuous (fun p : (fixedTimeInterval T)×Phase=>
      fderiv ℝ (fun ξ=>Real.log (g ξ p.1 p.2)) η v) := by
  let X := (fixedTimeInterval T)×Phase
  let L (s : ℝ) (p : X) := Real.log (g (η+s • v) p.1 p.2)
  let J (s : ℝ) (p : X) := fderiv ℝ (fun ξ=>Real.log (g ξ p.1 p.2)) (η+s • v) v
  have hL : ∀ s∈Icc (-r) r,Continuous (L s) := by
    intro s hs
    have hη' := interior_subset (hη s hs)
    have H := hc _ hη'
    exact H.log fun p=>(hp _ hη' p.1 p.1.property p.2).ne'
  have hder : ∀ s∈Icc (-r) r,∀ p : X,HasDerivAt (fun u=>L u p) (J s p) s := by
    intro s hs p
    exact (w1_variant_log_direction ha hD (hJ p.1 p.1.property) η v hr hη p.2).1 s hs
  have hLip : ∀ s∈Icc (-r) r,∀ p : X,|J s p-J 0 p|≤(D^2*‖v‖^2)*|s| := by
    intro s hs p
    have h0 : (0:ℝ)∈Icc (-r) r := ⟨by linarith,hr.le⟩
    have H := w1_variant_log_derivative_lipschitz ha hD (hJ p.1 p.1.property) p.2
      (η+s • v) (η+0 • v) (hη s hs) (hη 0 h0) v
    dsimp only [J] at *
    simp only [zero_smul,add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at H
    change |J s p-J 0 p|≤_
    dsimp only [J]
    simp only [zero_smul,add_zero]
    exact H.trans_eq (by ring)
  have H := w1_variant_uniform_parameter_derivative L J hr (by positivity : 0≤D^2*‖v‖^2) hL hder hLip
  simpa only [J,zero_smul,add_zero] using H

end RieszChaos.ProofsB
