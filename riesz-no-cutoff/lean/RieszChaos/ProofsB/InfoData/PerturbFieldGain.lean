module
public import RieszChaos.ProofsB.InfoData.PerturbDensityHolder
public import RieszChaos.ProofsB.InfoData.PerturbHolderJet

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

/-- Gain one complete spatial derivative on the actual Coulomb field
using the weighted half-Hölder top density derivative. Quantitative
constants are uniform over the compact physical window. -/
theorem w1_field_gain {T : ℝ} {f : ℝ→Phase→ℝ} (r : ℕ)
    (hGc : Continuous (fun p : ℝ×Pos=>CoulombCutoff.selfField 1 f p.1 p.2))
    (hf : ∀ t∈fixedTimeInterval T,ContDiff ℝ r (f t))
    {A H : ℝ} (hA : 0≤A) (hH : 0≤H)
    (hbd : ∀ t∈fixedTimeInterval T,∀ j≤r,∀ z,
      japaneseBracket z^10*‖iteratedFDeriv ℝ j (f t) z‖≤A)
    (hholder : ∀ t∈fixedTimeInterval T,∀ z z' : Phase,‖z-z'‖≤1 →
      ‖iteratedFDeriv ℝ r (f t) z-iteratedFDeriv ℝ r (f t) z'‖≤
        H*‖z-z'‖^(1/2:ℝ)*(japaneseBracket z^10)⁻¹) :
    JetH unitW (1/2:ℝ) (r+1) Pos (fun t : Icc 0 T=>CoulombCutoff.selfField 1 f t) := by
  obtain ⟨C₁,hC₁,hρ⟩ := w1_weighted_density_jets r
  obtain ⟨C₂,hC₂,hE⟩ := kernelConv_next r
  let D := C₂*(C₁*A+256*(H+2*A)*(∫ v : Pos,w1PosWeight v))
  have hall (t : ℝ) (ht : t∈Icc 0 T) :
      ContDiff ℝ (r+1) (CoulombCutoff.selfField 1 f t) ∧
      (∀ j≤r+1,∀ x,‖iteratedFDeriv ℝ j (CoulombCutoff.selfField 1 f t) x‖≤D) ∧
      ∀ x y : Pos,‖x-y‖≤1 →
        ‖iteratedFDeriv ℝ (r+1) (CoulombCutoff.selfField 1 f t) x-
          iteratedFDeriv ℝ (r+1) (CoulombCutoff.selfField 1 f t) y‖≤D*‖x-y‖^(1/2:ℝ) := by
    obtain ⟨hc,hR,hi,hI⟩ := hρ A (f t) hA (hf t ht) (hbd t ht)
    have hHρ := w1_weighted_density_holder r hA hH (hf t ht) (hbd t ht) (hholder t ht)
    have h := hE _ _ _ hc hi hR hI hHρ
    rw [CoulombCutoff.selfField_eq_kernelConv]
    exact h
  exact jet_of_holder_uniform (by norm_num) (by norm_num) (by omega) hGc D
    (fun t ht=>(hall t ht).1)
    (fun t ht j _ hj x=>(hall t ht).2.1 j hj x)
    (fun t ht x y hxy=>(hall t ht).2.2 x y hxy)

end RieszChaos.ProofsB
