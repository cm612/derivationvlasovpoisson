module

public import RieszChaos.Information.PosteriorDefs

/-! # The initial parameter score is the centered bump -/

@[expose] public section
namespace RieszChaos
open Set

noncomputable def infoGram_bumpDirection {ell : ℕ} (h : Fin ell → Phase → ℝ) (z : Phase) :
    ParameterSpace ell →L[ℝ] ℝ :=
  ∑ j, h j z • EuclideanSpace.proj j

/-- Obtain the initial score from the differentiated log normalizer on the
doubled box; no derivative of the base density in phase is involved. -/
theorem infoGram_initial_score {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ) (η : ParameterSpace ell)
    (h : Fin ell → Phase → ℝ) (base : Phase → ℝ) (logZ : ParameterSpace ell → ℝ)
    (J : ParameterSpace ell →L[ℝ] ℝ)
    (hη : η ∈ doubledParameterBox a ell) (huniq : UniqueDiffWithinAt ℝ (doubledParameterBox a ell) η)
    (hlog : ∀ ξ ∈ doubledParameterBox a ell, ∀ z, Real.log (g ξ z) =
      base z + infoGram_bumpDirection h z ξ - logZ ξ)
    (hZ : HasFDerivWithinAt logZ J (doubledParameterBox a ell) η)
    (hmean : ∀ i, J (EuclideanSpace.single i (1:ℝ)) = ∫ z, h i z * g η z) :
    ∀ i z, fisherScore g a η z i = h i z - ∫ w, h i w * g η w := by
  intro i z
  have h₁ : HasFDerivWithinAt (fun ξ : ParameterSpace ell => base z + infoGram_bumpDirection h z ξ - logZ ξ)
      (infoGram_bumpDirection h z - J) (doubledParameterBox a ell) η := by
    have ha : HasFDerivWithinAt (fun ξ : ParameterSpace ell => base z + infoGram_bumpDirection h z ξ)
        (infoGram_bumpDirection h z) (doubledParameterBox a ell) η :=
      (infoGram_bumpDirection h z).hasFDerivAt.hasFDerivWithinAt.const_add (base z)
    have he : ((fun ξ : ParameterSpace ell => base z + infoGram_bumpDirection h z ξ) - logZ) =
        (fun ξ => base z + infoGram_bumpDirection h z ξ - logZ ξ) := by
      funext ξ
      exact Pi.sub_apply _ _ _
    rw [← he]
    exact ha.sub hZ
  have h₂ := (h₁.congr' (fun ξ hξ => hlog ξ hξ z) hη).fderivWithin huniq
  unfold fisherScore
  rw [h₂]
  change infoGram_bumpDirection h z (EuclideanSpace.single i (1:ℝ)) -
    J (EuclideanSpace.single i (1:ℝ)) = _
  rw [hmean i]
  congr 1
  simp [infoGram_bumpDirection,EuclideanSpace.proj,PiLp.single_apply,Finset.sum_ite_eq']

end RieszChaos
