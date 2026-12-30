module

public import RieszChaos.ProofsB.SoftReverse.Sdv3Conj

/-! # Algebra of the transport by a linear isometry equivalence (prefix `sdv3_`, G2 continued)

For `E : K ≃ₗᵢ[ℝ] H`, the conjugation `sdv3_conjE E` is multiplicative, additive, sends `1` to `1`,
and commutes with the adjoint. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

universe u

section Alg

variable {K H : Type u} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma sdv3_conjE_mul (E : K ≃ₗᵢ[ℝ] H) (S T : K →L[ℝ] K) :
    sdv3_conjE E (S ∘L T) = sdv3_conjE E S ∘L sdv3_conjE E T := by
  ext x
  simp [sdv3_conjE_apply]

lemma sdv3_conjE_one (E : K ≃ₗᵢ[ℝ] H) : sdv3_conjE E (1 : K →L[ℝ] K) = 1 := by
  ext x
  simp [sdv3_conjE_apply]

lemma sdv3_conjE_sub (E : K ≃ₗᵢ[ℝ] H) (S T : K →L[ℝ] K) :
    sdv3_conjE E (S - T) = sdv3_conjE E S - sdv3_conjE E T := by
  ext x
  simp [sdv3_conjE_apply]

lemma sdv3_conjE_add (E : K ≃ₗᵢ[ℝ] H) (S T : K →L[ℝ] K) :
    sdv3_conjE E (S + T) = sdv3_conjE E S + sdv3_conjE E T := by
  ext x
  simp [sdv3_conjE_apply]

/-- The adjoint commutes with the transport by a linear isometry equivalence. -/
lemma sdv3_conjE_adjoint (E : K ≃ₗᵢ[ℝ] H) (T : K →L[ℝ] K) :
    sdv3_conjE E (ContinuousLinearMap.adjoint T)
      = ContinuousLinearMap.adjoint (sdv3_conjE E T) := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (fun x y => ?_)
  obtain ⟨x', rfl⟩ := E.surjective x
  obtain ⟨y', rfl⟩ := E.surjective y
  simp only [sdv3_conjE_apply_E, LinearIsometryEquiv.inner_map_map,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

end Alg

end RieszChaos.ProofsB
