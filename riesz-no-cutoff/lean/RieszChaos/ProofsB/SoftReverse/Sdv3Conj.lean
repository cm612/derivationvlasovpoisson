module

public import RieszChaos.ProofsB.SoftReverse.Sdv3Hs

/-! # G2: transport of spectral data, Hilbert--Schmidt norm and operator norm by a linear isometry
equivalence (prefix `sdv3_`)

For `E : K ≃ₗᵢ[ℝ] H` and `T : K →L K`, the conjugate `sdv3_conjE E T : H →L H` is `x ↦ E (T (E⁻¹ x))`.
It carries spectral resolutions, Hilbert--Schmidt membership, the Hilbert--Schmidt norm and the
operator norm of `T`. The composition maps of `sdva_conj` are of this form (`sdv3_ofMaps`). -/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

universe u

section Transport

variable {K H : Type u} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The conjugate `x ↦ E (T (E⁻¹ x))` of `T` by a linear isometry equivalence. -/
noncomputable def sdv3_conjE (E : K ≃ₗᵢ[ℝ] H) (T : K →L[ℝ] K) : H →L[ℝ] H :=
  (E.toContinuousLinearEquiv.toContinuousLinearMap) ∘L T ∘L
    (E.symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma sdv3_conjE_apply (E : K ≃ₗᵢ[ℝ] H) (T : K →L[ℝ] K) (x : H) :
    sdv3_conjE E T x = E (T (E.symm x)) := rfl

lemma sdv3_conjE_apply_E (E : K ≃ₗᵢ[ℝ] H) (T : K →L[ℝ] K) (x : K) :
    sdv3_conjE E T (E x) = E (T x) := by
  rw [sdv3_conjE_apply, LinearIsometryEquiv.symm_apply_apply]

/-- The Hilbert basis of `H` obtained by transporting a Hilbert basis of `K` along `E`. -/
noncomputable def sdv3_basis_map {ι : Type*} (E : K ≃ₗᵢ[ℝ] H) (b : HilbertBasis ι ℝ K) :
    HilbertBasis ι ℝ H :=
  HilbertBasis.ofRepr (E.symm.trans b.repr)

lemma sdv3_basis_map_apply {ι : Type*} (E : K ≃ₗᵢ[ℝ] H) (b : HilbertBasis ι ℝ K) (i : ι) :
    sdv3_basis_map E b i = E (b i) := rfl

/-- **G2, spectral part.** A spectral resolution of `T` gives one of its conjugate, with the same
eigenvalues. -/
noncomputable def sdv3_conjE_res (E : K ≃ₗᵢ[ℝ] H) {T : K →L[ℝ] K} (r : HasSpectralResolution T) :
    HasSpectralResolution (sdv3_conjE E T) where
  ι := r.ι
  b := sdv3_basis_map E r.b
  lam := r.lam
  eigen := fun i => by
    rw [sdv3_basis_map_apply, sdv3_conjE_apply_E, r.eigen i, map_smul]
  summable_sq := r.summable_sq
  one_add_pos := r.one_add_pos

/-- **G2, Hilbert--Schmidt part.** -/
theorem sdv3_conjE_isHS (E : K ≃ₗᵢ[ℝ] H) {T : K →L[ℝ] K} (hT : IsHilbertSchmidt T) :
    IsHilbertSchmidt (sdv3_conjE E T) := by
  obtain ⟨w, b, hs⟩ := hT
  refine sdv3_isHS_of_basis (sdv3_basis_map E b) _ ?_
  simp only [sdv3_basis_map_apply, sdv3_conjE_apply_E, LinearIsometryEquiv.norm_map]
  exact hs

/-- **G2, Hilbert--Schmidt norm.** The norm is transported unchanged. -/
theorem sdv3_conjE_hsNorm (E : K ≃ₗᵢ[ℝ] H) {T : K →L[ℝ] K} (hT : IsHilbertSchmidt T) :
    hsNorm (sdv3_conjE E T) (sdv3_conjE_isHS E hT) = hsNorm T hT := by
  have h2 : hsNorm (sdv3_conjE E T) (sdv3_conjE_isHS E hT) ^ 2 = hsNorm T hT ^ 2 := by
    rw [hsNorm_sq_eq_tsum_basis (sdv3_basis_map E (hsBasis T hT)) (sdv3_conjE_isHS E hT),
      hsNorm_sq_eq_tsum_basis (hsBasis T hT) hT]
    simp only [sdv3_basis_map_apply, sdv3_conjE_apply_E, LinearIsometryEquiv.norm_map]
  exact (pow_left_inj₀ (hsNorm_nonneg _ _) (hsNorm_nonneg _ _) two_ne_zero).mp h2

/-- **G2, operator norm.** -/
theorem sdv3_conjE_opNorm (E : K ≃ₗᵢ[ℝ] H) (T : K →L[ℝ] K) :
    ‖sdv3_conjE E T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
    rw [sdv3_conjE_apply, LinearIsometryEquiv.norm_map]
    calc ‖T (E.symm x)‖ ≤ ‖T‖ * ‖E.symm x‖ := T.le_opNorm _
      _ = ‖T‖ * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y => ?_)
    have h := (sdv3_conjE E T).le_opNorm (E y)
    rw [sdv3_conjE_apply_E, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h
    exact h

/-- A pair of mutually inverse norm-preserving maps is a linear isometry equivalence. -/
noncomputable def sdv3_ofMaps (JC : K →L[ℝ] H) (JI : H →L[ℝ] K)
    (hJI : ∀ F, JI (JC F) = F) (hJC : ∀ G, JC (JI G) = G) (hiso : ∀ F, ‖JC F‖ = ‖F‖) :
    K ≃ₗᵢ[ℝ] H where
  toLinearEquiv :=
    { toFun := JC
      map_add' := JC.map_add
      map_smul' := fun m x => JC.map_smul m x
      invFun := JI
      left_inv := hJI
      right_inv := hJC }
  norm_map' := hiso

/-- The conjugate built from the composition maps is `JC ∘L T ∘L JI`. -/
lemma sdv3_conjE_ofMaps (JC : K →L[ℝ] H) (JI : H →L[ℝ] K)
    (hJI : ∀ F, JI (JC F) = F) (hJC : ∀ G, JC (JI G) = G) (hiso : ∀ F, ‖JC F‖ = ‖F‖)
    (T : K →L[ℝ] K) :
    sdv3_conjE (sdv3_ofMaps JC JI hJI hJC hiso) T = JC ∘L T ∘L JI := by
  ext x
  rfl

end Transport

end RieszChaos.ProofsB
