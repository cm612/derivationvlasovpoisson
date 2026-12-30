module

public import RieszChaos.ProofsB.SoftReverse.Sdv3RevA

/-! # Hilbert--Schmidt norm of the reversed inverse defect (prefix `sdv3_`, G4 input)

`Y Y* - 1` for `Y = Ot.U 0 t₀` is the transport by `I` of `Uo Uo* - 1` (`Uo = O.U t₀ 0`), so its
Hilbert--Schmidt norm is `‖A_t_R O.U t₀‖_HS` by G1 and G2. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- `A_t_R U t = U_{t,0}* U_{t,0} - 1`. -/
lemma sdv3_A_eq {μ : Measure Phase} (U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) (t : ℝ) :
    A_t_R U t = ContinuousLinearMap.adjoint (U t 0) ∘L (U t 0) - 1 := by
  unfold A_t_R P_R
  rw [neg_sub]

/-- The transport of the identity: `E ∘ T ∘ E⁻¹` with `E = sdv3_EI J I` equals `I ∘ T ∘ J`. -/
lemma sdv3_conjE_EI {μ μR : Measure Phase} (J : Lp ℝ 2 μR →L[ℝ] Lp ℝ 2 μ)
    (I : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μR) (hJI : ∀ F, J (I F) = F) (hIJ : ∀ G, I (J G) = G)
    (hJiso : ∀ G, ‖J G‖ = ‖G‖) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    sdv3_conjE (sdv3_EI J I hJI hIJ hJiso) T = I ∘L T ∘L J :=
  sdv3_conjE_ofMaps I J hJI hIJ _ T

/-- The reversed inverse defect is a transport of the forward one. -/
lemma sdv3_YY_conj {C d T t₀ C₁ C₂ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0)
      (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)))
    (J : Lp ℝ 2 (vlasovMeasure (sdyRevG t₀ g) 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure g 0))
    (I : Lp ℝ 2 (vlasovMeasure g 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure (sdyRevG t₀ g) 0))
    (hJI : ∀ F, J (I F) = F) (hIJ : ∀ G, I (J G) = G)
    (hJiso : ∀ G, ‖J G‖ = ‖G‖)
    (hgen : J ∘L Ot.U t₀ 0 ∘L I = O.U 0 t₀) :
    Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (Ot.U 0 t₀) - 1
      = sdv3_conjE (sdv3_EI J I hJI hIJ hJiso)
          (O.U t₀ 0 ∘L ContinuousLinearMap.adjoint (O.U t₀ 0) - 1) := by
  have hY := sdv3_Y_eq hD h0 ht O Ot J I hJI hIJ hgen
  have hconj : sdv3_conjE (sdv3_EI J I hJI hIJ hJiso) (O.U t₀ 0) = Ot.U 0 t₀ := by
    rw [sdv3_conjE_EI J I hJI hIJ hJiso, hY]
  rw [sdv3_conjE_sub, sdv3_conjE_mul, sdv3_conjE_adjoint, sdv3_conjE_one, hconj]

/-- The Hilbert--Schmidt property of the reversed inverse defect. -/
theorem sdv3_YY_hs {C d T t₀ C₁ C₂ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0)
      (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ))) :
    IsHilbertSchmidt (Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (Ot.U 0 t₀) - 1) := by
  obtain ⟨J, I, hJI, hIJ, hJiso, hgen⟩ := sdv3_JI hD h0 ht O Ot
  have mtT : t₀ ∈ softTimeInterval T := ⟨h0.le, ht⟩
  have m0T : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hD.T_pos]⟩
  have hO := O.prop.inverse m0T mtT
  have hA := sdv3_A_eq O.U t₀
  rw [sdv3_YY_conj hD h0 ht O Ot J I hJI hIJ hJiso hgen]
  exact sdv3_conjE_isHS _ (sdv3_isHS_of_res
    (sdv3_B_res (O.U t₀ 0) (O.U 0 t₀) hO.1 hO.2 hA (O.spectral t₀ mtT)))

/-- The norm of the reversed inverse defect is the Hilbert--Schmidt norm of `A_t_R O.U t₀`. -/
theorem sdv3_YY_hsNorm {C d T t₀ C₁ C₂ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0)
      (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ))) :
    hsNorm (Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (Ot.U 0 t₀) - 1)
        (sdv3_YY_hs hD h0 ht O Ot)
      = hsNorm (A_t_R O.U t₀) (sdv3_isHS_of_res (O.spectral t₀ ⟨h0.le, ht⟩)) := by
  obtain ⟨J, I, hJI, hIJ, hJiso, hgen⟩ := sdv3_JI hD h0 ht O Ot
  have mtT : t₀ ∈ softTimeInterval T := ⟨h0.le, ht⟩
  have m0T : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hD.T_pos]⟩
  have hO := O.prop.inverse m0T mtT
  have hA := sdv3_A_eq O.U t₀
  have hB := sdv3_isHS_of_res
    (sdv3_B_res (O.U t₀ 0) (O.U 0 t₀) hO.1 hO.2 hA (O.spectral t₀ mtT))
  calc hsNorm (Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (Ot.U 0 t₀) - 1)
        (sdv3_YY_hs hD h0 ht O Ot)
      = hsNorm (sdv3_conjE (sdv3_EI J I hJI hIJ hJiso)
          (O.U t₀ 0 ∘L ContinuousLinearMap.adjoint (O.U t₀ 0) - 1)) (sdv3_conjE_isHS _ hB) :=
        hsNorm_congr_op (sdv3_YY_conj hD h0 ht O Ot J I hJI hIJ hJiso hgen)
          (sdv3_YY_hs hD h0 ht O Ot) (sdv3_conjE_isHS _ hB)
    _ = hsNorm (O.U t₀ 0 ∘L ContinuousLinearMap.adjoint (O.U t₀ 0) - 1) hB :=
        sdv3_conjE_hsNorm _ hB
    _ = hsNorm (A_t_R O.U t₀) (sdv3_isHS_of_res (O.spectral t₀ mtT)) :=
        sdv3_hsNorm_eq (O.U t₀ 0) (O.U 0 t₀) hO.1 hO.2 hA (O.spectral t₀ mtT)

end RieszChaos.ProofsB
