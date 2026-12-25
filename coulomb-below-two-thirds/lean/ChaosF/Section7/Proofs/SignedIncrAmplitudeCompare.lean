module
public import ChaosF.Section7.Proofs.SignedIncrTransportJets
public import ChaosF.Section6.Proofs.FrozenMeanDensityCompare

@[expose] public section
namespace ChaosF.S7
open Set S6
open CoulombCutoff (Pos)

/-- Changing the interpolated inverse or replacing the amplitude costs
its pointwise error. The inverse always acts at the same target and
the Jacobian error is paid separately. -/
theorem signed_incr_amplitude_compare_uniform :
    ∃ C₁≥0, ∃ C₂≥0, ∀
    (φ ψ : Pos → Pos) (S : Set Pos)
    (A B : Pos → Pos →L[ℝ] Pos) (y : Pos)
    (D₀ D₁ H G M E : ℝ) (hH : 0 ≤ H) (hG : 0 ≤ G) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hφ : InjOn φ S) (hψ : InjOn ψ S) (hY : y ∈ φ '' S ∩ ψ '' S)
    (hanti : ∀ x ∈ S, ∀ z ∈ S, dist x z ≤ 2*dist (φ x) (φ z))
    (hclose : ∀ x ∈ S, dist (φ x) (ψ x) ≤ D₀)
    (hclose' : ∀ x ∈ S, ‖fderiv ℝ φ x-fderiv ℝ ψ x‖ ≤ D₁)
    (hneφ : ∀ x ∈ S, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/2)
    (hneψ : ∀ x ∈ S, ‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/2)
    (hDψ : ∀ x ∈ S, ∀ z ∈ S, ‖fderiv ℝ ψ x-fderiv ℝ ψ z‖ ≤ G*dist x z)
    (hB : ∀ x ∈ S, ‖B x‖ ≤ M) (hLip : ∀ x ∈ S, ∀ z ∈ S, ‖B x-B z‖ ≤ H*dist x z)
    (hAB : ∀ x ∈ S, ‖A x-B x‖ ≤ E),
      let x := Function.invFunOn φ S y
      let z := Function.invFunOn ψ S y
      ‖|(fderiv ℝ φ x).det|⁻¹ • A x-|(fderiv ℝ ψ z).det|⁻¹ • B z‖  ≤
        C₁*(E+H*(2*D₀))+C₂*(D₁+G*(2*D₀))*M := by
  obtain ⟨d,hd,hlow⟩ := frozen_det_lower_bound
  obtain ⟨C,hC,hC'⟩ := signed_incr_recip_det_replacement
  refine ⟨d⁻¹,inv_nonneg.mpr hd.le,C,hC,?_⟩
  intro φ ψ S A B y D₀ D₁ H G M E hH hG hM hE hφ hψ hY hanti hclose hclose' hneφ hneψ hDψ hB hLip hAB
  obtain ⟨x,hx,hxy⟩ := hY.1
  obtain ⟨z,hz,hzy⟩ := hY.2
  have hxI : Function.invFunOn φ S y=x := by rw [←hxy]; exact hφ.leftInvOn_invFunOn hx
  have hzI : Function.invFunOn ψ S y=z := by rw [←hzy]; exact hψ.leftInvOn_invFunOn hz
  dsimp only
  rw [hxI,hzI]
  have hdist : dist x z ≤ 2*D₀ := frozen_inverse_match S φ ψ 2 D₀ (by norm_num)
    hanti hclose x z hx hz (hxy.trans hzy.symm)
  have hAn : ‖A x-B z‖  ≤  E+H*(2*D₀) := by
    rw [←sub_add_sub_cancel (A x) (B x) (B z)]
    exact (norm_add_le _ _).trans (add_le_add (hAB x hx)
      ((hLip x hx z hz).trans (mul_le_mul_of_nonneg_left hdist hH)))
  have hD : ‖fderiv ℝ φ x-fderiv ℝ ψ z‖ ≤ D₁+G*(2*D₀) := by
    rw [←sub_add_sub_cancel (fderiv ℝ φ x) (fderiv ℝ ψ x) (fderiv ℝ ψ z)]
    exact (norm_add_le _ _).trans (add_le_add (hclose' x hx)
      ((hDψ x hx z hz).trans (mul_le_mul_of_nonneg_left hdist hG)))
  let p := |(fderiv ℝ φ x).det|⁻¹
  let q := |(fderiv ℝ ψ z).det|⁻¹
  change ‖p • A x-q • B z‖  ≤  _
  have hp : 0 ≤ p := inv_nonneg.mpr (abs_nonneg _)
  have hpb : p ≤ d⁻¹ := inv_anti₀ hd (hlow _ (hneφ x hx))
  have hdb : |p-q|  ≤  C*(D₁+G*(2*D₀)) :=
    (hC' _ _ (hneφ x hx) (hneψ z hz)).trans (mul_le_mul_of_nonneg_left hD hC)
  rw [show p • A x-q • B z=p • (A x-B z)+(p-q) • B z by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hp,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul hpb hAn (norm_nonneg _) (inv_nonneg.mpr hd.le))
    (mul_le_mul hdb (hB z hz) (norm_nonneg _) ((abs_nonneg _).trans hdb))

/-- Pointwise form of the uniform inverse-amplitude comparison. -/
theorem signed_incr_amplitude_compare
    (φ ψ : Pos → Pos) (S : Set Pos)
    (A B : Pos → Pos →L[ℝ] Pos) (y : Pos)
    (D₀ D₁ H G M E : ℝ) (hH : 0 ≤ H) (hG : 0 ≤ G) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hφ : InjOn φ S) (hψ : InjOn ψ S) (hY : y ∈ φ '' S ∩ ψ '' S)
    (hanti : ∀ x ∈ S, ∀ z ∈ S, dist x z ≤ 2*dist (φ x) (φ z))
    (hclose : ∀ x ∈ S, dist (φ x) (ψ x) ≤ D₀)
    (hclose' : ∀ x ∈ S, ‖fderiv ℝ φ x-fderiv ℝ ψ x‖ ≤ D₁)
    (hneφ : ∀ x ∈ S, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/2)
    (hneψ : ∀ x ∈ S, ‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/2)
    (hDψ : ∀ x ∈ S, ∀ z ∈ S, ‖fderiv ℝ ψ x-fderiv ℝ ψ z‖ ≤ G*dist x z)
    (hB : ∀ x ∈ S, ‖B x‖ ≤ M) (hLip : ∀ x ∈ S, ∀ z ∈ S, ‖B x-B z‖ ≤ H*dist x z)
    (hAB : ∀ x ∈ S, ‖A x-B x‖ ≤ E) :
    ∃ C₁≥0, ∃ C₂≥0,
      let x := Function.invFunOn φ S y
      let z := Function.invFunOn ψ S y
      ‖|(fderiv ℝ φ x).det|⁻¹ • A x-|(fderiv ℝ ψ z).det|⁻¹ • B z‖  ≤
        C₁*(E+H*(2*D₀))+C₂*(D₁+G*(2*D₀))*M := by
  obtain ⟨C₁,hC₁,C₂,hC₂,h⟩ := signed_incr_amplitude_compare_uniform
  exact ⟨C₁,hC₁,C₂,hC₂,h φ ψ S A B y D₀ D₁ H G M E hH hG hM hE hφ hψ hY hanti
    hclose hclose' hneφ hneψ hDψ hB hLip hAB⟩

end ChaosF.S7
