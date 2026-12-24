module
public import ChaosF.Section6.Proofs.FrozenMeanPushDensity
public import ChaosF.Section6.Proofs.FrozenMeanDeterminant
public import ChaosF.Section6.Proofs.FrozenMeanInverse

@[expose] public section
namespace ChaosF.S6
open Set
open CoulombCutoff (Pos)

/-- Uniformly choose the Jacobian perturbation constant *before* the
frozen environment, launch time and configuration are given. -/
theorem frozen_push_density_comparison_uniform (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ ψ : Pos → Pos) (b : Pos → ℝ) (S : Set Pos)
      (D₀ D₁ L B d : ℝ) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hL : 0 ≤ L)
        (hB : 0 ≤ B) (hd : 0 < d)
        (hφ : InjOn φ S) (hψ : InjOn ψ S)
        (hanti : ∀ x ∈ S, ∀ z ∈ S, dist x z ≤ 2*dist (φ x) (φ z))
        (hclose : ∀ x ∈ S, dist (φ x) (ψ x) ≤ D₀)
        (hclose' : ∀ x ∈ S, ‖fderiv ℝ φ x - fderiv ℝ ψ x‖ ≤ D₁)
        (hDψ : ∀ x ∈ S, ∀ z ∈ S, ‖fderiv ℝ ψ x - fderiv ℝ ψ z‖ ≤ L*dist x z)
        (hb : ∀ x ∈ S, |b x| ≤ B) (hb' : ∀ x ∈ S, ∀ z ∈ S, |b x-b z| ≤ L*dist x z)
        (hdetφ : ∀ x ∈ S, d ≤ |(fderiv ℝ φ x).det|)
        (hdetψ : ∀ x ∈ S, d ≤ |(fderiv ℝ ψ x).det|)
        (hboundφ : ∀ x ∈ S, ‖fderiv ℝ φ x‖ ≤ M)
        (hboundψ : ∀ x ∈ S, ‖fderiv ℝ ψ x‖ ≤ M),
    ∀ y ∈ (φ '' S) ∩ (ψ '' S),
      |frozenPushDensity φ S b y-frozenPushDensity ψ S b y| ≤
        L*(2*D₀)/d+B*(K*(D₁+L*(2*D₀)))/d^2 := by
  obtain ⟨K,hK,hKL⟩ := frozen_det_lipschitz_on_ball M
  refine ⟨K,hK,?_⟩
  intro φ ψ b S D₀ D₁ L B d _ _ hL hB hd hφ hψ hanti hclose hclose' hDψ hb hb' hdetφ hdetψ hboundφ hboundψ
  intro y hy
  obtain ⟨x,hx,hxy⟩ := hy.1
  obtain ⟨z,hz,hzy⟩ := hy.2
  have hIx : Function.invFunOn φ S y = x := by
    rw [←hxy]
    exact hφ.leftInvOn_invFunOn hx
  have hIz : Function.invFunOn ψ S y = z := by
    rw [←hzy]
    exact hψ.leftInvOn_invFunOn hz
  have hdist : dist x z ≤ 2*D₀ :=
    frozen_inverse_match S φ ψ 2 D₀ (by norm_num) hanti hclose x z hx hz (hxy.trans hzy.symm)
  have hD : ‖fderiv ℝ φ x-fderiv ℝ ψ z‖ ≤ D₁+L*(2*D₀) := by
    calc
      _ ≤ ‖fderiv ℝ φ x-fderiv ℝ ψ x‖ + ‖fderiv ℝ ψ x-fderiv ℝ ψ z‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le
          (fderiv ℝ φ x-fderiv ℝ ψ x) (fderiv ℝ ψ x-fderiv ℝ ψ z)
      _ ≤ _ := add_le_add (hclose' x hx)
        ((hDψ x hx z hz).trans (mul_le_mul_of_nonneg_left hdist hL))
  have hJ : abs (abs (fderiv ℝ φ x).det - abs (fderiv ℝ ψ z).det) ≤ K*(D₁+L*(2*D₀)) :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans
      ((hKL _ _ (hboundφ x hx) (hboundψ z hz)).trans (mul_le_mul_of_nonneg_left hD hK))
  unfold frozenPushDensity
  simp only [hIx,hIz]
  exact frozen_jacobian_quotient _ _ _ _ d B _ _ hd (hdetφ x hx) (hdetψ z hz) hB
    (hb z hz) ((hb' x hx z hz).trans (mul_le_mul_of_nonneg_left hdist hL)) hJ

end ChaosF.S6
