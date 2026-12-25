module

public import RieszChaos.ProofsB.SoftShellBound
public import RieszChaos.ProofsB.ExactCoulombCutoffL1

/-! # The actual cutoff kernel and the diagonal score-difference envelope -/

@[expose] public section
namespace RieszChaos.ProofsB
open scoped InnerProductSpace RealInnerProductSpace

/-- The smooth cutoff at distance (d) is bounded by the profile used in the
two-time Coulomb convolution. -/
theorem dense_regularised_radial_envelope {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {d : ℝ} (hd : 0<d) (y : Pos) :
    ‖regularisedKernel 2 χ d y‖ ≤ 4*((d+‖y‖)^2)⁻¹ := by
  by_cases hy : ‖y‖ ≤ d
  · rw [regularisedKernel_eq_zero_of_norm_le hχ hd hy, norm_zero]
    positivity
  · have hy' : 0<‖y‖ := hd.trans (lt_of_not_ge hy)
    have hp : 0 < (d+‖y‖)^2 := by positivity
    calc
      _ ≤ ‖y‖ ^ (-2:ℝ) := norm_regularisedKernel_two_le hχ hd y
      _ = (‖y‖^2)⁻¹ := by rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
      _ ≤ _ := by
        rw [show 4*((d+‖y‖)^2)⁻¹ = 4/(d+‖y‖)^2 by ring, inv_eq_one_div]
        apply (div_le_div_iff₀ (sq_pos_of_pos hy') hp).2
        have hs : (d+‖y‖)^2 ≤ (2*‖y‖)^2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [le_of_not_ge hy]) 2
        nlinarith only [hs]

/-- In the symmetrised force the same-velocity score gap multiplies one
Coulomb force. The centring field and separations greater than the
velocity aperture contribute only a uniform bounded term. -/
theorem dense_diagonal_kernel_envelope {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {d ξ B E D : ℝ} (hd : 0<d) (hξ : 0<ξ) (hB : 0≤B) (hE : 0≤E) (hD : 0≤D)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase)
    (hψ : ‖velocityScore f s (Φ s 0 z)‖ ≤ B)
    (hψ' : ‖velocityScore f s (Φ s 0 z')‖ ≤ B)
    (hE₁ : ‖regularisedRieszField 2 χ d f s (Φ s 0 z).1‖ ≤ E)
    (hE₂ : ‖regularisedRieszField 2 χ d f s (Φ s 0 z').1‖ ≤ E)
    (hsmall : ‖(Φ s 0 z).1-(Φ s 0 z').1‖ ≤ ξ →
      ‖velocityScore f s (Φ s 0 z)-velocityScore f s (Φ s 0 z')‖ ≤ D*ξ) :
    |bKernel (regularisedPulledBackKernel 2 χ d f Φ) s z z'| ≤
      4*D*ξ*((d+‖(Φ s 0 z).1-(Φ s 0 z').1‖)^2)⁻¹ + (2*B*E+2*B*(ξ^2)⁻¹) := by
  let a := velocityScore f s (Φ s 0 z)
  let a' := velocityScore f s (Φ s 0 z')
  let x := (Φ s 0 z).1
  let x' := (Φ s 0 z').1
  let K := regularisedKernel 2 χ d
  let F := regularisedRieszField 2 χ d f s
  have hab : bKernel (regularisedPulledBackKernel 2 χ d f Φ) s z z' =
      ⟪a-a',K (x-x')⟫_ℝ - ⟪a,F x⟫_ℝ - ⟪a',F x'⟫_ℝ := by
    unfold bKernel symmetrisedKernel transposedKernel regularisedPulledBackKernel
      regularisedLinearisedKernel regularisedForceKernel
    change ⟪a,K (x-x')-F x⟫_ℝ + ⟪a',K (x'-x)-F x'⟫_ℝ = _
    rw [show x'-x = -(x-x') by abel, show K (-(x-x')) = -K (x-x') from
      regularisedKernel_neg hχ hd.le _, inner_sub_right, inner_sub_right, inner_neg_right, inner_sub_left]
    ring
  have h1 : |⟪a,F x⟫_ℝ| ≤ B*E := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hψ hE₁ (norm_nonneg _) hB)
  have h2 : |⟪a',F x'⟫_ℝ| ≤ B*E := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hψ' hE₂ (norm_nonneg _) hB)
  have hk : |⟪a-a',K (x-x')⟫_ℝ| ≤
      4*D*ξ*((d+‖x-x'‖)^2)⁻¹+2*B*(ξ^2)⁻¹ := by
    apply (abs_real_inner_le_norm _ _).trans
    by_cases hnear : ‖x-x'‖ ≤ ξ
    · have hh := mul_le_mul (hsmall hnear) (dense_regularised_radial_envelope hχ hd (x-x'))
        (norm_nonneg _) (mul_nonneg hD hξ.le)
      nlinarith only [hh,show 0 ≤ 2*B*(ξ^2)⁻¹ by positivity]
    · have hx : ξ≤‖x-x'‖ := le_of_not_ge hnear
      have hka : ‖K (x-x')‖ ≤ (ξ^2)⁻¹ := by
        refine (norm_regularisedKernel_two_le hχ hd _).trans ?_
        rw [Real.rpow_neg (norm_nonneg _),Real.rpow_two]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hξ.le hx 2)
      have ha : ‖a-a'‖ ≤ 2*B := (norm_sub_le _ _).trans (by linarith [hψ,hψ'])
      have hh := mul_le_mul ha hka (norm_nonneg _) (by positivity : 0≤2*B)
      exact hh.trans (le_add_of_nonneg_left (by positivity))
  rw [hab]
  have htriangle : |⟪a-a',K (x-x')⟫_ℝ-⟪a,F x⟫_ℝ-⟪a',F x'⟫_ℝ| ≤
      |⟪a-a',K (x-x')⟫_ℝ|+|⟪a,F x⟫_ℝ|+|⟪a',F x'⟫_ℝ| :=
    (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
  exact htriangle.trans (by change _ ≤ 4*D*ξ*((d+‖x-x'‖)^2)⁻¹ + _; linarith)

end RieszChaos.ProofsB
