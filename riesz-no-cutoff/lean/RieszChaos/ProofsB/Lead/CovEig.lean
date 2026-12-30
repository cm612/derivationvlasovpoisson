module

public import RieszChaos.ProofsB.Lead.CovBasic
public import RieszChaos.Infra.TraceLog

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProductSpace

universe u

/-- Eigenbasis of a self-adjoint Hilbert--Schmidt operator `J`: an orthonormal basis
`e` with `J e_i = μ_i e_i`, `∑ μ_i² = ‖J‖_HS²`. -/
theorem cov_eig {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (J : H →L[ℝ] H) (hsa : IsSelfAdjoint J) (hJ : IsHilbertSchmidt J) :
    ∃ (ι : Type u) (e : HilbertBasis ι ℝ H) (μ : ι → ℝ), (∀ i, J (e i) = μ i • e i) ∧
      Summable (fun i => μ i ^ 2) ∧ ∑' i, μ i ^ 2 = hsNorm J hJ ^ 2 := by
  set c : ℝ := 1 / (2 * (‖J‖ + 1)) with hcdef
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hcJ : c * ‖J‖ ≤ 1 / 2 := by
    rw [hcdef, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg J]
  have hJb : ∀ x : H, |⟪J x, x⟫_ℝ| ≤ ‖J‖ * ‖x‖ ^ 2 := by
    intro x
    calc |⟪J x, x⟫_ℝ| ≤ ‖J x‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖J‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (J.le_opNorm x) (norm_nonneg _)
      _ = ‖J‖ * ‖x‖ ^ 2 := by ring
  have hpos : IsStrictlyPositive (1 + c • J) := by
    intro x hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hexp : ⟪(1 + c • J) x, x⟫_ℝ = ‖x‖ ^ 2 + c * ⟪J x, x⟫_ℝ := by
      simp [inner_add_left, inner_smul_left]
    rw [hexp]
    have h1 := abs_le.1 (hJb x)
    have h2 : c * ‖J‖ * ‖x‖ ^ 2 ≤ 1 / 2 * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcJ (sq_nonneg _)
    have h3 : -(c * (‖J‖ * ‖x‖ ^ 2)) ≤ c * ⟪J x, x⟫_ℝ := by
      have := mul_le_mul_of_nonneg_left h1.1 hc0.le
      linarith
    have : 0 < ‖x‖ ^ 2 := by positivity
    nlinarith
  have hsc : IsSelfAdjoint (c • J) := by
    unfold IsSelfAdjoint at hsa ⊢
    simp [hsa]
  have hcHS : IsHilbertSchmidt (c • J) := isHilbertSchmidt_smul J hJ c
  obtain ⟨res⟩ := exists_hasSpectralResolution (c • J) hcHS hsc hpos
  have hne : c ≠ 0 := hc0.ne'
  have heig : ∀ i, J (res.b i) = (res.lam i / c) • res.b i := by
    intro i
    have h := res.eigen i
    rw [show ∀ x : H, (c • J) x = c • J x from fun _ => rfl] at h
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hn1 : ∀ i, ‖res.b i‖ = 1 := fun i => res.b.orthonormal.1 i
  have hnorm : ∀ i, ‖J (res.b i)‖ ^ 2 = (res.lam i / c) ^ 2 := by
    intro i
    rw [heig i, norm_smul, hn1 i, mul_one, Real.norm_eq_abs, sq_abs]
  have hsum : Summable fun i => ‖J (res.b i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hJ res.b
  have hsum' : Summable fun i => (res.lam i / c) ^ 2 := by
    simpa only [hnorm] using hsum
  refine ⟨res.ι, res.b, fun i => res.lam i / c, heig, hsum', ?_⟩
  have htsum : ∑' i, (res.lam i / c) ^ 2 = ∑' i, ‖J (res.b i)‖ ^ 2 :=
    tsum_congr (fun i => (hnorm i).symm)
  rw [htsum, ← hsNorm_sq_eq_tsum_basis res.b hJ]

/-- The Volterra-type operator `J_t = K_t + K_t^*` is self-adjoint. -/
theorem cov_famJ_isSelfAdjoint {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : ℝ → H →L[ℝ] H) (t : ℝ) : IsSelfAdjoint (famJ T t) := by
  unfold famJ IsSelfAdjoint
  rw [star_add, ← ContinuousLinearMap.star_eq_adjoint, star_star, add_comm]

end RieszChaos.ProofsB
