module
public import RieszChaos.ProofsB.Lead.CovFinal
public import RieszChaos.ProofsB.Lead.MasLead
public import RieszChaos.Infra.TraceLog

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace InnerProduct

namespace RieszChaos.ProofsB

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma limA_isHS {T U : ℝ → H →L[ℝ] H} {τ M K w t : ℝ} (F : LeadFamily T U τ M K w)
    (ht : t ∈ Icc (0:ℝ) τ) (hJ : IsHilbertSchmidt (famJ T t)) :
    IsHilbertSchmidt (famA U t) := by
  obtain ⟨C, _, hC⟩ := lead_cov_remainder (H := H) M
  exact (hC T U τ K w F t ht).2.2.2 hJ

lemma limA_spec {T U : ℝ → H →L[ℝ] H} {τ M K w t : ℝ} (F : LeadFamily T U τ M K w)
    (ht : t ∈ Icc (0:ℝ) τ) (hJ : IsHilbertSchmidt (famJ T t)) :
    Nonempty (HasSpectralResolution (famA U t)) := by
  have hA := limA_isHS (H := H) F ht hJ
  have hprod : ContinuousLinearMap.adjoint (U t) ∘L U t = star (U t) * U t := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
  have hsa : IsSelfAdjoint (famA U t) := by
    unfold famA
    rw [hprod]
    exact (IsSelfAdjoint.star_mul_self (U t)).sub (IsSelfAdjoint.one _)
  have hpos : IsStrictlyPositive (1 + famA U t) := by
    intro x hx
    have hx' : (1 + famA U t) x = ContinuousLinearMap.adjoint (U t) (U t x) := by
      unfold famA
      simp
    rw [hx', ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hUx : 0 < ‖U t x‖ := by
      by_contra hc
      have h0 : ‖U t x‖ = 0 := le_antisymm (not_lt.mp hc) (norm_nonneg _)
      have := F.U_lower t ht x
      rw [h0, mul_zero] at this
      linarith
    exact pow_pos hUx 2
  exact exists_hasSpectralResolution _ hA hsa hpos

lemma limA_pointwise (M : ℝ) : ∃ G : ℝ, 0 ≤ G ∧ ∀ (T U : ℝ → H →L[ℝ] H) (τ K w t : ℝ)
    (F : LeadFamily T U τ M K w), t ∈ Icc (0:ℝ) τ → ∀ hJ : IsHilbertSchmidt (famJ T t),
    ∃ hA : IsHilbertSchmidt (famA U t),
      |RieszChaos.m (famA U t) - hsNorm (famJ T t) hJ ^ 2 / 4|
          ≤ G * (K * t ^ 3 + w * t ^ 2 * (hsNorm (famA U t) hA + hsNorm (famJ T t) hJ) + t ^ 4) ∧
      |hsNorm (famA U t) hA ^ 2 - hsNorm (famJ T t) hJ ^ 2|
          ≤ G * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ + t ^ 4) := by
  obtain ⟨Cm, hCm0, hm⟩ := lead_mass_expansion (H := H) M
  obtain ⟨Cc, hCc0, hc⟩ := lead_cov_remainder (H := H) M
  refine ⟨Cm + Cc, add_nonneg hCm0 hCc0, fun T U τ K w t F ht hJ => ?_⟩
  have hA := limA_isHS (H := H) F ht hJ
  refine ⟨hA, ?_, ?_⟩
  · obtain ⟨hA', hm'⟩ := hm T U τ K w t F ht (limA_spec (H := H) F ht hJ).some
    have h3 := (hc T U τ K w F t ht).2.2.1 hA hJ
    have hK3 : 0 ≤ K * t ^ 3 := mul_nonneg F.K_nonneg (pow_nonneg ht.1 3)
    have hw2 : 0 ≤ w * t ^ 2 := mul_nonneg F.w_nonneg (sq_nonneg t)
    have ha0 : 0 ≤ hsNorm (famA U t) hA := hsNorm_nonneg _ _
    have hb0 : 0 ≤ hsNorm (famJ T t) hJ := hsNorm_nonneg _ _
    have ht4 : 0 ≤ t ^ 4 := by positivity
    have hY2 : 0 ≤ K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ + t ^ 4 := by
      have := mul_nonneg hw2 hb0
      linarith
    have key : |RieszChaos.m (famA U t) - hsNorm (famJ T t) hJ ^ 2 / 4|
        ≤ |RieszChaos.m (famA U t) - hsNorm (famA U t) hA ^ 2 / 4|
          + |hsNorm (famA U t) hA ^ 2 - hsNorm (famJ T t) hJ ^ 2| / 4 := by
      have e : RieszChaos.m (famA U t) - hsNorm (famJ T t) hJ ^ 2 / 4
          = (RieszChaos.m (famA U t) - hsNorm (famA U t) hA ^ 2 / 4)
            + (hsNorm (famA U t) hA ^ 2 - hsNorm (famJ T t) hJ ^ 2) / 4 := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div]
      norm_num
    have hm'' : |RieszChaos.m (famA U t) - hsNorm (famA U t) hA ^ 2 / 4|
        ≤ Cm * (K * t ^ 3 + w * t ^ 2 * hsNorm (famA U t) hA + t ^ 4) := hm'
    have h3' : |hsNorm (famA U t) hA ^ 2 - hsNorm (famJ T t) hJ ^ 2|
        ≤ Cc * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ + t ^ 4) := h3
    have p1 := mul_nonneg hCm0 (mul_nonneg hw2 hb0)
    have p2 := mul_nonneg hCc0 (mul_nonneg hw2 ha0)
    have p3 := mul_nonneg hCc0 hY2
    have p4 := mul_nonneg hCm0 hY2
    have hdiv : |hsNorm (famA U t) hA ^ 2 - hsNorm (famJ T t) hJ ^ 2| / 4 ≤ Cc * (K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ + t ^ 4) / 4 := by
      linarith
    nlinarith [mul_nonneg hCm0 hK3, mul_nonneg hCm0 ht4, mul_nonneg hCc0 hK3, mul_nonneg hCc0 ht4]
  · obtain ⟨hA', hm'⟩ := hm T U τ K w t F ht (limA_spec (H := H) F ht hJ).some
    have h3 := (hc T U τ K w F t ht).2.2.1 hA hJ
    have hK3 : 0 ≤ K * t ^ 3 := mul_nonneg F.K_nonneg (pow_nonneg ht.1 3)
    have hw2 : 0 ≤ w * t ^ 2 := mul_nonneg F.w_nonneg (sq_nonneg t)
    have hb0 : 0 ≤ hsNorm (famJ T t) hJ := hsNorm_nonneg _ _
    have ht4 : 0 ≤ t ^ 4 := by positivity
    have hY2 : 0 ≤ K * t ^ 3 + w * t ^ 2 * hsNorm (famJ T t) hJ + t ^ 4 := by
      have := mul_nonneg hw2 hb0
      linarith
    have := mul_nonneg hCm0 hY2
    nlinarith

end RieszChaos.ProofsB
