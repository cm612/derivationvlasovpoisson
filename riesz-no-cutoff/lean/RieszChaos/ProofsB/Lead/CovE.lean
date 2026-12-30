module

public import RieszChaos.ProofsB.Lead.CovL

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProductSpace

universe u

/-- Part (1c): `A_t + J_t` is Hilbert--Schmidt with HS norm `≤ 3 M² t²`. -/
theorem cov_E_hs {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T U : ℝ → H →L[ℝ] H} {τ M K w : ℝ} (F : LeadFamily T U τ M K w)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) :
    ∃ h : IsHilbertSchmidt (famA U t + famJ T t), hsNorm _ h ≤ 3 * M ^ 2 * t ^ 2 := by
  obtain ⟨hL, hLb⟩ := cov_L_hs F ht0 htτ
  have hmem : t ∈ Icc (0:ℝ) τ := ⟨ht0, htτ⟩
  have hM : 0 ≤ M := by linarith [F.one_le]
  obtain ⟨hX, hXb⟩ := F.X_four t hmem
  obtain ⟨hXa, hXab⟩ := F.X_four_adj t hmem
  obtain ⟨hcomp, hcompb⟩ := schatten4_comp_hs hXa hX
  have hcn := hcompb hcomp
  have hXn := schatten4Norm_nonneg _ hXa
  have hprod : schatten4Norm (ContinuousLinearMap.adjoint (U t - 1)) hXa *
      schatten4Norm (U t - 1) hX ≤ (M * t) * (M * t) :=
    mul_le_mul hXab hXb (schatten4Norm_nonneg _ hX) (mul_nonneg hM ht0)
  have hcomp_le : hsNorm (ContinuousLinearMap.adjoint (U t - 1) ∘L (U t - 1)) hcomp ≤
      M ^ 2 * t ^ 2 := by
    have := le_trans hcn hprod
    nlinarith [this]
  have hLa : IsHilbertSchmidt (ContinuousLinearMap.adjoint ((U t - 1) + famK T t)) :=
    ps_isHilbertSchmidt_adjoint _ hL
  have hadj : hsNorm (ContinuousLinearMap.adjoint ((U t - 1) + famK T t)) hLa =
      hsNorm ((U t - 1) + famK T t) hL := hsNorm_adjoint_eq _ hL
  have hLL : IsHilbertSchmidt ((U t - 1) + famK T t +
      ContinuousLinearMap.adjoint ((U t - 1) + famK T t)) :=
    RieszChaos.Proofs.hl_isHilbertSchmidt_add hL hLa
  have hE' : IsHilbertSchmidt (((U t - 1) + famK T t +
      ContinuousLinearMap.adjoint ((U t - 1) + famK T t)) +
      ContinuousLinearMap.adjoint (U t - 1) ∘L (U t - 1)) :=
    RieszChaos.Proofs.hl_isHilbertSchmidt_add hLL hcomp
  have hn1 := hsNorm_add_le hL hLa hLL
  have hn2 := hsNorm_add_le hLL hcomp hE'
  have hEq : famA U t + famJ T t = (((U t - 1) + famK T t +
      ContinuousLinearMap.adjoint ((U t - 1) + famK T t)) +
      ContinuousLinearMap.adjoint (U t - 1) ∘L (U t - 1)) := famA_add_famJ T U t
  rw [hEq]
  refine ⟨hE', ?_⟩
  rw [hadj] at hn1
  have hM2 : 0 ≤ M ^ 2 * t ^ 2 := by positivity
  nlinarith [hn1, hn2, hLb, hcomp_le, hM2]

end RieszChaos.ProofsB
