module

public import RieszChaos.ProofsB.SchattenReduction
public import RieszChaos.Proofs.HSell

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open RieszChaos RieszChaos.ProofsB

namespace RieszChaos.LimAbs

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem lim_hsInner_abs {ι : Type*} (b : HilbertBasis ι ℝ E) {U V : E →L[ℝ] E}
    (hU : IsHilbertSchmidt U) (hV : IsHilbertSchmidt V) :
    |hsInner b U V| ≤ hsNorm U hU * hsNorm V hV :=
  hsInner_cauchy_schwarz b hU hV

theorem lim_hsInner_neg_left {ι : Type*} (b : HilbertBasis ι ℝ E) (U V : E →L[ℝ] E) :
    hsInner b (-U) V = -hsInner b U V := by
  unfold hsInner
  rw [← tsum_neg]
  congr 1
  funext i
  simp [inner_neg_left]

theorem lim_hsInner_neg_right {ι : Type*} (b : HilbertBasis ι ℝ E) (U V : E →L[ℝ] E) :
    hsInner b U (-V) = -hsInner b U V := by
  unfold hsInner
  rw [← tsum_neg]
  congr 1
  funext i
  simp [inner_neg_right]

theorem lim_inner_perturb {ι : Type*} (b : HilbertBasis ι ℝ E)
    {J E₁ J' E₂ A A' : E →L[ℝ] E}
    (hJ : IsHilbertSchmidt J) (hE₁ : IsHilbertSchmidt E₁)
    (hJ' : IsHilbertSchmidt J') (hE₂ : IsHilbertSchmidt E₂)
    (hA : A = -J + E₁) (hA' : A' = -J' + E₂) :
    |hsInner b A A' - hsInner b J J'|
      ≤ hsNorm E₁ hE₁ * hsNorm J' hJ' + hsNorm J hJ * hsNorm E₂ hE₂
        + hsNorm E₁ hE₁ * hsNorm E₂ hE₂ := by
  have hnJ := RieszChaos.Proofs.hl_isHilbertSchmidt_neg hJ
  have hnJ' := RieszChaos.Proofs.hl_isHilbertSchmidt_neg hJ'
  have hW : IsHilbertSchmidt (-J' + E₂) := RieszChaos.Proofs.hl_isHilbertSchmidt_add hnJ' hE₂
  have hV : IsHilbertSchmidt (-J) := hnJ
  have hexp : hsInner b A A' = hsInner b J J' - hsInner b J E₂ - hsInner b E₁ J'
      + hsInner b E₁ E₂ := by
    rw [hA, hA', hsInner_add_left b hnJ hE₁ hW, hsInner_add_right b hnJ hnJ' hE₂,
      hsInner_add_right b hE₁ hnJ' hE₂, lim_hsInner_neg_left, lim_hsInner_neg_right,
      lim_hsInner_neg_left, lim_hsInner_neg_right]
    ring
  rw [hexp]
  have h1 := lim_hsInner_abs b hJ hE₂
  have h2 := lim_hsInner_abs b hE₁ hJ'
  have h3 := lim_hsInner_abs b hE₁ hE₂
  have key : hsInner b J J' - hsInner b J E₂ - hsInner b E₁ J' + hsInner b E₁ E₂
      - hsInner b J J' = -hsInner b J E₂ - hsInner b E₁ J' + hsInner b E₁ E₂ := by ring
  rw [key, show -hsInner b J E₂ - hsInner b E₁ J' + hsInner b E₁ E₂
      = -hsInner b J E₂ + -hsInner b E₁ J' + hsInner b E₁ E₂ by ring]
  have t1 := abs_add_three (-hsInner b J E₂) (-hsInner b E₁ J') (hsInner b E₁ E₂)
  rw [abs_neg, abs_neg] at t1
  linarith

end RieszChaos.LimAbs
