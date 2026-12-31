module

public import RieszChaos.ProofsB.Cut.MarkAddNorm
public import RieszChaos.ProofsB.M3.MomentTransfer

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- Supremum bounds on the three added jets, in the units of the
unweighted and force-weighted M3 rows. -/
structure cut_mark_add_sizes (a : MidScales) (N : ℕ) (W C g H M : ℝ) : Prop where
  grad_mass : g ≤ C*midD a N
  grad_square : g ≤ C*midG a N
  grad_weighted : g*W ≤ C*(a.r N)^a.d
  hess_mass : H ≤ C*midM1 a N
  hess_square : H ≤ C*midM2 a N
  hess_weighted : H*W ≤ C*a.h N*(a.r N)^(-1+a.d)
  third_mass : M ≤ C*(a.h N/a.r N)*midM1 a N
  third_square : M ≤ C*(a.h N/a.r N)*midM2 a N

set_option maxHeartbeats 700000 in
/-- Every numerical M3 row for the marked gradient and its first two
derivatives is stable under a bounded one-mark addition. It also
covers the numerical rows used in the E2 marked estimates. -/
theorem cut_mark_add_moment_rows
    {μ : Measure Phase} [IsProbabilityMeasure μ] {α : ℝ} {a : MidScales} {N : ℕ}
    {Q C W bg bH bM : ℝ} (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hbg : 0 ≤ bg) (hbH : 0 ≤ bH) (hbM : 0 ≤ bM)
    (hr : 0 < a.r N) (hh : 0 ≤ a.h N)
    {g H M ĝ Ĥ M' : Phase → Phase → ℝ}
    (hg : ∀ i j, 0 ≤ g i j) (hH : ∀ i j, 0 ≤ H i j) (hM : ∀ i j, 0 ≤ M i j)
    (hĝ : ∀ i j, 0 ≤ ĝ i j) (hĤ : ∀ i j, 0 ≤ Ĥ i j) (hM' : ∀ i j, 0 ≤ M' i j)
    (hIg : ∀ i, Integrable (fun j => g i j^2) μ)
    (hIH : ∀ i, Integrable (fun j => H i j^2) μ)
    (hIM : ∀ i, Integrable (fun j => M i j^2) μ)
    (hIMcol : ∀ j, Integrable (fun i => M i j) μ)
    (hgdom : ∀ i j, ĝ i j ≤ g i j+bg) (hHdom : ∀ i j, Ĥ i j ≤ H i j+bH)
    (hMdom : ∀ i j, M' i j ≤ M i j+bM)
    (hforce : ∀ ζ : Pos, (∫⁻ j, ENNReal.ofReal ‖rieszKernel α (position j-ζ)‖ ∂μ) ≤ ENNReal.ofReal W)
    (hb : cut_mark_add_sizes a N W C bg bH bM)
    (H₀ : mthree_moment_jets μ α g H M a N Q) :
    mthree_moment_jets μ α ĝ Ĥ M' a N (2*(Q+C)) := by
  have hlin {S b : ℝ} (hS : 0 ≤ S) (hb : b ≤ C*S) :
      Q*S+b ≤ (2*(Q+C))*S := by
    nlinarith only [hb,mul_nonneg hQ hS,mul_nonneg hC hS]
  have hsq {S b : ℝ} (hS : 0 ≤ S) (hb : b ≤ C*S) :
      2*(Q*S+b) ≤ (2*(Q+C))*S := by linarith only [hb]
  have hK (ζ : Pos) : Measurable (fun j : Phase => ‖rieszKernel α (position j-ζ)‖) :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp (measurable_fst.sub measurable_const)).norm
  have hd : 0 ≤ midD a N := by unfold midD; positivity
  have hg₂ : 0 ≤ midG a N := by unfold midG; positivity
  have h₁ : 0 ≤ midM1 a N := by unfold midM1; positivity
  have h₂ : 0 ≤ midM2 a N := by unfold midM2; positivity
  have ht : 0 ≤ a.h N/a.r N := div_nonneg hh hr.le
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact (cut_mark_add_lintegral (hg i) (mul_nonneg hQ hd) hbg (hgdom i) (H₀.grad_mass i)).trans
      (ENNReal.ofReal_le_ofReal (hlin hd hb.grad_mass))
  · intro i
    exact (cut_mark_add_square (hĝ i) (hg i) (mul_nonneg hQ hg₂) hbg (hIg i)
      (hgdom i) (H₀.grad_square i)).trans
      (pow_le_pow_left₀ (by positivity) (hsq hg₂ hb.grad_square) 2)
  · intro i ζ
    exact (cut_mark_add_weighted (hg i) (fun _ => norm_nonneg _) (hK ζ)
      (by positivity) hbg hW (hgdom i) (H₀.grad_weighted i ζ) (hforce ζ)).trans
      (ENNReal.ofReal_le_ofReal (hlin (by positivity) hb.grad_weighted))
  · intro i
    exact (cut_mark_add_lintegral (hH i) (mul_nonneg hQ h₁) hbH (hHdom i) (H₀.hess_mass i)).trans
      (ENNReal.ofReal_le_ofReal (hlin h₁ hb.hess_mass))
  · intro j
    exact (cut_mark_add_lintegral (fun i => hH i j) (mul_nonneg hQ h₁) hbH (fun i => hHdom i j)
      (H₀.hess_column j)).trans (ENNReal.ofReal_le_ofReal (hlin h₁ hb.hess_mass))
  · intro i
    exact (cut_mark_add_square (hĤ i) (hH i) (mul_nonneg hQ h₂) hbH (hIH i)
      (hHdom i) (H₀.hess_square i)).trans
      (pow_le_pow_left₀ (by positivity) (hsq h₂ hb.hess_square) 2)
  · intro i ζ
    have hp := cut_mark_add_weighted (hH i) (fun _ => norm_nonneg _) (hK ζ)
      (show 0 ≤ Q*a.h N*(a.r N)^(-1+a.d) by positivity) hbH hW (hHdom i)
      (by simpa only [mul_comm (H _ _)] using H₀.hess_weighted i ζ) (hforce ζ)
    refine (by simpa only [mul_comm (Ĥ _ _)] using hp :
      (∫⁻ j, ENNReal.ofReal (‖rieszKernel α (position j-ζ)‖*Ĥ i j) ∂μ) ≤ _).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc Q, mul_assoc (2*(Q+C))]
    exact hlin (by positivity) (by simpa only [mul_assoc] using hb.hess_weighted)
  · intro i
    refine (cut_mark_add_lintegral (hM i) (show 0 ≤ Q*(a.h N/a.r N)*midM1 a N by positivity)
      hbM (hMdom i) (H₀.third_mass i)).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [mul_assoc] using hlin (mul_nonneg ht h₁) (by simpa only [mul_assoc] using hb.third_mass)
  · intro j
    refine (cut_mark_add_integral (fun i => hM' i j) (hIMcol j) (fun i => hMdom i j)
      (H₀.third_column j)).trans ?_
    simpa only [mul_assoc] using hlin (mul_nonneg ht h₁) (by simpa only [mul_assoc] using hb.third_mass)
  · intro i
    refine (cut_mark_add_square (hM' i) (hM i) (show 0 ≤ Q*(a.h N/a.r N)*midM2 a N by positivity)
      hbM (hIM i) (hMdom i) (H₀.third_square i)).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    simpa only [mul_assoc] using hsq (mul_nonneg ht h₂) (by simpa only [mul_assoc] using hb.third_square)

end RieszChaos.ProofsB
