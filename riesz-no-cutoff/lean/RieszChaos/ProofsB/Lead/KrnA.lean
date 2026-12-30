module

public import RieszChaos.ProofsB.Lead.FamDefs
public import RieszChaos.ProofsB.Lead.KrnHS
public import RieszChaos.ProofsB.ExactCoulombIdentityTrace

/-! # The regularised operator `A_t` of the exact Coulomb setup (Theorem 3)

For `D : ExactCoulombSetup σ T0 χ f`, `N ≥ 1` and `t ∈ softTimeInterval T0`:
`famA (Ud N · 0) t = A_t_R (Ud N) t`, the kernel `-Pkernel N 0 t` represents
`A_t_R (Ud N) t`, the kernel is in `L²(μ × μ)` for `μ = vlasovMeasure f 0`, and
`A_t_R (Ud N) t` is Hilbert–Schmidt. -/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProduct

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Negation of a represented operator is represented by the negated kernel. -/
theorem krn_represents_neg {μ : Measure Phase} {K : Phase → Phase → ℝ}
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    RepresentsIntegralOperator (fun z z' => - K z z') (-T) := by
  intro f
  filter_upwards [hT f, Lp.coeFn_neg (T f)] with x h1 h2
  rw [show (-T) f = -(T f) from rfl, h2, Pi.neg_apply, h1, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [neg_mul])

/-- **Theorem 3.** The regularised operator `A_t` of the exact Coulomb setup. -/
theorem krn_A {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    famA (fun s => D.ops.Ud N s 0) t = A_t_R (D.ops.Ud N) t ∧
    RepresentsIntegralOperator (fun z z' => - D.ops.Pkernel N 0 t z z') (A_t_R (D.ops.Ud N) t) ∧
    MemLp (Function.uncurry (D.ops.Pkernel N 0 t)) 2
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ∧
    IsHilbertSchmidt (A_t_R (D.ops.Ud N) t) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := ec_isProbabilityMeasure_vlasovMeasure_zero D
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, D.base.hT0.le⟩
  obtain ⟨C, _hC0, hC⟩ := D.ops.Pkernel_bounded
  have hcont : Continuous (fun p : Phase × Phase => D.ops.Pkernel N 0 t p.1 p.2) :=
    (D.ops.Pkernel_phase_contDiff N 0 h0 t ht).continuous
  have hMem : MemLp (Function.uncurry (D.ops.Pkernel N 0 t)) 2
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    MemLp.of_bound hcont.aestronglyMeasurable (C / softCutoffScale σ N)
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]
        exact hC N hN 0 h0 t ht p.1 p.2)
  have hrep : RepresentsIntegralOperator (fun z z' => - D.ops.Pkernel N 0 t z z')
      (A_t_R (D.ops.Ud N) t) :=
    krn_represents_neg (D.ops.Pkernel_rep N 0 h0 t ht)
  have hHSK : IsHilbertSchmidtKernel (vlasovMeasure f 0)
      (fun z z' => - D.ops.Pkernel N 0 t z z') := hMem.neg
  refine ⟨?_, hrep, hMem, isHilbertSchmidt_of_representsIntegralOperator_proof hHSK hrep⟩
  unfold famA A_t_R P_R
  rw [neg_sub]

end RieszChaos.ProofsB
