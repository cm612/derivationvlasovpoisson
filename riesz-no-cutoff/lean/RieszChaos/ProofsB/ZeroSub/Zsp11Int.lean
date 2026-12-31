module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Lin

/-!
# zsp_11: integrability of weighted kernel products on `μ ⊗ μ` and of rows
-/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

variable {α : ℝ}

theorem zsp11_pair_int {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ} (hS : Zsp11Setting α F I)
    (hα0 : 0 < α) (hα3 : α < 3) {q1 q2 : ℝ} (h10 : 0 ≤ q1) (h11 : q1 < 1)
    (h20 : 0 ≤ q2) (h21 : q2 < 1) (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ I) :
    Integrable (fun p : Phase × Phase => F N s p.1 ^ (-q1) *
        (F N s p.2 ^ (-q2) * ‖RieszChaos.rieszKernel α (p.1.1 - p.2.1)‖))
      ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)) := by
  haveI := hS.prob N hN s hs
  obtain ⟨Cr, _, hCr⟩ := zsp11_row_int hS hα0 hα3 h20 h21
  obtain ⟨Cw, _, hCw⟩ := zsp11_weight_int hS h10 h11
  have hF : Measurable (F N s) := (hS.smooth N hN s hs).continuous.measurable
  have hK : Measurable (fun p : Phase × Phase => RieszChaos.rieszKernel α (p.1.1 - p.2.1)) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hmeas : Measurable (fun p : Phase × Phase => F N s p.1 ^ (-q1) *
      (F N s p.2 ^ (-q2) * ‖RieszChaos.rieszKernel α (p.1.1 - p.2.1)‖)) :=
    ((hF.comp measurable_fst).pow_const _).mul
      (((hF.comp measurable_snd).pow_const _).mul hK.norm)
  refine zsp11_prod_integrable (g := fun z z' => F N s z ^ (-q1) *
      (F N s z' ^ (-q2) * ‖RieszChaos.rieszKernel α (z.1 - z'.1)‖))
    (A := fun z => Cr * F N s z ^ (-q1)) hmeas ?_ ?_ ?_ ?_
  · intro z z'
    exact mul_nonneg (Real.rpow_nonneg (hS.pos N hN s hs z).le _)
      (mul_nonneg (Real.rpow_nonneg (hS.pos N hN s hs z').le _) (norm_nonneg _))
  · intro z
    exact ((hCr N hN s hs z.1).1).const_mul _
  · intro z
    have hint := (hCr N hN s hs z.1).2
    rw [integral_const_mul]
    calc F N s z ^ (-q1) * ∫ w, F N s w ^ (-q2) * ‖RieszChaos.rieszKernel α (z.1 - w.1)‖
          ∂(vlasovMeasure (F N) s)
        ≤ F N s z ^ (-q1) * Cr := mul_le_mul_of_nonneg_left hint
            (Real.rpow_nonneg (hS.pos N hN s hs z).le _)
      _ = Cr * F N s z ^ (-q1) := mul_comm _ _
  · exact ((hCw N hN s hs).1).const_mul Cr

end RieszChaos.ProofsB
