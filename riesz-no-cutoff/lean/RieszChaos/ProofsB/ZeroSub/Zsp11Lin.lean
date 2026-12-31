module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Two
public import RieszChaos.ProofsB.ZeroSub.Zsp11Dens
public import RieszChaos.Proofs.Centring

/-!
# zsp_11: integrability of the linearised kernel against weighted products

For `N ≥ 1`, `s ∈ I`, with `μ = vlasovMeasure (F N) s`, the kernel
`linK(z,z') = linearisedKernel α (F N) s z z'` satisfies
`|linK(z,z')| ≤ C F(z)^(-1/512) (‖K(z.1 - z'.1)‖ + C_E)`. Products of this kernel with
`F(z)^(-q1) F(z')^(-q2)` are integrable on `μ ⊗ μ`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

variable {α : ℝ}

theorem zsp11_lin_bound {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ} (hS : Zsp11Setting α F I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ CE : ℝ, 0 ≤ CE ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ I, ∀ z z' : Phase,
      ‖linearisedKernel α (F N) s z z'‖ ≤
        C * F N s z ^ (-(1 / 512 : ℝ)) * (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE) := by
  obtain ⟨C, hC0, hC⟩ := hS.score
  obtain ⟨CE, hCE0, hCE⟩ := hS.field
  refine ⟨C, hC0, CE, hCE0, fun N hN s hs z z' => ?_⟩
  unfold linearisedKernel linearisedForceKernel
  have hw : ‖RieszChaos.rieszKernel α (z.1 - z'.1) - rieszField α (F N) s z.1‖ ≤
      ‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE := by
    have h1 := norm_sub_le (RieszChaos.rieszKernel α (z.1 - z'.1)) (rieszField α (F N) s z.1)
    have h2 := hCE N hN s hs z.1
    linarith
  calc ‖inner ℝ (velocityScore (F N) s z) (RieszChaos.rieszKernel α (z.1 - z'.1) -
        rieszField α (F N) s z.1)‖
      ≤ ‖velocityScore (F N) s z‖ * ‖RieszChaos.rieszKernel α (z.1 - z'.1) -
        rieszField α (F N) s z.1‖ := norm_inner_le_norm _ _
    _ ≤ (C * F N s z ^ (-(1 / 512 : ℝ))) * (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE) :=
        mul_le_mul (hC N hN s hs z) hw (norm_nonneg _)
          (mul_nonneg hC0 (Real.rpow_nonneg (hS.pos N hN s hs z).le _))
    _ = C * F N s z ^ (-(1 / 512 : ℝ)) * (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE) := rfl

theorem zsp11_lin_meas {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ} (hS : Zsp11Setting α F I)
    (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ I) :
    Measurable (fun p : Phase × Phase => linearisedKernel α (F N) s p.1 p.2) := by
  have hm1 : Measurable (fun p : Phase × Phase => p.1.1) := measurable_fst.comp measurable_fst
  have hm2 : Measurable (fun p : Phase × Phase => p.2.1) := measurable_fst.comp measurable_snd
  have hK : Measurable (fun p : Phase × Phase => RieszChaos.rieszKernel α (p.1.1 - p.2.1)) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp (hm1.sub hm2)
  have hE : Measurable (fun p : Phase × Phase => rieszField α (F N) s p.1.1) :=
    (hS.field_meas N hN s hs).comp hm1
  have hV : Measurable (fun p : Phase × Phase => velocityScore (F N) s p.1) :=
    (hS.score_meas N hN s hs).comp measurable_fst
  unfold linearisedKernel linearisedForceKernel
  exact hV.inner (hK.sub hE)

end RieszChaos.ProofsB
