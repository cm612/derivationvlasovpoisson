module

public import RieszChaos.Proofs.KernelAdjoint
public import RieszChaos.Setting.Linearised

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

local notation "μ" => vlasovMeasure f 0

set_option maxHeartbeats 100000 in
/-- The bilinear pairing with the symmetrised generator is the integral against its kernel. -/
theorem varSup_inner_bs (D : LinearisedPropagatorData α T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T)
    (g k : Lp ℝ 2 μ) :
    inner ℝ g (b_s D.Tfam s k) =
      ∫ p : Phase × Phase, bKernel (pulledBackKernel α f D.Φ) s p.1 p.2 *
        (k : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1 ∂(Measure.prod μ μ) := by
  set K : Phase → Phase → ℝ := pulledBackKernel α f D.Φ s
  have hSch := D.kernel_schur s hs
  have hrep : RepresentsIntegralOperator K (D.Tfam s) := D.propagator.represents s hs
  have hI : ∀ a b : Lp ℝ 2 μ, Integrable (fun p : Phase × Phase => K p.1 p.2 * (a : Phase → ℝ) p.2 *
      (b : Phase → ℝ) p.1) (Measure.prod μ μ) :=
    fun a b => RieszChaos.Proofs.op_integrable_schur_mul hSch.measurable hSch.row hSch.column a b
  -- first summand: ⟪g, T k⟫
  have h1 : inner ℝ g (D.Tfam s k) = ∫ p : Phase × Phase, K p.1 p.2 * (k : Phase → ℝ) p.2 *
      (g : Phase → ℝ) p.1 ∂(Measure.prod μ μ) := by
    rw [real_inner_comm]
    exact RieszChaos.Proofs.op_inner_eq_integral hrep k g (hI k g)
  -- second summand: ⟪g, T^* k⟫ = ⟪T g, k⟫
  have hsw : ∫ p : Phase × Phase, K p.2 p.1 * (g : Phase → ℝ) p.1 * (k : Phase → ℝ) p.2
      ∂(Measure.prod μ μ) = ∫ p : Phase × Phase, K p.1 p.2 * (g : Phase → ℝ) p.2 * (k : Phase → ℝ) p.1
      ∂(Measure.prod μ μ) :=
    integral_prod_swap (fun q : Phase × Phase => K q.1 q.2 * (g : Phase → ℝ) q.2 * (k : Phase → ℝ) q.1)
  have h2 : inner ℝ g ((ContinuousLinearMap.adjoint (D.Tfam s)) k) = ∫ p : Phase × Phase,
      K p.2 p.1 * (k : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1 ∂(Measure.prod μ μ) := by
    rw [ContinuousLinearMap.adjoint_inner_right,
      RieszChaos.Proofs.op_inner_eq_integral hrep g k (hI g k), ← hsw]
    congr 1
    ext p
    ring
  have hI2 : Integrable (fun p : Phase × Phase => K p.2 p.1 * (k : Phase → ℝ) p.2 *
      (g : Phase → ℝ) p.1) (Measure.prod μ μ) := by
    refine ((hI g k).swap).congr (ae_of_all _ fun p => ?_)
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  have hb : b_s D.Tfam s k = D.Tfam s k + (ContinuousLinearMap.adjoint (D.Tfam s)) k := rfl
  rw [hb, inner_add_right, h1, h2, ← integral_add (hI k g) hI2]
  congr 1
  ext p
  simp only [bKernel, symmetrisedKernel, transposedKernel]
  ring

set_option maxHeartbeats 100000 in
/-- Integrating the generator in time gives the pairing against the integrated kernel. -/
theorem varSup_J_test_pairing [IsFiniteMeasure μ]
    (D : LinearisedPropagatorData α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {G K : Lp ℝ 2 μ} {φ ψ : Phase → ℝ}
    (hI : Integrable (fun q : ℝ × Phase × Phase =>
      bKernel (pulledBackKernel α f D.Φ) q.1 q.2.1 q.2.2 * ψ q.2.2 * φ q.2.1)
      ((volume.restrict (Ioc 0 t)).prod (Measure.prod μ μ)))
    (hGφ : (G : Phase → ℝ) =ᵐ[μ] φ) (hKψ : (K : Phase → ℝ) =ᵐ[μ] ψ) :
    inner ℝ G (J_t D.Tfam t K) = ∫ p, J_kernel (pulledBackKernel α f D.Φ) t p.1 p.2 * ψ p.2 * φ p.1
        ∂(Measure.prod μ μ) := by
  have ht0 : 0 ≤ t := ht.1
  have hsub : Set.uIcc 0 t ⊆ profileTimeInterval T := by
    rw [Set.uIcc_of_le ht0]
    exact fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩
  have hIb : IntervalIntegrable (fun s => b_s D.Tfam s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    have hT : ContinuousOn D.Tfam (Set.uIcc 0 t) := D.T_continuous.mono hsub
    exact hT.add (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hT)
  have h1 : inner ℝ G (J_t D.Tfam t K) = ∫ s in (0 : ℝ)..t, inner ℝ G (b_s D.Tfam s K) := by
    have hc := ((innerSL ℝ G).comp
      (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) K)).intervalIntegral_comp_comm hIb
    simpa [J_t] using hc.symm
  have h2 : ∀ s ∈ Set.uIcc 0 t, inner ℝ G (b_s D.Tfam s K) =
      ∫ p, bKernel (pulledBackKernel α f D.Φ) s p.1 p.2 * ψ p.2 * φ p.1
        ∂(Measure.prod μ μ) := by
    intro s hs
    rw [varSup_inner_bs D (hsub hs) G K]
    apply integral_congr_ae
    have e1 : ∀ᵐ p ∂(Measure.prod μ μ),
        (K : Phase → ℝ) p.2 = ψ p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hKψ
    have e2 : ∀ᵐ p ∂(Measure.prod μ μ),
        (G : Phase → ℝ) p.1 = φ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hGφ
    filter_upwards [e1, e2] with p hp1 hp2
    rw [hp1, hp2]
  rw [h1, intervalIntegral.integral_congr h2]
  rw [intervalIntegral.integral_of_le ht0, integral_integral_swap hI]
  congr 1
  ext p
  rw [J_kernel,intervalIntegral.integral_of_le ht0, integral_mul_const, integral_mul_const]


end RieszChaos.ProofsB
