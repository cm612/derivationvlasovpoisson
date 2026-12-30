module

public import RieszChaos.ProofsB.ZeroSub.ZstReferenceOperator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Norm-continuity of square-integrable kernel families with a common majorant -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace RieszChaos.ProofsB

theorem zst_lp_continuousOn_dom {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set ℝ} {K : ℝ → X → ℝ} {F : ℝ → Lp ℝ 2 μ}
    (hF : ∀ t ∈ S, (F t : X → ℝ) =ᵐ[μ] K t)
    (hm : ∀ t ∈ S, AEStronglyMeasurable (K t) μ)
    (hc : ∀ x, ContinuousOn (fun t => K t x) S)
    {B : X → ℝ} (hB : MemLp B 2 μ) (hb : ∀ t ∈ S, ∀ x, ‖K t x‖ ≤ B x) :
    ContinuousOn F S := by
  intro t ht
  show Tendsto F (𝓝[S] t) (𝓝 (F t))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq (s : ℝ) (hs : s ∈ S) :
      ‖F s - F t‖ ^ 2 = ∫ x, (K s x - K t x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F s) (F t), hF s hs, hF t ht] with x h1 h2 h3
    rw [h1]
    simp only [Pi.sub_apply, h2, h3, RCLike.inner_apply, conj_trivial]
    ring
  have hlim : Tendsto (fun s => ∫ x, (K s x - K t x) ^ 2 ∂μ) (𝓝[S] t) (𝓝 0) := by
    have hmeas : ∀ᶠ s in 𝓝[S] t,
        AEStronglyMeasurable (fun x => (K s x - K t x) ^ 2) μ :=
      (show ∀ᶠ s in 𝓝[S] t, s ∈ S from self_mem_nhdsWithin).mono fun s hs => ((hm s hs).sub (hm t ht)).pow 2
    have hbd : ∀ᶠ s in 𝓝[S] t, ∀ᵐ x ∂μ, ‖(K s x - K t x) ^ 2‖ ≤ (2 * B x) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine ae_of_all _ fun x => ?_
      have hdiff : ‖K s x - K t x‖ ≤ 2 * B x :=
        (norm_sub_le _ _).trans (by linarith [hb s hs x, hb t ht x])
      simpa only [norm_pow] using pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    have hi : Integrable (fun x => (2 * B x) ^ 2) μ := (hB.const_mul _).integrable_sq
    have hp : ∀ᵐ x ∂μ, Tendsto (fun s => (K s x - K t x) ^ 2) (𝓝[S] t) (𝓝 (0 : ℝ)) :=
      ae_of_all _ fun x => by simpa using (((hc x t ht).sub_const (K t x)).pow 2)
    simpa using tendsto_integral_filter_of_dominated_convergence (fun x => (2 * B x)^2)
      hmeas hbd hi hp
  have hlim' := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at hlim'
  refine hlim'.congr' ((show ∀ᶠ s in 𝓝[S] t, s ∈ S from self_mem_nhdsWithin).mono fun s hs => ?_)
  change Real.sqrt (∫ x, (K s x - K t x)^2 ∂μ) = _
  rw [← hsq s hs, Real.sqrt_sq (norm_nonneg _)]

#print axioms zst_lp_continuousOn_dom

end RieszChaos.ProofsB
