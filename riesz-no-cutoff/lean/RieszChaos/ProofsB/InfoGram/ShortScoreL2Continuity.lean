module

public import RieszChaos.ProofsB.InfoGram.ShortScoreEvolutionFromRows
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Bounded time-continuous score representatives are continuous in L² -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

/-- The time continuity needed by the Bochner score equation follows
from dominated convergence in the fixed true initial law. -/
theorem infoGram_short_score_L2_continuity (μ : Measure Phase) [IsFiniteMeasure μ]
    {T M : ℝ} (hM : 0 ≤ M) (A : ℝ→Phase→ℝ) (w : ℝ→Lp ℝ 2 μ)
    (hRep : ∀ s∈Icc 0 T,(w s : Phase→ℝ)=ᵐ[μ] A s)
    (hCont : ∀ p : Phase,ContinuousOn (fun s=>A s p) (Icc 0 T))
    (hA : ∀ s∈Icc 0 T,∀ p : Phase,|A s p| ≤ M) :
    ContinuousOn w (Icc 0 T) := by
  intro t ht
  let F (s : ℝ) (p : Phase) := (A s p-A t p)^2
  have hF (s : ℝ) (hs : s∈Icc (0:ℝ) T) :
      (∫ p,F s p ∂μ)=‖w s-w t‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hRep s hs,hRep t ht,Lp.coeFn_sub (w s) (w t)] with p hp hq hz
    rw [hz,Pi.sub_apply,hp,hq]
    simp [F,RCLike.inner_apply,pow_two]
  have hNear : ∀ᶠ s in 𝓝[Icc (0:ℝ) T] t,s∈Icc 0 T := self_mem_nhdsWithin
  have hMeas : ∀ᶠ s in 𝓝[Icc (0:ℝ) T] t,AEStronglyMeasurable (F s) μ := by
    filter_upwards [hNear] with s hs
    exact (((Lp.aestronglyMeasurable (w s)).congr (hRep s hs)).sub
      ((Lp.aestronglyMeasurable (w t)).congr (hRep t ht))).pow 2
  have hB : ∀ᶠ s in 𝓝[Icc (0:ℝ) T] t,∀ᵐ p ∂μ,‖F s p‖≤(2*M)^2 := by
    filter_upwards [hNear] with s hs
    exact Filter.Eventually.of_forall fun p=>by
      have hd := (abs_sub _ _).trans (add_le_add (hA s hs p) (hA t ht p))
      rw [show F s p=(A s p-A t p)^2 from rfl,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd.trans_eq (by ring)) 2
  have hLim : ∀ᵐ p ∂μ,Tendsto (fun s=>F s p) (𝓝[Icc (0:ℝ) T] t) (𝓝 0) :=
    Filter.Eventually.of_forall fun p=>by
      have H := ((hCont p t ht).tendsto.sub (tendsto_const_nhds (x:=A t p) (f:=𝓝[Icc (0:ℝ) T] t))).pow 2
      simpa [F] using H
  have hI := tendsto_integral_filter_of_dominated_convergence (fun _ : Phase=>(2*M)^2)
    hMeas hB (integrable_const _) hLim
  simp only [integral_zero] at hI
  have hN : Tendsto (fun s=>‖w s-w t‖^2) (𝓝[Icc (0:ℝ) T] t) (𝓝 0) :=
    hI.congr' (hNear.mono fun s hs=>hF s hs)
  have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hN
  have hZ : Tendsto (fun s=>‖w s-w t‖) (𝓝[Icc (0:ℝ) T] t) (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using hS
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hZ

end RieszChaos.ProofsB
