module

public import RieszChaos.ProofsB.InfoGram.LogQuotientContraction

/-! # Cauchy convergence of the actual one-direction log quotients -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Topology

/-- An approximate linear Volterra equation with vanishing errors
forces convergence of the base-direction quotient. The linear part
is compared in the phase-time uniform norm, not by differentiating
the nonlinear solution at a nearby parameter. -/
theorem infoGram_log_quotient_cauchy {Ω : Type*} [Nonempty Ω]
    {T Q B : ℝ} (hT : 0≤T) (hQ : 0≤Q) (hB : 0≤B) (hSmall : Q*T≤1/2)
    (w F : ℝ→ℝ→Ω→ℝ) (w₀ : Ω→ℝ) (e : ℝ→ℝ)
    {S : Set ℝ} (hS : S∈𝓝[≠] (0:ℝ))
    (he : Tendsto e (𝓝[≠] (0:ℝ)) (𝓝 0)) (he₀ : ∀ h∈S,0≤e h)
    (hBound : ∀ h∈S,∀ t∈Icc (0:ℝ) T,∀ p,|w h t p|≤B)
    (hInt : ∀ h∈S,∀ t∈Icc (0:ℝ) T,∀ p, IntervalIntegrable (fun s=>F h s p) volume 0 t)
    (hEq : ∀ h∈S,∀ t∈Icc (0:ℝ) T,∀ p,
      |w h t p-w₀ p-∫ s in (0:ℝ)..t,F h s p|≤e h)
    (hForce : ∀ h∈S,∀ k∈S,∀ M : ℝ,0≤M→
      (∀ t∈Icc (0:ℝ) T,∀ p,|w h t p-w k t p|≤M) →
      ∀ t∈Icc (0:ℝ) T,∀ p,|F h t p-F k t p|≤Q*M) :
    ∀ t∈Icc (0:ℝ) T,∀ p,∃ d : ℝ,Tendsto (fun h=>w h t p) (𝓝[≠] (0:ℝ)) (𝓝 d) := by
  have hDiff (h : ℝ) (hh : h∈S) (k : ℝ) (hk : k∈S) :
      ∀ t∈Icc (0:ℝ) T,∀ p,|w h t p-w k t p|≤2*(e h+e k) := by
    apply infoGram_short_log_quotient_contraction hT hQ (add_nonneg hB hB)
      (add_nonneg (he₀ h hh) (he₀ k hk)) hSmall
      (fun t p=>w h t p-w k t p) (fun t p=>F h t p-F k t p)
      (fun t ht p=>(abs_sub _ _).trans (add_le_add (hBound h hh t ht p) (hBound k hk t ht p)))
      (hForce h hh k hk)
    intro t ht p
    rw [intervalIntegral.integral_sub (hInt h hh t ht p) (hInt k hk t ht p)]
    have hId : w h t p-w k t p-((∫ s in (0:ℝ)..t,F h s p)-(∫ s in (0:ℝ)..t,F k s p)) =
      (w h t p-w₀ p-(∫ s in (0:ℝ)..t,F h s p)) -
        (w k t p-w₀ p-(∫ s in (0:ℝ)..t,F k s p)) := by abel
    rw [hId]
    exact (abs_sub _ _).trans (add_le_add (hEq h hh t ht p) (hEq k hk t ht p))
  intro t ht p
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  let V := {h | h∈S ∧ e h<ε/4}
  have hV : V∈𝓝[≠] (0:ℝ) := Filter.inter_mem hS (he (gt_mem_nhds (by positivity)))
  refine ⟨(fun h=>w h t p) '' V,mem_map.mpr (mem_of_superset hV (subset_preimage_image _ _)),?_⟩
  rintro _ ⟨h,hh,rfl⟩ _ ⟨k,hk,rfl⟩
  have hle := hDiff h hh.1 k hk.1 t ht p
  rw [Real.dist_eq]
  change |w h t p - w k t p| < ε
  linarith [hh.2,hk.2]

end RieszChaos.ProofsB
