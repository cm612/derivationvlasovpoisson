module

public import RepulsiveChaos.Infra.Convex.Support
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Stability of slopes under locally uniform convergence of finite
convex Lipschitz functions. -/

@[expose] public section

namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory
open scoped Topology

private theorem eval_moving {d : ℕ} {φn : ℕ → Space d → ℝ} {φ : Space d → ℝ}
    {R : ℝ} (hlim : TendstoUniformlyOn φn φ atTop (Metric.closedBall 0 R))
    (hφ : Continuous φ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {x : ℕ → Space d} {x₀ : Space d} (hx : Tendsto x atTop (𝓝 x₀))
    (hm : ∀ k, x k ∈ Metric.closedBall 0 R) :
    Tendsto (fun k => φn (n k) (x k)) atTop (𝓝 (φ x₀)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have h₁ := Metric.tendstoUniformlyOn_iff.1 hlim (ε/2) (by positivity)
  have ht : ∀ᶠ k in atTop, ∀ y ∈ Metric.closedBall (0 : Space d) R, dist (φn (n k) y) (φ y) < ε/2 :=
    (hn.eventually h₁).mono (fun k hk y hy => by simpa only [dist_comm] using hk y hy)
  have h₂ := Metric.tendsto_nhds.1 ((hφ.tendsto x₀).comp hx) (ε/2) (by positivity)
  filter_upwards [ht,h₂] with k htk hk
  change dist (φ (x k)) (φ x₀) < ε / 2 at hk
  exact (dist_triangle _ (φ (x k)) _).trans_lt (by linarith [htk (x k) (hm k)])

private theorem support_limit {d : ℕ} {φn : ℕ → Space d → ℝ} {φ : Space d → ℝ}
    (hφ : Continuous φ) (hlim : ∀ R, TendstoUniformlyOn φn φ atTop (Metric.closedBall 0 R))
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {x ξ : ℕ → Space d} {x₀ ξ₀ : Space d}
    (hx : Tendsto x atTop (𝓝 x₀)) (hξ : Tendsto ξ atTop (𝓝 ξ₀))
    {R : ℝ} (hm : ∀ k, x k ∈ Metric.closedBall 0 R)
    (hs : ∀ k, ξ k ∈ supportSlopes (φn (n k)) (x k)) :
    ξ₀ ∈ supportSlopes φ x₀ := by
  intro y
  have hleft : Tendsto (fun k => φn (n k) (x k) + inner ℝ (ξ k) (y-x k)) atTop
      (𝓝 (φ x₀ + inner ℝ ξ₀ (y-x₀))) :=
    (eval_moving (hlim R) hφ hn hx hm).add (hξ.inner (tendsto_const_nhds.sub hx))
  have hy : y ∈ Metric.closedBall (0 : Space d) ‖y‖ := by simp
  have hright := ((hlim ‖y‖).tendsto_at hy).comp hn
  exact le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun k => hs k y)

/-- Upper semicontinuity of compact slope images in the locally uniform topology.
The test points and subgradients are extracted from a common compact set. -/
theorem slopeImage_limit {d : ℕ} (φn : ℕ → Space d → ℝ) (φ : Space d → ℝ)
    (hn : ∀ n, ConvexLip (φn n)) (hφ : ConvexLip φ)
    (hlim : ∀ R : ℝ, TendstoUniformlyOn φn φ atTop (Metric.closedBall 0 R))
    (S : Set (Space d)) (hS : IsCompact S) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ ξ ∈ slopeImage (φn n) S,
      ∃ ζ ∈ slopeImage φ S, ‖ξ-ζ‖ ≤ ε := by
  intro ε hε
  by_contra h
  have hbad : ∃ᶠ k in atTop, ∃ ξ ∈ slopeImage (φn k) S,
      ∀ ζ ∈ slopeImage φ S, ε < ‖ξ-ζ‖ := by
    exact (not_eventually.1 h).mono (fun k hk => by push Not at hk; exact hk)
  obtain ⟨n,htn,hall⟩ := subseq_forall_of_frequently
    (p := fun k : ℕ => ∃ ξ ∈ slopeImage (φn k) S, ∀ ζ ∈ slopeImage φ S, ε < ‖ξ-ζ‖)
    (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop) hbad
  choose ξ hξ hfar using hall
  have hx (k : ℕ) : ∃ x ∈ S, ξ k ∈ supportSlopes (φn (n k)) x := by
    simpa only [slopeImage, mem_iUnion, exists_prop, id_eq] using hξ k
  choose x hxS hxs using hx
  let Q := S ×ˢ Metric.closedBall (0 : Space d) 1
  have hQ : IsCompact Q := hS.prod (isCompact_closedBall _ _)
  have hseq (k : ℕ) : (x k,ξ k) ∈ Q :=
    ⟨hxS k,supportSlopes_subset_ball (hn (n k)) _ (hxs k)⟩
  obtain ⟨p,hp,l,hl,hpl⟩ := hQ.tendsto_subseq hseq
  have hpl' : Tendsto (fun k => (x (l k), ξ (l k))) atTop (𝓝 p) := hpl
  have hxl : Tendsto (x ∘ l) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hpl'
  have hξl : Tendsto (ξ ∘ l) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hpl'
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn (continuous_id : Continuous (fun x : Space d => x)).continuousOn
  have hbound (k : ℕ) : (x ∘ l) k ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR _ (hxS (l k))
  have hp' := support_limit hφ.2.continuous hlim (htn.comp hl.tendsto_atTop)
    hxl hξl hbound (fun k => hxs (l k))
  have hmem : p.2 ∈ slopeImage φ S := mem_iUnion.2 ⟨p.1,mem_iUnion.2 ⟨hp.1,hp'⟩⟩
  have hh : Tendsto (fun k => ‖ξ (l k) - p.2‖) atTop (𝓝 (0 : ℝ)) := by
    simpa using (hξl.sub (tendsto_const_nhds (x := p.2))).norm
  have he : ε ≤ 0 := ge_of_tendsto hh (Eventually.of_forall fun k => (hfar (l k) _ hmem).le)
  linarith

end RepulsiveChaos.ConvexProof
