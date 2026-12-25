module

public import RieszChaos.ProofsB.InfoGram.LogQuotientContraction
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # Uniform parameter Hessians give continuity of time scores -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Topology
open scoped Topology

/-- On a one-sided parameter segment, bounded Hessians make the
pointwise score a uniform limit of genuine log difference quotients.
Only the undifferentiated profiles need to be jointly continuous in
the observation variables. -/
theorem infoGram_score_time_continuity_from_bounds {Ω : Type*} [TopologicalSpace Ω]
    {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (L D : ℝ→Ω→ℝ)
    (hCont : ∀ s∈Icc (0:ℝ) r,Continuous (L s))
    (hDer : ∀ p : Ω,∀ s∈Icc (0:ℝ) r,HasDerivWithinAt (fun t=>L t p) (D s p) (Icc 0 r) s)
    (hLip : ∀ p : Ω,∀ s∈Icc (0:ℝ) r,|D s p-D 0 p| ≤ K*s) :
    Continuous (D 0) := by
  let W := Ioc (0:ℝ) r
  let F (s : ℝ) (p : Ω) := (L s p-L 0 p)/s
  have h₀ : (0:ℝ)∈Icc 0 r := ⟨le_rfl,hr.le⟩
  have hB (s : ℝ) (hs : s∈W) (p : Ω) : ‖F s p-D 0 p‖ ≤ K*s := by
    let g (t : ℝ) := L t p-t*D 0 p
    have hg (t : ℝ) (ht : t∈Icc (0:ℝ) s) :
        HasDerivWithinAt g (D t p-D 0 p) (Icc 0 s) t :=
      by
        have hh := ((hDer p t (Icc_subset_Icc_right hs.2 ht)).sub
          ((hasDerivWithinAt_id t (Icc (0:ℝ) r)).mul_const (D 0 p))).mono (Icc_subset_Icc_right hs.2)
        simpa only [g,one_mul,id_eq,Pi.sub_def] using hh
    have hgd (t : ℝ) (ht : t∈Icc (0:ℝ) s) :
        ‖D t p-D 0 p‖ ≤ K*s := by
      rw [Real.norm_eq_abs]
      exact (hLip p t (Icc_subset_Icc_right hs.2 ht)).trans (mul_le_mul_of_nonneg_left ht.2 hK)
    have H := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg hgd ⟨le_rfl,hs.1.le⟩ ⟨hs.1.le,le_rfl⟩
    rw [sub_zero,Real.norm_of_nonneg hs.1.le] at H
    rw [Real.norm_eq_abs,show F s p-D 0 p=(g s-g 0)/s by dsimp [F,g]; field_simp [hs.1.ne']; ring,
      abs_div,abs_of_pos hs.1]
    exact (div_le_iff₀ hs.1).mpr (by simpa only [Real.norm_eq_abs] using H)
  have hNear : ∀ᶠ s in 𝓝[W] (0:ℝ),s∈W := self_mem_nhdsWithin
  have hLim : TendstoUniformly F (D 0) (𝓝[W] 0) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hx : ∀ᶠ s in 𝓝[W] (0:ℝ),K*s < ε :=
      ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (gt_mem_nhds (show K*0 < ε by simpa))
    filter_upwards [hNear,hx] with s hs hx p
    have h' : dist (D 0 p) (F s p) ≤ K*s := by
      rw [dist_comm,dist_eq_norm]
      exact hB s hs p
    exact h'.trans_lt hx
  haveI : NeBot (𝓝[W] (0:ℝ)) := by
    dsimp [W]
    rw [← mem_closure_iff_nhdsWithin_neBot,closure_Ioc hr.ne]
    exact h₀
  apply hLim.continuous
  apply hNear.frequently.mono
  intro s hs
  exact ((hCont s ⟨hs.1.le,hs.2⟩).sub (hCont 0 h₀)).div_const _

end RieszChaos.ProofsB
