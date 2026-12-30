module
public import RieszChaos.ProofsB.InfoData.VariantLogJetsOpen
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Metric Topology

/-- A uniform directional derivative Lipschitz bound justifies
continuity of the directional log-score jointly in time and phase,
without differentiating the family in time. -/
theorem w1_variant_uniform_parameter_derivative {X : Type*} [TopologicalSpace X]
    (g : ℝ→X→ℝ) (D : ℝ→X→ℝ) {r H : ℝ} (hr : 0<r) (hH : 0≤H)
    (hc : ∀ s∈Icc (-r) r,Continuous (g s))
    (hd : ∀ s∈Icc (-r) r,∀ x,HasDerivAt (fun u=>g u x) (D s x) s)
    (hL : ∀ s∈Icc (-r) r,∀ x,|D s x-D 0 x|≤H*|s|) :
    Continuous (D 0) := by
  let δ (n : ℕ) : ℝ := r/((n:ℝ)+1)
  have hδ (n : ℕ) : 0<δ n := by unfold δ; positivity
  have hδr (n : ℕ) : δ n≤r := div_le_self hr.le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  let q (n : ℕ) (x : X) := (g (δ n) x-g 0 x)/δ n
  have hq (n : ℕ) : Continuous (q n) :=
    ((hc (δ n) ⟨by linarith [hδ n],hδr n⟩).sub (hc 0 ⟨by linarith,hr.le⟩)).div_const _
  have hbound (n : ℕ) (x : X) : |q n x-D 0 x|≤H*δ n := by
    have hn := hδ n
    have hsub : Icc 0 (δ n)⊆Icc (-r) r := Icc_subset_Icc (by linarith) (hδr n)
    let v (s : ℝ) := g s x-s*D 0 x
    have hv (s : ℝ) (hs : s∈Icc 0 (δ n)) : HasDerivAt v (D s x-D 0 x) s := by
      have H := (hd s (hsub hs) x).sub ((hasDerivAt_id s).mul_const (D 0 x))
      convert H using 1 <;> simp [v]
      funext y; rfl
    have hder (s : ℝ) (hs : s∈Icc 0 (δ n)) : ‖deriv v s‖≤H*δ n := by
      rw [(hv s hs).deriv,Real.norm_eq_abs]
      exact (hL s (hsub hs) x).trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hs.1]; exact hs.2) hH)
    have hd' := (convex_Icc (0:ℝ) (δ n)).norm_image_sub_le_of_norm_fderiv_le
      (fun s hs=>(hv s hs).differentiableAt) (fun s hs=>by
        rw [←norm_deriv_eq_norm_fderiv]; exact hder s hs)
      (left_mem_Icc.mpr hn.le) (right_mem_Icc.mpr hn.le)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_pos hn] at hd'
    rw [show |q n x-D 0 x|=|v (δ n)-v 0|/δ n by
      unfold q v
      rw [show (g (δ n) x-g 0 x)/δ n-D 0 x=(g (δ n) x-δ n*D 0 x-(g 0 x-0*D 0 x))/δ n by field_simp; ring,abs_div,abs_of_pos hn]]
    exact (div_le_iff₀ hn).mpr (by nlinarith)
  have hlim : Tendsto δ atTop (𝓝 0) := by
    have H' : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop := tendsto_atTop_mono (fun n=>le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) tendsto_natCast_atTop_atTop
    simpa only [δ,div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp H').const_mul r
  have hconv : TendstoUniformly q (D 0) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have he : Tendsto (fun n=>H*δ n) atTop (𝓝 0) := by simpa using hlim.const_mul H
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn x
    rw [dist_comm,dist_eq_norm,Real.norm_eq_abs]
    exact (hbound n x).trans_lt hn
  exact hconv.continuous (Frequently.of_forall hq)

end RieszChaos.ProofsB
