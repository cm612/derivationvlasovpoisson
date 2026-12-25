module

public import ChaosF.Section7.Proofs.OutAffineProjection
public import ChaosF.Section7.Proofs.OutAffineConvexRanks

/-! # Convex maximal sums after subtracting a common affine path -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory
open scoped Topology

noncomputable def out_affine_proj {n : ℕ} (X F : ℝ → Fin n → Pos)
    (a : ℝ) (y w e : Pos) (i : Fin n) (t : ℝ) : ℝ :=
  inner ℝ e (X t i - (y + (t - a) • w)) + out_affine_G F a t

theorem out_affine_shift {n : ℕ} (q : ℝ) (hq : 0 < q) (K : Pos → Pos)
    (hrad : ∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ ∀ x, K x = g ‖x‖ • x)
    {a b : ℝ} (hab : a ≤ b) (X V F : ℝ → Fin n → Pos)
    (hd : ∀ i, ∀ u ∈ Icc a b,
      HasDerivWithinAt (fun u => X u i) (V u i) (Icc a b) u ∧
      HasDerivWithinAt (fun u => V u i)
        (q • ∑ j ∈ Finset.univ.erase i, K (X u i - X u j) + F u i) (Icc a b) u)
    (hF : ∀ i, ContinuousOn (fun u => F u i) (Icc a b))
    (e : Pos) (he : ‖e‖ = 1) (y w : Pos) :
    let p := out_affine_proj X F a y w e
    (∀ i, ContinuousOn (p i) (Icc a b)) ∧
      ∃ s : ℕ → ℝ → ℝ, (∀ k ≤ n, ConvexOn ℝ (Icc a b) (s k)) ∧
        ∀ k ≤ n, ∀ t ∈ Icc a b, ∃ A : Finset (Fin n),
          A.card = k ∧ s k t = ∑ i ∈ A, p i t ∧
          ∀ B : Finset (Fin n), B.card = k → ∑ i ∈ B, p i t ≤ s k t := by
  intro p
  let J := fun t => ∑ i, ‖F t i‖
  let H := fun t => ∫ s in a..t, J s
  let acc := fun i t => q • ∑ j ∈ Finset.univ.erase i, K (X t i - X t j) + F t i
  let path := fun t : ℝ => y + (t - a) • w
  obtain ⟨hGc, hGd⟩ := out_affine_G_derivatives F hab hF
  have hpath (t : ℝ) : HasDerivAt path w t := by
    simpa only [path, id_eq, one_smul] using (((hasDerivAt_id t).sub_const a).smul_const w).const_add y
  have hp (i : Fin n) : ContinuousOn (p i) (Icc a b) := by
    have hX : ContinuousOn (fun t => X t i) (Icc a b) :=
      fun t ht => (hd i t ht).1.continuousWithinAt
    have hpc : Continuous path := continuous_iff_continuousAt.mpr fun t => (hpath t).continuousAt
    exact (continuousOn_const.inner (hX.sub hpc.continuousOn)).add hGc
  refine ⟨hp, out_affine_convex_ranks p
    (fun i t => inner ℝ e (V t i - w) + H t)
    (fun i t => inner ℝ e (acc i t) + J t) hp ?_ ?_⟩
  · intro i t ht
    have hmem := Icc_mem_nhds ht.1 ht.2
    obtain ⟨hX, hV⟩ := hd i t (Ioo_subset_Icc_self ht)
    obtain ⟨hG₁, hG₂⟩ := hGd t ht
    refine ⟨?_, ?_⟩
    · have h := (hasDerivAt_const t e).inner ℝ ((hX.hasDerivAt hmem).sub (hpath t))
      change HasDerivAt (fun u => inner ℝ e (X u i - path u) + out_affine_G F a u)
        (inner ℝ e (V t i - w) + H t) t
      simpa only [Pi.sub_apply, inner_zero_left, add_zero] using h.fun_add hG₁
    · have h := (hasDerivAt_const t e).inner ℝ ((hV.hasDerivAt hmem).sub_const w)
      simpa only [inner_zero_left, add_zero] using h.fun_add hG₂
  · intro k hk t ht A hA htop
    refine out_affine_projection_acc q hq K hrad (X t) (F t) e he A ?_
    intro i hi j hj
    have h := htop i hi j hj
    simp only [p, out_affine_proj, inner_sub_right] at h
    linarith only [h]

end ChaosF.Proofs
