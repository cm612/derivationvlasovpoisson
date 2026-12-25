module

public import ChaosF.Section7.Proofs.OutAffineConvex
public import ChaosF.Section7.Proofs.OutAffineCut
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Corrected projections of a repulsive subsystem -/

@[expose] public section

namespace ChaosF.Proofs

open Filter MeasureTheory Set
open scoped Topology

/-- The second primitive of the summed exterior-acceleration norms. -/
noncomputable def out_affine_G {n : ℕ} (F : ℝ → Fin n → Pos) (a u : ℝ) : ℝ :=
  ∫ t in a..u, ∫ s in a..t, ∑ i, ‖F s i‖

private lemma out_affine_primitive {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => ∫ s in a..t, f s) (Icc a b) ∧
      ∀ t ∈ Ioo a b, HasDerivAt (fun u => ∫ s in a..u, f s) (f t) t := by
  refine ⟨?_, ?_⟩
  · have h := intervalIntegral.continuousOn_primitive_interval' (hc.intervalIntegrable_of_Icc (μ := volume) hab) left_mem_uIcc
    simpa only [uIcc_of_le hab] using h
  · intro t ht
    have hmem := Icc_mem_nhds ht.1 ht.2
    exact intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ⟨Icc a b, hmem, hc.aestronglyMeasurable measurableSet_Icc⟩
      ((hc t (Ioo_subset_Icc_self ht)).continuousAt hmem)

/-- Interior derivatives of the common projection correction. -/
lemma out_affine_G_derivatives {n : ℕ} (F : ℝ → Fin n → Pos) {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ i, ContinuousOn (fun u => F u i) (Icc a b)) :
    ContinuousOn (out_affine_G F a) (Icc a b) ∧
      ∀ t ∈ Ioo a b, HasDerivAt (out_affine_G F a) (∫ s in a..t, ∑ i, ‖F s i‖) t ∧
        HasDerivAt (fun u => ∫ s in a..u, ∑ i, ‖F s i‖) (∑ i, ‖F t i‖) t := by
  have hnorm : ContinuousOn (fun u => ∑ i, ‖F u i‖) (Icc a b) :=
    continuousOn_finsetSum _ (fun i _ => (hF i).norm)
  obtain ⟨hc, hd⟩ := out_affine_primitive hab hnorm
  obtain ⟨hc', hd'⟩ := out_affine_primitive hab hc
  exact ⟨hc', fun t ht => ⟨hd' t ht, hd t ht⟩⟩

/-- The cut contribution is nonnegative. The common correction bounds the
adverse exterior projection at each receiver of the cut. -/
lemma out_affine_projection_acc {n : ℕ} (q : ℝ) (hq : 0 < q) (K : Pos → Pos)
    (hrad : ∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ ∀ x, K x = g ‖x‖ • x)
    (X F : Fin n → Pos) (e : Pos) (he : ‖e‖ = 1) (A : Finset (Fin n))
    (htop : ∀ i ∈ A, ∀ j ∉ A, inner ℝ e (X j) ≤ inner ℝ e (X i)) :
    0 ≤ ∑ i ∈ A, (inner ℝ e (q • ∑ j ∈ Finset.univ.erase i, K (X i - X j) + F i) +
      ∑ j, ‖F j‖) := by
  have hcut := out_affine_cut q hq K hrad X e A (fun i hi j hj => by
    simpa only [real_inner_comm (X j) e, real_inner_comm (X i) e] using htop i hi j hj)
  have hcut' : 0 ≤ ∑ i ∈ A, inner ℝ e (q • ∑ j ∈ Finset.univ.erase i, K (X i - X j)) := by
    simpa only [real_inner_comm e] using hcut
  have hExt (i : Fin n) : 0 ≤ inner ℝ e (F i) + ∑ j, ‖F j‖ := by
    have hi : |inner ℝ e (F i)| ≤ ‖F i‖ := by
      simpa only [he, one_mul] using abs_real_inner_le_norm e (F i)
    have hs : ‖F i‖ ≤ ∑ j, ‖F j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (F j)) (Finset.mem_univ i)
    linarith [neg_abs_le (inner ℝ e (F i))]
  simp only [inner_add_right, add_assoc, Finset.sum_add_distrib] at *
  exact add_nonneg hcut' (by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun i _ => hExt i)

/-- The corrected coordinate sums obey the chord bound under the subsystem dynamics. -/
theorem out_affine_projection {n : ℕ} (q : ℝ) (hq : 0 < q) (K : Pos → Pos)
    (hrad : ∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ ∀ x, K x = g ‖x‖ • x)
    {a b : ℝ} (hab : a ≤ b) (X V F : ℝ → Fin n → Pos)
    (hd : ∀ i, ∀ u ∈ Icc a b,
      HasDerivWithinAt (fun u => X u i) (V u i) (Icc a b) u ∧
      HasDerivWithinAt (fun u => V u i)
        (q • ∑ j ∈ Finset.univ.erase i, K (X u i - X u j) + F u i) (Icc a b) u)
    (hF : ∀ i, ContinuousOn (fun u => F u i) (Icc a b))
    (e : Pos) (he : ‖e‖ = 1) {k : ℕ} (hk : k ≤ n) (l m : ℝ)
    (ha : ∀ A : Finset (Fin n), A.card = k →
      ∑ i ∈ A, (inner ℝ e (X a i) + out_affine_G F a a) ≤ l * a + m)
    (hb : ∀ A : Finset (Fin n), A.card = k →
      ∑ i ∈ A, (inner ℝ e (X b i) + out_affine_G F a b) ≤ l * b + m) :
    ∀ x ∈ Icc a b, ∀ A : Finset (Fin n), A.card = k →
      ∑ i ∈ A, (inner ℝ e (X x i) + out_affine_G F a x) ≤ l * x + m := by
  let J := fun t => ∑ i, ‖F t i‖
  let H := fun t => ∫ s in a..t, J s
  let acc := fun i t => q • ∑ j ∈ Finset.univ.erase i, K (X t i - X t j) + F t i
  obtain ⟨hGc, hGd⟩ := out_affine_G_derivatives F hab hF
  refine out_affine_convex hk
    (fun i t => inner ℝ e (X t i) + out_affine_G F a t)
    (fun i t => inner ℝ e (V t i) + H t)
    (fun i t => inner ℝ e (acc i t) + J t) ?_ ?_ ?_ l m ha hb
  · intro i
    exact (continuousOn_const.inner (fun u hu => (hd i u hu).1.continuousWithinAt)).add hGc
  · intro i t ht
    have hmem := Icc_mem_nhds ht.1 ht.2
    obtain ⟨hX, hV⟩ := hd i t (Ioo_subset_Icc_self ht)
    obtain ⟨hG₁, hG₂⟩ := hGd t ht
    refine ⟨?_, ?_⟩
    · have h := (hasDerivAt_const t e).inner ℝ (hX.hasDerivAt hmem)
      simpa only [inner_zero_left, add_zero] using h.fun_add hG₁
    · have h := (hasDerivAt_const t e).inner ℝ (hV.hasDerivAt hmem)
      simpa only [inner_zero_left, add_zero] using h.fun_add hG₂
  · intro t _ A _ htop
    refine out_affine_projection_acc q hq K hrad (X t) (F t) e he A ?_
    intro i hi j hj
    exact (add_le_add_iff_right (out_affine_G F a t)).mp (htop i hi j hj)

end ChaosF.Proofs
