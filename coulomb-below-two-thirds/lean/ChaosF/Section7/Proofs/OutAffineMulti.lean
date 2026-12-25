module

public import ChaosF.Section7.Proofs.OutAffineElapsed
public import ChaosF.Section7.Proofs.OutAffinePartition
public import Mathlib.Topology.Algebra.Monoid
public import ChaosF.Setting.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Simultaneous displacement covers and projection axes -/

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- A single partition suffices to control the displacement of every coordinate in a finite family. -/
theorem out_affine_multi {ι : Type} [Fintype ι] {a b r C : ℝ} (hab : a ≤ b) (hr : 0 < r) (hC : 0 ≤ C)
    (x : ι → ℝ → ℝ) (hx : ∀ i, ContinuousOn (x i) (Icc a b))
    (hv : ∀ i, ∀ m : ℕ, ∀ t : ℕ → ℝ, (∀ j ≤ m, t j ∈ Icc a b) → Monotone t →
      ∑ j ∈ Finset.range m, |x i (t (j + 1)) - x i (t j)| ≤ C * r) :
    ∃ S : Finset (ℝ × ℝ), S.card ≤ ⌈(Fintype.card ι : ℝ) * C⌉₊ + 1 ∧
      (∀ p ∈ S, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧
        ∀ i, ∀ u ∈ Icc p.1 p.2, ∀ v ∈ Icc p.1 p.2, |x i v - x i u| ≤ r) ∧
      ∀ t ∈ Icc a b, ∃ p ∈ S, t ∈ Icc p.1 p.2 := by
  choose f hfc hfm hfb hfd using fun i : ι =>
    out_affine_elapsed hab (mul_nonneg hC hr.le) (x i) (hx i) (hv i)
  let F := fun t => ∑ i, f i t
  have hFc : ContinuousOn F (Icc a b) := continuousOn_finsetSum _ fun i _ => hfc i
  have hFm : MonotoneOn F (Icc a b) := fun u hu v hv huv =>
    Finset.sum_le_sum fun i _ => hfm i hu hv huv
  have hFb : F b - F a ≤ ((Fintype.card ι : ℝ) * C) * r := by
    calc
      _ = ∑ i, (f i b - f i a) := (Finset.sum_sub_distrib (fun i => f i b) (fun i => f i a)).symm
      _ ≤ ∑ _i : ι, C * r := Finset.sum_le_sum fun i _ => hfb i
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  have hle (i : ι) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      |x i v - x i u| ≤ F v - F u := by
    refine (hfd i u hu v ⟨huv, hv.2⟩).trans ?_
    change f i v - f i u ≤ (∑ j, f j v) - ∑ j, f j u
    rw [← Finset.sum_sub_distrib]
    exact Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hfm j hu hv huv)) (Finset.mem_univ i)
  obtain ⟨S, hS, hpiece, hcover⟩ := out_affine_partition (C := (Fintype.card ι : ℝ) * C) hab hr
    (mul_nonneg (Nat.cast_nonneg _) hC) F hFc hFm hFb
  refine ⟨S, hS, ?_, hcover⟩
  intro p hp
  obtain ⟨ha, hab', hb, hinc⟩ := hpiece p hp
  refine ⟨ha, hab', hb, ?_⟩
  have hsub : Icc p.1 p.2 ⊆ Icc a b := Icc_subset_Icc ha hb
  have hstart : p.1 ∈ Icc a b := hsub (left_mem_Icc.mpr hab')
  have hstop : p.2 ∈ Icc a b := hsub (right_mem_Icc.mpr hab')
  have hbudget {u v : ℝ} (hu : u ∈ Icc p.1 p.2) (hv : v ∈ Icc p.1 p.2) :
      F v - F u ≤ r :=
    (sub_le_sub (hFm (hsub hv) hstop hv.2) (hFm hstart (hsub hu) hu.1)).trans hinc
  intro i u hu v hv
  rcases le_total u v with huv | hvu
  · exact (hle i (hsub hu) (hsub hv) huv).trans (hbudget hu hv)
  · rw [abs_sub_comm]
    exact (hle i (hsub hv) (hsub hu) hvu).trans (hbudget hv hu)

/-- The six signed coordinate axes convert projection bounds into an ambient norm bound. -/
theorem out_affine_axis : ∃ e : Fin 6 → Pos, (∀ j, ‖e j‖ = 1) ∧
    ∀ (x : Pos) (r : ℝ), 0 ≤ r → (∀ j, inner ℝ (e j) x ≤ r) → ‖x‖ ≤ 3 * r := by
  let q : Fin 2 × Fin 3 ≃ Fin 6 := finProdFinEquiv
  let axis (p : Fin 2 × Fin 3) : Pos :=
    if p.1 = 0 then EuclideanSpace.single p.2 (1 : ℝ) else -EuclideanSpace.single p.2 (1 : ℝ)
  let e (j : Fin 6) := axis (q.symm j)
  refine ⟨e, ?_, ?_⟩
  · intro j
    unfold e axis
    split <;> simp
  · intro x r hr h
    have hcoord (i : Fin 3) : |x i| ≤ r := by
      have hpos : x i ≤ r := by
        simpa [e, axis, EuclideanSpace.inner_single_left] using h (q (0, i))
      have hneg : -x i ≤ r := by
        simpa [e, axis, EuclideanSpace.inner_single_left] using h (q (1, i))
      exact abs_le.mpr ⟨by linarith, hpos⟩
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin 3, r ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs (x i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) _
      _ = 3 * r ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ _ := by nlinarith [sq_nonneg r]

end ChaosF.Proofs
