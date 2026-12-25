module

public import ChaosF.Section7.Proofs.OutAffineRanks
public import Mathlib.Topology.Order.Lattice

/-! # Convex size and labelled variation of corrected projections (L6214–6228) -/

@[expose] public section

namespace ChaosF.Proofs

open Set

structure out_affine_RankData {n : ℕ} (a b : ℝ) (p : Fin n → ℝ → ℝ) : Prop where
  cont : ∀ i, ContinuousOn (p i) (Icc a b)
  ranks : ∃ s : ℕ → ℝ → ℝ, (∀ k ≤ n, ConvexOn ℝ (Icc a b) (s k)) ∧
    ∀ k ≤ n, ∀ t ∈ Icc a b, ∃ A : Finset (Fin n), A.card = k ∧ s k t = ∑ i ∈ A, p i t ∧
      ∀ B : Finset (Fin n), B.card = k → ∑ i ∈ B, p i t ≤ s k t

theorem out_affine_peak {n : ℕ} (hn : 0 < n) {ι : Type} [Fintype ι] [Nonempty ι]
    {a b : ℝ} (p : ι → Fin n → ℝ → ℝ) (h : ∀ j, out_affine_RankData a b (p j)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc a b) ∧ ConvexOn ℝ (Icc a b) f ∧
      ∀ t ∈ Icc a b, (∀ j i, p j i t ≤ f t) ∧ ∃ j i, f t = p j i t := by
  let : NeZero n := ⟨hn.ne'⟩
  let q := fun ji : ι × Fin n => p ji.1 ji.2
  let f := fun t => Finset.univ.sup' Finset.univ_nonempty (fun ji => q ji t)
  have hf (t : ℝ) : (∀ j i, p j i t ≤ f t) ∧ ∃ j i, f t = p j i t := by
    refine ⟨fun j i => Finset.le_sup' (fun ji => q ji t) (Finset.mem_univ (j,i)), ?_⟩
    obtain ⟨⟨j,i⟩, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun ji => q ji t)
    exact ⟨j, i, he⟩
  refine ⟨f, ContinuousOn.finset_sup'_apply (f := q) Finset.univ_nonempty
    (fun ji _ => (h ji.1).cont ji.2), ⟨convex_Icc a b, ?_⟩, fun t _ => hf t⟩
  intro x hx y hy c d hc hd hcd
  obtain ⟨j, i, he⟩ := (hf (c • x + d • y)).2
  obtain ⟨s, hs, ht⟩ := (h j).ranks
  have hsf (t : ℝ) (htr : t ∈ Icc a b) : s 1 t ≤ f t := by
    obtain ⟨A, hA, ha, _⟩ := ht 1 hn t htr
    obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp hA
    rw [ha, Finset.sum_singleton]
    exact (hf t).1 j l
  obtain ⟨_, _, _, htop⟩ := ht 1 hn _ ((convex_Icc a b) hx hy hc hd hcd)
  rw [he]
  have hh := htop {i} (Finset.card_singleton i)
  rw [Finset.sum_singleton] at hh
  refine (hh.trans ((hs 1 hn).2 hx hy hc hd hcd)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (hsf x hx) hc)
    (mul_le_mul_of_nonneg_left (hsf y hy) hd)

theorem out_affine_rank_bound {n : ℕ} {a b l r R : ℝ} {p : Fin n → ℝ → ℝ}
    (h : out_affine_RankData a b p) (hsub : Icc l r ⊆ Icc a b)
    (hR : 0 ≤ R) (hp : ∀ t ∈ Icc l r, ∀ i, |p i t| ≤ R)
    (i : Fin n) (m : ℕ) (t : ℕ → ℝ) (htm : ∀ j ≤ m, t j ∈ Icc l r) (ht : Monotone t) :
    ∑ j ∈ Finset.range m, |p i (t (j + 1)) - p i (t j)| ≤ 2 * n * (8 * (n * R)) := by
  obtain ⟨s, hs, hm⟩ := h.ranks
  refine out_affine_rank_variation (n := n) (p i) s (by positivity) ((h.cont i).mono hsub)
    (fun u hu => out_affine_ranks (fun j => p j u) (fun k => s k u)
      (fun k hk => hm k hk u (hsub hu)) i)
    (fun k hk => (hs k hk).subset hsub (convex_Icc _ _)) ?_ m t htm ht
  intro k hk u hu
  obtain ⟨A, ha, he, _⟩ := hm k hk u (hsub hu)
  rw [he]
  calc
    _ ≤ ∑ j ∈ A, |p j u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ A, R := Finset.sum_le_sum fun j _ => hp u hu j
    _ = (k : ℝ) * R := by rw [Finset.sum_const, ha, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hR

end ChaosF.Proofs
