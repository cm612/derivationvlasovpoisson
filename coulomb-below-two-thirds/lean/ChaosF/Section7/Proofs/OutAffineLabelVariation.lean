module

public import ChaosF.Section7.Proofs.OutAffineLabel
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Variation of a continuous selection of finitely many coordinate paths -/

@[expose] public section

namespace ChaosF.Proofs

open Set
open scoped ENNReal

/-- A uniform bound on the variation sums gives a bound on extended variation. -/
lemma out_affine_evariation_le (f : ℝ → ℝ) {a b R : ℝ}
    (h : ∀ m : ℕ, ∀ t : ℕ → ℝ, (∀ j ≤ m, t j ∈ Icc a b) → Monotone t →
      ∑ j ∈ Finset.range m, |f (t (j + 1)) - f (t j)| ≤ R) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal R := by
  unfold eVariationOn
  apply iSup_le
  rintro ⟨m, ⟨t, hmono, hmem⟩⟩
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h m t (fun j _ => hmem j) hmono)

/-- A continuous selection has variation at most twice the summed variation of
its coordinate paths. -/
theorem out_affine_label_variation {n : ℕ} (x : ℝ → ℝ) (p : Fin n → ℝ → ℝ)
    {a b R : ℝ} (hR : 0 ≤ R) (hx : ContinuousOn x (Icc a b))
    (hp : ∀ t ∈ Icc a b, ∃ i, x t = p i t)
    (hv : ∀ i, ∀ m : ℕ, ∀ t : ℕ → ℝ, (∀ j ≤ m, t j ∈ Icc a b) → Monotone t →
      ∑ j ∈ Finset.range m, |p i (t (j + 1)) - p i (t j)| ≤ R)
    (m : ℕ) (t : ℕ → ℝ) (h : ∀ j ≤ m, t j ∈ Icc a b) (ht : Monotone t) :
    ∑ j ∈ Finset.range m, |x (t (j + 1)) - x (t j)| ≤ 2 * n * R := by
  have hglobal (i : Fin n) : eVariationOn (p i) (Icc a b) ≤ ENNReal.ofReal R :=
    out_affine_evariation_le (p i) (hv i)
  let U := fun j (i : Fin n) => eVariationOn (p i) (Icc (t j) (t (j + 1)))
  let D := fun j i => (U j i).toReal
  have hsub (j : ℕ) (hj : j ∈ Finset.range m) : Icc (t j) (t (j + 1)) ⊆ Icc a b := by
    have hjm : j < m := Finset.mem_range.mp hj
    exact Icc_subset_Icc (h j hjm.le).1 (h (j + 1) (Nat.succ_le_of_lt hjm)).2
  have hfin (j : ℕ) (hj : j ∈ Finset.range m) (i : Fin n) : U j i ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eVariationOn.mono (p i) (hsub j hj)).trans (hglobal i))
  have hstep (j : ℕ) (hj : j ∈ Finset.range m) :
      |x (t (j + 1)) - x (t j)| ≤ 2 * ∑ i, D j i := by
    have hj' : t j ≤ t (j + 1) := ht (Nat.le_succ j)
    apply out_affine_label x p hj' (hx.mono (hsub j hj))
      (fun u hu => hp u (hsub j hj hu)) (D j) (fun _ => ENNReal.toReal_nonneg)
    intro i s hs
    have hh := eVariationOn.edist_le (p i) hs (left_mem_Icc.mpr hj')
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (by
      rw [ENNReal.ofReal_toReal (hfin j hj i)]
      simpa only [edist_dist, Real.dist_eq] using hh)
  have hsum (i : Fin n) : ∑ j ∈ Finset.range m, D j i ≤ R := by
    dsimp only [D]
    rw [← ENNReal.toReal_sum (fun j hj => hfin j hj i)]
    change (∑ j ∈ Finset.range m, eVariationOn (p i)
      (Icc (t j) (t (j + 1)))).toReal ≤ R
    rw [eVariationOn.sum' (p i) ht]
    have htotal : Icc (t 0) (t m) ⊆ Icc a b :=
      Icc_subset_Icc (h 0 (Nat.zero_le m)).1 (h m le_rfl).2
    have hbound := (eVariationOn.mono (p i) htotal).trans (hglobal i)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hR)
  calc
    _ ≤ ∑ j ∈ Finset.range m, 2 * ∑ i, D j i := Finset.sum_le_sum hstep
    _ = 2 * ∑ i, ∑ j ∈ Finset.range m, D j i := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ _i : Fin n, R :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsum i) (by norm_num)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

end ChaosF.Proofs
