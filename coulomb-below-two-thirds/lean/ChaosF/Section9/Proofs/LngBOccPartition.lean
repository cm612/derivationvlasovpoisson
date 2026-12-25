module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Part F, Section 9: extending a short-interval estimate (L10125–10150) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

lemma lngB_occ_partition {a b δ C E : ℝ} (hab : a ≤ b) (hd : 0 < δ) (he : 0 ≤ E)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc a b))
    (h : ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, v - u ≤ δ →
      (∫ t in u..v, w t) ≤ C * (v - u) + E) :
    (∫ t in a..b, w t) ≤ (C + E / δ) * (b - a) + E := by
  have hshort (u : ℝ) (hu : u ∈ Icc a b) (hδ : b - u ≤ δ) :
      (∫ t in u..b, w t) ≤ (C + E / δ) * (b - u) + E := by
    refine (h u hu b ⟨hu.2, le_rfl⟩ hδ).trans ?_
    have hE : 0 ≤ E / δ * (b - u) := mul_nonneg (div_nonneg he hd.le) (sub_nonneg.mpr hu.2)
    rw [add_mul]
    linarith
  have haux (n : ℕ) : ∀ u ∈ Icc a b, b - u ≤ (n : ℝ) * δ →
      (∫ t in u..b, w t) ≤ (C + E / δ) * (b - u) + E := by
    induction n with
    | zero =>
      intro u hu hn
      exact hshort u hu (by simp at hn; linarith)
    | succ n ih =>
      intro u hu hn
      by_cases hδ : b - u ≤ δ
      · exact hshort u hu hδ
      · have huv : u ≤ u + δ := by linarith
        have hvb : u + δ ≤ b := by linarith [lt_of_not_ge hδ]
        have hv : u + δ ∈ Icc a b := ⟨hu.1.trans huv, hvb⟩
        have hlen : b - (u + δ) ≤ (n : ℝ) * δ := by
          rw [Nat.cast_succ, add_mul, one_mul] at hn
          linarith
        have hleft : IntervalIntegrable w volume u (u + δ) :=
          (hw.mono (Icc_subset_Icc hu.1 hvb)).intervalIntegrable_of_Icc huv
        have hright : IntervalIntegrable w volume (u + δ) b :=
          (hw.mono (Icc_subset_Icc hv.1 le_rfl)).intervalIntegrable_of_Icc hvb
        rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright]
        calc
          _ ≤ (C * (u + δ - u) + E) + ((C + E / δ) * (b - (u + δ)) + E) :=
            add_le_add (h u hu (u + δ) ⟨huv, hvb⟩ (by linarith)) (ih _ hv hlen)
          _ = _ := by field_simp [hd.ne']; ring
  exact haux ⌈(b - a) / δ⌉₊ a ⟨le_rfl, hab⟩ ((div_le_iff₀ hd).mp (Nat.le_ceil _))

#print axioms lngB_occ_partition

end ChaosF.Proofs
