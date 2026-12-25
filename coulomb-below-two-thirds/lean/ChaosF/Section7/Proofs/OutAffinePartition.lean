module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

/-! # A finite cover by intervals of controlled monotone increment -/

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- The closed preimage of a bin in a compact interval has extremal times, and
the difference of the function values at those times is bounded by the bin width. -/
private lemma out_affine_partition_bin {f : ℝ → ℝ} {a b u v : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hK : (Icc a b ∩ f ⁻¹' Icc u v).Nonempty) :
    let K := Icc a b ∩ f ⁻¹' Icc u v
    (a ≤ sInf K ∧ sInf K ≤ sSup K ∧ sSup K ≤ b ∧ f (sSup K) - f (sInf K) ≤ v - u) ∧
      K ⊆ Icc (sInf K) (sSup K) := by
  intro K
  have hc : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc) inter_subset_left
  have hlo := hc.isLeast_sInf hK
  have hhi := hc.isGreatest_sSup hK
  have ha : sInf K ∈ Icc a b := hlo.1.1
  have hb : sSup K ∈ Icc a b := hhi.1.1
  have hu : f (sInf K) ∈ Icc u v := hlo.1.2
  have hv : f (sSup K) ∈ Icc u v := hhi.1.2
  exact ⟨⟨ha.1, hlo.2 hhi.1, hb.2, sub_le_sub hv.2 hu.1⟩,
    fun t ht => ⟨hlo.2 ht, hhi.2 ht⟩⟩

/-- A continuous monotone function with increment at most `C*r` admits a cover
by at most `⌈C⌉₊+1` closed intervals with increment at most `r`. -/
theorem out_affine_partition {a b r C : ℝ} (hab : a ≤ b) (hr : 0 < r) (hC : 0 ≤ C)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b))
    (hbd : f b - f a ≤ C * r) :
    ∃ S : Finset (ℝ × ℝ), S.card ≤ ⌈C⌉₊ + 1 ∧
      (∀ p ∈ S, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ f p.2 - f p.1 ≤ r) ∧
        ∀ t ∈ Icc a b, ∃ p ∈ S, t ∈ Icc p.1 p.2 := by
  classical
  let L := fun k : ℕ => f a + (k : ℝ) * r
  let U := fun k : ℕ => f a + ((k : ℝ) + 1) * r
  let K := fun k => Icc a b ∩ f ⁻¹' Icc (L k) (U k)
  let I := (Finset.range (⌈C⌉₊ + 1)).filter (fun k => (K k).Nonempty)
  let pair := fun k => (sInf (K k), sSup (K k))
  let S := I.image pair
  have hbin (k : ℕ) (hk : (K k).Nonempty) :=
    out_affine_partition_bin (u := L k) (v := U k) hf hk
  refine ⟨S, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    have hK := (Finset.mem_filter.mp hk).2
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (hbin k hK).1
    have hw : U k - L k = r := by dsimp only [U, L]; ring
    exact ⟨h₁, h₂, h₃, h₄.trans_eq hw⟩
  · intro t ht
    have hlo := hm (left_mem_Icc.mpr hab) ht ht.1
    have hhi := hm ht (right_mem_Icc.mpr hab) ht.2
    let y := (f t - f a) / r
    let k := ⌊y⌋₊
    have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr hlo) hr.le
    have hyC : y ≤ C := (div_le_iff₀ hr).mpr ((sub_le_sub_right hhi _).trans hbd)
    have hlow : (k : ℝ) ≤ y := Nat.floor_le hy0
    have hup : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
    have hkC : k ≤ ⌈C⌉₊ := by exact_mod_cast (hlow.trans (hyC.trans (Nat.le_ceil C)))
    have hkt : t ∈ K k := by
      refine ⟨ht, ?_, ?_⟩
      · have hh := (le_div_iff₀ hr).mp hlow
        dsimp only [L]
        linarith
      · have hh := (div_lt_iff₀ hr).mp hup
        dsimp only [U]
        linarith
    have hK : (K k).Nonempty := ⟨t, hkt⟩
    have hkI : k ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkC), hK⟩
    exact ⟨pair k, Finset.mem_image.mpr ⟨k, hkI, rfl⟩, (hbin k hK).2 hkt⟩

end ChaosF.Proofs
