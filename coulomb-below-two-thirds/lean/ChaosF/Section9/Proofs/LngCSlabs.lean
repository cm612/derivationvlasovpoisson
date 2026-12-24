module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped BigOperators

/-- The number of slabs includes the last, possibly degenerate, truncated slab. -/
noncomputable def lngC_slabCount (t a : ℝ) : ℕ := ⌊t / a⌋₊ + 1

lemma lngC_slab_start_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (j : Fin (lngC_slabCount t a)) : (j : ℝ) * a ≤ t := by
  have hj : j.val ≤ ⌊t / a⌋₊ := Nat.le_of_lt_succ j.isLt
  exact (le_div_iff₀ ha).1 ((show (j : ℝ) ≤ (⌊t / a⌋₊ : ℕ) by exact_mod_cast hj).trans
    (Nat.floor_le (div_nonneg ht ha.le)))

/-- Uniform bounds on the untruncated slab endpoints and the slab count. -/
theorem lngC_slab_bounds {a t T : ℝ} (ha : 0 < a) (haT : a ≤ T) (ht : 0 ≤ t)
    (htT : t ≤ 2 * T) :
    (∀ j : Fin (lngC_slabCount t a), 0 ≤ (j : ℝ) * a ∧ (j : ℝ) * a + a ≤ 3 * T) ∧
      (lngC_slabCount t a : ℝ) ≤ 3 * T / a := by
  constructor
  · intro j
    exact ⟨mul_nonneg (Nat.cast_nonneg j.val) ha.le, by linarith [lngC_slab_start_le ha ht j]⟩
  · have hfloor : (⌊t / a⌋₊ : ℝ) * a ≤ t :=
      (le_div_iff₀ ha).1 (Nat.floor_le (div_nonneg ht ha.le))
    apply (le_div_iff₀ ha).2
    simp only [lngC_slabCount, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

/-- Bound a subinterval integral by the full truncated slabs that meet the subinterval. -/
theorem lngC_slab_integral {a t t₁ t₂ : ℝ} (ha : 0 < a) (h₁ : 0 ≤ t₁)
    (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ t) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioc 0 t)) (hf₀ : ∀ u ∈ Ioc 0 t, 0 ≤ f u) :
    ∫ u in t₁..t₂, f u ≤
      ∑ j ∈ (Finset.univ : Finset (Fin (lngC_slabCount t a))).filter
        (fun j : Fin (lngC_slabCount t a) => ∃ u ∈ Icc t₁ t₂, u ∈ Icc ((j : ℝ) * a) ((j : ℝ) * a + a)),
        ∫ u in (j : ℝ) * a..min t ((j : ℝ) * a + a), f u := by
  classical
  let J := (Finset.univ : Finset (Fin (lngC_slabCount t a))).filter
    (fun j : Fin (lngC_slabCount t a) => ∃ u ∈ Icc t₁ t₂, u ∈ Icc ((j : ℝ) * a) ((j : ℝ) * a + a))
  let s (j : Fin (lngC_slabCount t a)) := Ioc ((j : ℝ) * a) (min t ((j : ℝ) * a + a))
  have ht : 0 ≤ t := h₁.trans (h₁₂.trans h₂)
  have hend (j : Fin (lngC_slabCount t a)) : (j : ℝ) * a ≤ min t ((j : ℝ) * a + a) :=
    le_min (lngC_slab_start_le ha ht j) (le_add_of_nonneg_right ha.le)
  have hs (j : Fin (lngC_slabCount t a)) : s j ⊆ Ioc 0 t :=
    Ioc_subset_Ioc (mul_nonneg (Nat.cast_nonneg j.val) ha.le) (min_le_left _ _)
  have hsub : (⋃ j ∈ J, s j) ⊆ Ioc 0 t := by
    exact iUnion₂_subset fun j _ => hs j
  have hcover : Ioc t₁ t₂ ⊆ ⋃ j ∈ J, s j := by
    intro u hu
    have hu₀ : 0 < u := h₁.trans_lt hu.1
    have hc : 1 ≤ ⌈u / a⌉₊ := Nat.one_le_ceil_iff.2 (div_pos hu₀ ha)
    have hc' : ⌈u / a⌉₊ ≤ lngC_slabCount t a :=
      (Nat.ceil_mono (div_le_div_of_nonneg_right (hu.2.trans h₂) ha.le)).trans
        (Nat.ceil_le_floor_add_one _)
    let j : Fin (lngC_slabCount t a) := ⟨⌈u / a⌉₊ - 1, by omega⟩
    have hj : (j.val + 1 : ℕ) = ⌈u / a⌉₊ := Nat.sub_add_cancel hc
    have hleft : (j : ℝ) * a < u :=
      (lt_div_iff₀ ha).1 ((Nat.ceil_eq_iff (n := ⌈u / a⌉₊) (by omega)).1 rfl).1
    have hright : u ≤ (j : ℝ) * a + a := by
      have hcast : (⌈u / a⌉₊ : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hj.symm
      have h := (div_le_iff₀ ha).1 (Nat.le_ceil (u / a))
      rwa [hcast, add_mul, one_mul] at h
    have hmem : j ∈ J := Finset.mem_filter.2
      ⟨Finset.mem_univ j, u, ⟨hu.1.le, hu.2⟩, ⟨hleft.le, hright⟩⟩
    exact mem_iUnion₂.2 ⟨j, hmem, hleft, le_min (hu.2.trans h₂) hright⟩
  have hdisj : (↑J : Set (Fin (lngC_slabCount t a))).Pairwise (fun i j => Disjoint (s i) (s j)) := by
    have horder (i j : Fin (lngC_slabCount t a)) (hij : i.val < j.val) : Disjoint (s i) (s j) := by
      have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
      have hgap : (i : ℝ) * a + a ≤ (j : ℝ) * a := by
        simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hcast ha.le
      exact disjoint_left.2 fun _ hi hj =>
        (not_lt_of_ge ((hi.2.trans (min_le_right _ _)).trans hgap)) hj.1
    intro i _ j _ hij
    have hne : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
    rcases lt_or_gt_of_ne hne with h | h
    · exact horder i j h
    · exact (horder j i h).symm
  change (∫ u in t₁..t₂, f u) ≤ ∑ j ∈ J, ∫ u in (j : ℝ) * a..min t ((j : ℝ) * a + a), f u
  rw [intervalIntegral.integral_of_le h₁₂]
  calc
    _ ≤ ∫ u in ⋃ j ∈ J, s j, f u :=
      setIntegral_mono_set (hf.mono_set hsub) (ae_restrict_of_forall_mem
        (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc) (fun u hu => hf₀ u (hsub hu)))
        hcover.eventuallySubset
    _ = _ := by
      rw [integral_biUnion_finset J (fun _ _ => measurableSet_Ioc) hdisj
        (fun j _ => hf.mono_set (hs j))]
      exact Finset.sum_congr rfl fun j _ => (intervalIntegral.integral_of_le (hend j)).symm

end ChaosF.Proofs
