module

public import ChaosF.Section4.FrameDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Integrating the short-block array over one aligned long block -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory

lemma lngB_compare_block_range (n m g : ℕ) (hm : 0 < m) :
    (Finset.range n).filter (fun l => l / m = g) =
      Finset.Ico (g * m) (min ((g + 1) * m) n) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, lt_min_iff, Nat.div_eq_iff hm,
    Nat.add_mul, one_mul]
  omega

theorem lngB_compare_blocks (d te : ℝ) (m g : ℕ) (hd : 0 < d) (hm : 0 < m)
    (_hte : 0 ≤ te) (hg : g < nSteps (m*d) te) (f : ℕ → ℝ → ℝ)
    (hf : ∀ l, ContinuousOn (f l) (Icc 0 te)) :
    (∑ l ∈ (Finset.range (nSteps d te)).filter (fun l => l / m = g),
        ∫ u in (startOf d l)..(endOf d te l), f l u) =
      ∫ u in (startOf (m*d) g)..(endOf (m*d) te g), f ⌊u/d⌋₊ u := by
  let n := nSteps d te
  let p := g * m
  let q := (g + 1) * m
  let σ := fun l : ℕ => min (startOf d l) te
  let W := fun u : ℝ => f ⌊u / d⌋₊ u
  have hstart (l : ℕ) (hl : l < n) : startOf d l < te :=
    (lt_div_iff₀ hd).mp (Nat.lt_ceil.mp hl)
  have hσn : σ n = te := min_eq_right ((div_le_iff₀ hd).mp (Nat.le_ceil (te / d)))
  have hlong : 0 < (m : ℝ) * d := mul_pos (by exact_mod_cast hm) hd
  have hp0 : startOf (m*d) g < te := (lt_div_iff₀ hlong).mp (Nat.lt_ceil.mp hg)
  have hpcast : startOf d p = startOf (m*d) g := by
    unfold startOf p
    push_cast
    ring
  have hqcast : startOf d q = ((g : ℝ) + 1) * ((m : ℝ) * d) := by
    unfold startOf q
    push_cast
    ring
  have hpn : p < n := Nat.lt_ceil.mpr ((lt_div_iff₀ hd).mpr (show startOf d p < te by rwa [hpcast]))
  have hpq : p ≤ q := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hσp : σ p = startOf (m*d) g := by unfold σ; rw [hpcast, min_eq_left hp0.le]
  have hσq : σ q = endOf (m*d) te g := by unfold σ endOf; rw [hqcast]
  have hσend : σ (min q n) = endOf (m*d) te g := by
    rcases le_total q n with h | h
    · rw [min_eq_left h, hσq]
    · rw [min_eq_right h, hσn, ← hσq]
      have hcast : (n : ℝ) ≤ q := by exact_mod_cast h
      exact (min_eq_right (((div_le_iff₀ hd).mp (Nat.le_ceil (te / d))).trans
        (mul_le_mul_of_nonneg_right hcast hd.le))).symm
  have hshort (l : ℕ) (hl : l < n) :
      (∫ u in startOf d l..endOf d te l, f l u) = ∫ u in σ l..σ (l + 1), W u ∧
        IntervalIntegrable W volume (σ l) (σ (l + 1)) := by
    have hσl : σ l = startOf d l := min_eq_left (hstart l hl).le
    have hσl' : σ (l + 1) = endOf d te l := by simp only [σ, startOf, endOf, Nat.cast_add, Nat.cast_one]
    rw [hσl, hσl']
    have hzero : 0 ≤ startOf d l := mul_nonneg (Nat.cast_nonneg _) hd.le
    have hle : startOf d l ≤ endOf d te l :=
      le_min (mul_le_mul_of_nonneg_right (by linarith : (l : ℝ) ≤ l + 1) hd.le) (hstart l hl).le
    have hi : IntervalIntegrable (f l) volume (startOf d l) (endOf d te l) :=
      ((hf l).mono (Icc_subset_Icc hzero (min_le_right _ _))).intervalIntegrable_of_Icc hle
    have he : EqOn (f l) W (Ioo (startOf d l) (endOf d te l)) := by
      intro u hu
      have hu₀ := hzero.trans hu.1.le
      have hfloor : ⌊u / d⌋₊ = l := (Nat.floor_eq_iff (div_nonneg hu₀ hd.le)).mpr
        ⟨(le_div_iff₀ hd).mpr hu.1.le, (div_lt_iff₀ hd).mpr (hu.2.trans_le (min_le_left _ _))⟩
      simp [W, hfloor]
    exact ⟨intervalIntegral.integral_congr_Ioo_of_le hle he,
      hi.congr_uIoo (by rwa [uIoo_of_le hle])⟩
  rw [lngB_compare_block_range _ _ _ hm]
  change (∑ l ∈ Finset.Ico p (min q n), ∫ u in startOf d l..endOf d te l, f l u) = _
  have hn (l : ℕ) (hl : l ∈ Finset.Ico p (min q n)) : l < n :=
    (Finset.mem_Ico.mp hl).2.trans_le (min_le_right _ _)
  calc
    _ = ∑ l ∈ Finset.Ico p (min q n), ∫ u in σ l..σ (l + 1), W u :=
      Finset.sum_congr rfl fun l hl => (hshort l (hn l hl)).1
    _ = ∫ u in σ p..σ (min q n), W u :=
      intervalIntegral.sum_integral_adjacent_intervals_Ico (le_min hpq hpn.le)
        (fun l hl => (hshort l (hn l (Finset.mem_Ico.mpr hl))).2)
    _ = _ := by rw [hσp, hσend]

end ChaosF.Proofs
