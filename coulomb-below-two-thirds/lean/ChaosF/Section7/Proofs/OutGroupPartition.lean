module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Partitioning a time interval by exterior impulse -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

private lemma out_group_partition_cover {s : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hs : ∀ i < n, s i ≤ s (i + 1)) :
    ∀ u ∈ Icc (s 0) (s n), ∃ i < n, u ∈ Icc (s i) (s (i + 1)) := by
  intro u hu
  have he : ∃ j, u ≤ s j := ⟨n, hu.2⟩
  let j := Nat.find he
  have hj : j ≤ n := Nat.find_min' he hu.2
  have hju : u ≤ s j := Nat.find_spec he
  by_cases hj0 : j = 0
  · refine ⟨0, hn, hu.1, ?_⟩
    exact (hj0 ▸ hju : u ≤ s 0).trans (hs _ hn)
  · have hjp : j - 1 < j := by omega
    have hsucc : j - 1 + 1 = j := by omega
    refine ⟨j - 1, hjp.trans_le hj, (lt_of_not_ge (Nat.find_min he hjp)).le, ?_⟩
    rwa [hsucc]

/-- A continuous nonnegative impulse density admits a consecutive partition
whose pieces each have impulse at most `d/h`. -/
theorem out_group_partition {a b d h : ℝ} (hab : a ≤ b) (hd : 0 < d) (hh : 0 < h)
    (F : ℝ → ℝ) (hc : ContinuousOn F (Icc a b)) (hn : ∀ x ∈ Icc a b, 0 ≤ F x) :
    ∃ (n : ℕ) (s : ℕ → ℝ), s 0 = a ∧ s n = b ∧
      (n : ℝ) ≤ 1 + h * (∫ u in a..b, F u) / d ∧
      (∀ i < n, a ≤ s i ∧ s i ≤ s (i + 1) ∧ s (i + 1) ≤ b ∧
        (∫ u in s i..s (i + 1), F u) ≤ d / h) ∧
      (∀ u ∈ Icc a b, ∃ i < n, u ∈ Icc (s i) (s (i + 1))) := by
  classical
  let G := fun t => ∫ u in a..t, F u
  let E := G b
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hab hn
  have hGa : G a = 0 := by simp [G]
  by_cases hE0 : E = 0
  · let s := fun i : ℕ => if i = 0 then a else b
    refine ⟨1, s, by simp [s], by simp [s], ?_, ?_, ?_⟩
    · change ((1 : ℕ) : ℝ) ≤ 1 + h * E / d
      simp [hE0]
    · intro i hi
      have hi' : i = 0 := by omega
      subst i
      simpa [s, hab, show (∫ u in a..b, F u) = 0 from hE0] using
        (div_nonneg hd.le hh.le : (0 : ℝ) ≤ d / h)
    · intro u hu
      exact ⟨0, by simp, by simpa [s] using hu⟩
  have hEpos : 0 < E := lt_of_le_of_ne hE (Ne.symm hE0)
  have hi (t : ℝ) (ht : t ∈ Icc a b) : IntervalIntegrable F volume a t :=
    (hc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hGc : ContinuousOn G (Icc a b) := by
    simpa only [G, uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval'
      (hc.intervalIntegrable_of_Icc (μ := volume) hab) (left_mem_uIcc (a := a) (b := b))
  have hGm : MonotoneOn G (Icc a b) := by
    intro u hu v hv huv
    apply sub_nonneg.mp
    change 0 ≤ (∫ t in a..v, F t) - ∫ t in a..u, F t
    rw [intervalIntegral.integral_interval_sub_left (hi v hv) (hi u hu)]
    exact intervalIntegral.integral_nonneg huv (fun t ht => hn t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩)
  let n := ⌊h * E / d⌋₊ + 1
  have hn0 : 0 < n := Nat.succ_pos _
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  let e := E / (n : ℝ)
  have he : 0 < e := div_pos hEpos hnR
  have hnlo : h * E / d < (n : ℝ) := by
    dsimp only [n]
    push_cast
    exact Nat.lt_floor_add_one _
  have hnhi : (n : ℝ) ≤ 1 + h * E / d := by
    have hb := Nat.floor_le (div_nonneg (mul_nonneg hh.le hE) hd.le)
    dsimp only [n]
    push_cast
    linarith
  have hecap : e ≤ d / h := (div_le_div_iff₀ hnR hh).mpr
    (by simpa only [mul_comm E h, mul_comm d (n : ℝ)] using ((div_lt_iff₀ hd).mp hnlo).le)
  have hne : (n : ℝ) * e = E := by
    dsimp only [e]
    rw [mul_div_cancel₀ _ hnR.ne']
  have hpoint (k : ℕ) (hk : k ≤ n) : ∃ w ∈ Icc a b, G w = (k : ℝ) * e := by
    have hkR : (k : ℝ) ≤ n := by exact_mod_cast hk
    apply intermediate_value_Icc hab hGc
    exact ⟨hGa ▸ mul_nonneg (Nat.cast_nonneg _) he.le,
      (mul_le_mul_of_nonneg_right hkR he.le).trans_eq hne⟩
  choose! w hw hG using hpoint
  let s := fun k => if k = 0 then a else if k = n then b else w k
  have hs0 : s 0 = a := by simp [s]
  have hsn : s n = b := by simp [s, hn0.ne']
  have hs (k : ℕ) (hk : k ≤ n) : s k ∈ Icc a b ∧ G (s k) = (k : ℝ) * e := by
    by_cases hk0 : k = 0
    · subst k
      simp [hs0, hGa, hab]
    by_cases hkn : k = n
    · subst k
      rw [hsn, hne]
      exact ⟨right_mem_Icc.mpr hab, rfl⟩
    · simpa only [s, ite_eq_right hk0, ite_eq_right hkn] using And.intro (hw k hk) (hG k hk)
  have hm (k : ℕ) (hk : k < n) : s k ≤ s (k + 1) := by
    have hks := hs k hk.le
    have hk1 := hs (k + 1) (Nat.succ_le_of_lt hk)
    by_contra! hlt
    have hc := hGm hk1.1 hks.1 hlt.le
    rw [hks.2, hk1.2, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hc
    linarith
  refine ⟨n, s, hs0, hsn, hnhi, ?_, ?_⟩
  · intro k hk
    have hks := hs k hk.le
    have hk1 := hs (k + 1) (Nat.succ_le_of_lt hk)
    refine ⟨hks.1.1, hm k hk, hk1.1.2, ?_⟩
    have hdiff : (∫ u in s k..s (k + 1), F u) = e := by
      rw [← intervalIntegral.integral_interval_sub_left (hi _ hk1.1) (hi _ hks.1)]
      change G (s (k + 1)) - G (s k) = e
      rw [hk1.2, hks.2, Nat.cast_add, Nat.cast_one]
      ring
    exact hdiff.le.trans hecap
  · rw [← hs0, ← hsn]
    exact out_group_partition_cover hn0 hm

end ChaosF.Proofs
