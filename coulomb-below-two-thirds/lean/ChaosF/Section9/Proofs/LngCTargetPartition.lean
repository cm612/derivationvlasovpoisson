module

public import ChaosF.Section9.Proofs.LngCShell
public import ChaosF.Section9.Proofs.LngCTargetGap

/-! # The time partition for an ordinary target (L10692–10705, L11042–11051) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

lemma lngC_target_jump {N : ℕ} {S : Finset ℝ} (hs : ∀ x, x ∈ S ↔ IsLvl N x)
    (F : ℝ → ℝ) {A : ℝ} (ha : 0 ≤ A) (h : (S.card : ℝ) * A < F xD - F xe) :
    ∃ x y, IsLvl N x ∧ IsPrev N x y ∧ A < F y - F x := by
  have he : xe ≤ xD := by norm_num [xe, xD, eta]
  have h₀ : xe ∈ S := (hs xe).mpr ⟨⟨le_rfl, he⟩, Or.inl rfl⟩
  let R := fun y => S.filter (fun x => x < y)
  let B := S.filter (fun y => F y ≤ F xe + ((R y).card : ℝ) * A)
  have hB : B.Nonempty := ⟨xe, Finset.mem_filter.mpr ⟨h₀,
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ha)⟩⟩
  let x := B.max' hB
  obtain ⟨hx, hxF⟩ := Finset.mem_filter.mp (show x ∈ B from Finset.max'_mem B hB)
  have hxl := (hs x).mp hx
  have hxD : x < xD := by
    apply lt_of_le_of_ne hxl.1.2
    intro hh
    have hc : ((R x).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_filter_le S _
    rw [← hh] at h
    linarith [mul_le_mul_of_nonneg_right hc ha]
  obtain ⟨y, hy⟩ := lngC_target_prev hs hxl hxD
  have hyF : F xe + ((R y).card : ℝ) * A < F y := by
    by_contra! hy'
    exact (not_le.mpr hy.2.1) (Finset.le_max' B y (Finset.mem_filter.mpr ⟨(hs y).mpr hy.1, hy'⟩))
  refine ⟨x, y, hxl, hy, ?_⟩
  have hs' : R x ⊆ R y := by
    intro z hz
    obtain ⟨hzm, hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzm, hzx.trans hy.2.1⟩
  have hc := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs').mpr
    ⟨x, Finset.mem_filter.mpr ⟨hx, hy.2.1⟩, fun hh => lt_irrefl x (Finset.mem_filter.mp hh).2⟩)
  have hc' : ((R x).card : ℝ) + 1 ≤ (R y).card := by exact_mod_cast Nat.succ_le_of_lt hc
  linarith [mul_le_mul_of_nonneg_right hc' ha]

/-- Use the trigger itself at the top level, including on blocks longer than the nominal scale. -/
noncomputable def lngC_target_time {N : ℕ} (D : Block N) (H : Entries N)
    (i : Fin N) (t x : ℝ) : ℝ :=
  if x = xD then t else min t (att D H (sc x N) i + sc (xT + x - xD) N)

lemma lngC_target_time_mem {N : ℕ} {D : Block N} (H : Entries N)
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 D.tf) (x : ℝ) :
    lngC_target_time D H i t x ∈ Icc 0 t := by
  unfold lngC_target_time
  split
  · exact ⟨ht.1, le_rfl⟩
  have hn : 0 ≤ att D H (sc x N) i := by
    unfold att
    apply le_csInf ⟨D.tf + 1, Or.inl rfl⟩
    rintro u (hu | hu)
    · rw [mem_singleton_iff.mp hu]
      linarith [ht.1, ht.2]
    · exact hu.1.1
  exact ⟨le_min ht.1 (add_nonneg hn (Real.rpow_nonneg (Nat.cast_nonneg _) _)), min_le_left _ _⟩

theorem lngC_target_partition {N : ℕ} {D : Block N} (H : Entries N) (i : Fin N)
    {S : Finset ℝ} (hs : ∀ x, x ∈ S ↔ IsLvl N x)
    {t U A : ℝ} (ht : t ∈ Icc 0 D.tf) (ha : 0 ≤ A)
    (hi : IntegrableOn (lngC_shell D H U i) (Ioc 0 t))
    (h : ((S.card : ℝ) + 1) * A < shellB D H U 0 t i) :
    A < shellB D H U 0 (lngC_target_time D H i t xe) i ∨
    ∃ x y, IsLvl N x ∧ IsPrev N x y ∧
      att D H (sc x N) i + sc (xT + x - xD) N < lngC_target_time D H i t y ∧
      A < shellB D H U (att D H (sc x N) i + sc (xT + x - xD) N)
        (lngC_target_time D H i t y) i := by
  by_cases he : A < shellB D H U 0 (lngC_target_time D H i t xe) i
  · exact Or.inl he
  right
  let T := lngC_target_time D H i t
  have hm : ∀ x, T x ∈ Icc 0 t := lngC_target_time_mem H i ht
  have hD : T xD = t := by simp [T, lngC_target_time]
  obtain ⟨x, y, hx, hy, hxy⟩ := lngC_target_jump hs
    (fun x => shellB D H U 0 (T x) i) ha (by rw [hD]; dsimp only [T]; linarith)
  have hInt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      IntervalIntegrable (lngC_shell D H U i) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hi.mono_set fun _ hu => ⟨ha.trans_lt hu.1, hu.2.trans hb⟩)
  simp only [lngC_shell_eq] at hxy
  have hix := hInt le_rfl (hm x).1 (hm x).2
  have hlt : T x < T y := by
    by_contra! hyx
    have hp := intervalIntegral.integral_mono_interval le_rfl (hm y).1 hyx
      (Filter.Eventually.of_forall (lngC_shell_nonneg D H U i)) hix
    linarith
  have htt : T x = att D H (sc x N) i + sc (xT + x - xD) N := by
    have hxt := hlt.trans_le (hm y).2
    have hne := (hy.2.1.trans_le hy.1.1.2).ne
    simp only [T, lngC_target_time, ite_eq_right hne] at hxt ⊢
    exact min_eq_right (le_of_not_ge fun he => hxt.ne (min_eq_left he))
  refine ⟨x, y, hx, hy, htt ▸ hlt, ?_⟩
  rw [← htt, lngC_shell_eq]
  rw [← intervalIntegral.integral_add_adjacent_intervals hix
    (hInt (hm x).1 hlt.le (hm y).2)] at hxy
  linarith

end ChaosF.Proofs
