module

public import VPFPChaos.Tracking.F1.InitMeasure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Block F1: radial moments of the truncated kernel

This file proves the radial integration formula on `Pos`, defines the near-ball profile
`trkF1_cutNear`, and bounds the first, second and fourth radial moments of the truncated
inverse-distance kernel near the origin.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Radial integration formula for nonnegative measurable functions on `ℝ³`. -/
lemma trkF1_radial_lintegral (φ : ℝ → ℝ) (hφm : Measurable φ)
    (hφnn : ∀ r, 0 ≤ φ r)
    (hint : IntegrableOn (fun r : ℝ => r ^ 2 * φ r) (Ioi (0 : ℝ)) volume) :
    ∫⁻ y : Pos, ENNReal.ofReal (φ ‖y‖) ∂volume =
      ENNReal.ofReal (3 * volume.real (Metric.ball (0 : Pos) 1)) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * φ r) := by
  have hInt : Integrable (fun y : Pos => φ ‖y‖) volume := by
    rw [integrable_fun_norm_addHaar (μ := (volume : Measure Pos))]
    simpa [Pos, finrank_euclideanSpace_fin, smul_eq_mul] using hint
  have hnn : 0 ≤ᵐ[volume] fun y : Pos => φ ‖y‖ :=
    Filter.Eventually.of_forall fun y => hφnn ‖y‖
  have hnn2 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r : ℝ => r ^ 2 * φ r :=
    Filter.Eventually.of_forall fun r => mul_nonneg (sq_nonneg r) (hφnn r)
  have hof1 := ofReal_integral_eq_lintegral_ofReal hInt hnn
  have hof2 := ofReal_integral_eq_lintegral_ofReal hint hnn2
  rw [← hof1, ← hof2]
  congr 1
  rw [integral_fun_norm_addHaar (μ := (volume : Measure Pos)) φ]
  simp [Pos, smul_eq_mul, nsmul_eq_mul, mul_assoc]


/-- The radial profile of the truncated kernel restricted to the unit ball. -/
noncomputable def trkF1_cutNear (N k : ℕ) (r : ℝ) : ℝ :=
  if 0 < r ∧ r ≤ 1 then (min r⁻¹ (N : ℝ)) ^ k else 0

/-- Measurability of the near profile. -/
lemma trkF1_cutNear_measurable (N k : ℕ) : Measurable (trkF1_cutNear N k) := by
  unfold trkF1_cutNear
  have hm : Measurable (fun r : ℝ => (min r⁻¹ (N : ℝ)) ^ k) :=
    (measurable_id.inv.min measurable_const).pow_const k
  exact Measurable.ite (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) hm measurable_const

/-- Nonnegativity of the near profile for `N ≥ 1`. -/
lemma trkF1_cutNear_nonneg {N : ℕ} (hN : 0 < N) (k : ℕ) (r : ℝ) :
    0 ≤ trkF1_cutNear N k r := by
  unfold trkF1_cutNear
  split_ifs with h
  · have hr : 0 ≤ r⁻¹ := inv_nonneg.mpr h.1.le
    have hNr : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    exact pow_nonneg (le_min hr hNr) k
  · exact le_refl 0

/-- On the unit ball, the near profile is the `k`-th power of the truncated kernel. -/
lemma trkF1_cutNear_apply {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : 0 < k) (z : Pos) :
    trkF1_cutNear N k ‖z‖ = if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ k else 0 := by
  unfold trkF1_cutNear trkF1_cut
  by_cases hz0 : ‖z‖ = 0
  · have hzle : ‖z‖ ≤ 1 := by simp [hz0]
    rw [ite_eq_left hzle, ite_eq_right (by simp [hz0])]
    simp [hz0, zero_pow hk.ne']
  · have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
    by_cases hzle : ‖z‖ ≤ 1
    · rw [ite_eq_left ⟨hzpos, hzle⟩, ite_eq_left hzle]
    · have hnot : ¬ (0 < ‖z‖ ∧ ‖z‖ ≤ 1) := fun h => hzle h.2
      rw [ite_eq_right hnot, ite_eq_right hzle]

/-- Interval-integrability helper for bounded measurable functions on a compact interval. -/
private lemma trkF1_intervalIntegrable_of_bound {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hm : Measurable f) {C : ℝ} (hC : ∀ x ∈ Icc a b, ‖f x‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hfin : (volume : Measure ℝ) (Ioc a b) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hfin hm.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x ⟨hx.1.le, hx.2⟩

/-- Truncating the `Ioi 0` integral to the support interval `(0,1]`. -/
private lemma trkF1_Ioi_eq_Ioc_one {f : ℝ → ℝ}
    (h0 : ∀ r, r ≤ 0 → f r = 0) (h1 : ∀ r, 1 < r → f r = 0) :
    ∫ r in Ioi (0 : ℝ), f r = ∫ r in Ioc (0 : ℝ) 1, f r := by
  have hA : ∫ r in Ioi (0 : ℝ), f r = ∫ r, f r := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    exact h0 r (by simpa using hr)
  have hB : ∫ r in Ioc (0 : ℝ) 1, f r = ∫ r, f r := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    by_cases hr0 : r ≤ 0
    · exact h0 r hr0
    · have hr1 : 1 < r := by
        by_contra hle
        exact hr ⟨lt_of_not_ge hr0, le_of_not_gt hle⟩
      exact h1 r hr1
  rw [hA, ← hB]

/-- First radial moment of the truncated kernel near the origin is bounded by `1`. -/
lemma trkF1_near_one_integral_le (N : ℕ) (hN : 0 < N) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * trkF1_cutNear N 1 r ≤ 1 := by
  let f : ℝ → ℝ := fun r => r ^ 2 * trkF1_cutNear N 1 r
  have hzero0 : ∀ r, r ≤ 0 → f r = 0 := by
    intro r hr
    have hnot : ¬ (0 < r ∧ r ≤ 1) := fun h => not_lt_of_ge hr h.1
    simp [f, trkF1_cutNear, hnot]
  have hzero1 : ∀ r, 1 < r → f r = 0 := by
    intro r hr
    have hnot : ¬ (0 < r ∧ r ≤ 1) := fun h => not_le_of_gt hr h.2
    simp [f, trkF1_cutNear, hnot]
  rw [trkF1_Ioi_eq_Ioc_one hzero0 hzero1, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have hmf : Measurable f := by
    unfold f
    exact (measurable_id.pow_const 2).mul (trkF1_cutNear_measurable N 1)
  have hNi : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hbdd : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ (N : ℝ) ^ (1 : ℕ) + 1 := by
    intro x hx
    have hxnn : 0 ≤ x := hx.1
    have hfnn : 0 ≤ f x := mul_nonneg (sq_nonneg x) (trkF1_cutNear_nonneg hN 1 x)
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
    have hcut : trkF1_cutNear N 1 x ≤ (N : ℝ) := by
      unfold trkF1_cutNear
      split_ifs
      · simpa [pow_one] using pow_le_pow_left₀ (le_min (inv_nonneg.mpr hxnn) hNi) (min_le_right _ _) 1
      · exact hNi
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    calc f x = x ^ 2 * trkF1_cutNear N 1 x := rfl
      _ ≤ 1 * (N : ℝ) := mul_le_mul hx2 hcut (trkF1_cutNear_nonneg hN 1 x) (by norm_num)
      _ ≤ (N : ℝ) ^ (1 : ℕ) + 1 := by rw [pow_one]; linarith
  have hintf : IntervalIntegrable f volume 0 1 :=
    trkF1_intervalIntegrable_of_bound (by norm_num) hmf hbdd
  have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hle : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ (1 : ℝ) := by
    intro x hx
    by_cases h0 : 0 < x
    · have hx1 : x ≤ 1 := hx.2
      have hcut : trkF1_cutNear N 1 x = min x⁻¹ (N : ℝ) := by
        unfold trkF1_cutNear; rw [ite_eq_left ⟨h0, hx1⟩]; simp
      change x ^ 2 * trkF1_cutNear N 1 x ≤ 1
      rw [hcut]
      have hmin : min x⁻¹ (N : ℝ) ≤ x⁻¹ := min_le_left _ _
      calc x ^ 2 * min x⁻¹ (N : ℝ) ≤ x ^ 2 * x⁻¹ :=
            mul_le_mul_of_nonneg_left hmin (sq_nonneg x)
        _ = x := by field_simp [h0.ne']
        _ ≤ 1 := hx1
    · have hx0 : x = 0 := le_antisymm (not_lt.mp h0) hx.1
      subst hx0
      simp [f, trkF1_cutNear]
  calc ∫ x in (0 : ℝ)..1, f x ≤ ∫ x in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) hintf hint1 hle
    _ = 1 := by simp

/-- Second radial moment of the truncated kernel near the origin is bounded by `1`. -/
lemma trkF1_near_two_integral_le (N : ℕ) (hN : 0 < N) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * trkF1_cutNear N 2 r ≤ 1 := by
  let f : ℝ → ℝ := fun r => r ^ 2 * trkF1_cutNear N 2 r
  have hzero0 : ∀ r, r ≤ 0 → f r = 0 := by
    intro r hr
    have hnot : ¬ (0 < r ∧ r ≤ 1) := fun h => not_lt_of_ge hr h.1
    simp [f, trkF1_cutNear, hnot]
  have hzero1 : ∀ r, 1 < r → f r = 0 := by
    intro r hr
    have hnot : ¬ (0 < r ∧ r ≤ 1) := fun h => not_le_of_gt hr h.2
    simp [f, trkF1_cutNear, hnot]
  rw [trkF1_Ioi_eq_Ioc_one hzero0 hzero1, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have hmf : Measurable f := by
    unfold f
    exact (measurable_id.pow_const 2).mul (trkF1_cutNear_measurable N 2)
  have hNi : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hbdd : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ (N : ℝ) ^ 2 + 1 := by
    intro x hx
    have hxnn : 0 ≤ x := hx.1
    have hfnn : 0 ≤ f x := mul_nonneg (sq_nonneg x) (trkF1_cutNear_nonneg hN 2 x)
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
    have hcut : trkF1_cutNear N 2 x ≤ (N : ℝ) ^ 2 := by
      unfold trkF1_cutNear
      split_ifs
      · exact pow_le_pow_left₀ (le_min (inv_nonneg.mpr hxnn) hNi) (min_le_right _ _) 2
      · exact pow_nonneg hNi 2
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    calc f x = x ^ 2 * trkF1_cutNear N 2 x := rfl
      _ ≤ 1 * (N : ℝ) ^ 2 := mul_le_mul hx2 hcut (trkF1_cutNear_nonneg hN 2 x) (by norm_num)
      _ ≤ (N : ℝ) ^ 2 + 1 := by linarith
  have hintf : IntervalIntegrable f volume 0 1 :=
    trkF1_intervalIntegrable_of_bound (by norm_num) hmf hbdd
  have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hle : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ (1 : ℝ) := by
    intro x hx
    by_cases h0 : 0 < x
    · have hx1 : x ≤ 1 := hx.2
      have hcut : trkF1_cutNear N 2 x = (min x⁻¹ (N : ℝ)) ^ 2 := by
        unfold trkF1_cutNear; rw [ite_eq_left ⟨h0, hx1⟩]
      change x ^ 2 * trkF1_cutNear N 2 x ≤ 1
      rw [hcut]
      have hmin : min x⁻¹ (N : ℝ) ≤ x⁻¹ := min_le_left _ _
      have hmin2 : (min x⁻¹ (N : ℝ)) ^ 2 ≤ (x⁻¹) ^ 2 :=
        pow_le_pow_left₀ (le_min (inv_nonneg.mpr h0.le) hNi) hmin 2
      calc x ^ 2 * (min x⁻¹ (N : ℝ)) ^ 2 ≤ x ^ 2 * (x⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_left hmin2 (sq_nonneg x)
        _ = 1 := by field_simp [h0.ne']
    · have hx0 : x = 0 := le_antisymm (not_lt.mp h0) hx.1
      subst hx0
      simp [f, trkF1_cutNear]
  calc ∫ x in (0 : ℝ)..1, f x ≤ ∫ x in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) hintf hint1 hle
    _ = 1 := by simp


/-- Fourth radial moment of the truncated kernel near the origin is bounded by `2N`. -/
lemma trkF1_near_four_integral_le (N : ℕ) (hN : 0 < N) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * trkF1_cutNear N 4 r ≤ 2 * (N : ℝ) := by
  let f : ℝ → ℝ := fun r => r ^ 2 * trkF1_cutNear N 4 r
  have hzero0 : ∀ r, r ≤ 0 → f r = 0 := by
    intro r hr
    have hnot : ¬ (0 < r ∧ r ≤ 1) := fun h => not_lt_of_ge hr h.1
    simp [f, trkF1_cutNear, hnot]
  have hzero1 : ∀ r, 1 < r → f r = 0 := by
    intro r hr
    have hnot : ¬ (0 < r ∧ r ≤ 1) := fun h => not_le_of_gt hr h.2
    simp [f, trkF1_cutNear, hnot]
  rw [trkF1_Ioi_eq_Ioc_one hzero0 hzero1,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let c : ℝ := (N : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr hNr
  have hc1 : c ≤ 1 := by
    dsimp [c]
    exact inv_le_one_of_one_le₀ hN1
  have hcN : c * (N : ℝ) = 1 := by
    dsimp [c]; field_simp [hNr.ne']
  have hmf : Measurable f := by
    unfold f
    exact (measurable_id.pow_const 2).mul (trkF1_cutNear_measurable N 4)
  have hcut_bdd : ∀ x : ℝ, trkF1_cutNear N 4 x ≤ (N : ℝ) ^ 4 := by
    intro x
    unfold trkF1_cutNear
    split_ifs
    · exact pow_le_pow_left₀ (le_min (inv_nonneg.mpr (by linarith [le_refl (0:ℝ)])) hNr.le)
        (min_le_right _ _) 4
    · exact pow_nonneg hNr.le 4
  have hfbdd : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ (N : ℝ) ^ 4 := by
    intro x hx
    have hxnn : 0 ≤ x := hx.1
    have hfnn : 0 ≤ f x := mul_nonneg (sq_nonneg x) (trkF1_cutNear_nonneg hN 4 x)
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    exact (mul_le_mul_of_nonneg_left (hcut_bdd x) (sq_nonneg x)).trans
      (by simpa using mul_le_mul_of_nonneg_right hx2 (pow_nonneg hNr.le 4))
  have hint01 : IntervalIntegrable f volume 0 1 :=
    trkF1_intervalIntegrable_of_bound (by norm_num) hmf hfbdd
  have hint0c : IntervalIntegrable f volume 0 c :=
    trkF1_intervalIntegrable_of_bound (by linarith) hmf (fun x hx => by
      have hx1 : x ≤ 1 := by linarith [hx.2]
      exact hfbdd x ⟨hx.1, hx1⟩)
  have hintc1 : IntervalIntegrable f volume c 1 :=
    trkF1_intervalIntegrable_of_bound hc1 hmf (fun x hx => by
      exact hfbdd x ⟨hc.le.trans hx.1, hx.2⟩)
  have hsplit : ∫ x in (0 : ℝ)..1, f x =
      (∫ x in (0 : ℝ)..c, f x) + ∫ x in c..1, f x := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint0c hintc1]
  rw [hsplit]
  -- bound on (0,c]
  have hleft : ∫ x in (0 : ℝ)..c, f x ≤ (N : ℝ) := by
    have hint_const : IntervalIntegrable (fun _ : ℝ => (N : ℝ) ^ 4 * c ^ 2) volume 0 c :=
      intervalIntegrable_const
    have hle : ∀ x ∈ Icc (0 : ℝ) c, f x ≤ (N : ℝ) ^ 4 * c ^ 2 := by
      intro x hx
      have hx2 : x ^ 2 ≤ c ^ 2 := by
        have hxnn : 0 ≤ x := hx.1
        exact pow_le_pow_left₀ hxnn hx.2 2
      calc f x = x ^ 2 * trkF1_cutNear N 4 x := rfl
        _ ≤ c ^ 2 * (N : ℝ) ^ 4 :=
            mul_le_mul hx2 (hcut_bdd x) (trkF1_cutNear_nonneg hN 4 x) (sq_nonneg c)
        _ = (N : ℝ) ^ 4 * c ^ 2 := by ring
    calc ∫ x in (0 : ℝ)..c, f x ≤ ∫ x in (0 : ℝ)..c, (N : ℝ) ^ 4 * c ^ 2 :=
          intervalIntegral.integral_mono_on hc.le hint0c hint_const hle
      _ = (N : ℝ) ^ 4 * c ^ 2 * c := by
          rw [intervalIntegral.integral_const]; simp [sub_zero, smul_eq_mul]; ring
      _ = (N : ℝ) := by
          dsimp [c]
          field_simp [hNr.ne']
  -- bound on [c,1]
  have hzero_not_mem : (0 : ℝ) ∉ Set.uIcc c 1 := by
    rw [Set.uIcc_of_le hc1]
    intro h0
    exact absurd h0.1 (not_le_of_gt hc)
  have hright : ∫ x in c..1, f x ≤ (N : ℝ) := by
    have hle : ∀ x ∈ Icc c 1, f x ≤ x ^ (-2 : ℝ) := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hc hx.1
      have hcut : trkF1_cutNear N 4 x = (min x⁻¹ (N : ℝ)) ^ 4 := by
        unfold trkF1_cutNear
        rw [ite_eq_left ⟨hxpos, hx.2⟩]
      have hmin : min x⁻¹ (N : ℝ) ≤ x⁻¹ := min_le_left _ _
      have hmin4 : (min x⁻¹ (N : ℝ)) ^ 4 ≤ (x⁻¹) ^ 4 :=
        pow_le_pow_left₀ (le_min (inv_nonneg.mpr hxpos.le) hNr.le) hmin 4
      calc f x = x ^ 2 * trkF1_cutNear N 4 x := rfl
        _ = x ^ 2 * (min x⁻¹ (N : ℝ)) ^ 4 := by rw [hcut]
        _ ≤ x ^ 2 * (x⁻¹) ^ 4 := mul_le_mul_of_nonneg_left hmin4 (sq_nonneg x)
        _ = x ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hxpos.le]
            simp only [Real.rpow_natCast]
            field_simp [hxpos.ne']
    have hint_rpow : IntervalIntegrable (fun x : ℝ => x ^ (-2 : ℝ)) volume c 1 :=
      intervalIntegral.intervalIntegrable_rpow (μ := (volume : Measure ℝ)) (Or.inr hzero_not_mem)
    have hInt_rpow : ∫ x in c..1, x ^ (-2 : ℝ) = (N : ℝ) - 1 := by
      rw [integral_rpow (Or.inr ⟨by norm_num, hzero_not_mem⟩)]
      have h1 : (1 : ℝ) ^ ((-2 : ℝ) + 1) = 1 := by
        rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, inv_one]
      have h2 : c ^ ((-2 : ℝ) + 1) = (N : ℝ) := by
        rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
        dsimp [c]
        rw [inv_inv]
      rw [h1, h2]
      ring
    calc ∫ x in c..1, f x ≤ ∫ x in c..1, x ^ (-2 : ℝ) :=
          intervalIntegral.integral_mono_on hc1 hintc1 hint_rpow hle
      _ = (N : ℝ) - 1 := hInt_rpow
      _ ≤ (N : ℝ) := by linarith
  calc (∫ x in (0 : ℝ)..c, f x) + ∫ x in c..1, f x ≤ (N : ℝ) + (N : ℝ) :=
        add_le_add hleft hright
    _ = 2 * (N : ℝ) := by ring

end VPFPChaos.Tracking.F1
