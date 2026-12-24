module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.MeetProb

/-! # Part F, Section 9: encounter probabilities on the longer horizon -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set Classical
open scoped ENNReal

theorem lngA_meet_main (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (N : ℕ) (hN : 1 ≤ N)
    (hs : sc xT N ≤ pad / 6) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (r V : ℝ) (hr : 0 < r) (hV1 : V ≤ 1)
    (hrs : r ≤ V * sc xT N) (z' : Phase) :
    markLaw f t₀ {z | ∃ u ∈ Icc 0 (2 * sc xT N), ‖(ref φ t₀ u z).1 - (ref φ t₀ u z').1‖ ≤ r ∧
        ‖(ref φ t₀ u z).2 - (ref φ t₀ u z').2‖ ≤ V} ≤
      ENNReal.ofReal (sp_meet_C Cf * sc xT N * r ^ 2 * V ^ 4) := by
  have hpad : 0 < pad := hf.pad_pos
  have hT : 0 < T := hf.T_pos
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hK1 : 1 ≤ max 1 Cf := le_max_left _ _
  have hK0 : 0 < max 1 Cf := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le one_pos hN)
  have hs0 : 0 < sc xT N := Real.rpow_pos_of_pos hN0 _
  have hs1 : sc xT N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num [xT, eta])
  set s := sc xT N with hsdef
  have hVpos : 0 < V := by
    by_contra h
    push_neg at h
    nlinarith
  set δ := min (r / (21 * V)) (1 / (21 * max 1 Cf)) with hδdef
  have hδpos : 0 < δ := lt_min (div_pos hr (by linarith)) (div_pos one_pos (by linarith))
  have hδ1 : δ * (21 * V) ≤ r :=
    (le_div_iff₀ (by linarith)).1 (min_le_left _ _)
  have hδ2 : δ * (21 * max 1 Cf) ≤ 1 :=
    (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have hδs : δ ≤ s := (min_le_left _ _).trans ((div_le_iff₀ (by linarith)).2 (by nlinarith))
  set n := ⌈2 * s / δ⌉₊ with hndef
  have hwin : ∀ w : ℝ, 0 ≤ w → w ≤ 3 * s → t₀ + w ∈ Icc (-pad / 2) (T + pad / 2) :=
    fun w hw0 hw1 => ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hwinP : ∀ w : ℝ, 0 ≤ w → w ≤ 3 * s → t₀ + w ∈ paddedWindow T pad :=
    fun w hw0 hw1 => ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have ht₀p : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  unfold markLaw
  set A : ℝ → Set Phase := fun v =>
    {z | ‖(ref φ t₀ v z).1 - (ref φ t₀ v z').1‖ ≤ 11 * r ∧ ‖(ref φ t₀ v z).2 - (ref φ t₀ v z').2‖ ≤ 21 * V}
    with hAdef
  have hcover : {z | ∃ u ∈ Icc 0 (2 * sc xT N), ‖(ref φ t₀ u z).1 - (ref φ t₀ u z').1‖ ≤ r ∧
        ‖(ref φ t₀ u z).2 - (ref φ t₀ u z').2‖ ≤ V} ⊆ ⋃ k ∈ Finset.range (n + 1), A ((k : ℝ) * δ) := by
    intro z hz
    obtain ⟨u, ⟨hu0, hu2s⟩, hu1, hu2⟩ := hz
    have hk1 : u ≤ (⌈u / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδpos).1 (Nat.le_ceil _)
    have hk2 : (⌈u / δ⌉₊ : ℝ) * δ < u + δ := by
      have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hu0 hδpos.le)) hδpos
      rwa [add_mul, div_mul_cancel₀ _ hδpos.ne', one_mul] at h
    have hkn : ⌈u / δ⌉₊ ≤ n :=
      Nat.ceil_mono (div_le_div_of_nonneg_right hu2s hδpos.le)
    refine Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hkn)) ?_
    have hv : (⌈u / δ⌉₊ : ℝ) * δ ∈ Icc u (u + δ) := ⟨hk1, hk2.le⟩
    have hW : ∀ w ∈ Icc u (u + δ), t₀ + w ∈ paddedWindow T pad :=
      fun w hw => hwinP w (le_trans hu0 hw.1) (by linarith [hw.2])
    obtain ⟨b1, b2⟩ := sp_mesh_step T pad Cf cf f hf φ hφ t₀ ht₀p z z' u δ r V
      hr hVpos (hrs.trans (mul_le_of_le_one_right hVpos.le hs1)) hδpos.le hδ1 hδ2 hW (by linarith) (by linarith) _ hv
    exact ⟨b1, b2⟩
  have hnδ : (n : ℝ) * δ ≤ 2 * s + δ := by
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * s / δ from div_nonneg (by linarith) hδpos.le)
    have h := mul_le_mul_of_nonneg_right (le_of_lt hc) hδpos.le
    rw [add_mul, div_mul_cancel₀ _ hδpos.ne', one_mul] at h
    linarith
  have hkδ : ∀ k ∈ Finset.range (n + 1), t₀ + (k : ℝ) * δ ∈ Icc (-pad / 2) (T + pad / 2) := by
    intro k hk
    have hk' : (k : ℝ) ≤ n := by
      have := Finset.mem_range.1 hk
      exact_mod_cast Nat.lt_succ_iff.1 this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkd : (k : ℝ) * δ ≤ 3 * s := by
      have := mul_le_mul_of_nonneg_right hk' hδpos.le
      linarith
    exact hwin _ (mul_nonneg hk0 hδpos.le) hkd
  have hn : (n : ℝ) + 1 ≤ 2 * s / δ + 2 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * s / δ from div_nonneg (by linarith) hδpos.le)
    linarith
  have key := sp_final_real s r V δ (max 1 Cf) (Cf * (sp_C0 * sp_C0) * 11 ^ 3 * 21 ^ 3) n hs0 hs1 hr
    hVpos hrs hK1 (mul_nonneg (mul_nonneg (mul_nonneg hCf (mul_nonneg sp_C0_nonneg sp_C0_nonneg)) (by norm_num))
      (by norm_num)) hδpos hδdef hn
  have hfinal : ((n : ℝ) + 1) * (Cf * ((sp_C0 * (11 * r) ^ 3) * (sp_C0 * (21 * V) ^ 3))) ≤
      sp_meet_C Cf * s * r ^ 2 * V ^ 4 := by
    rw [sp_meet_C, abs_of_nonneg hCf]
    have e : ((n : ℝ) + 1) * (Cf * ((sp_C0 * (11 * r) ^ 3) * (sp_C0 * (21 * V) ^ 3)))
        = ((n : ℝ) + 1) * (Cf * (sp_C0 * sp_C0) * 11 ^ 3 * 21 ^ 3 * (r ^ 3 * V ^ 3)) := by ring
    have e2 : (Cf * (sp_C0 * sp_C0) * 11 ^ 3 * 21 ^ 3 * (44 + 42 * max 1 Cf) + 1) * s * r ^ 2 * V ^ 4
        = Cf * (sp_C0 * sp_C0) * 11 ^ 3 * 21 ^ 3 * (44 + 42 * max 1 Cf) * (s * (r ^ 2 * V ^ 4))
          + s * (r ^ 2 * V ^ 4) := by ring
    rw [e, e2]
    have hpos : 0 ≤ s * (r ^ 2 * V ^ 4) := mul_nonneg hs0.le (by positivity)
    linarith [key]
  calc CoulombCutoff.initialMeasure (f t₀) {z | ∃ u ∈ Icc 0 (2 * sc xT N), ‖(ref φ t₀ u z).1 - (ref φ t₀ u z').1‖ ≤ r ∧
        ‖(ref φ t₀ u z).2 - (ref φ t₀ u z').2‖ ≤ V}
      ≤ CoulombCutoff.initialMeasure (f t₀) (⋃ k ∈ Finset.range (n + 1), A ((k : ℝ) * δ)) :=
        measure_mono hcover
    _ ≤ ∑ k ∈ Finset.range (n + 1), CoulombCutoff.initialMeasure (f t₀) (A ((k : ℝ) * δ)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal
          (Cf * ((sp_C0 * (11 * r) ^ 3) * (sp_C0 * (21 * V) ^ 3))) :=
        Finset.sum_le_sum fun k hk =>
          sp_box T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ ((k : ℝ) * δ) (hkδ k hk) z' (11 * r) (21 * V)
            (by linarith) (by linarith)
    _ = ENNReal.ofReal (((n : ℝ) + 1) * (Cf * ((sp_C0 * (11 * r) ^ 3) * (sp_C0 * (21 * V) ^ 3)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        ring
    _ ≤ ENNReal.ofReal (sp_meet_C Cf * s * r ^ 2 * V ^ 4) := ENNReal.ofReal_le_ofReal hfinal

private lemma lngA_meet_scale_le {N : ℕ} (hN : 1 ≤ N) {M a b : ℝ}
    (h : M ≤ (N : ℝ) ^ (b - a)) : M * sc a N ≤ sc b N := by
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold sc
  calc
    _ ≤ (N : ℝ) ^ (b - a) * (N : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hpos.le _)
    _ = _ := by rw [← Real.rpow_add hpos, sub_add_cancel]

/-- The cost of the distinguished secondary encounter edge. -/
theorem lngA_secondary_cost (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ z' : Phase,
      markLaw f t₀ {z | ∃ u ∈ Icc 0 (2 * sc xT N),
        ‖(ref φ t₀ u z).1 - (ref φ t₀ u z').1‖ ≤ 100 * sc (xT + xD) N ∧
        ‖(ref φ t₀ u z).2 - (ref φ t₀ u z').2‖ ≤ 10 * sc xs N} ≤
          ENNReal.ofReal (C * sc xrho N / N) := by
  let C := 100000000 * sp_meet_C Cf
  refine ⟨C, mul_pos (by norm_num) (sp_meet_C_pos Cf), ?_⟩
  by_cases hpad : 0 < pad
  swap
  · exact ⟨0, fun _ hf => (hpad hf.pad_pos).elim⟩
  obtain ⟨NH, hNH⟩ := sp_absorb (6 / pad) (0 - xT) (by norm_num [xT, eta])
  obtain ⟨NV, hNV⟩ := sp_absorb 10 (0 - xs) (by norm_num [xs, eta])
  obtain ⟨NR, hNR⟩ := sp_absorb 10 (xs - xD) (by norm_num [xs, xD, eta])
  refine ⟨max NH (max NV NR), ?_⟩
  intro f hf φ hφ N hN hN1 t₀ ht z'
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs : sc xT N ≤ pad / 6 := by
    have h := lngA_meet_scale_le hN1 (hNH N (by omega))
    have hzero : sc 0 N = 1 := Real.rpow_zero _
    rw [hzero] at h
    have hmul := mul_le_mul_of_nonneg_right h hpad.le
    have he : (6 / pad * sc xT N) * pad = 6 * sc xT N := by
      field_simp
    rw [he, one_mul] at hmul
    linarith
  have hV : 10 * sc xs N ≤ 1 := by
    have h := lngA_meet_scale_le hN1 (hNV N (by omega))
    simpa only [sc, Real.rpow_zero] using h
  have hr : 100 * sc (xT + xD) N ≤ (10 * sc xs N) * sc xT N := by
    have h := lngA_meet_scale_le hN1 (hNR N (by omega))
    have hT : 0 ≤ 10 * sc xT N := mul_nonneg (by norm_num) (Real.rpow_nonneg hpos.le _)
    have hmul := mul_le_mul_of_nonneg_right h hT
    have he : sc (xT + xD) N = sc xT N * sc xD N := Real.rpow_add hpos _ _
    rw [he]
    nlinarith only [hmul]
  have hrpos : 0 < 100 * sc (xT + xD) N :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hpos _)
  refine (lngA_meet_main T pad Cf cf f hf φ hφ N hN1 hs t₀ ht _ _ hrpos hV hr z').trans_eq ?_
  congr 1
  unfold C sc
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hpos.le, ← Real.rpow_mul_natCast hpos.le]
  calc
    _ = (100000000 * sp_meet_C Cf) *
        ((N : ℝ) ^ xT * (N : ℝ) ^ ((xT + xD) * (2 : ℕ)) * (N : ℝ) ^ (xs * (4 : ℕ))) := by ring
    _ = _ := by
      have hquot : (N : ℝ) ^ (xrho - 1) = (N : ℝ) ^ xrho / N := by
        rw [Real.rpow_sub hpos, Real.rpow_one]
      rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, mul_div_assoc, ← hquot]
      congr 1
      unfold xrho
      push_cast
      ring

end ChaosF.Proofs
