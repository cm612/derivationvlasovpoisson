module

public import ChaosF.Section7.Proofs.MksSlowMass

/-! # `mks_slow`, the two class conditions of `tcl_class` and the arithmetic. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- The class of triples `e`: speeds, a marked third label, and two launch velocities within `2u`. -/
def mks_Q1 (F : Pred) (N : ℕ) (s t₁ h' um : ℝ) (e : Fin 3) (w : Fin (1 + 2) → Phase) : Prop :=
  (‖(w 0).2‖ ≤ logScale N ^ 2 ∧ ‖(w 1).2‖ ≤ logScale N ^ 2 ∧
    ‖(w 0).2 - (w 1).2‖ ≤ (if e = 0 then 2 * um else 2 * logScale N ^ 2)) ∧ (mks_qm F N s t₁ h' (w 0) (w 2) ∧
    (e = 0 ∨ ‖(w (if e = 1 then 0 else 1)).2 - (w 2).2‖ ≤ 2 * um))

/-- The class of four labels `e`. -/
def mks_Q2 (F : Pred) (N : ℕ) (s t₁ h' a b h d um : ℝ) (e : Fin 2) (w : Fin (2 + 2) → Phase) : Prop :=
  (‖(w 0).2‖ ≤ logScale N ^ 2 ∧ ‖(w 1).2‖ ≤ logScale N ^ 2 ∧
    ‖(w 0).2 - (w 1).2‖ ≤ 2 * logScale N ^ 2) ∧ mks_qm F N s t₁ h' (w 0) (w 2) ∧
    mks_E F s a b h d um (mks_K N) (w (if e = 0 then 0 else 2)) (w 3)

/-- Translations of the second mark keep all velocities and the other marks. -/
theorem mks_upd {n : ℕ} (w : Fin (n + 2) → Phase) (x : Pos) :
    (∀ k, (Function.update w 1 (x, (w 1).2) k).2 = (w k).2) ∧
    (∀ k, k ≠ 1 → Function.update w 1 (x, (w 1).2) k = w k) := by
  refine ⟨fun k => ?_, fun k hk => Function.update_of_ne hk _ _⟩
  by_cases hk : k = 1
  · subst hk; simp
  · rw [Function.update_of_ne hk]

theorem mks_hsm {n : ℕ} (i : Fin n) (r : ℝ) : MeasurableSet {w : Fin n → Phase | ‖(w i).2‖ ≤ r} :=
  measurableSet_le (measurable_snd.comp (measurable_pi_apply i)).norm measurable_const

theorem mks_cond1 {T pad : ℝ} {F : Pred} (hφ : ReferenceFlow T pad F.E.f F.E.φ) {N : ℕ} (L : Restart N)
    {s t₁ um M1 : ℝ} (hs : s ∈ paddedWindow T pad) (hJ2 : Icc t₁ (t₁ + 8 * L.h') ⊆ paddedWindow T pad)
    (hM10 : 0 ≤ M1) (B : ℝ) (hB : (N : ℝ) ^ 3 * B = M1) (e : Fin 3)
    (hmass : (Measure.pi fun _ : Fin 3 => RepulsiveChaos.markLaw F.E.f s) {w | mks_S1 F N s t₁ L.h' um e w} ≤
      ENNReal.ofReal B) :
    MeasurableSet {w | mks_Q1 F N s t₁ L.h' um e w} ∧
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → mks_Q1 F N s t₁ L.h' um e w →
        mks_Q1 F N s t₁ L.h' um e (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
      0 ≤ M1 ∧
      (N : ℝ≥0∞) ^ (1 + 2) * (Measure.pi fun _ : Fin (1 + 2) => RepulsiveChaos.markLaw F.E.f s)
        {w | mks_Q1 F N s t₁ L.h' um e w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t s (w 0) - F.E.φ t s (w 1)).1‖ ≤ 20 * scRf N}
        ≤ ENNReal.ofReal M1 := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hqmm := mks_qmm (F := F) hφ hs N t₁ L.h' hJ2
  refine ⟨?_, ?_, hM10, ?_⟩
  · have h1 := (mks_hsm (n := 1 + 2) 0 (logScale N ^ 2)).inter ((mks_hsm (n := 1 + 2) 1 (logScale N ^ 2)).inter
      (mks_hvm (n := 1 + 2) 0 1 (if e = 0 then 2 * um else 2 * logScale N ^ 2)))
    have h2 := mks_hwm (n := 1 + 2) 0 2 (mks_qm F N s t₁ L.h') hqmm
    have h4 : MeasurableSet {w : Fin (1 + 2) → Phase |
        e = 0 ∨ ‖(w (if e = 1 then 0 else 1)).2 - (w 2).2‖ ≤ 2 * um} := by
      by_cases he : e = 0
      · simp [he]
      · simp only [he, false_or]
        exact mks_hvm _ _ _
    exact h1.inter (h2.inter h4)
  · intro w ξ _ h
    unfold mks_Q1 at h ⊢
    have hu := mks_upd (n := 1) w ((w 1).1 + scRf N • ξ)
    have h0 := hu.2 0 (by decide)
    have h2 := hu.2 2 (by decide)
    simp only [hu.1, h0, h2]
    exact h
  · have hsub : {w : Fin (1 + 2) → Phase | mks_Q1 F N s t₁ L.h' um e w ∧
        scBf N / 4 ≤ ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ∧
        ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
        ‖(F.E.φ t s (w 0) - F.E.φ t s (w 1)).1‖ ≤ 20 * scRf N} ⊆
        {w : Fin 3 → Phase | mks_S1 F N s t₁ L.h' um e w} := by
      rintro w ⟨hw, -, t, ht, -, -, hx⟩
      obtain ⟨⟨h1, h2, h3'⟩, h4⟩ := hw
      exact ⟨⟨h1, h2, h3', t, ht, hx⟩, h4⟩
    refine (mul_le_mul_right ((measure_mono hsub).trans hmass) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hN0, ← ENNReal.ofReal_mul (pow_nonneg hN0 _), ← hB]

theorem mks_cond2 {T pad : ℝ} {F : Pred} (hφ : ReferenceFlow T pad F.E.f F.E.φ) {N : ℕ} (L : Restart N)
    {s t₁ um M2 : ℝ} (hs : s ∈ paddedWindow T pad) (hJ2 : Icc t₁ (t₁ + 8 * L.h') ⊆ paddedWindow T pad)
    (hI : Icc L.I.a L.I.b ⊆ paddedWindow T pad) (hM20 : 0 ≤ M2) (B : ℝ) (hB : (N : ℝ) ^ 4 * B = M2) (e : Fin 2)
    (hmass : (Measure.pi fun _ : Fin 4 => RepulsiveChaos.markLaw F.E.f s)
      {w | mks_S2 F N s t₁ L.h' L.I.a L.I.b L.I.h L.I.d um e w} ≤ ENNReal.ofReal B) :
    MeasurableSet {w | mks_Q2 F N s t₁ L.h' L.I.a L.I.b L.I.h L.I.d um e w} ∧
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → mks_Q2 F N s t₁ L.h' L.I.a L.I.b L.I.h L.I.d um e w →
        mks_Q2 F N s t₁ L.h' L.I.a L.I.b L.I.h L.I.d um e
          (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
      0 ≤ M2 ∧
      (N : ℝ≥0∞) ^ (2 + 2) * (Measure.pi fun _ : Fin (2 + 2) => RepulsiveChaos.markLaw F.E.f s)
        {w | mks_Q2 F N s t₁ L.h' L.I.a L.I.b L.I.h L.I.d um e w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t s (w 0) - F.E.φ t s (w 1)).1‖ ≤ 20 * scRf N}
        ≤ ENNReal.ofReal M2 := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hqmm := mks_qmm (F := F) hφ hs N t₁ L.h' hJ2
  have hEm := mks_E_meas (F := F) hφ hs L.I.a L.I.b L.I.h L.I.d um (mks_K N) hI
  refine ⟨?_, ?_, hM20, ?_⟩
  · have h1 := (mks_hsm (n := 2 + 2) 0 (logScale N ^ 2)).inter ((mks_hsm (n := 2 + 2) 1 (logScale N ^ 2)).inter
      (mks_hvm (n := 2 + 2) 0 1 (2 * logScale N ^ 2)))
    have h2 := mks_hwm (n := 2 + 2) 0 2 (mks_qm F N s t₁ L.h') hqmm
    have h4 := mks_hwm (n := 2 + 2) (if e = 0 then 0 else 2) 3
      (mks_E F s L.I.a L.I.b L.I.h L.I.d um (mks_K N)) hEm
    exact h1.inter (h2.inter h4)
  · intro w ξ _ h
    unfold mks_Q2 at h ⊢
    have hu := mks_upd (n := 2) w ((w 1).1 + scRf N • ξ)
    have h0 := hu.2 0 (by decide)
    have h2 := hu.2 2 (by decide)
    have h3' := hu.2 3 (by decide)
    have hk := hu.2 (if e = 0 then 0 else 2) (by split_ifs <;> decide)
    simp only [hu.1, h0, h2, h3', hk]
    exact h
  · have hsub : {w : Fin (2 + 2) → Phase | mks_Q2 F N s t₁ L.h' L.I.a L.I.b L.I.h L.I.d um e w ∧
        scBf N / 4 ≤ ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ∧
        ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
        ‖(F.E.φ t s (w 0) - F.E.φ t s (w 1)).1‖ ≤ 20 * scRf N} ⊆
        {w : Fin 4 → Phase | mks_S2 F N s t₁ L.h' L.I.a L.I.b L.I.h L.I.d um e w} := by
      rintro w ⟨hw, -, t, ht, -, -, hx⟩
      obtain ⟨⟨h1, h2, h3'⟩, h4⟩ := hw
      exact ⟨⟨h1, h2, h3', t, ht, hx⟩, h4⟩
    refine (mul_le_mul_right ((measure_mono hsub).trans hmass) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hN0, ← ENNReal.ofReal_mul (pow_nonneg hN0 _), ← hB]

/-- The arithmetic of the clause `slow`. -/
theorem mks_arith (N q4 m₀ m : ℕ) (Cc1 Cc2 A A' C₀ τ h' R z' ρ h d um X M1 M2 D3 D4 Lg B0 Λ₁ q : ℝ)
    (hN0 : (0 : ℝ) < N) (hq : q = (N : ℝ)⁻¹) (hCc1 : 0 < Cc1) (hCc2 : 0 < Cc2) (hA0 : 0 < A) (hA'0 : 0 < A')
    (hC₀ : 0 < C₀) (hτ : 0 < τ) (hh'0 : 0 < h') (hR : 0 < R) (hz'0 : 0 < z') (hz'ρ : z' ≤ ρ) (hh0 : 0 ≤ h)
    (hu0 : 0 ≤ um) (hL1 : 1 ≤ Lg) (hX : X = τ * R ^ 2 * h' * R ^ 2)
    (hM1 : M1 = (N : ℝ) ^ 3 * (A * (Lg ^ 4 * X * um ^ 3)))
    (hM2 : M2 = (N : ℝ) ^ 4 * (A' * (Lg ^ 5 * X * (h * um ^ 4 * d ^ 2))))
    (hD3 : D3 = 3 * (q4 : ℝ) ^ 2) (hD4 : D4 = (((q4 : ℝ) + 1) * (10 + 1)) * ((q4 : ℝ) * q4 * 10))
    (hq4r : (q4 : ℝ) ≤ (C₀ + 1) * Lg ^ m₀)
    (hm1 : 4 + 2 * m₀ ≤ m) (hm2 : 5 + 3 * m₀ ≤ m)
    (hB0 : B0 = 9 * Cc1 * A * (C₀ + 2) ^ 2 + 220 * Cc2 * A' * (C₀ + 2) ^ 3) (hΛ : 2 * B0 * Lg ^ m ≤ Λ₁) :
    2 * (q / z') * (3 * (Cc1 * ((z' / R) ^ 2 * M1) * D3) + 2 * (Cc2 * ((z' / R) ^ 2 * M2) * D4)) ≤
      Λ₁ * (N * τ * ρ * (N * h' * R ^ 2) * (um ^ 3 + N * h * d ^ 2 * um ^ 4)) := by
  have hL0 : 0 ≤ Lg := zero_le_one.trans hL1
  have hB00 : 0 < B0 := by rw [hB0]; positivity
  have hq0 : 0 ≤ 2 * (q / z') := by rw [hq]; positivity
  have hLm0 : 1 ≤ Lg ^ m₀ := one_le_pow₀ hL1
  have hD3r : D3 ≤ 3 * (C₀ + 2) ^ 2 * Lg ^ (2 * m₀) := by
    have h1 : (q4 : ℝ) ≤ (C₀ + 2) * Lg ^ m₀ :=
      hq4r.trans (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hLm0))
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    rw [hD3]
    rw [mul_comm 2 m₀, pow_mul]
    linarith
  have hD4r : D4 ≤ 110 * (C₀ + 2) ^ 3 * Lg ^ (3 * m₀) := by
    have h1 : (q4 : ℝ) ≤ (C₀ + 2) * Lg ^ m₀ :=
      hq4r.trans (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hLm0))
    have h2 : (q4 : ℝ) + 1 ≤ (C₀ + 2) * Lg ^ m₀ := by
      have e : (C₀ + 2) * Lg ^ m₀ = (C₀ + 1) * Lg ^ m₀ + Lg ^ m₀ := by ring
      linarith
    have h3' : ((q4 : ℝ) + 1) * q4 * q4 ≤ ((C₀ + 2) * Lg ^ m₀) ^ 3 := by
      rw [show ((C₀ + 2) * Lg ^ m₀) ^ 3 = ((C₀ + 2) * Lg ^ m₀) * ((C₀ + 2) * Lg ^ m₀) *
        ((C₀ + 2) * Lg ^ m₀) by ring]
      have h0 : (0 : ℝ) ≤ (C₀ + 2) * Lg ^ m₀ := mul_nonneg (by linarith) (zero_le_one.trans hLm0)
      exact mul_le_mul (mul_le_mul h2 h1 (Nat.cast_nonneg _) h0) h1 (Nat.cast_nonneg _) (mul_nonneg h0 h0)
    have e1 : D4 = 110 * (((q4 : ℝ) + 1) * q4 * q4) := by rw [hD4]; ring
    have e2 : 110 * (C₀ + 2) ^ 3 * Lg ^ (3 * m₀) = 110 * ((C₀ + 2) * Lg ^ m₀) ^ 3 := by
      rw [mul_comm 3 m₀, pow_mul]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h3' (by norm_num)
  obtain ⟨Lm, hLm⟩ : ∃ Lm : ℝ, Lm = Lg ^ m := ⟨_, rfl⟩
  have hLm0' : 0 ≤ Lm := hLm ▸ pow_nonneg hL0 _
  have hl1 : Lg ^ 4 * Lg ^ (2 * m₀) ≤ Lm := by
    rw [hLm, ← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  have hl2 : Lg ^ 5 * Lg ^ (3 * m₀) ≤ Lm := by
    rw [hLm, ← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (N : ℝ) ^ 3 * τ * h' * R ^ 2 * z' ^ 2 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hN0.le _) hτ.le) hh'0.le) (sq_nonneg _))
      (sq_nonneg _)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (N : ℝ) * (h * um ^ 4 * d ^ 2) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact mul_nonneg hN0.le (mul_nonneg (mul_nonneg hh0 (pow_nonneg hu0 _)) (sq_nonneg _))
  have eM1 : (z' / R) ^ 2 * M1 = A * Lg ^ 4 * um ^ 3 * Y := by
    rw [hM1, hY, hX]; field_simp
  have eM2 : (z' / R) ^ 2 * M2 = A' * Lg ^ 5 * W * Y := by
    rw [hM2, hY, hW, hX]; field_simp
  have t1 : 3 * (Cc1 * ((z' / R) ^ 2 * M1) * D3) ≤ (9 * Cc1 * A * (C₀ + 2) ^ 2) * Lm * um ^ 3 * Y := by
    have h0 : 0 ≤ Cc1 * (A * Lg ^ 4 * um ^ 3 * Y) :=
      mul_nonneg hCc1.le (mul_nonneg (mul_nonneg (mul_nonneg hA0.le (pow_nonneg hL0 _)) (pow_nonneg hu0 _)) hY0)
    rw [eM1]
    have h1 := mul_le_mul_of_nonneg_left hD3r h0
    have h2 := mul_le_mul_of_nonneg_left hl1 (show 0 ≤ 9 * Cc1 * A * (C₀ + 2) ^ 2 * um ^ 3 * Y from
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hu0 _)) hY0)
    have e3 : Cc1 * (A * Lg ^ 4 * um ^ 3 * Y) * (3 * (C₀ + 2) ^ 2 * Lg ^ (2 * m₀)) * 3 =
        9 * Cc1 * A * (C₀ + 2) ^ 2 * um ^ 3 * Y * (Lg ^ 4 * Lg ^ (2 * m₀)) := by ring
    have e4 : (9 * Cc1 * A * (C₀ + 2) ^ 2) * Lm * um ^ 3 * Y = 9 * Cc1 * A * (C₀ + 2) ^ 2 * um ^ 3 * Y * Lm := by
      ring
    rw [e4]
    linarith
  have t2 : 2 * (Cc2 * ((z' / R) ^ 2 * M2) * D4) ≤ (220 * Cc2 * A' * (C₀ + 2) ^ 3) * Lm * W * Y := by
    have h0 : 0 ≤ Cc2 * (A' * Lg ^ 5 * W * Y) :=
      mul_nonneg hCc2.le (mul_nonneg (mul_nonneg (mul_nonneg hA'0.le (pow_nonneg hL0 _)) hW0) hY0)
    rw [eM2]
    have h1 := mul_le_mul_of_nonneg_left hD4r h0
    have h2 := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ 220 * Cc2 * A' * (C₀ + 2) ^ 3 * W * Y from
      mul_nonneg (mul_nonneg (by positivity) hW0) hY0)
    have e3 : Cc2 * (A' * Lg ^ 5 * W * Y) * (110 * (C₀ + 2) ^ 3 * Lg ^ (3 * m₀)) * 2 =
        220 * Cc2 * A' * (C₀ + 2) ^ 3 * W * Y * (Lg ^ 5 * Lg ^ (3 * m₀)) := by ring
    have e4 : (220 * Cc2 * A' * (C₀ + 2) ^ 3) * Lm * W * Y = 220 * Cc2 * A' * (C₀ + 2) ^ 3 * W * Y * Lm := by ring
    rw [e4]
    linarith
  have t3 : 3 * (Cc1 * ((z' / R) ^ 2 * M1) * D3) + 2 * (Cc2 * ((z' / R) ^ 2 * M2) * D4) ≤
      B0 * Lm * (um ^ 3 + W) * Y := by
    have h1 : 0 ≤ (9 * Cc1 * A * (C₀ + 2) ^ 2) * Lm * W * Y :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hLm0') hW0) hY0
    have h2 : 0 ≤ (220 * Cc2 * A' * (C₀ + 2) ^ 3) * Lm * um ^ 3 * Y :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hLm0') (pow_nonneg hu0 _)) hY0
    have e : B0 * Lm * (um ^ 3 + W) * Y = (9 * Cc1 * A * (C₀ + 2) ^ 2) * Lm * um ^ 3 * Y +
        (220 * Cc2 * A' * (C₀ + 2) ^ 3) * Lm * W * Y +
        (9 * Cc1 * A * (C₀ + 2) ^ 2) * Lm * W * Y + (220 * Cc2 * A' * (C₀ + 2) ^ 3) * Lm * um ^ 3 * Y := by
      rw [hB0]; ring
    rw [e]
    linarith
  refine (mul_le_mul_of_nonneg_left t3 hq0).trans ?_
  have eW : um ^ 3 + W = um ^ 3 + N * h * d ^ 2 * um ^ 4 := by
    rw [hW]; ring
  have hW' : 0 ≤ um ^ 3 + W := add_nonneg (pow_nonneg hu0 _) hW0
  rw [← eW]
  obtain ⟨Z0, hZ0⟩ : ∃ Z0 : ℝ, Z0 = (N : ℝ) ^ 2 * τ * h' * R ^ 2 := ⟨_, rfl⟩
  have hZ00 : 0 ≤ Z0 := by
    rw [hZ0]
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hN0.le _) hτ.le) hh'0.le) (sq_nonneg _)
  have e5 : 2 * (q / z') * (B0 * Lm * (um ^ 3 + W) * Y) = (2 * B0 * Lm) * (Z0 * z' * (um ^ 3 + W)) := by
    rw [hq, hY, hZ0]; field_simp
  have e6 : (N : ℝ) * τ * ρ * (N * h' * R ^ 2) * (um ^ 3 + W) = Z0 * ρ * (um ^ 3 + W) := by
    rw [hZ0]; ring
  rw [e5, e6]
  have h2B : 2 * B0 * Lm ≤ Λ₁ := hLm ▸ hΛ
  refine mul_le_mul h2B ?_ (mul_nonneg (mul_nonneg hZ00 hz'0.le) hW')
    (le_trans (mul_nonneg (by positivity) hLm0') h2B)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz'ρ hZ00) hW'

end ChaosF.Proofs
