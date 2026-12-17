module

public import CoulombCutoff.Long.S3Shift.Two
public import CoulombCutoff.Short.S4Average.Visits
public import CoulombCutoff.Long.S3Shift.TwoAux

/-!
# Visits and projection: `eq:projection` (rev3 §3.1)

Realises `eq:projection` of rev3 (L932-938, R3.3.2; node B.3.2; = rev4 A.S4.3 `visit_projection`):
a visit to `|R_s| ≤ C r` in `|s| ≤ l ≤ 2 τ log² N` implies `|R_0| ≲ r + l|u|` and
`sup_{|s| ≤ l} |Ṙ_s - u| ≲ l (r + l|u|)`, `u = v - v'`; when `|u| ≥ r` the duration of the visits
is at most `C r/|u|`.

Lean form: as `visit_projection` with the two-sided time window `s ∈ [-l, l]` (rev3) instead of
`[0, l]` (rev4), `l ≤ 2 τ log² N` with `τ = tauLong`, relative path from `shiftCtx`; the constant
`C₃` depends on the data and `C_v ≥ 1` (the visit constant `C`), `N₀` likewise. Differs from the
paper: all `l > 0`, `r > 0`; the duration is the Lebesgue measure of `{s ∈ [-l, l] : |R_s| ≤ C r}`.

Main declarations: `visit_projection_long`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Two-sided version of `visit_core`: the same bounds on `[-l, l]` (apply `visit_core` to the
path and to its time reversal). -/
theorem visit_core_two (R W D : ℝ → Pos) (L l : ℝ) (hL : 0 ≤ L) (hl : 0 ≤ l)
    (hLl : L * l ^ 2 ≤ 1 / 4) (hR : ∀ s, HasDerivAt R (W s) s) (hW : ∀ s, HasDerivAt W (D s) s)
    (hD : ∀ s ∈ Set.Icc (-l) l, ‖D s‖ ≤ L * ‖R s‖) :
    ∃ m : ℝ, (∀ s ∈ Set.Icc (-l) l, ‖R s‖ ≤ m) ∧ m ≤ 2 * (‖R 0‖ + l * ‖W 0‖) ∧
      (∀ s ∈ Set.Icc (-l) l, ‖W s - W 0‖ ≤ L * l * m) ∧
      (∀ s ∈ Set.Icc (-l) l, ‖R s - R 0 - s • W 0‖ ≤ L * l ^ 2 * m) := by
  obtain ⟨m₁, h1, h2, h3, h4⟩ := visit_core R W D L l hL hl hLl hR hW
    (fun s hs => hD s ⟨by linarith [hs.1], hs.2⟩)
  have hR' : ∀ s, HasDerivAt (fun s => R (-s)) ((fun s => -W (-s)) s) s := by
    intro s
    exact ((hR (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
  have hW' : ∀ s, HasDerivAt (fun s => -W (-s)) ((fun s => D (-s)) s) s := by
    intro s
    exact (((hW (-s)).scomp s (hasDerivAt_neg s)).neg).congr_deriv (by simp)
  obtain ⟨m₂, g1, g2, g3, g4⟩ := visit_core (fun s => R (-s)) (fun s => -W (-s)) (fun s => D (-s))
    L l hL hl hLl hR' hW' (fun s hs => by
      have := hD (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simpa using this)
  refine ⟨max m₁ m₂, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases le_total 0 s with h | h
    · exact (h1 s ⟨h, hs.2⟩).trans (le_max_left _ _)
    · have := g1 (-s) ⟨by linarith, by linarith [hs.1]⟩
      simp only [neg_neg] at this
      exact this.trans (le_max_right _ _)
  · refine max_le h2 ?_
    simpa using g2
  · intro s hs
    rcases le_total 0 s with h | h
    · exact (h3 s ⟨h, hs.2⟩).trans (by gcongr; exact le_max_left _ _)
    · have := g3 (-s) ⟨by linarith, by linarith [hs.1]⟩
      simp only [neg_neg, neg_zero] at this
      have e : ‖W s - W 0‖ = ‖-W s - -W 0‖ := by rw [← norm_neg]; congr 1; abel
      rw [e]
      exact this.trans (by gcongr; exact le_max_right _ _)
  · intro s hs
    rcases le_total 0 s with h | h
    · exact (h4 s ⟨h, hs.2⟩).trans (by gcongr; exact le_max_left _ _)
    · have := g4 (-s) ⟨by linarith, by linarith [hs.1]⟩
      simp only [neg_neg, neg_zero, smul_neg, neg_smul] at this
      have e : R s - R 0 - s • W 0 = R s - R 0 + -(s • W 0) := by abel
      rw [e]
      refine le_trans (le_of_eq ?_) (this.trans (by gcongr; exact le_max_right _ _))
      congr 1

/-- Two-sided duration of the visits (both halves of `visit_duration`). -/
theorem visit_duration_two (R W : ℝ → Pos) (u : Pos) (l Cv r : ℝ) (hl : 0 ≤ l) (hCv0 : 0 < Cv)
    (hr : 0 < r) (hbpos : 0 < ‖u‖) (hRd : ∀ s, HasDerivAt R (W s) s)
    (hWb2 : ∀ s ∈ Set.Icc (-l) l, ‖W s - u‖ ≤ ‖u‖ / 2) :
    volume {s : ℝ | s ∈ Set.Icc (-l) l ∧ ‖R s‖ ≤ Cv * r} ≤
      ENNReal.ofReal (16 * Cv * r / ‖u‖) := by
  set Sp : Set ℝ := {s | s ∈ Set.Icc (0 : ℝ) l ∧ ‖R s‖ ≤ Cv * r} with hSp
  set Sm : Set ℝ := {s | s ∈ Set.Icc (0 : ℝ) l ∧ ‖R (-s)‖ ≤ Cv * r} with hSm
  have hsub : {s : ℝ | s ∈ Set.Icc (-l) l ∧ ‖R s‖ ≤ Cv * r} ⊆ Sp ∪ (Neg.neg ⁻¹' Sm) := by
    intro s hs
    rcases le_total 0 s with h | h
    · exact Or.inl ⟨⟨h, hs.1.2⟩, hs.2⟩
    · exact Or.inr ⟨⟨by linarith, by linarith [hs.1.1]⟩, by simpa using hs.2⟩
  have hp : volume Sp ≤ ENNReal.ofReal (8 * Cv * r / ‖u‖) := by
    by_cases hne : Sp.Nonempty
    · obtain ⟨s₀, hs₀, hv⟩ := hne
      exact visit_duration R W u l Cv r hl hCv0 hr hbpos hRd
        (fun s hs => hWb2 s ⟨by linarith [hs.1], hs.2⟩) s₀ hs₀ hv
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact zero_le
  have hm : volume Sm ≤ ENNReal.ofReal (8 * Cv * r / ‖u‖) := by
    by_cases hne : Sm.Nonempty
    · obtain ⟨s₀, hs₀, hv⟩ := hne
      have hRd' : ∀ s, HasDerivAt (fun s => R (-s)) ((fun s => -W (-s)) s) s := by
        intro s
        exact ((hRd (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
      have := visit_duration (fun s => R (-s)) (fun s => -W (-s)) (-u) l Cv r hl hCv0 hr
        (by simpa using hbpos) hRd'
        (fun s hs => by
          have h1 := hWb2 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
          have e : -W (-s) - -u = -(W (-s) - u) := by abel
          rw [e, norm_neg, norm_neg]; exact h1) s₀ hs₀ hv
      rw [norm_neg] at this
      exact this
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact zero_le
  calc volume {s : ℝ | s ∈ Set.Icc (-l) l ∧ ‖R s‖ ≤ Cv * r} ≤ volume (Sp ∪ (Neg.neg ⁻¹' Sm)) :=
        measure_mono hsub
    _ ≤ volume Sp + volume (Neg.neg ⁻¹' Sm) := measure_union_le _ _
    _ = volume Sp + volume Sm := by rw [Measure.measure_preimage_neg]
    _ ≤ ENNReal.ofReal (8 * Cv * r / ‖u‖) + ENNReal.ofReal (8 * Cv * r / ‖u‖) := add_le_add hp hm
    _ = ENNReal.ofReal (16 * Cv * r / ‖u‖) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **`eq:projection`** (rev3 L932-938, R3.3.2; B.3.2). -/
theorem visit_projection_long :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ →
    ∀ Cv : ℝ, 1 ≤ Cv → ∃ C₃ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ l : ℝ, 0 < l → l ≤ 2 * tauLong β κ N * Real.log N ^ 2 → ∀ r : ℝ, 0 < r →
    ∀ z z' : Phase,
      (∃ s ∈ Set.Icc (-l) l,
          ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos t s z z'‖ ≤ Cv * r) →
        ‖z.1 - z'.1‖ ≤ C₃ * (r + l * ‖z.2 - z'.2‖) ∧
        (∀ s ∈ Set.Icc (-l) l,
          ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relVel t s z z' - (z.2 - z'.2)‖ ≤
            C₃ * l * (r + l * ‖z.2 - z'.2‖)) ∧
        (r ≤ ‖z.2 - z'.2‖ →
          volume {s : ℝ | s ∈ Set.Icc (-l) l ∧
              ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos t s z z'‖ ≤ Cv * r} ≤
            ENNReal.ofReal (C₃ * r / ‖z.2 - z'.2‖)) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cv hCv
  have hω := hD.sign
  have hT := hD.time_pos
  have hβ : 1 / 2 ≤ β := hD.beta_mem.1
  have hκ : 0 < κ := hD.kappa_mem.1
  obtain ⟨C1, α, hV⟩ := vp_bounds_long ω hω T hT W n fin hD.datum
  set L : ℝ := |C1| with hLdef
  have hL : 0 ≤ L := abs_nonneg _
  have hCv0 : 0 < Cv := by linarith
  set δ : ℝ := 1 / (32 * ((L + 1) * Cv)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := two_tau_log_sq_le hβ hκ hδ
  refine ⟨16 * Cv * (L + 1), N₀, ?_⟩
  intro f φ hsol N hN t ht l hl hlτ r hr z z' ⟨s₀, hs₀, hvis⟩
  have hVB := hV f hsol.solution hsol.initial φ hsol.characteristic
  set c' := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hc'
  have hchar : IsVlasovCharacteristic c'.ω c'.f c'.φ := hsol.characteristic
  have hlδ : l ≤ δ := hlτ.trans (hN₀ N hN)
  have hk : (L + 1) * Cv * l ≤ 1 / 32 := by
    rw [hδdef, le_div_iff₀ (by positivity)] at hlδ
    nlinarith
  have hone : 1 ≤ (L + 1) * Cv := by nlinarith
  have hl1 : l ≤ 1 := by nlinarith
  have hLl : L * l ≤ 1 / 32 := by nlinarith
  have hLl2 : L * l ^ 2 ≤ 1 / 4 := by nlinarith
  have hRd : ∀ s, HasDerivAt (fun s => c'.relPos t s z z') (c'.relVel t s z z') s := fun s =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t z s).1.sub (AvgCtx.pathAt_hasDerivAt_char hchar t z' s).1
  have hWd : ∀ s, HasDerivAt (fun s => c'.relVel t s z z')
      (selfField c'.ω c'.f (t + s) (c'.pathAt t s z).1 -
        selfField c'.ω c'.f (t + s) (c'.pathAt t s z').1) s := fun s =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t z s).2.sub (AvgCtx.pathAt_hasDerivAt_char hchar t z' s).2
  have hD' : ∀ s ∈ Set.Icc (-l) l,
      ‖selfField c'.ω c'.f (t + s) (c'.pathAt t s z).1 -
        selfField c'.ω c'.f (t + s) (c'.pathAt t s z').1‖ ≤ L * ‖c'.relPos t s z z'‖ := by
    intro s hs
    have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have hd : Differentiable ℝ (selfField ω f (t + s)) :=
      (hVB.field_contDiff _ hmem).differentiable (by norm_num)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfField ω f (t + s)) (s := Set.univ)
      (C := L) (fun x _ => hd x)
      (fun x _ => (hVB.fderiv_field_le _ hmem x).trans (le_abs_self C1))
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
  have hR0 : c'.relPos t 0 z z' = z.1 - z'.1 := AvgCtx.relPos_zero_char hchar t z z'
  have hW0 : c'.relVel t 0 z z' = z.2 - z'.2 := by
    simp [AvgCtx.relVel, AvgCtx.pathAt, hchar.self]
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := visit_core_two _ _ _ L l hL hl.le hLl2 hRd hWd hD'
  rw [hR0, hW0] at hm2
  simp only [hR0, hW0] at hm3 hm4
  set a := ‖z.1 - z'.1‖ with ha
  set b := ‖z.2 - z'.2‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm1 0 ⟨by linarith, hl.le⟩)
  have hLm : L * l ^ 2 * m ≤ (1 / 16) * (a + l * b) := by
    have : L * l ^ 2 ≤ 1 / 32 := by nlinarith
    nlinarith
  have hA : a ≤ 2 * Cv * r + 2 * l * b := by
    have h1 := hm4 s₀ hs₀
    have h2 : ‖z.1 - z'.1‖ ≤ ‖c'.relPos t s₀ z z'‖ +
        ‖c'.relPos t s₀ z z' - (z.1 - z'.1) - s₀ • (z.2 - z'.2)‖ + ‖s₀ • (z.2 - z'.2)‖ := by
      calc ‖z.1 - z'.1‖ = ‖-(c'.relPos t s₀ z z') +
            (c'.relPos t s₀ z z' - (z.1 - z'.1) - s₀ • (z.2 - z'.2)) + s₀ • (z.2 - z'.2)‖ := by
              rw [← norm_neg]; congr 1; abel
        _ ≤ ‖-(c'.relPos t s₀ z z')‖ + ‖c'.relPos t s₀ z z' - (z.1 - z'.1) - s₀ • (z.2 - z'.2)‖
            + ‖s₀ • (z.2 - z'.2)‖ := norm_add₃_le
        _ = _ := by rw [norm_neg]
    have h3 : ‖s₀ • (z.2 - z'.2)‖ ≤ l * b := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.2 hs₀) hb0
    nlinarith
  have hA' : a + l * b ≤ 3 * Cv * (r + l * b) := by nlinarith [mul_nonneg hl.le hb0]
  have hWb : ∀ s ∈ Set.Icc (-l) l, ‖c'.relVel t s z z' - (z.2 - z'.2)‖ ≤
      6 * L * Cv * l * (r + l * b) := by
    intro s hs
    refine (hm3 s hs).trans ?_
    have : m ≤ 6 * Cv * (r + l * b) := by nlinarith
    calc L * l * m ≤ L * l * (6 * Cv * (r + l * b)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hC3 : 6 * L * Cv ≤ 16 * Cv * (L + 1) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have : a ≤ 16 * Cv * (L + 1) * (r + l * b) := by nlinarith [mul_nonneg hl.le hb0]
    exact this
  · intro s hs
    refine (hWb s hs).trans ?_
    have : 0 ≤ l * (r + l * b) := by positivity
    nlinarith
  · intro hrb
    have hbpos : 0 < b := lt_of_lt_of_le hr hrb
    have hWb2 : ∀ s ∈ Set.Icc (-l) l, ‖c'.relVel t s z z' - (z.2 - z'.2)‖ ≤ b / 2 := by
      intro s hs
      refine (hWb s hs).trans ?_
      have h1 : r + l * b ≤ 2 * b := by nlinarith
      have h2 : 0 ≤ L * Cv * l := by positivity
      have h3 : L * Cv * l ≤ 1 / 32 := by nlinarith
      calc 6 * L * Cv * l * (r + l * b) = 6 * (L * Cv * l) * (r + l * b) := by ring
        _ ≤ 6 * (L * Cv * l) * (2 * b) := by gcongr
        _ ≤ b / 2 := by nlinarith
    have := visit_duration_two (fun s => c'.relPos t s z z') (fun s => c'.relVel t s z z')
      (z.2 - z'.2) l Cv r hl.le hCv0 hr hbpos hRd hWb2
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    show 16 * Cv * r / b ≤ 16 * Cv * (L + 1) * r / b
    apply div_le_div_of_nonneg_right _ hbpos.le
    have : 0 ≤ Cv * r := by positivity
    nlinarith

end CoulombCutoff
