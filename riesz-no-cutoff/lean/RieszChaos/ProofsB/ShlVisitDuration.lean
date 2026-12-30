module

public import RieszChaos.ProofsB.ShlGronwall

/-!
# Visit duration along a pair of characteristics (M1 sup, TeX eq:shell)

Given the forward/backward Grönwall estimates at a visit time `u0`, every visit time `u` satisfies
`|u - u0| |W u0| ≤ 6 r`, the velocity stays bounded by `2|W u0| + r`, and the visit set `V` has
`|W u0| · |V| ≤ 12 r`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

theorem shl_visit_consequences {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Λ h r : ℝ} {Y W : ℝ → E} {u0 : ℝ}
    (hΛ : 0 ≤ Λ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hr : 0 ≤ r) (hΛh : Λ * h ≤ 1 / 8)
    (hu0 : u0 ∈ Icc 0 h) (hY0 : ‖Y u0‖ ≤ 2 * r)
    (hE1 : ∀ u ∈ Icc 0 h, ‖W u - W u0‖ ≤ 2 * Λ * (2 * r + h * ‖W u0‖) * h)
    (hE2 : ∀ u ∈ Icc 0 h, ‖Y u - Y u0 - (u - u0) • W u0‖ ≤
      2 * Λ * (2 * r + h * ‖W u0‖) * |u - u0|) :
    (∀ u ∈ Icc 0 h, ‖W u‖ ≤ 2 * ‖W u0‖ + r) ∧
    (∀ u ∈ Icc 0 h, ‖Y u‖ ≤ 2 * r → |u - u0| * ‖W u0‖ ≤ 6 * r) := by
  set b := ‖W u0‖ with hb
  have hb0 : 0 ≤ b := norm_nonneg _
  have hΛ' : Λ * h ≤ 1 := by linarith
  constructor
  · intro u hu
    have h1 := hE1 u hu
    have h4 : ‖W u‖ ≤ ‖W u0‖ + ‖W u - W u0‖ := by
      have := norm_add_le (W u - W u0) (W u0)
      rw [sub_add_cancel] at this
      linarith
    have h5 : 2 * Λ * (2 * r + h * ‖W u0‖) * h ≤ r + ‖W u0‖ / 4 := by
      have e : 2 * Λ * (2 * r + h * ‖W u0‖) * h = 4 * r * (Λ * h) + 2 * (Λ * h) * (h * ‖W u0‖) := by ring
      rw [e]
      have a1 : 4 * r * (Λ * h) ≤ r / 2 := by nlinarith
      have a2 : 2 * (Λ * h) * (h * ‖W u0‖) ≤ ‖W u0‖ / 4 := by
        have : 0 ≤ h * ‖W u0‖ := mul_nonneg hh hb0
        nlinarith
      linarith
    linarith
  · intro u hu hYu
    have hut : |u - u0| ≤ h := by
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hu0.1, hu0.2]
    have ht0 : 0 ≤ |u - u0| := abs_nonneg _
    set t := |u - u0| with ht
    set D := Y u - Y u0 - (u - u0) • W u0 with hD
    have hDb : ‖D‖ ≤ 2 * Λ * (2 * r + h * b) * t := hE2 u hu
    have hΛt : Λ * t ≤ 1 / 8 := le_trans (mul_le_mul_of_nonneg_left hut hΛ) hΛh
    have hDb2 : 2 * Λ * (2 * r + h * b) * t ≤ r / 2 + t * b / 4 := by
      have e : 2 * Λ * (2 * r + h * b) * t = 4 * r * (Λ * t) + 2 * (Λ * h) * (t * b) := by ring
      rw [e]
      have a1 : 4 * r * (Λ * t) ≤ r / 2 := by nlinarith
      have a2 : 2 * (Λ * h) * (t * b) ≤ t * b / 4 := by
        have : 0 ≤ t * b := mul_nonneg ht0 hb0
        nlinarith
      linarith
    have hsplit : (u - u0) • W u0 = (Y u - Y u0) - D := by rw [hD]; abel
    have hn : ‖(u - u0) • W u0‖ ≤ ‖Y u‖ + ‖Y u0‖ + ‖D‖ := by
      rw [hsplit]
      calc ‖(Y u - Y u0) - D‖ ≤ ‖Y u - Y u0‖ + ‖D‖ := norm_sub_le _ _
        _ ≤ ‖Y u‖ + ‖Y u0‖ + ‖D‖ := by linarith [norm_sub_le (Y u) (Y u0)]
    have hnorm : ‖(u - u0) • W u0‖ = t * b := by rw [norm_smul, Real.norm_eq_abs]
    rw [hnorm] at hn
    linarith


/-- Visit set measure bounds: `|W u0| · |V| ≤ 12 r` and `|V| ≤ h`, with `V` the set of times in
`[0,h]` where `|Y| ≤ 2r`. -/
theorem shl_visit_measure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Λ h r : ℝ} {Y W : ℝ → E} {u0 : ℝ}
    (hΛ : 0 ≤ Λ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hr : 0 ≤ r) (hΛh : Λ * h ≤ 1 / 8)
    (hu0 : u0 ∈ Icc 0 h) (hY0 : ‖Y u0‖ ≤ 2 * r)
    (hE1 : ∀ u ∈ Icc 0 h, ‖W u - W u0‖ ≤ 2 * Λ * (2 * r + h * ‖W u0‖) * h)
    (hE2 : ∀ u ∈ Icc 0 h, ‖Y u - Y u0 - (u - u0) • W u0‖ ≤
      2 * Λ * (2 * r + h * ‖W u0‖) * |u - u0|) :
    ‖W u0‖ * volume.real {u : ℝ | u ∈ Icc 0 h ∧ ‖Y u‖ ≤ 2 * r} ≤ 12 * r ∧
      volume.real {u : ℝ | u ∈ Icc 0 h ∧ ‖Y u‖ ≤ 2 * r} ≤ h := by
  set V := {u : ℝ | u ∈ Icc 0 h ∧ ‖Y u‖ ≤ 2 * r} with hV
  have hdur := (shl_visit_consequences hΛ hh hh1 hr hΛh hu0 hY0 hE1 hE2).2
  constructor
  · rcases eq_or_lt_of_le (norm_nonneg (W u0)) with hb | hb
    · rw [← hb, zero_mul]; linarith
    · have hsub : V ⊆ Icc (u0 - 6 * r / ‖W u0‖) (u0 + 6 * r / ‖W u0‖) := by
        intro u hu
        have hd := hdur u hu.1 hu.2
        have hd' : |u - u0| ≤ 6 * r / ‖W u0‖ := by
          rw [le_div_iff₀ hb]; linarith
        rw [abs_le] at hd'
        exact ⟨by linarith [hd'.1], by linarith [hd'.2]⟩
      have hvol := measureReal_mono (μ := volume) hsub (by simp [Real.volume_Icc])
      have hIcc : volume.real (Icc (u0 - 6 * r / ‖W u0‖) (u0 + 6 * r / ‖W u0‖)) = 12 * r / ‖W u0‖ := by
        rw [Real.volume_real_Icc]
        have hpos : 0 ≤ 6 * r / ‖W u0‖ := by positivity
        have hw : (0 : ℝ) ≤ (u0 + 6 * r / ‖W u0‖) - (u0 - 6 * r / ‖W u0‖) := by linarith
        rw [max_eq_left hw]
        ring
      rw [hIcc] at hvol
      calc ‖W u0‖ * volume.real V ≤ ‖W u0‖ * (12 * r / ‖W u0‖) :=
            mul_le_mul_of_nonneg_left hvol hb.le
        _ = 12 * r := by
          have hb' : ‖W u0‖ ≠ 0 := hb.ne'
          field_simp
  · have hsub : V ⊆ Icc 0 h := fun u hu => hu.1
    have := measureReal_mono (μ := volume) hsub (by simp [Real.volume_Icc])
    have hw : (0 : ℝ) ≤ h - 0 := by linarith
    rw [Real.volume_real_Icc, max_eq_left hw] at this
    linarith

end RieszChaos.ProofsB
