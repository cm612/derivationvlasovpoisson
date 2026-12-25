module

public import ChaosF.Section3.Proofs.CpTransB

/-! # Part F, Section 3: transport of the test function without the good-box hypothesis
(FILE CpTransB2, prefix `cp_`)

`t4'`: as `cp_t4`, but the hypothesis `1560 Vb Λ (ε+R₂) ≤ U²` is dropped. The term `3 Vb Λ/U²`
of `cp_term_transport_lower` is kept as an error per box; its sum over the boxes of the (at most one)
active slab is bounded by the packing `mx_be_pack`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

lemma cp_mx_c_lower {U : ℝ} (hU : 0 < U) (z : Pos) (hz : U / 8 ≤ ‖z‖) :
    1 / 65 ≤ ‖z‖ ^ 2 * mx_c U z := by
  unfold mx_c
  rw [show ‖z‖ ^ 2 * (U ^ 2 + ‖z‖ ^ 2)⁻¹ = ‖z‖ ^ 2 / (U ^ 2 + ‖z‖ ^ 2) by ring,
    le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg z]

/-- One box of `t4'`: the lower bound of the transport derivative, with the error `3 Vb Λ/U²·be`
kept in all cases and the large-velocity error `B₂·be` in the flagged boxes. -/
lemma cp_box_bound' {ε U a w σ Vb Λ R2 L : ℝ} (hε : 0 < ε) (hU : 0 < U) (hw : 0 < w)
    (hL : L ^ 2 * w ≤ U / 16) (hΛ1 : 1 ≤ Λ) (hΛ : 1 + Real.log (1 + R2 / ε) ≤ Λ)
    (hVb0 : 0 ≤ Vb) (e : cp_Lat) {Xf Vf : ℝ → Pos} {u : ℝ} {Xd Vd : Pos}
    (hX : HasDerivAt Xf Xd u) (hV : HasDerivAt Vf Vd u) (x v : Pos)
    (hy : ‖x - Xf u‖ ≤ R2) (hVd : ‖Vd‖ ≤ Vb)
    (hdev : 16 * Λ * ‖Xd - Vf u‖ ≤ U / 8) (hvel : U / 4 ≤ ‖w • (mx_pt e).2 - Vf u‖) :
    cp_be a w σ u e x v / (520 * (ε + ‖x - Xf u‖))
        - (if L ^ 2 * w < ‖v - w • (mx_pt e).2‖
            then (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be a w σ u e x v else 0)
        - 3 * Vb * Λ / U ^ 2 * cp_be a w σ u e x v
      ≤ cp_be a w σ u e x v * (inner ℝ (mx_G ε (x - Xf u)) (fderiv ℝ (mx_J U) (v - Vf u) (-Vd))
        + inner ℝ (fderiv ℝ (mx_G ε) (x - Xf u) (v - Xd)) (mx_J U (v - Vf u))) := by
  have hbe : 0 ≤ cp_be a w σ u e x v := by unfold cp_be; exact (mx_be_pos _).le
  have hΛ0 : 0 ≤ Λ := by linarith
  have hLg : 1 + Real.log (1 + ‖x - Xf u‖ / ε) ≤ Λ := by
    have h1 : Real.log (1 + ‖x - Xf u‖ / ε) ≤ Real.log (1 + R2 / ε) :=
      Real.log_le_log (by positivity) (by have := div_le_div_of_nonneg_right hy hε.le; linarith)
    linarith
  have hn0 : 0 ≤ ‖Xd - Vf u‖ := norm_nonneg _
  have hdev' : ‖Xd - Vf u‖ ≤ U := by
    nlinarith [mul_nonneg (sub_nonneg.2 hΛ1) hn0]
  have hD : ε ≤ ε + ‖x - Xf u‖ := by linarith [norm_nonneg (x - Xf u)]
  have hD0 : 0 < ε + ‖x - Xf u‖ := by linarith [norm_nonneg (x - Xf u)]
  have hz : (v - Vf u) - (Xd - Vf u) = v - Xd := sub_sub_sub_cancel_right _ _ _
  have hKb : 0 ≤ 3 * Vb * Λ / U ^ 2 * cp_be a w σ u e x v :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hVb0) hΛ0) (by positivity)) hbe
  by_cases hbad : L ^ 2 * w < ‖v - w • (mx_pt e).2‖
  · rw [if_pos hbad]
    have hB := cp_bracket_abs hε hU (x - Xf u) (v - Vf u) (Xd - Vf u) Vd hVd hdev'
    rw [hz] at hB
    have h6 : 6 * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) / (ε + ‖x - Xf u‖) ≤ 6 * Λ / ε := by
      rw [div_le_div_iff₀ hD0 hε]
      nlinarith [norm_nonneg (x - Xf u)]
    have h3 : 3 * Vb * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) / U ^ 2 ≤ 3 * Vb * Λ / U ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    have hBle : |inner ℝ (mx_G ε (x - Xf u)) (fderiv ℝ (mx_J U) (v - Vf u) (-Vd))
        + inner ℝ (fderiv ℝ (mx_G ε) (x - Xf u) (v - Xd)) (mx_J U (v - Vf u))|
        ≤ 6 * Λ / ε + 3 * Vb * Λ / U ^ 2 := by linarith
    have hneg := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hBle) hbe
    have hdiv : cp_be a w σ u e x v / (520 * (ε + ‖x - Xf u‖))
        ≤ cp_be a w σ u e x v / (520 * ε) :=
      div_le_div_of_nonneg_left hbe (by positivity) (by linarith)
    have hsplit : (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be a w σ u e x v
        = cp_be a w σ u e x v / (520 * ε)
          + cp_be a w σ u e x v * (6 * Λ / ε + 3 * Vb * Λ / U ^ 2) := by
      ring
    rw [hsplit]
    linarith
  · rw [if_neg hbad, sub_zero]
    push_neg at hbad
    have hz8 : U / 8 ≤ ‖v - Vf u‖ := by
      have h1 := norm_add_le (w • (mx_pt e).2 - v) (v - Vf u)
      have h2 : (w • (mx_pt e).2 - v) + (v - Vf u) = w • (mx_pt e).2 - Vf u := by abel
      rw [h2, norm_sub_rev (w • (mx_pt e).2) v] at h1
      linarith
    have hsmall_lg : 16 * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) * ‖Xd - Vf u‖
        ≤ 16 * Λ * ‖Xd - Vf u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLg (by norm_num)) hn0
    have hsmall : 16 * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) * ‖Xd - Vf u‖ ≤ ‖v - Vf u‖ := by
      linarith
    have hL3 := cp_term_transport_lower (a := a) (w := w) (σ := σ) hε hU e hX hV x v hVd hsmall
    have hcz := cp_mx_c_lower hU (v - Vf u) hz8
    have hLg3 : 3 * Vb * (1 + Real.log (1 + ‖x - Xf u‖ / ε)) / U ^ 2
        ≤ 3 * Vb * Λ / U ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    have hq : 1 / (520 * (ε + ‖x - Xf u‖))
        ≤ (1 / 4) * ‖v - Vf u‖ ^ 2 * mx_c U (v - Vf u) / (ε + ‖x - Xf u‖) := by
      have e1 : (1 / 4) * (1 / 65) / (ε + ‖x - Xf u‖)
          = 2 * (1 / (520 * (ε + ‖x - Xf u‖))) := by
        field_simp
        ring
      have e2 : (1 / 4) * (1 / 65) / (ε + ‖x - Xf u‖)
          ≤ (1 / 4) * ‖v - Vf u‖ ^ 2 * mx_c U (v - Vf u) / (ε + ‖x - Xf u‖) :=
        div_le_div_of_nonneg_right (by nlinarith [hcz]) hD0.le
      have e3 : 0 ≤ 1 / (520 * (ε + ‖x - Xf u‖)) := by positivity
      linarith
    have hb1 := mul_le_mul_of_nonneg_left hq hbe
    rw [mul_one_div] at hb1
    have hb2 := mul_le_mul_of_nonneg_left hLg3 hbe
    linarith [hL3, hb1, hb2]

/-- **t4'**: transport of the test function without the good-box hypothesis. At a time `u` which is
not a jump time, `cp_g` has derivative `cp_Dg` along the characteristic, and
`(1/520) Q' − s² (C Vb Λ/U² + B₂ C e^{−L²/4}) ≤ cp_Dg`, where `B₂ = 1/(520ε) + 6Λ/ε + 3VbΛ/U²`. -/
theorem cp_t4' : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U w s Vb Λ R2 L : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (Xd Vd : ℕ → cp_Lat → Pos)
    (u : ℝ) (x v : Pos), cp_Slabs ε U w M σ σ' a → 0 ≤ Vb → 1 ≤ Λ →
      1 + Real.log (1 + R2 / ε) ≤ Λ → L ^ 2 * w ≤ U / 16 →
      (∀ m ∈ M, u ≠ σ m ∧ u ≠ σ' m) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e) u) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (V m e) (Vd m e) u) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖x - X m e u‖ ≤ R2) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖Vd m e‖ ≤ Vb) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, 16 * Λ * ‖Xd m e - V m e u‖ ≤ U / 8) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, U / 4 ≤ ‖w • (mx_pt e).2 - V m e u‖) →
      HasDerivAt (fun τ : ℝ => cp_g ε U s w M σ σ' a 𝒞 X V (u + τ) (x + τ • v) v)
          (cp_Dg ε U s w M σ σ' a 𝒞 X V Xd Vd u x v) 0 ∧
        (1 / 520) * cp_Qp ε s w M σ σ' a 𝒞 X u x v
          - s ^ 2 * (C * (Vb * Λ / U ^ 2)
              + (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * C * Real.exp (-L ^ 2 / 4))
          ≤ cp_Dg ε U s w M σ σ' a 𝒞 X V Xd Vd u x v := by
  obtain ⟨Cpk, hCpk⟩ := mx_be_pack
  obtain ⟨Ctl, hCtl⟩ := mx_be_tail
  have hP0 : 0 ≤ max Cpk 0 := le_max_right _ _
  have hQ0 : 0 ≤ max Ctl 0 := le_max_right _ _
  refine ⟨3 * max Cpk 0 + max Ctl 0, by linarith, fun ε U w s Vb Λ R2 L M σ σ' a 𝒞 X V Xd Vd u x v
    hS hVb0 hΛ1 hΛ hL hu hX hV hy hVd hdev hvel => ?_⟩
  have hε : 0 < ε := hS.pos.1
  have hw : 0 < w := hS.pos.2.1
  have hU : 0 < U := hS.pos.2.2.2
  refine ⟨cp_g_char_hasDerivAt hε hU M σ σ' a 𝒞 X V Xd Vd u x v hu hX hV, ?_⟩
  have hΛ0 : 0 ≤ Λ := by linarith
  have hB2 : 0 ≤ 1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2 := by
    have h1 : 0 ≤ 1 / (520 * ε) := by positivity
    have h2 : 0 ≤ 6 * Λ / ε := div_nonneg (by linarith) hε.le
    have h3 : 0 ≤ 3 * Vb * Λ / U ^ 2 := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hVb0) hΛ0) (by positivity)
    linarith
  have hV0 : 0 ≤ Vb * Λ / U ^ 2 := div_nonneg (mul_nonneg hVb0 hΛ0) (by positivity)
  have hKc : 0 ≤ (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * max Ctl 0 * Real.exp (-L ^ 2 / 4) :=
    mul_nonneg (mul_nonneg hB2 hQ0) (Real.exp_pos _).le
  have hpt : ∀ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∀ e ∈ 𝒞 m,
      cp_be (a m) w (σ m) u e x v / (520 * (ε + ‖x - X m e u‖))
        - (if L ^ 2 * w < ‖v - w • (mx_pt e).2‖
            then (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be (a m) w (σ m) u e x v
            else 0)
        - 3 * Vb * Λ / U ^ 2 * cp_be (a m) w (σ m) u e x v
        ≤ cp_be (a m) w (σ m) u e x v * (inner ℝ (mx_G ε (x - X m e u))
            (fderiv ℝ (mx_J U) (v - V m e u) (-Vd m e))
          + inner ℝ (fderiv ℝ (mx_G ε) (x - X m e u) (v - Xd m e)) (mx_J U (v - V m e u))) := by
    intro m hm e he
    have hmM : m ∈ M := (Finset.mem_filter.1 hm).1
    exact cp_box_bound' (a := a m) (w := w) (σ := σ m) hε hU hw hL hΛ1 hΛ hVb0 e
      (hX m hmM e he) (hV m hmM e he) x v (hy m hmM e he) (hVd m hmM e he)
      (hdev m hmM e he) (hvel m hmM e he)
  have htail : ∀ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
      ∑ e ∈ 𝒞 m, (if L ^ 2 * w < ‖v - w • (mx_pt e).2‖
            then (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be (a m) w (σ m) u e x v
            else 0)
        ≤ (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * max Ctl 0 * Real.exp (-L ^ 2 / 4) := by
    intro m hm
    set p : Pos × Pos := ((a m * w)⁻¹ • (x - (u - σ m) • v), w⁻¹ • v) with hp
    have key : ∀ e : cp_Lat, L ^ 2 * w < ‖v - w • (mx_pt e).2‖ → L ^ 2 ≤ ‖p - mx_pt e‖ := by
      intro e he
      have h1 : ‖(p - mx_pt e).2‖ = w⁻¹ * ‖v - w • (mx_pt e).2‖ := by
        have e1 : (p - mx_pt e).2 = w⁻¹ • v - (mx_pt e).2 := rfl
        rw [e1, show w⁻¹ • v - (mx_pt e).2 = w⁻¹ • (v - w • (mx_pt e).2) by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hw.ne', one_smul], norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hw.le)]
      have h2 : ‖(p - mx_pt e).2‖ ≤ ‖p - mx_pt e‖ := norm_snd_le _
      have h3 : w⁻¹ * (L ^ 2 * w) < w⁻¹ * ‖v - w • (mx_pt e).2‖ :=
        mul_lt_mul_of_pos_left he (inv_pos.2 hw)
      have h4 : w⁻¹ * (L ^ 2 * w) = L ^ 2 := by field_simp
      linarith
    have hcomp : ∀ e ∈ 𝒞 m, (if L ^ 2 * w < ‖v - w • (mx_pt e).2‖
            then (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be (a m) w (σ m) u e x v
            else 0)
          ≤ (if L ^ 2 ≤ ‖p - mx_pt e‖
            then (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be (a m) w (σ m) u e x v
            else 0) := by
      intro e _
      split_ifs with h1 h2
      · exact le_refl _
      · exact absurd (key e h1) h2
      · exact mul_nonneg hB2 (by unfold cp_be; exact (mx_be_pos _).le)
      · exact le_refl _
    refine (Finset.sum_le_sum hcomp).trans ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hT0 := hCtl p (𝒞 m) (L ^ 2) (sq_nonneg L)
    have hT1 : ∑ e ∈ (𝒞 m).filter (fun e => L ^ 2 ≤ ‖p - mx_pt e‖), cp_be (a m) w (σ m) u e x v
        ≤ max Ctl 0 * Real.exp (-L ^ 2 / 4) :=
      hT0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    exact mul_le_mul_of_nonneg_left hT1 hB2 |>.trans (le_of_eq (by ring))
  have hsum_low : ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
      (cp_be (a m) w (σ m) u e x v / (520 * (ε + ‖x - X m e u‖))
        - (if L ^ 2 * w < ‖v - w • (mx_pt e).2‖
            then (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be (a m) w (σ m) u e x v
            else 0)
        - 3 * Vb * Λ / U ^ 2 * cp_be (a m) w (σ m) u e x v)
      ≤ ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
          cp_be (a m) w (σ m) u e x v * (inner ℝ (mx_G ε (x - X m e u))
            (fderiv ℝ (mx_J U) (v - V m e u) (-Vd m e))
          + inner ℝ (fderiv ℝ (mx_G ε) (x - X m e u) (v - Xd m e)) (mx_J U (v - V m e u))) :=
    Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun e he => hpt m hm e he
  have hgt : ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m, (if L ^ 2 * w < ‖v - w • (mx_pt e).2‖
            then (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * cp_be (a m) w (σ m) u e x v
            else 0)
      ≤ (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * max Ctl 0 * Real.exp (-L ^ 2 / 4) := by
    calc _ ≤ ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * max Ctl 0 * Real.exp (-L ^ 2 / 4) :=
          Finset.sum_le_sum htail
      _ = ((M.filter (fun m => u ∈ Ico (σ m) (σ' m))).card : ℝ) * ((1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * max Ctl 0 * Real.exp (-L ^ 2 / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * ((1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * max Ctl 0 * Real.exp (-L ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast cp_card_le_one hS u) hKc
      _ = _ := one_mul _
  -- the packing of the boxes of the active slab
  have hpk : ∀ m, ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v ≤ max Cpk 0 := by
    intro m
    have h := hCpk (cp_P (a m) w (σ m) u v + ((a m * w)⁻¹ • x, (0 : Pos))) (𝒞 m)
    have e1 : ∀ e : cp_Lat, cp_be (a m) w (σ m) u e x v
        = mx_be ((cp_P (a m) w (σ m) u v + ((a m * w)⁻¹ • x, (0 : Pos))) - mx_pt e) := by
      intro e
      rw [cp_be_eq]
      congr 1
      unfold cp_c
      abel
    simp only [e1]
    exact h.trans (le_max_left _ _)
  have hpk_sum : ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
      cp_be (a m) w (σ m) u e x v ≤ max Cpk 0 := by
    calc _ ≤ ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), max Cpk 0 :=
          Finset.sum_le_sum fun m _ => hpk m
      _ = ((M.filter (fun m => u ∈ Ico (σ m) (σ' m))).card : ℝ) * max Cpk 0 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * max Cpk 0 := mul_le_mul_of_nonneg_right (by exact_mod_cast cp_card_le_one hS u) hP0
      _ = _ := one_mul _
  have hKsum : ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
      3 * Vb * Λ / U ^ 2 * cp_be (a m) w (σ m) u e x v ≤ 3 * Vb * Λ / U ^ 2 * max Cpk 0 := by
    simp_rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hpk_sum (by positivity)
  have hQ : (1 / 520) * cp_Qp ε s w M σ σ' a 𝒞 X u x v
      = s ^ 2 * ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
          (cp_be (a m) w (σ m) u e x v / (520 * (ε + ‖x - X m e u‖))) := by
    have e1 : (1 / 520 : ℝ) * cp_Qp ε s w M σ σ' a 𝒞 X u x v
        = s ^ 2 * ((1 / 520) * ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
            cp_be (a m) w (σ m) u e x v / (ε + ‖x - X m e u‖)) := by
      unfold cp_Qp; ring
    rw [e1, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hBCQ : (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * max Ctl 0 * Real.exp (-L ^ 2 / 4)
      ≤ (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * (3 * max Cpk 0 + max Ctl 0)
          * Real.exp (-L ^ 2 / 4) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hB2) (Real.exp_pos _).le
  have hC2 : 3 * Vb * Λ / U ^ 2 * max Cpk 0
      ≤ (3 * max Cpk 0 + max Ctl 0) * (Vb * Λ / U ^ 2) := by
    have e1 : 3 * Vb * Λ / U ^ 2 = 3 * (Vb * Λ / U ^ 2) := by ring
    rw [e1]
    nlinarith [mul_nonneg hV0 hQ0]
  rw [hQ]
  unfold cp_Dg
  have h1 := mul_le_mul_of_nonneg_left hsum_low (sq_nonneg s)
  have h2 := mul_le_mul_of_nonneg_left (hgt.trans hBCQ) (sq_nonneg s)
  have h3 := mul_le_mul_of_nonneg_left (hKsum.trans hC2) (sq_nonneg s)
  simp only [Finset.sum_sub_distrib, mul_sub] at h1 ⊢
  linarith

end ChaosF.Proofs
