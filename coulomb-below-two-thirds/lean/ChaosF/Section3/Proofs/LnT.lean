module

public import ChaosF.Section3.Proofs.LnA6

/-! # Part F, Section 3: the three-point inequality `la_tri` of the line action (pure facts, no particles)

For three distinct points `x_i, x_l, x_j` (`a = x_i - x_j`, `b = x_l - x_j`, `a - b = x_i - x_l`) and
`F(v) = q |K_eps(v)|`, the pressure of a pair seen from a third point is
`la_p ζ q ε P S R = F(P - S) ⟪T(P - R) - T(S - R), (P - S)/|P - S|⟫`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF

/-- The force size `F(v) = q |K_eps(v)|` (`q = charge N`). -/
noncomputable def la_F (ζ : ℝ → ℝ) (q ε : ℝ) (v : Pos) : ℝ := q * ‖coreForce ζ ε v‖

/-- The pressure `p = F(P-S) ⟪T(P-R) - T(S-R), (P-S)/|P-S|⟫` of the pair `{P,S}` seen from `R`. -/
noncomputable def la_p (ζ : ℝ → ℝ) (q ε : ℝ) (P S R : Pos) : ℝ :=
  la_F ζ q ε (P - S) * (inner ℝ (la_T ε (P - R) - la_T ε (S - R)) (P - S) / ‖P - S‖)

lemma la_F_nonneg {ζ : ℝ → ℝ} {q ε : ℝ} (hq : 0 ≤ q) (v : Pos) : 0 ≤ la_F ζ q ε v :=
  mul_nonneg hq (norm_nonneg _)

lemma la_F_soft {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (v : Pos) :
    la_F ζ q ε v ≤ 8 * q / (ε + ‖v‖) ^ 2 := by
  unfold la_F
  have h := coreForce_le_softened_proof ζ hζ hε v
  calc q * ‖coreForce ζ ε v‖ ≤ q * (8 / (ε + ‖v‖) ^ 2) := mul_le_mul_of_nonneg_left h hq
    _ = 8 * q / (ε + ‖v‖) ^ 2 := by ring

lemma la_norm_coreForce {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {u : Pos} (hu : u ≠ 0) :
    ‖coreForce ζ ε u‖ = ε ^ (-2 : ℝ) * coreProfile ζ (‖u‖ / ε) := by
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hn : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
  have hc : 0 ≤ ε ^ (-2 : ℝ) * coreProfile ζ (‖u‖ / ε) :=
    mul_nonneg (Real.rpow_nonneg hε.le _) (la_pr_nonneg hζ (div_nonneg (norm_nonneg _) hε.le))
  unfold coreForce
  rw [if_neg hu, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg hc]

/-- Radius comparison for the force: `F(v) ≤ 72 F(w)` for `‖v‖ ≤ ‖w‖ ≤ 3 max(‖v‖, ε)`. -/
lemma la_F_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) {v w : Pos}
    (hv : v ≠ 0) (hvw : ‖v‖ ≤ ‖w‖) (hw : ‖w‖ ≤ 3 * max ‖v‖ ε) :
    la_F ζ q ε v ≤ 72 * la_F ζ q ε w := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hvw; linarith
  unfold la_F
  rw [la_norm_coreForce hζ hε hv, la_norm_coreForce hζ hε hw0]
  have h := la_force_radius hζ hε hv0 hvw hw
  calc q * (ε ^ (-2 : ℝ) * coreProfile ζ (‖v‖ / ε))
      ≤ q * (72 * (ε ^ (-2 : ℝ) * coreProfile ζ (‖w‖ / ε))) := mul_le_mul_of_nonneg_left h hq
    _ = 72 * (q * (ε ^ (-2 : ℝ) * coreProfile ζ (‖w‖ / ε))) := by ring

lemma la_p_nonneg {ζ : ℝ → ℝ} {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) {P S R : Pos}
    (hPS : P ≠ S) (hPR : P ≠ R) (hSR : S ≠ R) : 0 ≤ la_p ζ q ε P S R := by
  unfold la_p
  have h := la_inner_lower hε (sub_ne_zero.mpr hPR) (sub_ne_zero.mpr hSR)
  have e : P - R - (S - R) = P - S := by abel
  rw [e] at h
  have h0 : 0 ≤ inner ℝ (la_T ε (P - R) - la_T ε (S - R)) (P - S) := by
    refine le_trans ?_ h
    refine div_nonneg (sq_nonneg _) ?_
    have := norm_nonneg (P - R)
    have := norm_nonneg (S - R)
    linarith
  exact mul_nonneg (la_F_nonneg hq _) (div_nonneg h0 (norm_nonneg _))

/-- A longest side carries half of its force in its pressure. -/
lemma la_side {ζ : ℝ → ℝ} {q ε : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) {P S R : Pos}
    (hPS : P ≠ S) (hPR : P ≠ R) (hSR : S ≠ R) (h1 : ‖P - R‖ ≤ ‖P - S‖) (h2 : ‖S - R‖ ≤ ‖P - S‖) :
    la_F ζ q ε (P - S) ≤ 2 * la_p ζ q ε P S R := by
  have e : P - R - (S - R) = P - S := by abel
  have hl := la_inner_long hε (sub_ne_zero.mpr hPR) (sub_ne_zero.mpr hSR)
    (by rw [e]; exact h1) (by rw [e]; exact h2)
  rw [e] at hl
  have hd : 0 < ‖P - S‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPS)
  have hF := la_F_nonneg (ζ := ζ) (ε := ε) hq (P - S)
  unfold la_p
  have key : la_F ζ q ε (P - S) * (‖P - S‖ / 2 / ‖P - S‖)
      ≤ la_F ζ q ε (P - S) * (inner ℝ (la_T ε (P - R) - la_T ε (S - R)) (P - S) / ‖P - S‖) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl hd.le) hF
  have e2 : la_F ζ q ε (P - S) * (‖P - S‖ / 2 / ‖P - S‖) = la_F ζ q ε (P - S) / 2 := by
    field_simp
  linarith

lemma la_amgm (x k : ℝ) (hk : 0 < k) : 2 * x ≤ k + x ^ 2 / k := by
  have h : 0 ≤ (x - k) ^ 2 / k := div_nonneg (sq_nonneg _) hk.le
  have e : (x - k) ^ 2 / k = x ^ 2 / k - 2 * x + k := by
    field_simp
    ring
  linarith

/-- Real core, case `a ≤ ε` or `a ≤ 2d`: Cauchy–Schwarz with `T ≤ 2L`. -/
lemma la_real_12 {F T L w V θ S A q ε : ℝ} (hF : 0 ≤ F) (hw : 0 ≤ w) (hV : 0 < V) (hθ : 0 < θ)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hTL : T ≤ 2 * L) (hFS : F ≤ 144 * S)
    (hFA : F * (ε + A) ≤ 16 * q / ε) (hε : 0 < ε) (hq : 0 ≤ q) (hA : 0 ≤ A) :
    F * T * w / V ≤ θ * S + 2304 * L ^ 2 / θ * (q / ε) / V ^ 2 * w ^ 2 / (ε + A) := by
  have hk : 0 < θ / 144 := by positivity
  have h1 := la_amgm (L * w / V) (θ / 144) hk
  have hFT : F * T * w / V ≤ F * (2 * (L * w / V)) := by
    calc F * T * w / V ≤ F * (2 * L) * w / V := by gcongr
      _ = F * (2 * (L * w / V)) := by ring
  have hFh : F * (2 * (L * w / V)) ≤ F * (θ / 144 + (L * w / V) ^ 2 / (θ / 144)) :=
    mul_le_mul_of_nonneg_left h1 hF
  have hFbound : F ≤ 16 * q / ε / (ε + A) := by
    rw [le_div_iff₀ (by linarith)]; exact hFA
  have hterm : F * ((L * w / V) ^ 2 / (θ / 144))
      ≤ 2304 * L ^ 2 / θ * (q / ε) / V ^ 2 * w ^ 2 / (ε + A) := by
    calc F * ((L * w / V) ^ 2 / (θ / 144))
        = F * (L ^ 2 * w ^ 2 / V ^ 2) * (144 / θ) := by field_simp
      _ ≤ (16 * q / ε / (ε + A)) * (L ^ 2 * w ^ 2 / V ^ 2) * (144 / θ) := by gcongr
      _ = 2304 * L ^ 2 / θ * (q / ε) / V ^ 2 * w ^ 2 / (ε + A) := by field_simp; ring
  have hFθ : (θ / 144) * F ≤ θ * S := by
    have := mul_le_mul_of_nonneg_left hFS hk.le
    calc (θ / 144) * F ≤ (θ / 144) * (144 * S) := this
      _ = θ * S := by ring
  have hsplit : F * (θ / 144 + (L * w / V) ^ 2 / (θ / 144))
      = (θ / 144) * F + F * ((L * w / V) ^ 2 / (θ / 144)) := by ring
  linarith [hFT, hFh, hterm, hFθ, hsplit]

/-- Real core, case `a > ε`, `d < a/2`: the Lipschitz bound A3 and the lower bound A4. -/
lemma la_real_3 {F T L w V θ S p A d ε q : ℝ} (hF : 0 ≤ F) (hw : 0 ≤ w) (hV : 0 < V) (hθ : 0 < θ)
    (hL : 0 ≤ L) (hd : 0 ≤ d) (hA : 0 < A) (hεA : ε ≤ A) (hε : 0 < ε) (hq : 0 ≤ q) (hT : 0 ≤ T)
    (hTA : A * T ≤ 6 * L * d) (hp : F * d / (4 * A) ≤ p) (hpS : p ≤ S) (hFd : F * d ≤ 8 * q / ε) :
    F * T * w / V ≤ θ * S + 2304 * L ^ 2 / θ * (q / ε) / V ^ 2 * w ^ 2 / (ε + A) := by
  have hX0 : 0 ≤ F * d / A := div_nonneg (mul_nonneg hF hd) hA.le
  have hT' : T ≤ 6 * L * d / A := by
    rw [le_div_iff₀ hA]; linarith [mul_comm A T]
  have h1 : F * T * w / V ≤ 6 * L * (F * d / A) * w / V := by
    calc F * T * w / V ≤ F * (6 * L * d / A) * w / V := by gcongr
      _ = 6 * L * (F * d / A) * w / V := by ring
  have hK0 : 0 ≤ 72 * L ^ 2 * w ^ 2 / (θ * V ^ 2) :=
    div_nonneg (by positivity) (mul_nonneg hθ.le (by positivity))
  have h2 := la_amgm (3 * L * w / V) (θ / 8) (by positivity)
  have e2 : (3 * L * w / V) ^ 2 / (θ / 8) = 72 * L ^ 2 * w ^ 2 / (θ * V ^ 2) := by
    field_simp
    ring
  rw [e2] at h2
  have h3 : 6 * L * (F * d / A) * w / V
      ≤ (F * d / A) * (θ / 8) + (F * d / A) * (72 * L ^ 2 * w ^ 2 / (θ * V ^ 2)) := by
    have e : 6 * L * (F * d / A) * w / V = (F * d / A) * (2 * (3 * L * w / V)) := by ring
    have := mul_le_mul_of_nonneg_left h2 hX0
    rw [e, ← mul_add] at *
    linarith [mul_add (F * d / A) (θ / 8) (72 * L ^ 2 * w ^ 2 / (θ * V ^ 2))]
  have hX4 : F * d / A ≤ 4 * p := by
    have e : F * d / A = 4 * (F * d / (4 * A)) := by ring
    rw [e]; linarith
  have h4 : (F * d / A) * (θ / 8) ≤ θ * S := by
    have := mul_le_mul_of_nonneg_right hX4 (by positivity : (0:ℝ) ≤ θ / 8)
    nlinarith [mul_le_mul_of_nonneg_left hpS hθ.le]
  have hr : (ε + A) / A ≤ 2 := by rw [div_le_iff₀ hA]; linarith
  have hXb : (F * d / A) * (ε + A) ≤ 16 * (q / ε) := by
    have e : (F * d / A) * (ε + A) = (F * d) * ((ε + A) / A) := by ring
    rw [e]
    calc (F * d) * ((ε + A) / A) ≤ (8 * q / ε) * 2 :=
          mul_le_mul hFd hr (div_nonneg (by linarith) hA.le) (div_nonneg (by linarith) hε.le)
      _ = 16 * (q / ε) := by ring
  have hXb' : F * d / A ≤ 16 * (q / ε) / (ε + A) := by
    rw [le_div_iff₀ (by linarith)]; exact hXb
  have h5 : (F * d / A) * (72 * L ^ 2 * w ^ 2 / (θ * V ^ 2))
      ≤ 2304 * L ^ 2 / θ * (q / ε) / V ^ 2 * w ^ 2 / (ε + A) := by
    have hq' : 0 ≤ q / ε := div_nonneg hq hε.le
    have e : 2304 * L ^ 2 / θ * (q / ε) / V ^ 2 * w ^ 2 / (ε + A)
        = 2 * ((16 * (q / ε) / (ε + A)) * (72 * L ^ 2 * w ^ 2 / (θ * V ^ 2))) := by
      field_simp
      ring
    have hnn : 0 ≤ (16 * (q / ε) / (ε + A)) * (72 * L ^ 2 * w ^ 2 / (θ * V ^ 2)) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) hK0
    calc (F * d / A) * (72 * L ^ 2 * w ^ 2 / (θ * V ^ 2))
        ≤ (16 * (q / ε) / (ε + A)) * (72 * L ^ 2 * w ^ 2 / (θ * V ^ 2)) :=
          mul_le_mul_of_nonneg_right hXb' hK0
      _ ≤ 2 * ((16 * (q / ε) / (ε + A)) * (72 * L ^ 2 * w ^ 2 / (θ * V ^ 2))) := by linarith
      _ = _ := e.symm
  linarith [h1, h3, h4, h5]

/-- **la_tri** (three-point inequality).  For distinct `x_i, x_l, x_j`, with `a = x_i - x_j`, `b = x_l - x_j`:
`F(x_i-x_l) |T a - T b| w / V ≤ θ (p_j(i,l) + p_i(j,l) + p_l(i,j)) + (2304 Λ²/θ)(q/ε) w²/(V² (ε+|a|))`. -/
theorem la_tri {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε Λ θ V w : ℝ} (hq : 0 ≤ q) (hε : 0 < ε)
    (hΛ1 : 1 ≤ Λ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hw : 0 ≤ w) (hV : 0 < V) {xi xl xj : Pos}
    (hil : xi ≠ xl) (hlj : xl ≠ xj) (hij : xi ≠ xj)
    (g1 : la_g ε ‖xi - xl‖ ≤ Λ) (g2 : la_g ε ‖xi - xj‖ ≤ Λ) (g3 : la_g ε ‖xl - xj‖ ≤ Λ) :
    la_F ζ q ε (xi - xl) * ‖la_T ε (xi - xj) - la_T ε (xl - xj)‖ * w / V
      ≤ θ * (la_p ζ q ε xi xl xj + la_p ζ q ε xl xj xi + la_p ζ q ε xi xj xl)
        + 2304 * Λ ^ 2 / θ * (q / ε) / V ^ 2 * w ^ 2 / (ε + ‖xi - xj‖) := by
  have hA0 : xi - xj ≠ 0 := sub_ne_zero.mpr hij
  have hB0 : xl - xj ≠ 0 := sub_ne_zero.mpr hlj
  have hd0 : xi - xl ≠ 0 := sub_ne_zero.mpr hil
  have hAp : 0 < ‖xi - xj‖ := norm_pos_iff.mpr hA0
  have hdp : 0 < ‖xi - xl‖ := norm_pos_iff.mpr hd0
  have hL0 : 0 ≤ Λ := by linarith
  have hp1 := la_p_nonneg (ζ := ζ) hq hε (P := xi) (S := xl) (R := xj) hil hij hlj
  have hp2 := la_p_nonneg (ζ := ζ) hq hε (P := xl) (S := xj) (R := xi) hlj hil.symm hij.symm
  have hp3 := la_p_nonneg (ζ := ζ) hq hε (P := xi) (S := xj) (R := xl) hij hil hlj.symm
  have hF := la_F_nonneg (ζ := ζ) (ε := ε) hq (xi - xl)
  have hT2 : ‖la_T ε (xi - xj) - la_T ε (xl - xj)‖ ≤ 2 * Λ := by
    have := norm_sub_le (la_T ε (xi - xj)) (la_T ε (xl - xj))
    linarith [la_T_norm_le hε (xi - xj), la_T_norm_le hε (xl - xj)]
  have hBle : ‖xl - xj‖ ≤ ‖xi - xj‖ + ‖xi - xl‖ := by
    have := norm_sub_le (xi - xj) (xi - xl)
    have e : xi - xj - (xi - xl) = xl - xj := by abel
    rw [e] at this
    exact this
  have hsoft := la_F_soft hζ hq hε (xi - xl)
  have hεd : 0 < ε + ‖xi - xl‖ := by linarith [norm_nonneg (xi - xl)]
  have hFd : la_F ζ q ε (xi - xl) * ‖xi - xl‖ ≤ 8 * q / ε := by
    calc la_F ζ q ε (xi - xl) * ‖xi - xl‖ ≤ 8 * q / (ε + ‖xi - xl‖) ^ 2 * ‖xi - xl‖ :=
          mul_le_mul_of_nonneg_right hsoft (norm_nonneg _)
      _ ≤ 8 * q / ε := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hε]
          nlinarith [mul_nonneg hq (sq_nonneg (ε - ‖xi - xl‖)),
            mul_nonneg hq (mul_nonneg hε.le (norm_nonneg (xi - xl)))]
  by_cases hc3 : ε < ‖xi - xj‖ ∧ ‖xi - xl‖ < ‖xi - xj‖ / 2
  · obtain ⟨hεA, hdA⟩ := hc3
    have hA3 := la_T_sub_le hε hA0 hB0 g2 g3
    have e : xi - xj - (xl - xj) = xi - xl := by abel
    rw [e] at hA3
    have hp : la_F ζ q ε (xi - xl) * ‖xi - xl‖ / (4 * ‖xi - xj‖) ≤ la_p ζ q ε xi xl xj := by
      unfold la_p
      have h := la_inner_lower hε hA0 hB0
      rw [e] at h
      have hD : ε + ‖xi - xj‖ + ‖xl - xj‖ ≤ 4 * ‖xi - xj‖ := by linarith
      have h' : ‖xi - xl‖ ^ 2 / (4 * ‖xi - xj‖)
          ≤ inner ℝ (la_T ε (xi - xj) - la_T ε (xl - xj)) (xi - xl) := by
        refine le_trans ?_ h
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [norm_nonneg (xl - xj)]) hD
      have hinner : ‖xi - xl‖ / (4 * ‖xi - xj‖)
          ≤ inner ℝ (la_T ε (xi - xj) - la_T ε (xl - xj)) (xi - xl) / ‖xi - xl‖ := by
        rw [le_div_iff₀ hdp]
        calc ‖xi - xl‖ / (4 * ‖xi - xj‖) * ‖xi - xl‖ = ‖xi - xl‖ ^ 2 / (4 * ‖xi - xj‖) := by ring
          _ ≤ _ := h'
      calc la_F ζ q ε (xi - xl) * ‖xi - xl‖ / (4 * ‖xi - xj‖)
          = la_F ζ q ε (xi - xl) * (‖xi - xl‖ / (4 * ‖xi - xj‖)) := by ring
        _ ≤ la_F ζ q ε (xi - xl) * (inner ℝ (la_T ε (xi - xj) - la_T ε (xl - xj)) (xi - xl)
              / ‖xi - xl‖) := mul_le_mul_of_nonneg_left hinner hF
    exact la_real_3 hF hw hV hθ hL0 (norm_nonneg _) hAp hεA.le hε hq (norm_nonneg _) hA3 hp
      (by linarith [hp2, hp3]) hFd
  · have hcase : ‖xi - xj‖ ≤ ε ∨ ‖xi - xj‖ ≤ 2 * ‖xi - xl‖ := by
      by_contra hcon
      push_neg at hcon
      exact hc3 ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
    have hεA2 : ε + ‖xi - xj‖ ≤ 2 * (ε + ‖xi - xl‖) := by
      rcases hcase with h | h <;> linarith [norm_nonneg (xi - xl)]
    have hFA : la_F ζ q ε (xi - xl) * (ε + ‖xi - xj‖) ≤ 16 * q / ε := by
      calc la_F ζ q ε (xi - xl) * (ε + ‖xi - xj‖)
          ≤ (8 * q / (ε + ‖xi - xl‖) ^ 2) * (2 * (ε + ‖xi - xl‖)) :=
            mul_le_mul hsoft hεA2 (by linarith [norm_nonneg (xi - xj)])
              (div_nonneg (by linarith) (sq_nonneg _))
        _ = 16 * q / (ε + ‖xi - xl‖) := by
            field_simp
            ring
        _ ≤ 16 * q / ε := div_le_div_of_nonneg_left (by linarith) hε (by linarith [norm_nonneg (xi - xl)])
    have hB3 : ‖xl - xj‖ ≤ 3 * max ‖xi - xl‖ ε := by
      rcases hcase with h | h <;>
        linarith [le_max_left ‖xi - xl‖ ε, le_max_right ‖xi - xl‖ ε, norm_nonneg (xi - xl)]
    have hA3 : ‖xi - xj‖ ≤ 3 * max ‖xi - xl‖ ε := by
      rcases hcase with h | h <;>
        linarith [le_max_left ‖xi - xl‖ ε, le_max_right ‖xi - xl‖ ε, norm_nonneg (xi - xl)]
    -- the longest side is `xi - xl`
    have caseD : ‖xl - xj‖ ≤ ‖xi - xl‖ → ‖xi - xj‖ ≤ ‖xi - xl‖ →
        la_F ζ q ε (xi - xl) ≤ 144 * (la_p ζ q ε xi xl xj + la_p ζ q ε xl xj xi
          + la_p ζ q ε xi xj xl) := by
      intro hBd hAd
      have h := la_side (ζ := ζ) hε hq (P := xi) (S := xl) (R := xj) hil hij hlj hAd hBd
      linarith [hp2, hp3]
    -- the longest side is `xi - xj`
    have caseA : ‖xi - xl‖ ≤ ‖xi - xj‖ → ‖xl - xj‖ ≤ ‖xi - xj‖ →
        la_F ζ q ε (xi - xl) ≤ 144 * (la_p ζ q ε xi xl xj + la_p ζ q ε xl xj xi
          + la_p ζ q ε xi xj xl) := by
      intro hdA hBA
      have h1 := la_F_le hζ hq hε hd0 hdA hA3
      have h2 := la_side (ζ := ζ) hε hq (P := xi) (S := xj) (R := xl) hij hil hlj.symm
        hdA (by rw [norm_sub_rev]; exact hBA)
      linarith [hp1, hp2]
    -- the longest side is `xl - xj`
    have caseB : ‖xi - xl‖ ≤ ‖xl - xj‖ → ‖xi - xj‖ ≤ ‖xl - xj‖ →
        la_F ζ q ε (xi - xl) ≤ 144 * (la_p ζ q ε xi xl xj + la_p ζ q ε xl xj xi
          + la_p ζ q ε xi xj xl) := by
      intro hdB hAB
      have h1 := la_F_le hζ hq hε hd0 hdB hB3
      have h2 := la_side (ζ := ζ) hε hq (P := xl) (S := xj) (R := xi) hlj hil.symm hij.symm
        (by rw [norm_sub_rev]; exact hdB) (by rw [norm_sub_rev]; exact hAB)
      linarith [hp1, hp3]
    have hFS : la_F ζ q ε (xi - xl) ≤ 144 * (la_p ζ q ε xi xl xj + la_p ζ q ε xl xj xi
          + la_p ζ q ε xi xj xl) := by
      rcases le_total ‖xi - xj‖ ‖xi - xl‖ with hAd | hdA
      · rcases le_total ‖xl - xj‖ ‖xi - xl‖ with hBd | hdB
        · exact caseD hBd hAd
        · exact caseB hdB (by linarith)
      · rcases le_total ‖xl - xj‖ ‖xi - xj‖ with hBA | hAB
        · exact caseA hdA hBA
        · exact caseB (by linarith) hAB
    exact la_real_12 hF hw hV hθ hL0 (norm_nonneg _) hT2 hFS hFA hε hq (norm_nonneg _)
