module

public import CoulombCutoff.Long.S4Pair.Visit
public import CoulombCutoff.Long.S4Pair.PairTotalAux
public import CoulombCutoff.Long.S3Shift.Projection

/-!
# Helpers for rev3 §4.3, pairs with `Z^* ≥ 1` (node B.4.7)

Auxiliary lemmas for `BadPairs.lean` (rev3 L1195-1207):

* `badaux_exponent_identity`: `3 e_0 + 2y - 42 - 4 max(0, 9y/10 - 21/10) = a_0` (the exponent
  identity behind `(N² m³ ε² A_*⁴)⁻¹ = L^{a_0 + 8κ}`);
* `badaux_integral_arctan_le`, `badaux_integral_path_le`: the duration bound of `eq:projection` in
  integrated form, `∫_{-l}^{l} (ε² + |R_s|²)⁻¹ ds ≤ 4π/(√(ε² + d²) |u|)` when `Ṙ_s` stays within
  `|u|/2` of `u` and `|R_s| ≥ d` (projection on `u`, an `arctan` primitive);
* `badaux_shell_sum`: `∑_k U_k³ r_k² (r_k + m U_k) ≤ 2 (Q + 1) (N² m³ ε² A⁴)⁻¹ / N²` over shells
  with `N A r_k² ≤ Q` (`U_k = (N m r_k A)⁻¹`, `r_k = 2^k ε`);
* `badaux_phase_ball_mass`, `badaux_mesh`: the phase density bound on transported phase balls and
  the mesh of step `r/(2V)`;
* `bad_pair_prob_sub`: the probability of a dyadic visit with `|u| ≤ C_v L^σ U_r`, with the
  subpower `L^{5σ}` (see its docstring for why `L^σ` is not enough).

Main declarations: `badaux_integral_path_le`, `badaux_shell_sum`, `bad_pair_prob_sub`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The exponent identity of rev3 L1203-1205: `3 e_0 + 2y - 42 - 4 max(0, 9y/10 - 21/10) = a_0`
for all `β` (case split at `y = 7/3`, i.e. `β = 5/9`). -/
theorem badaux_exponent_identity (β : ℝ) :
    3 * eZero β + 2 * yExp β - 42 - 4 * max 0 (9 * yExp β / 10 - 21 / 10) = aZero β := by
  unfold eZero aZero aStar yExp
  rcases le_total β (5 / 9) with h | h
  · have h1 : (21 + 3 * (42 * β - 21)) / 2 ≤ 21 - 3 * ((42 + 4 * (42 * β - 21)) / 11) / 2 := by
      linarith
    have h2 : (29 * (42 * β - 21) - 21) / 10 ≤ (42 + 4 * (42 * β - 21)) / 11 := by linarith
    have h3 : 9 * (42 * β - 21) / 10 - 21 / 10 ≤ 0 := by linarith
    rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]
    ring
  · have h1 : 21 - 3 * ((42 + 4 * (42 * β - 21)) / 11) / 2 ≤ (21 + 3 * (42 * β - 21)) / 2 := by
      linarith
    have h2 : (42 + 4 * (42 * β - 21)) / 11 ≤ (29 * (42 * β - 21) - 21) / 10 := by linarith
    have h3 : 0 ≤ 9 * (42 * β - 21) / 10 - 21 / 10 := by linarith
    rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
    ring

/-- `∫_{-l}^{l} (a² + p(s)²)⁻¹ ds ≤ π/(a b)` when `p' ≥ b > 0` on `[-l, l]` (`arctan` primitive). -/
theorem badaux_integral_arctan_le {p p' : ℝ → ℝ} {l a b : ℝ} (hl : 0 ≤ l) (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ s, HasDerivAt p (p' s) s) (hp'c : Continuous p')
    (hpb : ∀ s ∈ Set.Icc (-l) l, b ≤ p' s) :
    ∫ s in (-l)..l, (a ^ 2 + p s ^ 2)⁻¹ ≤ Real.pi / (a * b) := by
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun s => (hp s).continuousAt
  have hpos : ∀ s, 0 < a ^ 2 + p s ^ 2 := fun s => by positivity
  have hF : ∀ s, HasDerivAt (fun s => Real.arctan (p s / a) / a)
      (p' s * (a ^ 2 + p s ^ 2)⁻¹) s := by
    intro s
    have h1 := ((hp s).div_const a).arctan.div_const a
    convert h1 using 1
    field_simp
  have hc1 : Continuous fun s => (a ^ 2 + p s ^ 2)⁻¹ :=
    (continuous_const.add (hpc.pow 2)).inv₀ fun s => (hpos s).ne'
  have hc2 : Continuous fun s => b⁻¹ * (p' s * (a ^ 2 + p s ^ 2)⁻¹) :=
    continuous_const.mul (hp'c.mul hc1)
  have hmono : ∫ s in (-l)..l, (a ^ 2 + p s ^ 2)⁻¹ ≤
      ∫ s in (-l)..l, b⁻¹ * (p' s * (a ^ 2 + p s ^ 2)⁻¹) := by
    refine intervalIntegral.integral_mono_on (by linarith) (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _) fun s hs => ?_
    have h1 := hpb s hs
    have h2 := (hpos s)
    rw [← mul_assoc]
    have : 1 ≤ b⁻¹ * p' s := by rw [inv_mul_eq_div, le_div_iff₀ hb]; linarith
    have h3 : 0 ≤ (a ^ 2 + p s ^ 2)⁻¹ := (inv_pos.2 h2).le
    nlinarith
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
      ((hp'c.mul hc1).intervalIntegrable _ _)]
  have e1 := Real.arctan_lt_pi_div_two (p l / a)
  have e2 := Real.neg_pi_div_two_lt_arctan (p (-l) / a)
  have : Real.arctan (p l / a) / a - Real.arctan (p (-l) / a) / a ≤ Real.pi / a := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) ha.le
  calc b⁻¹ * (Real.arctan (p l / a) / a - Real.arctan (p (-l) / a) / a) ≤ b⁻¹ * (Real.pi / a) :=
        mul_le_mul_of_nonneg_left this (inv_pos.2 hb).le
    _ = Real.pi / (a * b) := by field_simp

/-- **Duration bound of `eq:projection`, integrated** (rev3 L937-938): if `Ṙ_s = W_s` stays
within `|u|/2` of `u ≠ 0` and `|R_s| ≥ d` on `[-l, l]`, then
`∫_{-l}^{l} (ε² + |R_s|²)⁻¹ ds ≤ 4π / (√(ε² + d²) |u|)`.  Projection on `û = u/|u|`:
`p = ⟨û, R⟩` has `p' ≥ |u|/2`, and `2(ε² + |R|²) ≥ ε² + d² + p²`. -/
theorem badaux_integral_path_le {R W : ℝ → Pos} {u : Pos} {l ε d : ℝ} (hl : 0 ≤ l) (hε : 0 < ε)
    (hu : 0 < ‖u‖) (hR : ∀ s, HasDerivAt R (W s) s) (hWc : Continuous W)
    (hW : ∀ s ∈ Set.Icc (-l) l, ‖W s - u‖ ≤ ‖u‖ / 2)
    (hRd : ∀ s ∈ Set.Icc (-l) l, d ≤ ‖R s‖) (hd : 0 ≤ d) :
    ∫ s in (-l)..l, (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ ≤
      4 * Real.pi / (Real.sqrt (ε ^ 2 + d ^ 2) * ‖u‖) := by
  set a := Real.sqrt (ε ^ 2 + d ^ 2) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = ε ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have hu0 : u ≠ 0 := norm_pos_iff.1 hu
  set w : Pos := (‖u‖⁻¹ : ℝ) • u with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw]; exact norm_smul_inv_norm hu0
  have hwu : inner ℝ w u = ‖u‖ := by
    rw [hw, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  set p : ℝ → ℝ := fun s => inner ℝ w (R s) with hpdef
  set p' : ℝ → ℝ := fun s => inner ℝ w (W s) with hp'def
  have hp : ∀ s, HasDerivAt p (p' s) s := fun s => by
    have := (hasDerivAt_const s w).inner ℝ (hR s)
    simpa using this
  have hp'c : Continuous p' := continuous_const.inner hWc
  have hpb : ∀ s ∈ Set.Icc (-l) l, ‖u‖ / 2 ≤ p' s := by
    intro s hs
    have h1 : p' s = ‖u‖ + inner ℝ w (W s - u) := by
      simp only [hp'def, inner_sub_right, hwu]; ring
    have h2 : |inner ℝ w (W s - u)| ≤ ‖W s - u‖ := by
      have := abs_real_inner_le_norm w (W s - u)
      rwa [hw1, one_mul] at this
    have h3 := hW s hs
    rw [h1]
    linarith [neg_abs_le (inner ℝ w (W s - u))]
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun s => (hR s).continuousAt
  have hpR : ∀ s, |p s| ≤ ‖R s‖ := fun s => by
    have := abs_real_inner_le_norm w (R s)
    rwa [hw1, one_mul] at this
  have hI := badaux_integral_arctan_le hl ha0 (by positivity : 0 < ‖u‖ / 2) hp hp'c hpb
  have hc1 : Continuous fun s => (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ :=
    (continuous_const.add (hRc.norm.pow 2)).inv₀ fun s =>
      (show 0 < ε ^ 2 + ‖R s‖ ^ 2 by positivity).ne'
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun s => (hp s).continuousAt
  have hc2 : Continuous fun s => (a ^ 2 + p s ^ 2)⁻¹ :=
    (continuous_const.add (hpc.pow 2)).inv₀ fun s =>
      (show 0 < a ^ 2 + p s ^ 2 by positivity).ne'
  have hmono : ∫ s in (-l)..l, (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ ≤ ∫ s in (-l)..l, 2 * (a ^ 2 + p s ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on (by linarith) (hc1.intervalIntegrable _ _)
      ((continuous_const.mul hc2).intervalIntegrable _ _) fun s hs => ?_
    have h1 := hRd s hs
    have h2 := hpR s
    have h3 : p s ^ 2 ≤ ‖R s‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h4 : d ^ 2 ≤ ‖R s‖ ^ 2 := pow_le_pow_left₀ hd h1 2
    have h5 : 0 < a ^ 2 + p s ^ 2 := by positivity
    have h6 : 0 < ε ^ 2 + ‖R s‖ ^ 2 := by positivity
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ h6 h5]
    nlinarith
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul]
  calc 2 * ∫ s in (-l)..l, (a ^ 2 + p s ^ 2)⁻¹ ≤ 2 * (Real.pi / (a * (‖u‖ / 2))) :=
        mul_le_mul_of_nonneg_left hI (by norm_num)
    _ = 4 * Real.pi / (a * ‖u‖) := by field_simp; ring

/-- **The geometric sum over shells** (rev3 L1203-1205): for `r_k = 2^k ε`, `U_k = (N m r_k A)⁻¹`
and a finite set `S` of shells with `N A r_k² ≤ Q`,
`∑_{k ∈ S} U_k³ r_k² (r_k + m U_k) ≤ 2 (Q + 1) (N² m³ ε² A⁴)⁻¹ / N²`.  Each term is
`(N m A)⁻³ (1 + (N A r_k²)⁻¹) ≤ (Q + 1) (N m A)⁻³ (N A r_k²)⁻¹`, and `∑ r_k⁻² ≤ 2 ε⁻²`. -/
theorem badaux_shell_sum {N m A ε Q : ℝ} (hN : 0 < N) (hm : 0 < m) (hA : 0 < A) (hε : 0 < ε)
    (hQ : 0 ≤ Q) (S : Finset ℕ) (hS : ∀ k ∈ S, N * A * (2 ^ k * ε) ^ 2 ≤ Q) :
    ∑ k ∈ S, (N * m * (2 ^ k * ε) * A)⁻¹ ^ 3 * (2 ^ k * ε) ^ 2 *
        ((2 ^ k * ε) + m * (N * m * (2 ^ k * ε) * A)⁻¹) ≤
      2 * (Q + 1) * ((N ^ 2 * m ^ 3 * ε ^ 2 * A ^ 4)⁻¹ / N ^ 2) := by
  set B : ℝ := (N * m * A) ^ 3 * (N * A) * ε ^ 2 with hB
  have hB0 : 0 < B := by positivity
  have hterm : ∀ k ∈ S, (N * m * (2 ^ k * ε) * A)⁻¹ ^ 3 * (2 ^ k * ε) ^ 2 *
      ((2 ^ k * ε) + m * (N * m * (2 ^ k * ε) * A)⁻¹) ≤ (Q + 1) * B⁻¹ * (1 / 2 : ℝ) ^ k := by
    intro k hk
    set r : ℝ := 2 ^ k * ε with hr
    have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hr0 : 0 < r := by positivity
    have hQk := hS k hk
    have e1 : (N * m * r * A)⁻¹ ^ 3 * r ^ 2 * (r + m * (N * m * r * A)⁻¹) =
        ((N * m * A) ^ 3)⁻¹ * ((N * A * r ^ 2 + 1) / (N * A * r ^ 2)) := by
      field_simp
    rw [e1]
    have e2 : (Q + 1) * B⁻¹ * (1 / 2 : ℝ) ^ k =
        ((N * m * A) ^ 3)⁻¹ * ((Q + 1) / (N * A * ε ^ 2 * 2 ^ k)) := by
      rw [hB, one_div, inv_pow]; field_simp
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (2 : ℝ) ^ k ≤ (2 ^ k) ^ 2 := by nlinarith
    have h5 : N * A * ε ^ 2 * 2 ^ k ≤ N * A * r ^ 2 := by
      rw [hr]
      have : N * A * (2 ^ k * ε) ^ 2 = N * A * ε ^ 2 * (2 ^ k) ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : 0 ≤ N * A * ε ^ 2 * 2 ^ k := by positivity
    nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hgeo : ∑ k ∈ S, (1 / 2 : ℝ) ^ k ≤ 2 := by
    obtain ⟨M, hM⟩ : ∃ M, S ⊆ Finset.range M :=
      ⟨S.sup id + 1, fun k hk => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hM fun _ _ _ => by positivity).trans
      (sum_geometric_two_le M)
  have e3 : (N ^ 2 * m ^ 3 * ε ^ 2 * A ^ 4)⁻¹ / N ^ 2 = B⁻¹ := by
    rw [hB]; field_simp
  rw [e3]
  have : 0 ≤ (Q + 1) * B⁻¹ := by positivity
  nlinarith

/-- **Phase density bound on a transported phase ball** (rev3 L1201, "the phase density bound"):
`μ_t{w : φ_{t+s,t}(w) ∈ B_ρ(a) × B_ν(b)} = μ_{t+s}(B_ρ(a) × B_ν(b)) ≤ K V₀ ρ³ ν³` for a density
`g_τ ≤ K` transported by the flow (`AvgCtx.map_pathAt_ref`). -/
theorem badaux_phase_ball_mass : ∃ V₀ : ℝ, 0 ≤ V₀ ∧ ∀ (c : AvgCtx) (T L : ℝ), ShiftHyp c T L →
    ∀ (g : ℝ → Phase → ℝ) (g0 : Phase → ℝ), (∀ τ z, g τ z = g0 (c.φ 0 τ z)) → ∀ K : ℝ, 0 ≤ K →
    (∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, g τ z ≤ K) →
    ∀ t s : ℝ, t ∈ Set.Icc (-1 : ℝ) (T + 1) → t + s ∈ Set.Icc (-1 : ℝ) (T + 1) →
    ∀ (a b : Pos) (ρ ν : ℝ), 0 ≤ ρ → 0 ≤ ν →
      vlasovMeasure g t {w | ‖(c.pathAt t s w).1 - a‖ ≤ ρ ∧ ‖(c.pathAt t s w).2 - b‖ ≤ ν} ≤
        ENNReal.ofReal (K * V₀ * ρ ^ 3 * ν ^ 3) := by
  set V₁ : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hV₁
  have hV₁0 : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have hV₁e : volume (Metric.ball (0 : Pos) 1) = ENNReal.ofReal V₁ := by
    rw [hV₁, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  refine ⟨V₁ ^ 2, by positivity, ?_⟩
  intro c T L h g g0 hg K hK hgK t s ht hts a b ρ ν hρ hν
  have hpc : Continuous (c.pathAt t s) := AvgCtx.continuous_pathAt_char h t s
  set B : Set Phase := Metric.closedBall a ρ ×ˢ Metric.closedBall b ν with hB
  have hBm : MeasurableSet B :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hset : {w | ‖(c.pathAt t s w).1 - a‖ ≤ ρ ∧ ‖(c.pathAt t s w).2 - b‖ ≤ ν} =
      c.pathAt t s ⁻¹' B := by
    ext w; simp [hB, dist_eq_norm]
  rw [hset, ← Measure.map_apply hpc.measurable hBm, AvgCtx.map_pathAt_ref h g g0 hg ht hts]
  have h1 : vlasovMeasure g (t + s) B ≤ ENNReal.ofReal K * volume B := by
    unfold vlasovMeasure
    rw [withDensity_apply _ hBm, ← setLIntegral_const]
    exact lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hgK _ hts w)
  have h2 : volume B = ENNReal.ofReal (ρ ^ 3) * ENNReal.ofReal V₁ *
      (ENNReal.ofReal (ν ^ 3) * ENNReal.ofReal V₁) := by
    rw [hB, Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_closedBall _ _ hρ,
      Measure.addHaar_closedBall _ _ hν, finrank_euclideanSpace_fin, hV₁e]
  refine h1.trans (le_of_eq ?_)
  rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- **The mesh of step `r/(2V)`** (rev3 L1200-1201): if `|Ṙ| ≤ 2V` on `[-l, l]` and
`|R_s| ≤ 2r` at some `s ∈ [-l, l]`, then at the mesh point `s_j = -l + j r/(2V) ≤ s` next to `s`
(`j ≤ ⌊2l/(r/(2V))⌋`) we have `|R_{s_j}| ≤ 3r`. -/
theorem badaux_mesh {R W : ℝ → Pos} {l r V s : ℝ} (hr : 0 < r) (hV : 0 < V)
    (hR : ∀ x, HasDerivAt R (W x) x) (hW : ∀ x ∈ Set.Icc (-l) l, ‖W x‖ ≤ 2 * V)
    (hs : s ∈ Set.Icc (-l) l) (hRs : ‖R s‖ ≤ 2 * r) :
    ∃ j ∈ Finset.range (⌊2 * l / (r / (2 * V))⌋₊ + 1),
      -l + j * (r / (2 * V)) ∈ Set.Icc (-l) l ∧ ‖R (-l + j * (r / (2 * V)))‖ ≤ 3 * r := by
  set δ : ℝ := r / (2 * V) with hδ
  have hδ0 : 0 < δ := by positivity
  have hsl : 0 ≤ (s + l) / δ := div_nonneg (by linarith [hs.1]) hδ0.le
  set j : ℕ := ⌊(s + l) / δ⌋₊ with hj
  have hj1 : (j : ℝ) * δ ≤ s + l := by
    have := Nat.floor_le hsl
    rwa [le_div_iff₀ hδ0] at this
  have hj2 : s + l < ((j : ℝ) + 1) * δ := by
    have := Nat.lt_floor_add_one ((s + l) / δ)
    rwa [div_lt_iff₀ hδ0] at this
  have hj0 : 0 ≤ (j : ℝ) * δ := by positivity
  set sj : ℝ := -l + j * δ with hsj
  have hsj1 : sj ∈ Set.Icc (-l) l := ⟨by linarith, by linarith [hs.2]⟩
  refine ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono ?_)), hsj1, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith [hs.2]) hδ0.le
  have hsjs : sj ≤ s := by linarith
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := R) (f' := W) (C := 2 * V)
    (a := sj) (b := s) (fun x _ => (hR x).hasDerivWithinAt)
    (fun x hx => hW x ⟨by linarith [hsj1.1, hx.1], by linarith [hs.2, hx.2]⟩) s ⟨hsjs, le_rfl⟩
  have h1 : 2 * V * (s - sj) ≤ r := by
    have : s - sj ≤ δ := by linarith
    calc 2 * V * (s - sj) ≤ 2 * V * δ := mul_le_mul_of_nonneg_left this (by positivity)
      _ = r := by rw [hδ]; field_simp
  calc ‖R sj‖ = ‖R s - (R s - R sj)‖ := by congr 1; abel
    _ ≤ ‖R s‖ + ‖R s - R sj‖ := norm_sub_le _ _
    _ ≤ 2 * r + r := add_le_add hRs (hmv.trans h1)
    _ = 3 * r := by ring

/-- **Probability of a dyadic visit with `|u| ≤ C_v L^σ U_r`, with subpower `L^{5σ}`** (leaf;
rev3 L1199-1203; B.4.7): for each `z` and shell `r = 2^k ε`, `U = U_r = (N m r A_*)⁻¹`,
`μ_t{z' : ∃ |s| ≤ m log²N, |R_s| ≤ 2r; |u| ≤ C_v L^σ U} ≤ C L^{5σ} U³ r² (r + m U)`.
This is `bad_pair_prob` with `L^{5σ}` in place of `L^σ`: the velocity window `V = C_v L^σ U`
enters cubed (`V³ = C_v³ L^{3σ} U³`), and the time window `l = m log²N` once more
(`r + l V ≤ C L^{2σ} (r + m U)`), so `L^σ` cannot hold (see the report on `bad_pair_prob`).
Informal proof (rev3 "mesh of step `r/U_r` and the phase density bound"): put
`V = |C_v| L^σ U`, `l = m log²N`.  If `r ≥ l V`, `eq:projection` gives `|x - x'| ≤ C₃ (2r + l V)
≤ 3 C₃ r`, and the density bound `g_t ≤ K` gives `≤ K |B_{3C₃ r}| |B_V| ≲ r³ V³`.  If `r < l V`,
`eq:projection` gives `|Ṙ_s| ≤ 2V` on `[-l, l]`; on the mesh `s_j = -l + j r/(2V)`
(`≤ 4 l V/r + 2` points) a visit at `s` gives `|R_{s_j}| ≤ 3r`, `|Ṙ_{s_j}| ≤ 2V` at the mesh point
`s_j ≤ s` nearest to it, and `μ_t{z' : φ_{t+s_j,t}(z') ∈ B_{3r}(x_{s_j}) × B_{2V}(v_{s_j})}
= μ_{t+s_j}(…) ≤ K |B_{3r}| |B_{2V}|` (`AvgCtx.map_pathAt_ref`, `visit_env_facts`); the sum is
`≲ K V³ r² (r + l V)`.  Finally `V³ r² (r + l V) ≤ C L^{5σ} U³ r² (r + m U)` by
`log²N ≤ C_σ L^σ`. -/
theorem bad_pair_prob_sub : ∀ Cv : ℝ, PairDet fun N σ C e t =>
    ∀ z : Phase, ∀ k : ℕ,
      e.mu t {z' | (∃ s ∈ Set.Icc (-(mLong e.β e.κ N * Real.log N ^ 2))
            (mLong e.β e.κ N * Real.log N ^ 2),
          ‖e.ctx.relPos t s z z'‖ ≤ 2 * shellScaleLong e.β N k) ∧
        ‖z.2 - z'.2‖ ≤ Cv * lScale N ^ σ *
          ((N : ℝ) * mLong e.β e.κ N * shellScaleLong e.β N k * AStarLong e.β e.κ N)⁻¹} ≤
      ENNReal.ofReal (C * lScale N ^ (5 * σ) *
        (((N : ℝ) * mLong e.β e.κ N * shellScaleLong e.β N k * AStarLong e.β e.κ N)⁻¹ ^ 3 *
          shellScaleLong e.β N k ^ 2 *
          (shellScaleLong e.β N k + mLong e.β e.κ N *
            ((N : ℝ) * mLong e.β e.κ N * shellScaleLong e.β N k * AStarLong e.β e.κ N)⁻¹))) := by
  intro Cv ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  have hβ := hD.β_mem
  have hκ := hD.κ_mem
  have hn := hD.datum.n_gt
  obtain ⟨Lf, K, -, hK0, henv⟩ := visit_env_facts hD
  obtain ⟨V₀, hV₀, hball⟩ := badaux_phase_ball_mass
  obtain ⟨C₃, N₁, hproj⟩ :=
    visit_projection_long ω T β c κ W n fin ϕ Cg hLD χ hD.profile 2 (by norm_num)
  obtain ⟨Ch, hCh0, hCh⟩ := log_sq_le_lScale hσ
  set C₄ : ℝ := |C₃| + 1 with hC₄
  have hC₄1 : 1 ≤ C₄ := by have := abs_nonneg C₃; linarith
  obtain ⟨N₂, hN₂⟩ := two_tau_log_sq_le hβ.1 hκ.1 (δ := 1 / (2 * C₄)) (by positivity)
  set B₀ : ℝ := K * V₀ * (8 * C₄ ^ 3 + 216) with hB₀
  have hB₀0 : 0 ≤ B₀ := by positivity
  refine ⟨B₀ * |Cv| ^ 3 * (1 + 4 * Ch * |Cv|), max (max N₁ N₂) 3, ?_⟩
  intro f φ N Kε ob hS hN t ht z k
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁', hN₂'⟩, hN3⟩ := hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  obtain ⟨hsh, hgK, -⟩ := henv f φ N Kε ob hS
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set L := lScale N with hLdef
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  set m := mLong β κ N with hmdef
  set A := AStarLong β κ N with hAdef
  have hm0 : 0 < m := Real.rpow_pos_of_pos hL0 _
  have hA0 : 0 < A := Real.rpow_pos_of_pos hL0 _
  set lg := Real.log N with hlg
  have hlg1 : 1 ≤ lg ^ 2 := one_le_log_sq hN3
  set l := m * lg ^ 2 with hldef
  have hl0 : 0 < l := by positivity
  have hmτ : m ≤ tauLong β κ N := mLong_le_tauLong hβ hκ.1 hN1
  have hτ := hN₂ N hN₂'
  have hτl : l ≤ tauLong β κ N * lg ^ 2 := mul_le_mul_of_nonneg_right hmτ (by positivity)
  have hτ0 : 0 < tauLong β κ N := Real.rpow_pos_of_pos hL0 _
  have hlτ : l ≤ 2 * tauLong β κ N * lg ^ 2 := by
    have : 0 ≤ tauLong β κ N * lg ^ 2 := by positivity
    linarith
  have hC₄l : C₄ * l ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hτ
    have := mul_le_mul_of_nonneg_left hτl (by linarith : (0 : ℝ) ≤ C₄)
    linarith
  have hl1 : l ≤ 1 / 4 := by
    have : l ≤ C₄ * l := le_mul_of_one_le_left hl0.le hC₄1
    linarith
  -- the shell and the velocity window
  set r := shellScaleLong β N k with hrdef
  have hr0 : 0 < r := mul_pos (by positivity) (capAux_cutoffScale_pos β hN1)
  set U : ℝ := ((N : ℝ) * m * r * A)⁻¹ with hU
  have hU0 : 0 < U := by positivity
  set V : ℝ := |Cv| * L ^ σ * U with hV
  have hV0 : 0 ≤ V := by positivity
  set c' : AvgCtx := e.sctx with hc'
  have hchar : IsVlasovCharacteristic c'.ω c'.f c'.φ := hS.char
  have hRd : ∀ z' : Phase, ∀ x, HasDerivAt (fun x => c'.relPos t x z z') (c'.relVel t x z z') x :=
    fun z' x => (AvgCtx.pathAt_hasDerivAt_char hchar t z x).1.sub
      (AvgCtx.pathAt_hasDerivAt_char hchar t z' x).1
  -- the density bound and the transport
  have hg : ∀ τ w, e.g τ w = initialReference ϕ Cg W fin N (c'.φ 0 τ w) := fun τ w => rfl
  have hgK' : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ w, e.g τ w ≤ K := fun τ hτ w =>
    (hgK τ hτ w).trans (mul_le_of_le_one_right hK0
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_angleBr _) (by linarith)))
  have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hts : ∀ x ∈ Set.Icc (-l) l, t + x ∈ Set.Icc (-1 : ℝ) (T + 1) := fun x hx =>
    ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hx.2]⟩
  have hball' : ∀ x ∈ Set.Icc (-l) l, ∀ (a b : Pos) (ρ ν : ℝ), 0 ≤ ρ → 0 ≤ ν →
      e.mu t {w | ‖(c'.pathAt t x w).1 - a‖ ≤ ρ ∧ ‖(c'.pathAt t x w).2 - b‖ ≤ ν} ≤
        ENNReal.ofReal (K * V₀ * ρ ^ 3 * ν ^ 3) := fun x hx a b ρ ν hρ hν =>
    hball c' T Lf hsh e.g _ hg K hK0 hgK' t x ht' (hts x hx) a b ρ ν hρ hν
  -- the event with `|u| ≤ V`
  set E' : Set Phase := {z' | (∃ s ∈ Set.Icc (-l) l, ‖c'.relPos t s z z'‖ ≤ 2 * r) ∧
    ‖z.2 - z'.2‖ ≤ V} with hE'
  have hmain : e.mu t E' ≤ ENNReal.ofReal (B₀ * V ^ 3 * r ^ 2 * (r + 4 * l * V)) := by
    by_cases hcase : l * V ≤ r
    · have hsub : E' ⊆ {w | ‖(c'.pathAt t 0 w).1 - z.1‖ ≤ 2 * C₄ * r ∧
          ‖(c'.pathAt t 0 w).2 - z.2‖ ≤ V} := by
        rintro z' ⟨⟨s, hs, hv⟩, hu⟩
        obtain ⟨h1, -, -⟩ := hproj f φ hLS N hN₁' t ht l hl0 hlτ r hr0 z z' ⟨s, hs, hv⟩
        simp only [Set.mem_ofPred_eq, AvgCtx.pathAt_zero hchar]
        refine ⟨?_, by rw [norm_sub_rev]; exact hu⟩
        rw [norm_sub_rev]
        have h2 : C₃ ≤ C₄ := by have := le_abs_self C₃; linarith
        have h3 : 0 ≤ r + l * ‖z.2 - z'.2‖ := by positivity
        have h4 : l * ‖z.2 - z'.2‖ ≤ l * V := mul_le_mul_of_nonneg_left hu hl0.le
        calc ‖z.1 - z'.1‖ ≤ C₃ * (r + l * ‖z.2 - z'.2‖) := h1
          _ ≤ C₄ * (r + l * ‖z.2 - z'.2‖) := mul_le_mul_of_nonneg_right h2 h3
          _ ≤ C₄ * (r + r) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = 2 * C₄ * r := by ring
      refine (measure_mono hsub).trans ((hball' 0 ⟨by linarith, by linarith⟩ z.1 z.2 _ _
        (by positivity) hV0).trans (ENNReal.ofReal_le_ofReal ?_))
      have h1 : r ^ 3 ≤ r ^ 2 * (r + 4 * l * V) := by
        have : 0 ≤ r ^ 2 * (4 * l * V) := by positivity
        nlinarith
      have h2 : K * V₀ * (8 * C₄ ^ 3) ≤ B₀ := by
        rw [hB₀]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc K * V₀ * (2 * C₄ * r) ^ 3 * V ^ 3 = (K * V₀ * (8 * C₄ ^ 3)) * (V ^ 3 * r ^ 3) := by
            ring
        _ ≤ B₀ * (V ^ 3 * (r ^ 2 * (r + 4 * l * V))) :=
            mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity) hB₀0
        _ = B₀ * V ^ 3 * r ^ 2 * (r + 4 * l * V) := by ring
    · rw [not_le] at hcase
      have hVpos : 0 < V := by
        rcases hV0.lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at hcase; linarith
      set δ : ℝ := r / (2 * V) with hδ
      have hδ0 : 0 < δ := by positivity
      set J : ℕ := ⌊2 * l / δ⌋₊ with hJ
      set F : ℕ → Set Phase := fun j => {w | ‖(c'.pathAt t (-l + j * δ) w).1 -
          (c'.pathAt t (-l + j * δ) z).1‖ ≤ 3 * r ∧
        ‖(c'.pathAt t (-l + j * δ) w).2 - (c'.pathAt t (-l + j * δ) z).2‖ ≤ 2 * V} with hF
      have hsub : E' ⊆ ⋃ j ∈ Finset.range (J + 1), F j := by
        rintro z' ⟨⟨s, hs, hv⟩, hu⟩
        obtain ⟨-, hW, -⟩ := hproj f φ hLS N hN₁' t ht l hl0 hlτ r hr0 z z' ⟨s, hs, hv⟩
        have hW2 : ∀ x ∈ Set.Icc (-l) l, ‖c'.relVel t x z z'‖ ≤ 2 * V := by
          intro x hx
          have h1 := hW x hx
          have h2 : C₃ ≤ C₄ := by have := le_abs_self C₃; linarith
          have h3 : 0 ≤ l * (r + l * ‖z.2 - z'.2‖) := by positivity
          have h4 : l * ‖z.2 - z'.2‖ ≤ l * V := mul_le_mul_of_nonneg_left hu hl0.le
          have h5 : C₄ * l * (r + l * ‖z.2 - z'.2‖) ≤ C₄ * l * (2 * (l * V)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h6 : C₄ * l * (2 * (l * V)) ≤ V := by
            have h7 : C₄ * l * l ≤ 1 / 4 * 1 :=
              mul_le_mul hC₄l (by linarith) hl0.le (by norm_num)
            have h8 := mul_le_mul_of_nonneg_right h7 hVpos.le
            nlinarith
          have h9 : C₃ * l * (r + l * ‖z.2 - z'.2‖) ≤ C₄ * l * (r + l * ‖z.2 - z'.2‖) := by
            have := mul_le_mul_of_nonneg_right h2 h3
            linarith
          calc ‖c'.relVel t x z z'‖ = ‖(c'.relVel t x z z' - (z.2 - z'.2)) + (z.2 - z'.2)‖ := by
                congr 1; abel
            _ ≤ ‖c'.relVel t x z z' - (z.2 - z'.2)‖ + ‖z.2 - z'.2‖ := norm_add_le _ _
            _ ≤ V + V := add_le_add (h1.trans (h9.trans (h5.trans h6))) hu
            _ = 2 * V := by ring
        obtain ⟨j, hj, hsj, hRj⟩ := badaux_mesh hr0 hVpos (hRd z') hW2 hs hv
        refine Set.mem_biUnion hj ⟨?_, ?_⟩
        · rw [norm_sub_rev]; exact hRj
        · rw [norm_sub_rev]; exact hW2 _ hsj
      have hFj : ∀ j ∈ Finset.range (J + 1), e.mu t (F j) ≤
          ENNReal.ofReal (K * V₀ * (3 * r) ^ 3 * (2 * V) ^ 3) := by
        intro j hj
        have hjJ : (j : ℝ) ≤ J := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hJ2 : (J : ℝ) * δ ≤ 2 * l := by
          have := Nat.floor_le (show 0 ≤ 2 * l / δ by positivity)
          rwa [le_div_iff₀ hδ0] at this
        have hj0 : 0 ≤ (j : ℝ) * δ := by positivity
        have hjδ : (j : ℝ) * δ ≤ J * δ := mul_le_mul_of_nonneg_right hjJ hδ0.le
        exact hball' _ ⟨by linarith, by linarith⟩ _ _ _ _ (by positivity) (by positivity)
      have hJb : ((J : ℝ) + 1) ≤ 4 * l * V / r + 1 := by
        have := Nat.floor_le (show 0 ≤ 2 * l / δ by positivity)
        have e1 : 2 * l / δ = 4 * l * V / r := by rw [hδ]; field_simp; ring
        linarith
      calc e.mu t E' ≤ e.mu t (⋃ j ∈ Finset.range (J + 1), F j) := measure_mono hsub
        _ ≤ ∑ j ∈ Finset.range (J + 1), e.mu t (F j) := measure_biUnion_finset_le _ _
        _ ≤ ∑ j ∈ Finset.range (J + 1), ENNReal.ofReal (K * V₀ * (3 * r) ^ 3 * (2 * V) ^ 3) :=
            Finset.sum_le_sum hFj
        _ = ENNReal.ofReal (((J : ℝ) + 1) * (K * V₀ * (3 * r) ^ 3 * (2 * V) ^ 3)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ENNReal.ofReal_mul (p := (J : ℝ) + 1) (by positivity)]
            congr 1
            rw [show ((J : ℝ) + 1) = ((J + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (B₀ * V ^ 3 * r ^ 2 * (r + 4 * l * V)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : ((J : ℝ) + 1) * (K * V₀ * (3 * r) ^ 3 * (2 * V) ^ 3) ≤
                (4 * l * V / r + 1) * (K * V₀ * (3 * r) ^ 3 * (2 * V) ^ 3) :=
              mul_le_mul_of_nonneg_right hJb (by positivity)
            have e2 : (4 * l * V / r + 1) * (K * V₀ * (3 * r) ^ 3 * (2 * V) ^ 3) =
                K * V₀ * 216 * V ^ 3 * r ^ 2 * (r + 4 * l * V) := by
              field_simp; ring
            have h2 : K * V₀ * 216 ≤ B₀ := by
              rw [hB₀]
              have hC43 : 0 ≤ C₄ ^ 3 := pow_nonneg (by linarith) 3
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have h3 : 0 ≤ V ^ 3 * r ^ 2 * (r + 4 * l * V) := by positivity
            calc ((J : ℝ) + 1) * (K * V₀ * (3 * r) ^ 3 * (2 * V) ^ 3)
                ≤ K * V₀ * 216 * V ^ 3 * r ^ 2 * (r + 4 * l * V) := h1.trans (le_of_eq e2)
              _ = (K * V₀ * 216) * (V ^ 3 * r ^ 2 * (r + 4 * l * V)) := by ring
              _ ≤ B₀ * (V ^ 3 * r ^ 2 * (r + 4 * l * V)) := mul_le_mul_of_nonneg_right h2 h3
              _ = B₀ * V ^ 3 * r ^ 2 * (r + 4 * l * V) := by ring
  -- conclusion
  have hsubE : {z' | (∃ s ∈ Set.Icc (-l) l, ‖e.ctx.relPos t s z z'‖ ≤ 2 * r) ∧
      ‖z.2 - z'.2‖ ≤ Cv * L ^ σ * U} ⊆ E' := by
    rintro z' ⟨hv, hu⟩
    refine ⟨hv, hu.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cv)
      (by positivity)) hU0.le
  refine (measure_mono hsubE).trans (hmain.trans (ENNReal.ofReal_le_ofReal ?_))
  -- `V³ r² (r + 4 l V) ≤ |C_v|³ (1 + 4 C_h |C_v|) L^{5σ} U³ r² (r + m U)`
  have hLσ : 1 ≤ L ^ σ := Real.one_le_rpow hL1 hσ.le
  have hL5 : L ^ (5 * σ) = (L ^ σ) ^ 3 * (L ^ σ) ^ 2 := by
    rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num; ring_nf
  have hlgCh : lg ^ 2 ≤ Ch * L ^ σ := hCh N hN1
  have h1 : r + 4 * l * V ≤ (1 + 4 * Ch * |Cv|) * (L ^ σ) ^ 2 * (r + m * U) := by
    have h2 : 4 * l * V ≤ 4 * Ch * |Cv| * (L ^ σ) ^ 2 * (m * U) := by
      have h3 : 4 * l * V = 4 * |Cv| * L ^ σ * (m * U) * lg ^ 2 := by rw [hldef, hV]; ring
      rw [h3]
      have h4 : 0 ≤ 4 * |Cv| * L ^ σ * (m * U) := by positivity
      calc 4 * |Cv| * L ^ σ * (m * U) * lg ^ 2 ≤ 4 * |Cv| * L ^ σ * (m * U) * (Ch * L ^ σ) :=
            mul_le_mul_of_nonneg_left hlgCh h4
        _ = 4 * Ch * |Cv| * (L ^ σ) ^ 2 * (m * U) := by ring
    have h5 : r ≤ (L ^ σ) ^ 2 * r := le_mul_of_one_le_left hr0.le (one_le_pow₀ hLσ)
    have h6 : 0 ≤ Ch * |Cv| * (L ^ σ) ^ 2 * r := by positivity
    have h7 : 0 ≤ (L ^ σ) ^ 2 * (m * U) := by positivity
    nlinarith
  have hV3 : V ^ 3 = |Cv| ^ 3 * (L ^ σ) ^ 3 * U ^ 3 := by rw [hV]; ring
  rw [hV3, hL5]
  have h8 : 0 ≤ B₀ * (|Cv| ^ 3 * (L ^ σ) ^ 3 * U ^ 3) * r ^ 2 := by positivity
  calc B₀ * (|Cv| ^ 3 * (L ^ σ) ^ 3 * U ^ 3) * r ^ 2 * (r + 4 * l * V) ≤
      B₀ * (|Cv| ^ 3 * (L ^ σ) ^ 3 * U ^ 3) * r ^ 2 *
        ((1 + 4 * Ch * |Cv|) * (L ^ σ) ^ 2 * (r + m * U)) := mul_le_mul_of_nonneg_left h1 h8
    _ = B₀ * |Cv| ^ 3 * (1 + 4 * Ch * |Cv|) * ((L ^ σ) ^ 3 * (L ^ σ) ^ 2) *
        (U ^ 3 * r ^ 2 * (r + m * U)) := by ring

end CoulombCutoff
