module

public import ChaosF.Final.Proofs.WeaCDefs
public import CoulombCutoff.Infra.VP.Apriori.Energy

/-! # Part W2: the abstract kernel estimate for `wea_c2` (prefix `wc2a_`).

`wc2_D ζ ε u = K_eps u - K u` (`K = coulombKernel 1`) vanishes for `|u| >= eps`, satisfies `|D u| <= 2 |u|^(-2)`
and is odd. Against a Lipschitz weight `g` (or a Lipschitz current `J`), `int g(y) D(x-y) dy` is `O(L eps^2)`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

/-- The difference of the cut-off kernel and the Coulomb kernel `K = coulombKernel 1`. -/
noncomputable def wc2_D (ζ : ℝ → ℝ) (ε : ℝ) (u : Pos) : Pos :=
  coreForce ζ ε u - CoulombCutoff.coulombKernel 1 u

/-- `a^(-2) a = a^(-1)` for `a >= 0` (both sides are `0` at `a = 0`). -/
theorem wc2a_rpow_mul {a : ℝ} (ha : 0 ≤ a) : a ^ (-2 : ℝ) * a = a ^ (-1 : ℝ) := by
  rcases ha.eq_or_lt with h | h
  · subst h
    simp [Real.zero_rpow]
  · rw [← Real.rpow_add_one h.ne' (-2)]
    norm_num

/-- The integral of `|x - y|^(-1)` over the ball of radius `eps`: `2 pi eps^2`. -/
theorem wc2a_ind {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    Integrable ((ball x ε).indicator (fun y : Pos => ‖x - y‖ ^ (-1 : ℝ))) ∧
      ∫ y : Pos, (ball x ε).indicator (fun y : Pos => ‖x - y‖ ^ (-1 : ℝ)) y = 2 * Real.pi * ε ^ 2 := by
  have h := CoulombCutoff.integrable_integral_indicator_ball_rpow (s := 1) (R := ε) (by norm_num) hε x
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have h2 : (3 : ℝ) - 1 = 2 := by norm_num
  rw [h2, Real.rpow_two]
  ring

theorem wc2a_D_bound {D : Pos → Pos} {ε : ℝ} (hD0 : ∀ u : Pos, ε ≤ ‖u‖ → D u = 0)
    (hDb : ∀ u : Pos, ‖D u‖ ≤ 2 * ‖u‖ ^ (-2 : ℝ)) (x y : Pos) :
    ‖D (x - y)‖ * ‖x - y‖ ≤ 2 * (ball x ε).indicator (fun y : Pos => ‖x - y‖ ^ (-1 : ℝ)) y := by
  by_cases h : y ∈ ball x ε
  · rw [indicator_of_mem h]
    have hn : ‖x - y‖ ^ (-2 : ℝ) * ‖x - y‖ = ‖x - y‖ ^ (-1 : ℝ) := wc2a_rpow_mul (norm_nonneg _)
    calc ‖D (x - y)‖ * ‖x - y‖ ≤ (2 * ‖x - y‖ ^ (-2 : ℝ)) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (hDb _) (norm_nonneg _)
      _ = 2 * ‖x - y‖ ^ (-1 : ℝ) := by rw [mul_assoc, hn]
  · rw [indicator_of_notMem h]
    have h1 : ε ≤ dist y x := not_lt.1 (fun hlt => h (mem_ball.2 hlt))
    have h2 : ε ≤ ‖x - y‖ := by rwa [dist_eq_norm, norm_sub_rev] at h1
    rw [hD0 (x - y) h2, norm_zero, zero_mul]
    simp

theorem wc2a_D_int {D : Pos → Pos} {ε : ℝ} (hε : 0 < ε) (hDm : Measurable D)
    (hD0 : ∀ u : Pos, ε ≤ ‖u‖ → D u = 0) (hDb : ∀ u : Pos, ‖D u‖ ≤ 2 * ‖u‖ ^ (-2 : ℝ)) :
    Integrable D := by
  have h := CoulombCutoff.integrable_integral_indicator_ball_rpow (s := 2) (R := ε) (by norm_num) hε (0 : Pos)
  simp only [zero_sub, norm_neg] at h
  refine Integrable.mono' (h.1.const_mul 2) hDm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ ball (0 : Pos) ε
  · rw [indicator_of_mem hu]
    exact hDb u
  · rw [indicator_of_notMem hu, hD0 u]
    · simp
    · have h1 : ε ≤ dist u 0 := not_lt.1 (fun hlt => hu (mem_ball.2 hlt))
      simpa using h1

theorem wc2a_D_zero {D : Pos → Pos} (hDo : ∀ u : Pos, D (-u) = -D u) : ∫ u : Pos, D u = 0 := by
  have h1 : ∫ u : Pos, D (-u) = ∫ u : Pos, D u := integral_neg_eq_self D volume
  simp only [hDo, integral_neg] at h1
  have h2 : (2 : ℝ) • ∫ u : Pos, D u = 0 := by
    rw [two_smul]
    nth_rewrite 2 [← h1]
    exact add_neg_cancel _
  rcases smul_eq_zero.1 h2 with h | h
  · norm_num at h
  · exact h

/-- The vector form: a Lipschitz scalar weight `g` gives `|int g(y) D(x-y) dy| <= 4 pi L eps^2`. -/
theorem wc2a_scalar {D : Pos → Pos} {ε : ℝ} (hε : 0 < ε) (hDm : Measurable D)
    (hD0 : ∀ u : Pos, ε ≤ ‖u‖ → D u = 0) (hDb : ∀ u : Pos, ‖D u‖ ≤ 2 * ‖u‖ ^ (-2 : ℝ))
    (hDo : ∀ u : Pos, D (-u) = -D u)
    {g : Pos → ℝ} (hgm : Measurable g) {L M : ℝ} (hL : 0 ≤ L)
    (hgL : ∀ x y : Pos, |g x - g y| ≤ L * ‖x - y‖) (hgM : ∀ y : Pos, |g y| ≤ M) (x : Pos) :
    ‖∫ y : Pos, g y • D (x - y)‖ ≤ 4 * Real.pi * L * ε ^ 2 := by
  have hDint := wc2a_D_int hε hDm hD0 hDb
  have hDx : Integrable (fun y : Pos => D (x - y)) := hDint.comp_sub_left x
  have hmD : Measurable (fun y : Pos => D (x - y)) := hDm.comp (measurable_const.sub measurable_id)
  have hsplit : (fun y : Pos => g y • D (x - y)) =
      fun y => (g y - g x) • D (x - y) + g x • D (x - y) := by
    funext y
    rw [← add_smul, sub_add_cancel]
  have hI1 : Integrable (fun y : Pos => (g y - g x) • D (x - y)) := by
    refine Integrable.mono' (hDx.norm.const_mul (2 * M)) ((hgm.sub measurable_const).smul hmD).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |g y - g x| ≤ |g y| + |g x| := abs_sub _ _
    have h2 := hgM y
    have h3 := hgM x
    have h4 : |g y - g x| ≤ 2 * M := by linarith
    calc |g y - g x| * ‖D (x - y)‖ ≤ (2 * M) * ‖D (x - y)‖ :=
          mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      _ = 2 * M * ‖D (x - y)‖ := rfl
  have hI2 : Integrable (fun y : Pos => g x • D (x - y)) := hDx.smul (g x)
  have hzero : ∫ y : Pos, g x • D (x - y) = 0 := by
    rw [integral_smul, integral_sub_left_eq_self D volume x, wc2a_D_zero hDo, smul_zero]
  have hbound : Integrable (fun y : Pos => L * (2 * (ball x ε).indicator (fun y : Pos => ‖x - y‖ ^ (-1 : ℝ)) y)) :=
    ((wc2a_ind hε x).1.const_mul 2).const_mul L
  have hpt : ∀ y : Pos, ‖(g y - g x) • D (x - y)‖ ≤
      L * (2 * (ball x ε).indicator (fun y : Pos => ‖x - y‖ ^ (-1 : ℝ)) y) := by
    intro y
    rw [norm_smul, Real.norm_eq_abs]
    have h1' : |g y - g x| ≤ L * ‖x - y‖ := by
      rw [show ‖x - y‖ = ‖y - x‖ from norm_sub_rev x y]
      exact hgL y x
    have h2 := wc2a_D_bound hD0 hDb x y
    calc |g y - g x| * ‖D (x - y)‖ ≤ (L * ‖x - y‖) * ‖D (x - y)‖ :=
          mul_le_mul_of_nonneg_right h1' (norm_nonneg _)
      _ = L * (‖D (x - y)‖ * ‖x - y‖) := by ring
      _ ≤ L * (2 * (ball x ε).indicator (fun y : Pos => ‖x - y‖ ^ (-1 : ℝ)) y) :=
          mul_le_mul_of_nonneg_left h2 hL
  rw [hsplit, integral_add hI1 hI2, hzero, add_zero]
  calc ‖∫ y : Pos, (g y - g x) • D (x - y)‖
      ≤ ∫ y : Pos, L * (2 * (ball x ε).indicator (fun y : Pos => ‖x - y‖ ^ (-1 : ℝ)) y) :=
        norm_integral_le_of_norm_le hbound (Filter.Eventually.of_forall hpt)
    _ = 4 * Real.pi * L * ε ^ 2 := by
        rw [integral_const_mul, integral_const_mul, (wc2a_ind hε x).2]
        ring

/-- The current form: a Lipschitz vector field `J` gives `|int <D(x-y), J y> dy| <= 4 pi L eps^2`. -/
theorem wc2a_inner {D : Pos → Pos} {ε : ℝ} (hε : 0 < ε) (hDm : Measurable D)
    (hD0 : ∀ u : Pos, ε ≤ ‖u‖ → D u = 0) (hDb : ∀ u : Pos, ‖D u‖ ≤ 2 * ‖u‖ ^ (-2 : ℝ))
    (hDo : ∀ u : Pos, D (-u) = -D u)
    {J : Pos → Pos} (hJm : Measurable J) {L M : ℝ} (hL : 0 ≤ L)
    (hJL : ∀ x y : Pos, ‖J x - J y‖ ≤ L * ‖x - y‖) (hJM : ∀ y : Pos, ‖J y‖ ≤ M) (x : Pos) :
    ‖∫ y : Pos, inner ℝ (D (x - y)) (J y)‖ ≤ 4 * Real.pi * L * ε ^ 2 := by
  have hDint := wc2a_D_int hε hDm hD0 hDb
  have hDx : Integrable (fun y : Pos => D (x - y)) := hDint.comp_sub_left x
  have hmD : Measurable (fun y : Pos => D (x - y)) := hDm.comp (measurable_const.sub measurable_id)
  have hsplit : (fun y : Pos => inner ℝ (D (x - y)) (J y)) =
      fun y => inner ℝ (D (x - y)) (J y - J x) + inner ℝ (J x) (D (x - y)) := by
    funext y
    rw [inner_sub_right, real_inner_comm (J x) (D (x - y))]
    ring
  have hI1 : Integrable (fun y : Pos => inner ℝ (D (x - y)) (J y - J x)) := by
    have hmI : Measurable (fun y : Pos => inner ℝ (D (x - y)) (J y - J x)) :=
      Measurable.inner (𝕜 := ℝ) hmD (hJm.sub measurable_const)
    refine Integrable.mono' (hDx.norm.const_mul (M + M)) hmI.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    have h1 : ‖J y - J x‖ ≤ M + M := le_trans (norm_sub_le _ _) (add_le_add (hJM y) (hJM x))
    calc ‖inner ℝ (D (x - y)) (J y - J x)‖ ≤ ‖D (x - y)‖ * ‖J y - J x‖ := norm_inner_le_norm _ _
      _ ≤ ‖D (x - y)‖ * (M + M) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (M + M) * ‖D (x - y)‖ := by ring
  have hI2 : Integrable (fun y : Pos => inner ℝ (J x) (D (x - y))) := by
    have := hDx.inner_const (𝕜 := ℝ) (J x)
    exact this.congr (Filter.Eventually.of_forall fun y => (real_inner_comm _ _).symm)
  have hzero : ∫ y : Pos, inner ℝ (J x) (D (x - y)) = 0 := by
    rw [integral_inner hDx (J x), integral_sub_left_eq_self D volume x, wc2a_D_zero hDo, inner_zero_right]
  have hbound : Integrable (fun y : Pos => L * (2 * (ball x ε).indicator (fun y : Pos => ‖x - y‖ ^ (-1 : ℝ)) y)) :=
    ((wc2a_ind hε x).1.const_mul 2).const_mul L
  have hpt : ∀ y : Pos, ‖inner ℝ (D (x - y)) (J y - J x)‖ ≤
      L * (2 * (ball x ε).indicator (fun y : Pos => ‖x - y‖ ^ (-1 : ℝ)) y) := by
    intro y
    have h1' : ‖J y - J x‖ ≤ L * ‖x - y‖ := by
      rw [show ‖x - y‖ = ‖y - x‖ from norm_sub_rev x y]
      exact hJL y x
    have h2 := wc2a_D_bound hD0 hDb x y
    calc ‖inner ℝ (D (x - y)) (J y - J x)‖ ≤ ‖D (x - y)‖ * ‖J y - J x‖ := norm_inner_le_norm _ _
      _ ≤ ‖D (x - y)‖ * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left h1' (norm_nonneg _)
      _ = L * (‖D (x - y)‖ * ‖x - y‖) := by ring
      _ ≤ L * (2 * (ball x ε).indicator (fun y : Pos => ‖x - y‖ ^ (-1 : ℝ)) y) :=
          mul_le_mul_of_nonneg_left h2 hL
  rw [hsplit, integral_add hI1 hI2, hzero, add_zero]
  calc ‖∫ y : Pos, inner ℝ (D (x - y)) (J y - J x)‖
      ≤ ∫ y : Pos, L * (2 * (ball x ε).indicator (fun y : Pos => ‖x - y‖ ^ (-1 : ℝ)) y) :=
        norm_integral_le_of_norm_le hbound (Filter.Eventually.of_forall hpt)
    _ = 4 * Real.pi * L * ε ^ 2 := by
        rw [integral_const_mul, integral_const_mul, (wc2a_ind hε x).2]
        ring

end ChaosF
