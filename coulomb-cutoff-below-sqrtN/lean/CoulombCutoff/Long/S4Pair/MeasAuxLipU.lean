module

public import CoulombCutoff.Long.S4Pair.MeasAuxLipTools

/-!
# The doubly centred kernel `U^Q` is bounded and Lipschitz in `(a, b)` (auxiliary to node B.2.1)

Auxiliary to `PairEnv.measAuxAe_primP_locLip` (`MeasAuxAe`); realises no numbered statement.  For a
probability measure `μ`, a bounded Lipschitz score `ψ` and a bounded Lipschitz kernel `Q`,
`U^Q = h - Π₁ h - Π₂ h + Π₁Π₂ h` (`UQ`) with `h = (ψ(a) - ψ(b)) · Q(x_a - x_b)` is bounded and
globally Lipschitz in `(a, b)`, with constants depending only on the bounds.  Also the global
Lipschitz bound of `K^r = χ(|·|/r) K_ε`.

Main declarations: `UQ_bdd_lip`, `kernelCut_global_bdd_lip`.
-/

@[expose] public section

namespace CoulombCutoff

open Set MeasureTheory

section HQ

variable {ψ : Phase → Pos} {Q : Pos → Pos} {Bψ Lψ BQ LQ : ℝ}

theorem norm_fst_sub_le (a a' : Phase) : ‖a.1 - a'.1‖ ≤ dist a a' := by
  rw [dist_eq_norm, ← Prod.fst_sub]; exact norm_fst_le _

theorem hQ_lip_left (hψb : ∀ z, ‖ψ z‖ ≤ Bψ) (hψL : ∀ z z', ‖ψ z - ψ z'‖ ≤ Lψ * dist z z')
    (hQb : ∀ x, ‖Q x‖ ≤ BQ) (hQL : ∀ x y, ‖Q x - Q y‖ ≤ LQ * ‖x - y‖) (hLQ : 0 ≤ LQ) (a a' b : Phase) :
    |hQ ψ Q a b - hQ ψ Q a' b| ≤ (Lψ * BQ + (Bψ + Bψ) * LQ) * dist a a' := by
  have e : hQ ψ Q a b - hQ ψ Q a' b =
      inner ℝ (ψ a - ψ a') (Q (a.1 - b.1)) +
        inner ℝ (ψ a' - ψ b) (Q (a.1 - b.1) - Q (a'.1 - b.1)) := by
    unfold hQ
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [e]
  have h1 : |inner ℝ (ψ a - ψ a') (Q (a.1 - b.1))| ≤ Lψ * dist a a' * BQ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hψL _ _) (hQb _) (norm_nonneg _) ((norm_nonneg _).trans (hψL _ _)))
  have h2 : |inner ℝ (ψ a' - ψ b) (Q (a.1 - b.1) - Q (a'.1 - b.1))| ≤
      (Bψ + Bψ) * (LQ * dist a a') := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hn : ‖ψ a' - ψ b‖ ≤ Bψ + Bψ := (norm_sub_le _ _).trans (add_le_add (hψb _) (hψb _))
    have hq : ‖Q (a.1 - b.1) - Q (a'.1 - b.1)‖ ≤ LQ * dist a a' := by
      refine (hQL _ _).trans ?_
      have : ‖(a.1 - b.1) - (a'.1 - b.1)‖ ≤ dist a a' := by
        rw [show (a.1 - b.1) - (a'.1 - b.1) = a.1 - a'.1 by abel]; exact norm_fst_sub_le a a'
      exact mul_le_mul_of_nonneg_left this hLQ
    exact mul_le_mul hn hq (norm_nonneg _) ((norm_nonneg _).trans hn)
  calc _ ≤ _ := (abs_add_le _ _)
    _ ≤ Lψ * dist a a' * BQ + (Bψ + Bψ) * (LQ * dist a a') := add_le_add h1 h2
    _ = _ := by ring

theorem hQ_lip_right (hψb : ∀ z, ‖ψ z‖ ≤ Bψ) (hψL : ∀ z z', ‖ψ z - ψ z'‖ ≤ Lψ * dist z z')
    (hQb : ∀ x, ‖Q x‖ ≤ BQ) (hQL : ∀ x y, ‖Q x - Q y‖ ≤ LQ * ‖x - y‖) (hLQ : 0 ≤ LQ)
    (a b b' : Phase) :
    |hQ ψ Q a b - hQ ψ Q a b'| ≤ (Lψ * BQ + (Bψ + Bψ) * LQ) * dist b b' := by
  have e : hQ ψ Q a b - hQ ψ Q a b' =
      inner ℝ (ψ b' - ψ b) (Q (a.1 - b.1)) +
        inner ℝ (ψ a - ψ b') (Q (a.1 - b.1) - Q (a.1 - b'.1)) := by
    unfold hQ
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [e]
  have h1 : |inner ℝ (ψ b' - ψ b) (Q (a.1 - b.1))| ≤ Lψ * dist b b' * BQ := by
    refine (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ?_ (hQb _) (norm_nonneg _) ((norm_nonneg _).trans (hψL b b')))
    rw [dist_comm b b']; exact hψL _ _
  have h2 : |inner ℝ (ψ a - ψ b') (Q (a.1 - b.1) - Q (a.1 - b'.1))| ≤
      (Bψ + Bψ) * (LQ * dist b b') := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hn : ‖ψ a - ψ b'‖ ≤ Bψ + Bψ := (norm_sub_le _ _).trans (add_le_add (hψb _) (hψb _))
    have hq : ‖Q (a.1 - b.1) - Q (a.1 - b'.1)‖ ≤ LQ * dist b b' := by
      refine (hQL _ _).trans ?_
      have : ‖(a.1 - b.1) - (a.1 - b'.1)‖ ≤ dist b b' := by
        rw [show (a.1 - b.1) - (a.1 - b'.1) = -(b.1 - b'.1) by abel, norm_neg]
        exact norm_fst_sub_le b b'
      exact mul_le_mul_of_nonneg_left this hLQ
    exact mul_le_mul hn hq (norm_nonneg _) ((norm_nonneg _).trans hn)
  calc _ ≤ _ := (abs_add_le _ _)
    _ ≤ Lψ * dist b b' * BQ + (Bψ + Bψ) * (LQ * dist b b') := add_le_add h1 h2
    _ = _ := by ring

end HQ

/-- `U^Q` is bounded and globally Lipschitz in `(a, b)` for a probability measure `μ`. -/
theorem UQ_bdd_lip (μ : Measure Phase) [IsProbabilityMeasure μ] {ψ : Phase → Pos} {Q : Pos → Pos}
    {Bψ Lψ BQ LQ : ℝ} (hψc : Continuous ψ) (hQc : Continuous Q) (hψb : ∀ z, ‖ψ z‖ ≤ Bψ)
    (hψL : ∀ z z', ‖ψ z - ψ z'‖ ≤ Lψ * dist z z') (hQb : ∀ x, ‖Q x‖ ≤ BQ)
    (hQL : ∀ x y, ‖Q x - Q y‖ ≤ LQ * ‖x - y‖) (hLQ : 0 ≤ LQ) (hLψ : 0 ≤ Lψ) :
    (∀ a b, |UQ μ ψ Q a b| ≤ 4 * ((Bψ + Bψ) * BQ)) ∧
      ∀ a a' b b', |UQ μ ψ Q a b - UQ μ ψ Q a' b'| ≤
        2 * (Lψ * BQ + (Bψ + Bψ) * LQ) * (dist a a' + dist b b') := by
  set Bh : ℝ := (Bψ + Bψ) * BQ with hBh
  set Lh : ℝ := Lψ * BQ + (Bψ + Bψ) * LQ with hLh
  have hh : ∀ a b, |hQ ψ Q a b| ≤ Bh := fun a b => abs_hQ_le ψ Q hψb hQb a b
  have hhc : Continuous fun p : Phase × Phase => hQ ψ Q p.1 p.2 := by
    unfold hQ
    exact ((hψc.comp continuous_fst).sub (hψc.comp continuous_snd)).inner
      (hQc.comp ((continuous_fst.fst).sub (continuous_snd.fst)))
  have hint1 : ∀ b, Integrable (fun w => hQ ψ Q w b) μ := fun b =>
    Integrable.of_bound (hhc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable Bh
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hh w b)
  have hint2 : ∀ a, Integrable (fun w => hQ ψ Q a w) μ := fun a =>
    Integrable.of_bound (hhc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable Bh
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hh a w)
  have bd : ∀ F : Phase → ℝ, (∀ w, |F w| ≤ Bh) → |∫ w, F w ∂μ| ≤ Bh := fun F hF => by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := F) (C := Bh)
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hF w)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  have lp : ∀ F F' : Phase → ℝ, Integrable F μ → Integrable F' μ → ∀ D : ℝ,
      (∀ w, |F w - F' w| ≤ D) → |∫ w, F w ∂μ - ∫ w, F' w ∂μ| ≤ D := fun F F' hF hF' D hD => by
    rw [← integral_sub hF hF']
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => F w - F' w) (C := D)
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hD w)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  refine ⟨fun a b => ?_, fun a a' b b' => ?_⟩
  · unfold UQ projFirst projSecond
    have h1 := hh a b
    have h2 := bd (fun w => hQ ψ Q w b) (fun w => hh w b)
    have h3 := bd (fun w => hQ ψ Q a w) (fun w => hh a w)
    have h4 : |∫ w, ∫ w', hQ ψ Q w w' ∂μ ∂μ| ≤ Bh :=
      bd _ (fun w => bd (fun w' => hQ ψ Q w w') (fun w' => hh w w'))
    calc _ ≤ |hQ ψ Q a b| + |∫ w, hQ ψ Q w b ∂μ| + |∫ w, hQ ψ Q a w ∂μ| +
          |∫ w, ∫ w', hQ ψ Q w w' ∂μ ∂μ| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
            (add_le_add ((abs_sub _ _).trans le_rfl) le_rfl)) le_rfl)
      _ ≤ 4 * ((Bψ + Bψ) * BQ) := by rw [hBh] at *; linarith
  · have hLh0 : 0 ≤ Lh := by
      have hBψ : 0 ≤ Bψ := (norm_nonneg _).trans (hψb 0)
      have hBQ : 0 ≤ BQ := (norm_nonneg _).trans (hQb 0)
      positivity
    have l1 := hQ_lip_left hψb hψL hQb hQL hLQ a a' b
    have l2 := hQ_lip_right hψb hψL hQb hQL hLQ a' b b'
    have A2 := lp (fun w => hQ ψ Q w b) (fun w => hQ ψ Q w b') (hint1 b) (hint1 b')
      (Lh * dist b b') (fun w => hQ_lip_right hψb hψL hQb hQL hLQ w b b')
    have A3 := lp (fun w => hQ ψ Q a w) (fun w => hQ ψ Q a' w) (hint2 a) (hint2 a')
      (Lh * dist a a') (fun w => hQ_lip_left hψb hψL hQb hQL hLQ a a' w)
    have A1 : |hQ ψ Q a b - hQ ψ Q a' b'| ≤ Lh * dist a a' + Lh * dist b b' := by
      calc _ = |(hQ ψ Q a b - hQ ψ Q a' b) + (hQ ψ Q a' b - hQ ψ Q a' b')| := by
            congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add l1 l2)
    unfold UQ projFirst projSecond
    calc _ = |(hQ ψ Q a b - hQ ψ Q a' b') - (∫ w, hQ ψ Q w b ∂μ - ∫ w, hQ ψ Q w b' ∂μ) -
          (∫ w, hQ ψ Q a w ∂μ - ∫ w, hQ ψ Q a' w ∂μ)| := by congr 1; ring
      _ ≤ |hQ ψ Q a b - hQ ψ Q a' b'| + |∫ w, hQ ψ Q w b ∂μ - ∫ w, hQ ψ Q w b' ∂μ| +
          |∫ w, hQ ψ Q a w ∂μ - ∫ w, hQ ψ Q a' w ∂μ| := by
          refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ _ := by nlinarith

/-- `K^r = χ(|·|/r) K_ε` is bounded and globally Lipschitz. -/
theorem kernelCut_global_bdd_lip {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {Kε : Pos → Pos} {Lk : ℝ}
    (hLk : 0 ≤ Lk) (hK : ∀ x y, ‖Kε x - Kε y‖ ≤ Lk * ‖x - y‖) (hK0 : Kε 0 = 0) {r : ℝ}
    (hr : 0 < r) :
    ∃ BQ LQ : ℝ, 0 ≤ BQ ∧ 0 ≤ LQ ∧ (∀ x, ‖kernelCut χ Kε r x‖ ≤ BQ) ∧
      ∀ x y, ‖kernelCut χ Kε r x - kernelCut χ Kε r y‖ ≤ LQ * ‖x - y‖ := by
  have hr0 : r ≠ 0 := hr.ne'
  set Q : Pos → Pos := kernelCut χ Kε r with hQdef
  have hQ0 : ∀ x, 2 * r ≤ ‖x‖ → Q x = 0 := fun x hx => by
    show χ (‖x‖ / r) • Kε x = 0
    rw [hχ.eq_zero _ ((le_div_iff₀ hr).2 hx), zero_smul]
  have hBQ : ∀ x, ‖Q x‖ ≤ Lk * (2 * r) := fun x => by
    by_cases h2 : 2 * r ≤ ‖x‖
    · rw [hQ0 x h2, norm_zero]; positivity
    · have h2' : ‖x‖ ≤ 2 * r := (not_le.1 h2).le
      have hχ' := hχ.mem_Icc_fixedCore (‖x‖ / r)
      show ‖χ (‖x‖ / r) • Kε x‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ'.1]
      have h1 := hK x 0
      rw [hK0, sub_zero, sub_zero] at h1
      calc χ (‖x‖ / r) * ‖Kε x‖ ≤ 1 * ‖Kε x‖ := mul_le_mul_of_nonneg_right hχ'.2 (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h1.trans (mul_le_mul_of_nonneg_left h2' hLk)
  obtain ⟨Lc, hLc0, hLc⟩ := lipOnSet_kernelCut hχ hLk hK hK0 hr (3 * r)
  set BQ : ℝ := Lk * (2 * r) with hBQdef
  have hBQ0 : 0 ≤ BQ := by positivity
  refine ⟨BQ, max Lc (BQ / r), hBQ0, (hLc0.trans (le_max_left _ _)), hBQ, fun x y => ?_⟩
  have hLQ0 : 0 ≤ max Lc (BQ / r) := hLc0.trans (le_max_left _ _)
  have aux : ∀ x y : Pos, 3 * r < ‖y‖ → ‖Q x - Q y‖ ≤ max Lc (BQ / r) * ‖x - y‖ := by
    intro x y hy
    rw [hQ0 y (by linarith), sub_zero]
    by_cases hx : 2 * r ≤ ‖x‖
    · rw [hQ0 x hx, norm_zero]; positivity
    · have hxy : r ≤ ‖x - y‖ := by
        have := norm_sub_norm_le y x
        rw [norm_sub_rev] at this
        linarith [not_le.1 hx]
      calc ‖Q x‖ ≤ BQ := hBQ x
        _ = BQ / r * r := by field_simp
        _ ≤ BQ / r * ‖x - y‖ := mul_le_mul_of_nonneg_left hxy (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  by_cases hx : ‖x‖ ≤ 3 * r
  · by_cases hy : ‖y‖ ≤ 3 * r
    · have := hLc x (by simpa using hx) y (by simpa using hy)
      rw [dist_eq_norm, dist_eq_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact aux x y (not_le.1 hy)
  · have := aux y x (not_le.1 hx)
    rwa [norm_sub_rev (Q y) (Q x), norm_sub_rev y x] at this

end CoulombCutoff
