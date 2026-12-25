module

public import RepulsiveChaos.Infra.Profile

/-! # Plateau/transition profiles (G1-F, general lemma)

A function `g` which is the exact power `r^(1-sigma)` on `(0,3/4]`, the exact Coulomb force `r^(-2)` on `[1,∞)`,
and is bounded above and below by positive constants and Lipschitz on `[3/4,1]`, is a radial profile with a constant
`plateauCg L m M` depending only on the data `L,m,M` of the transition region (not on `sigma`). -/

@[expose] public section
namespace RepulsiveChaos
open Set

/-- The constant of the plateau lemma. -/
noncomputable def plateauCg (L m M : ℝ) : ℝ := 100 * (1 + m⁻¹ + M + L)

/-- Gluing of Lipschitz bounds on adjacent intervals. -/
theorem lip_glue (f : ℝ → ℝ) (u v w K : ℝ)
    (h1 : ∀ a b, u ≤ a → a ≤ b → b ≤ v → |f a - f b| ≤ K * (b - a))
    (h2 : ∀ a b, v ≤ a → a ≤ b → b ≤ w → |f a - f b| ≤ K * (b - a)) :
    ∀ a b, u ≤ a → a ≤ b → b ≤ w → |f a - f b| ≤ K * (b - a) := by
  intro a b ha hab hb
  by_cases hbv : b ≤ v
  · exact h1 a b ha hab hbv
  by_cases hva : v ≤ a
  · exact h2 a b hva hab hb
  push_neg at hbv hva
  have e1 := h1 a v ha hva.le le_rfl
  have e2 := h2 v b le_rfl hbv.le hb
  calc |f a - f b| = |(f a - f v) + (f v - f b)| := by ring_nf
    _ ≤ |f a - f v| + |f v - f b| := abs_add_le _ _
    _ ≤ K * (v - a) + K * (b - v) := add_le_add e1 e2
    _ = K * (b - a) := by ring

theorem isRadialProfile_of_plateau (σ : ℝ) (hs : 0 < σ) (hs1 : σ < 1) (g : ℝ → ℝ)
    (hcont : ContinuousOn g (Ioi 0))
    (hin : ∀ r : ℝ, 0 < r → r ≤ 3 / 4 → g r = r ^ (1 - σ))
    (hout : ∀ r : ℝ, 1 ≤ r → g r = r ^ (-2 : ℝ))
    (L m M : ℝ) (hm : 0 < m) (hL0 : 0 ≤ L)
    (hlo : ∀ r : ℝ, 3 / 4 ≤ r → r ≤ 1 → m ≤ g r)
    (hhi : ∀ r : ℝ, 3 / 4 ≤ r → r ≤ 1 → g r ≤ M)
    (hlip : ∀ p q : ℝ, 3 / 4 ≤ p → p ≤ q → q ≤ 1 → |g p - g q| ≤ L * (q - p)) :
    IsRadialProfile σ (plateauCg L m M) g := by
  have hmM : m ≤ M := (hlo (3 / 4) le_rfl (by norm_num)).trans (hhi (3 / 4) le_rfl (by norm_num))
  have hM0 : 0 ≤ M := hm.le.trans hmM
  have hminv : 0 < m⁻¹ := inv_pos.2 hm
  set Cg := plateauCg L m M with hCg
  have hCgdef : Cg = 100 * (1 + m⁻¹ + M + L) := rfl
  have hCg1 : 1 ≤ Cg := by rw [hCgdef]; nlinarith
  have hCg0 : 0 < Cg := by linarith
  have hCgM : 4 / 3 * M ≤ Cg := by rw [hCgdef]; nlinarith
  have hCgm : m⁻¹ ≤ Cg := by rw [hCgdef]; nlinarith
  -- the envelope
  have hmu1 : ∀ r : ℝ, 0 < r → r ≤ 1 → min (r ^ (1 - σ)) (r ^ (-2 : ℝ)) = r ^ (1 - σ) := by
    intro r hr0 hr1
    exact min_eq_left (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith))
  have hmu2 : ∀ r : ℝ, 1 ≤ r → min (r ^ (1 - σ)) (r ^ (-2 : ℝ)) = r ^ (-2 : ℝ) := by
    intro r hr
    exact min_eq_right (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
  have hmu_pos : ∀ r : ℝ, 0 < r → 0 < min (r ^ (1 - σ)) (r ^ (-2 : ℝ)) := fun r hr =>
    lt_min (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hr _)
  have hmu_le1 : ∀ r : ℝ, 0 < r → min (r ^ (1 - σ)) (r ^ (-2 : ℝ)) ≤ 1 := by
    intro r hr
    rcases le_total r 1 with h | h
    · rw [hmu1 r hr h]; exact Real.rpow_le_one hr.le h (by linarith)
    · rw [hmu2 r h]; exact Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  have hmu_mid : ∀ r : ℝ, 3 / 4 ≤ r → r ≤ 1 → 3 / 4 ≤ min (r ^ (1 - σ)) (r ^ (-2 : ℝ)) := by
    intro r h1 h2
    have hr : 0 < r := by linarith
    rw [hmu1 r hr h2]
    have : r ^ (1 : ℝ) ≤ r ^ (1 - σ) :=
      Real.rpow_le_rpow_of_exponent_ge hr h2 (by linarith)
    rw [Real.rpow_one] at this
    linarith
  -- scalar quotient
  have hq1 : ∀ r : ℝ, 0 < r → r ≤ 3 / 4 → g r / r = r ^ (-σ) := fun r hr h => by
    rw [hin r hr h]; exact rpow_one_sub_div σ r hr
  have hq3 : ∀ r : ℝ, 1 ≤ r → g r / r = r ^ (-3 : ℝ) := fun r h => by
    rw [hout r h]; exact rpow_neg_two_div r (by linarith)
  have hgpos : ∀ r : ℝ, 0 < r → 0 < g r := by
    intro r hr
    by_cases h1 : r ≤ 3 / 4
    · rw [hin r hr h1]; exact Real.rpow_pos_of_pos hr _
    by_cases h2 : r ≤ 1
    · exact lt_of_lt_of_le hm (hlo r (by linarith) h2)
    · rw [hout r (by linarith)]; exact Real.rpow_pos_of_pos hr _
  refine ⟨hgpos, hcont, ?_, ?_, hin, hout, ?_, ?_⟩
  · intro r hr
    have hμ0 := hmu_pos r hr
    have hp1 := Real.rpow_pos_of_pos hr (1 - σ)
    have hp2 := Real.rpow_pos_of_pos hr (-2 : ℝ)
    by_cases h1 : r ≤ 3 / 4
    · rw [hin r hr h1, hmu1 r hr (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hCg1 hp1.le]
    by_cases h2 : r ≤ 1
    · have h3 := mul_le_mul_of_nonneg_left (hmu_mid r (by linarith) h2) hCg0.le
      have := hhi r (by linarith) h2
      linarith
    · rw [hout r (by linarith), hmu2 r (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hCg1 hp2.le]
  · intro r hr
    have hμ0 := hmu_pos r hr
    have hp1 := Real.rpow_pos_of_pos hr (1 - σ)
    have hp2 := Real.rpow_pos_of_pos hr (-2 : ℝ)
    have hinv : 0 < Cg⁻¹ := inv_pos.2 hCg0
    have hinv1 : Cg⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCg1
    by_cases h1 : r ≤ 3 / 4
    · rw [hin r hr h1, hmu1 r hr (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hinv1 hp1.le]
    by_cases h2 : r ≤ 1
    · have hmg := hlo r (by linarith) h2
      have hμ1 := hmu_le1 r hr
      have hCm : Cg⁻¹ ≤ m := by
        rw [inv_le_comm₀ hCg0 hm]; exact hCgm
      nlinarith [mul_le_mul hCm hμ1 hμ0.le hm.le]
    · rw [hout r (by linarith), hmu2 r (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hinv1 hp2.le]
  · -- annulus
    have hP1 : ∀ a b : ℝ, 1 / 4 ≤ a → a ≤ b → b ≤ 3 / 4 →
        |g a / a - g b / b| ≤ 16 * (b - a) := by
      intro a b ha hab hb
      rw [hq1 a (by linarith) (by linarith), hq1 b (by linarith) hb]
      have h := rpow_diff_le (-σ) (1 / 4) a b (by linarith) (by norm_num) ha hab
      have e1 : (1 / 4 : ℝ) ^ (-σ - 1) ≤ 16 := by
        have : (1 / 4 : ℝ) ^ (-σ - 1) ≤ (1 / 4 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        have h16 : (1 / 4 : ℝ) ^ (-2 : ℝ) = 16 := by
          rw [Real.rpow_neg (by norm_num)]; norm_num
        linarith
      have hpos : 0 ≤ (1 / 4 : ℝ) ^ (-σ - 1) := Real.rpow_nonneg (by norm_num) _
      have hba : 0 ≤ b - a := by linarith
      refine h.trans ?_
      rw [neg_neg]
      nlinarith [mul_nonneg hpos hba, mul_nonneg hs.le hba]
    have hP2 : ∀ a b : ℝ, 3 / 4 ≤ a → a ≤ b → b ≤ 1 →
        |g a / a - g b / b| ≤ (2 * L + 2 * M) * (b - a) := by
      intro a b ha hab hb
      have ha0 : 0 < a := by linarith
      have hb0 : 0 < b := by linarith
      have hba : 0 ≤ b - a := by linarith
      have e : g a / a - g b / b = (g a - g b) / a + g b * (1 / a - 1 / b) := by
        field_simp
        ring
      have hl := hlip a b ha hab hb
      have hga : |(g a - g b) / a| ≤ 4 / 3 * (L * (b - a)) := by
        rw [abs_div, abs_of_pos ha0, div_le_iff₀ ha0]
        have : 0 ≤ L * (b - a) := mul_nonneg hL0 hba
        nlinarith
      have hdiff : |1 / a - 1 / b| ≤ 16 / 9 * (b - a) := by
        have : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
        rw [this, abs_of_nonneg (div_nonneg hba (by positivity)), div_le_iff₀ (by positivity)]
        have hab' : 9 / 16 ≤ a * b := by nlinarith
        nlinarith
      have hgb : 0 ≤ g b ∧ g b ≤ M := ⟨(hgpos b hb0).le, hhi b (by linarith) hb⟩
      have hgd : |g b * (1 / a - 1 / b)| ≤ M * (16 / 9 * (b - a)) := by
        rw [abs_mul, abs_of_nonneg hgb.1]
        exact mul_le_mul hgb.2 hdiff (abs_nonneg _) hM0
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have h1 : 0 ≤ L * (b - a) := mul_nonneg hL0 hba
      have h2 : 0 ≤ M * (b - a) := mul_nonneg hM0 hba
      nlinarith
    have hP3 : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 5 → |g a / a - g b / b| ≤ 16 * (b - a) := by
      intro a b ha hab hb
      rw [hq3 a ha, hq3 b (by linarith)]
      have h := rpow_diff_le (-3) 1 a b (by norm_num) (by norm_num) ha hab
      rw [Real.one_rpow] at h
      refine h.trans ?_
      have : 0 ≤ b - a := by linarith
      nlinarith
    have hK : ∀ a b : ℝ, 1 / 4 ≤ a → a ≤ b → b ≤ 5 →
        |g a / a - g b / b| ≤ (16 + 2 * L + 2 * M) * (b - a) := by
      have hP1' : ∀ a b : ℝ, 1 / 4 ≤ a → a ≤ b → b ≤ 3 / 4 →
          |g a / a - g b / b| ≤ (16 + 2 * L + 2 * M) * (b - a) := by
        intro a b ha hab hb
        refine (hP1 a b ha hab hb).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
        linarith
      have hP2' : ∀ a b : ℝ, 3 / 4 ≤ a → a ≤ b → b ≤ 1 →
          |g a / a - g b / b| ≤ (16 + 2 * L + 2 * M) * (b - a) := by
        intro a b ha hab hb
        refine (hP2 a b ha hab hb).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
        linarith
      have hP3' : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 5 →
          |g a / a - g b / b| ≤ (16 + 2 * L + 2 * M) * (b - a) := by
        intro a b ha hab hb
        refine (hP3 a b ha hab hb).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
        linarith
      have g12 := lip_glue (fun r => g r / r) (1 / 4) (3 / 4) 1 _ hP1' hP2'
      have g123 := lip_glue (fun r => g r / r) (1 / 4) 1 5 _ g12 hP3'
      exact g123
    have hMh : ∀ p : ℝ, 1 / 4 ≤ p → p ≤ 5 → 0 ≤ g p / p ∧ g p / p ≤ 4 + 2 * M := by
      intro p hp1 hp5
      have hp0 : 0 < p := by linarith
      refine ⟨div_nonneg (hgpos p hp0).le hp0.le, ?_⟩
      by_cases h1 : p ≤ 3 / 4
      · rw [hq1 p hp0 h1]
        have h1' : p ^ (-σ) ≤ (1 / 4 : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp1 (by linarith)
        have h2 : (1 / 4 : ℝ) ^ (-σ) ≤ (1 / 4 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        have h3 : (1 / 4 : ℝ) ^ (-1 : ℝ) = 4 := by rw [Real.rpow_neg_one]; norm_num
        linarith
      by_cases h2 : p ≤ 1
      · rw [div_le_iff₀ hp0]
        have := hhi p (by linarith) h2
        nlinarith
      · rw [hq3 p (by linarith)]
        have : p ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        linarith
    intro x y hx1 hx2 hy1 hy2
    have := profField_lip_ann_of g (16 + 2 * L + 2 * M) (4 + 2 * M) hMh
      (fun p q hp _ hq hq5 hpq => hK p q hp hpq hq5) x y hx1 hx2 hy1 hy2
    have hd := norm_nonneg (x - y)
    have : (4 + 2 * M + 5 * (16 + 2 * L + 2 * M)) ≤ Cg := by rw [hCgdef]; nlinarith
    nlinarith
  · intro m' hm' x y hmx hmy hd
    have := profField_lip_far g hout m' hm' x y hmx hmy hd
    have h3 : 0 ≤ m' ^ (-3 : ℝ) * ‖x - y‖ :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (norm_nonneg _)
    have h6 : (6 : ℝ) ≤ Cg := by rw [hCgdef]; nlinarith
    nlinarith

end RepulsiveChaos
