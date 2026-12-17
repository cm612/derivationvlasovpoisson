module

public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S2Law.Bounds
public import CoulombCutoff.Short.S4Average.TwoTime

/-!
# Auxiliary lemmas for `eq:two` and `eq:projection` (rev3 §3.1)

Support for `two_time_integral_long`: the dyadic assembly (`twoTimeL_core`), the path lemmas for
the reference density `g_t = g_0 ∘ φ_{0,t}` (`AvgCtx.map_pathAt_ref`, `path_ball_mass_gen`,
`joint_ball_mass_gen`), the rebased two-time integral (`two_time_ordered`) and parameter lemmas
(`log_sq_le_lScale`, `two_tau_log_sq_le`, `dyadic_count_long`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

theorem pow_split_aux (x : ℝ) (a b : ℕ) (ha : a ≤ 3) (hab : 3 ≤ a + b) :
    x ^ b = x ^ (3 - a) * x ^ (a + b - 3) := by
  rw [← pow_add]; congr 1; omega

/-- One-sided single-radius term: `r ≤ x`, `m ≤ Mb r³`. -/
theorem twoTimeL_aux {r x m Mb : ℝ} (a b : ℕ) (ha : a ≤ 3) (hab : 3 ≤ a + b) (hr : 0 < r)
    (hrx : r ≤ x) (hMb : 0 ≤ Mb) (hm : m ≤ Mb * r ^ 3) :
    (r ^ a)⁻¹ * (x ^ b)⁻¹ * m ≤ Mb / x ^ (a + b - 3) := by
  have hx : 0 < x := hr.trans_le hrx
  have e3 : r ^ 3 = r ^ a * r ^ (3 - a) := by rw [← pow_add]; congr 1; omega
  calc (r ^ a)⁻¹ * (x ^ b)⁻¹ * m ≤ (r ^ a)⁻¹ * (x ^ b)⁻¹ * (Mb * r ^ 3) := by gcongr
    _ = Mb * r ^ (3 - a) / x ^ b := by rw [e3]; field_simp
    _ ≤ Mb * x ^ (3 - a) / x ^ b := by gcongr
    _ = Mb / x ^ (a + b - 3) := by
        rw [pow_split_aux x a b ha hab]; field_simp

/-- Two-radius term for exponents `a, b ∈ {2, 3}`. -/
theorem twoTimeL_pair_le {ε s r r' m Mb Kj : ℝ} (a b : ℕ) (ha : a = 2 ∨ a = 3) (hb : b = 2 ∨ b = 3)
    (hε : 0 < ε) (hs : 0 ≤ s) (hr : ε ≤ r) (hr' : ε ≤ r') (hMb : 0 ≤ Mb) (hKj : 0 ≤ Kj)
    (hm1 : m ≤ Mb * r ^ 3) (hm2 : m ≤ Mb * r' ^ 3)
    (hm3 : 0 < s → m ≤ Kj * r ^ 3 * r' ^ 3 / s ^ 3) :
    (r ^ a)⁻¹ * (r' ^ b)⁻¹ * m ≤ 8 * (Mb + Kj) * ((ε + s) ^ (a + b - 3))⁻¹ := by
  have hr0 : 0 < r := hε.trans_le hr
  have hr'0 : 0 < r' := hε.trans_le hr'
  have hes : 0 < ε + s := by linarith
  have ha3 : a ≤ 3 := by omega
  have hb3 : b ≤ 3 := by omega
  have hab : 3 ≤ a + b := by omega
  have hp3 : a + b - 3 ≤ 3 := by omega
  set p := a + b - 3 with hp
  have h8 : ∀ x : ℝ, 0 < x → ε + s ≤ 2 * x → (ε + s) ^ p ≤ 8 * x ^ p := by
    intro x hx h
    have h4 : (ε + s) ^ p ≤ (2 * x) ^ p := pow_le_pow_left₀ hes.le h p
    rw [mul_pow] at h4
    have h5 : (2 : ℝ) ^ p ≤ 8 := by
      calc (2 : ℝ) ^ p ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hp3
        _ = 8 := by norm_num
    calc (ε + s) ^ p ≤ 2 ^ p * x ^ p := h4
      _ ≤ 8 * x ^ p := by gcongr
  have hMK : 0 ≤ Mb + Kj := by linarith
  have fin : ∀ (w x : ℝ), 0 < x → 0 ≤ w → w ≤ Mb + Kj → ε + s ≤ 2 * x →
      w / x ^ p ≤ 8 * (Mb + Kj) * ((ε + s) ^ p)⁻¹ := by
    intro w x hx hw hwM hx2
    have hxp : 0 < x ^ p := pow_pos hx p
    have hesp : 0 < (ε + s) ^ p := pow_pos hes p
    have := h8 x hx hx2
    rw [← div_eq_mul_inv, div_le_div_iff₀ hxp hesp]
    nlinarith [mul_nonneg hw hxp.le]
  by_cases hcase : r ≤ s ∧ r' ≤ s
  · obtain ⟨h1, h2⟩ := hcase
    have hs0 : 0 < s := hr0.trans_le h1
    have h3 := hm3 hs0
    have e3 : r ^ 3 = r ^ a * r ^ (3 - a) := by rw [← pow_add]; congr 1; omega
    have e3' : r' ^ 3 = r' ^ b * r' ^ (3 - b) := by rw [← pow_add]; congr 1; omega
    have e2 : s ^ 3 = s ^ (3 - a) * s ^ (3 - b) * s ^ p := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc (r ^ a)⁻¹ * (r' ^ b)⁻¹ * m ≤ (r ^ a)⁻¹ * (r' ^ b)⁻¹ * (Kj * r ^ 3 * r' ^ 3 / s ^ 3) := by
          gcongr
      _ = Kj * r ^ (3 - a) * r' ^ (3 - b) / s ^ 3 := by rw [e3, e3']; field_simp
      _ ≤ Kj * s ^ (3 - a) * s ^ (3 - b) / s ^ 3 := by gcongr
      _ = Kj / s ^ p := by rw [e2]; field_simp
      _ ≤ _ := fin Kj s hs0 hKj (by linarith) (by linarith)
  · rw [not_and_or, not_le, not_le] at hcase
    rcases le_total r r' with hrr | hrr
    · have hρ : s < r' := by rcases hcase with h | h <;> linarith
      have := twoTimeL_aux a b ha3 hab hr0 hrr hMb hm1
      exact this.trans (fin Mb r' hr'0 hMb (by linarith) (by linarith))
    · have hρ : s < r := by rcases hcase with h | h <;> linarith
      have := twoTimeL_aux b a hb3 (by omega) hr'0 hrr hMb hm2
      have e : (r ^ a)⁻¹ * (r' ^ b)⁻¹ * m = (r' ^ b)⁻¹ * (r ^ a)⁻¹ * m := by ring
      rw [e]
      have e2 : b + a - 3 = p := by omega
      rw [e2] at this
      exact this.trans (fin Mb r hr0 hMb (by linarith) (by linarith))


/-- **Dyadic assembly** for `eq:two`: from the three ball-mass bounds to the two-time integral
bound `∫ (ε + A)^{-a} (ε + B)^{-b} dμ ≤ C Λ² (ε + s)^{-(a+b-3)}`, `Λ ≥ J + 1`, `2^J ε ≥ 1`. -/
theorem twoTimeL_core {μ : Measure Phase} [IsProbabilityMeasure μ] {A B : Phase → ℝ}
    (hAm : Measurable A) (hBm : Measurable B) (hA0 : ∀ x, 0 ≤ A x) (hB0 : ∀ x, 0 ≤ B x)
    {ε s Mb Kj Λ : ℝ} (J a b : ℕ) (ha : a = 2 ∨ a = 3) (hb : b = 2 ∨ b = 3) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hJ : 1 ≤ 2 ^ J * ε) (hΛ : (J : ℝ) + 1 ≤ Λ)
    (hMb : 0 ≤ Mb) (hKj : 0 ≤ Kj)
    (hball1 : ∀ ρ : ℝ, 0 ≤ ρ → μ.real {x | A x ≤ ρ} ≤ Mb * ρ ^ 3)
    (hball2 : ∀ ρ : ℝ, 0 ≤ ρ → μ.real {x | B x ≤ ρ} ≤ Mb * ρ ^ 3)
    (hjoint : 0 < s → ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' →
      μ.real {x | A x ≤ r ∧ B x ≤ r'} ≤ Kj * r ^ 3 * r' ^ 3 / s ^ 3) :
    ∫ x, ((ε + A x) ^ a)⁻¹ * ((ε + B x) ^ b)⁻¹ ∂μ ≤
      (512 * (Mb + Kj) + 128 * (Mb + 1) + 8) * Λ ^ 2 * ((ε + s) ^ (a + b - 3))⁻¹ := by
  have hΛ1 : 1 ≤ Λ := by
    have : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    linarith
  refine (integral_dyadic_pair_le μ hAm hBm hA0 hB0 hε a b J hJ).trans ?_
  have hr : ∀ j : ℕ, ε ≤ 2 ^ j * ε := fun j =>
    le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
  have hrpos : ∀ j : ℕ, 0 < 2 ^ j * ε := fun j => by positivity
  have hab : 3 ≤ a + b := by omega
  have hp3 : a + b - 3 ≤ 3 := by omega
  set p := a + b - 3 with hp
  set X : ℝ := ((ε + s) ^ p)⁻¹ with hX
  have hX0 : 0 ≤ X := by positivity
  have hX8 : 1 ≤ 8 * X := by
    have h1 : ε + s ≤ 2 := by linarith
    have h2 : (ε + s) ^ p ≤ 8 := by
      calc (ε + s) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by linarith) h1 p
        _ ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hp3
        _ = 8 := by norm_num
    have h3 : 0 < (ε + s) ^ p := by positivity
    rw [hX, ← div_eq_mul_inv, le_div_iff₀ h3]; linarith
  have ha3 : a ≤ 3 := by omega
  have hb3 : b ≤ 3 := by omega
  have h2a : (2 : ℝ) ^ a ≤ 8 := by rcases ha with rfl | rfl <;> norm_num
  have h2b : (2 : ℝ) ^ b ≤ 8 := by rcases hb with rfl | rfl <;> norm_num
  have tE : ∀ j j' : ℕ, (2 ^ a * ((2 ^ j * ε) ^ a)⁻¹) * (2 ^ b * ((2 ^ j' * ε) ^ b)⁻¹) *
      μ.real {x | A x ≤ 2 ^ j * ε ∧ B x ≤ 2 ^ j' * ε} ≤ 512 * (Mb + Kj) * X := by
    intro j j'
    set m := μ.real {x | A x ≤ 2 ^ j * ε ∧ B x ≤ 2 ^ j' * ε}
    have hm0 : 0 ≤ m := measureReal_nonneg
    have hm1 : m ≤ Mb * (2 ^ j * ε) ^ 3 :=
      (measureReal_mono (Set.ofPred_subset_ofPred.2 fun x hx => hx.1)).trans (hball1 _ (hrpos j).le)
    have hm2 : m ≤ Mb * (2 ^ j' * ε) ^ 3 :=
      (measureReal_mono (Set.ofPred_subset_ofPred.2 fun x hx => hx.2)).trans (hball2 _ (hrpos j').le)
    have key := twoTimeL_pair_le a b ha hb hε hs0 (hr j) (hr j') hMb hKj hm1 hm2
      (fun hsp => hjoint hsp _ _ (hrpos j).le (hrpos j').le)
    have e : (2 ^ a * ((2 ^ j * ε) ^ a)⁻¹) * (2 ^ b * ((2 ^ j' * ε) ^ b)⁻¹) * m =
        (2 ^ a * 2 ^ b) * (((2 ^ j * ε) ^ a)⁻¹ * ((2 ^ j' * ε) ^ b)⁻¹ * m) := by ring
    rw [e]
    have h64 : (2 : ℝ) ^ a * 2 ^ b ≤ 64 := by
      have := mul_le_mul h2a h2b (by positivity) (by norm_num)
      linarith
    have h0 : 0 ≤ ((2 ^ j * ε) ^ a)⁻¹ * ((2 ^ j' * ε) ^ b)⁻¹ * m := by
      have := hrpos j; have := hrpos j'; positivity
    calc (2 ^ a * 2 ^ b : ℝ) * (((2 ^ j * ε) ^ a)⁻¹ * ((2 ^ j' * ε) ^ b)⁻¹ * m) ≤
        64 * (8 * (Mb + Kj) * X) := mul_le_mul h64 key h0 (by norm_num)
      _ = 512 * (Mb + Kj) * X := by ring
  have tF : ∀ j : ℕ, 2 ^ a * ((2 ^ j * ε) ^ a)⁻¹ * μ.real {x | A x ≤ 2 ^ j * ε} ≤
      64 * (Mb + 1) * X := by
    intro j
    have key := twoTime_single_le a ha3 (hrpos j) hMb measureReal_nonneg
      (hball1 _ (hrpos j).le) measureReal_le_one
    have hk0 : 0 ≤ ((2 ^ j * ε) ^ a)⁻¹ * μ.real {x | A x ≤ 2 ^ j * ε} := by
      have := hrpos j; positivity
    calc 2 ^ a * ((2 ^ j * ε) ^ a)⁻¹ * μ.real {x | A x ≤ 2 ^ j * ε} =
        2 ^ a * (((2 ^ j * ε) ^ a)⁻¹ * μ.real {x | A x ≤ 2 ^ j * ε}) := by ring
      _ ≤ 8 * ((Mb + 1) * (8 * X)) :=
          mul_le_mul h2a (key.trans (le_mul_of_one_le_right (by linarith) hX8)) hk0 (by norm_num)
      _ = 64 * (Mb + 1) * X := by ring
  have tG : ∀ j : ℕ, 2 ^ b * ((2 ^ j * ε) ^ b)⁻¹ * μ.real {x | B x ≤ 2 ^ j * ε} ≤
      64 * (Mb + 1) * X := by
    intro j
    have key := twoTime_single_le b hb3 (hrpos j) hMb measureReal_nonneg
      (hball2 _ (hrpos j).le) measureReal_le_one
    have hk0 : 0 ≤ ((2 ^ j * ε) ^ b)⁻¹ * μ.real {x | B x ≤ 2 ^ j * ε} := by
      have := hrpos j; positivity
    calc 2 ^ b * ((2 ^ j * ε) ^ b)⁻¹ * μ.real {x | B x ≤ 2 ^ j * ε} =
        2 ^ b * (((2 ^ j * ε) ^ b)⁻¹ * μ.real {x | B x ≤ 2 ^ j * ε}) := by ring
      _ ≤ 8 * ((Mb + 1) * (8 * X)) :=
          mul_le_mul h2b (key.trans (le_mul_of_one_le_right (by linarith) hX8)) hk0 (by norm_num)
      _ = 64 * (Mb + 1) * X := by ring
  set R := Finset.range (J + 1) with hR
  have hcard : (R.card : ℝ) = J + 1 := by rw [hR, Finset.card_range]; push_cast; ring
  have s1 := Finset.sum_le_sum fun j (_ : j ∈ R) =>
    Finset.sum_le_sum fun j' (_ : j' ∈ R) => tE j j'
  have s2 := Finset.sum_le_sum fun j (_ : j ∈ R) => tF j
  have s3 := Finset.sum_le_sum fun j (_ : j ∈ R) => tG j
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at s1 s2 s3
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hMK : 0 ≤ Mb + Kj := by linarith
  have hM1 : 0 ≤ Mb + 1 := by linarith
  have hJ1 : (0 : ℝ) ≤ (J : ℝ) + 1 := by linarith
  have b1 : ((J : ℝ) + 1) * (((J : ℝ) + 1) * (512 * (Mb + Kj) * X)) ≤
      512 * (Mb + Kj) * Λ ^ 2 * X := by
    have : ((J : ℝ) + 1) * ((J : ℝ) + 1) ≤ Λ ^ 2 := by nlinarith
    calc ((J : ℝ) + 1) * (((J : ℝ) + 1) * (512 * (Mb + Kj) * X)) =
        (((J : ℝ) + 1) * ((J : ℝ) + 1)) * (512 * (Mb + Kj) * X) := by ring
      _ ≤ Λ ^ 2 * (512 * (Mb + Kj) * X) := by gcongr
      _ = _ := by ring
  have b2 : ((J : ℝ) + 1) * (64 * (Mb + 1) * X) + ((J : ℝ) + 1) * (64 * (Mb + 1) * X) ≤
      128 * (Mb + 1) * Λ ^ 2 * X := by
    have : (J : ℝ) + 1 ≤ Λ ^ 2 := by nlinarith
    calc ((J : ℝ) + 1) * (64 * (Mb + 1) * X) + ((J : ℝ) + 1) * (64 * (Mb + 1) * X) =
        ((J : ℝ) + 1) * (128 * (Mb + 1) * X) := by ring
      _ ≤ Λ ^ 2 * (128 * (Mb + 1) * X) := by gcongr
      _ = _ := by ring
  have b3 : (1 : ℝ) ≤ 8 * Λ ^ 2 * X := by nlinarith
  nlinarith


/-- Hypotheses on a context for the Long §3 path lemmas: sign, classical solution, its
characteristics, and a uniform Lipschitz bound `L` on the field on `[-1, T+1]`. -/
structure ShiftHyp (c : AvgCtx) (T L : ℝ) : Prop where
  /-- `ω = ±1`. -/
  hω : c.ω = 1 ∨ c.ω = -1
  /-- `f` is a classical solution. -/
  sol : IsClassicalVPSolution c.ω c.f
  /-- `φ` are its characteristics. -/
  char : IsVlasovCharacteristic c.ω c.f c.φ
  /-- `L ≥ 0`. -/
  L_nonneg : 0 ≤ L
  /-- Lipschitz bound of the field on `[-1, T+1]`. -/
  lip : ∀ σ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x y : Pos,
    ‖selfField c.ω c.f σ x - selfField c.ω c.f σ y‖ ≤ L * ‖x - y‖

/-- Derivatives of the path components. -/
theorem AvgCtx.pathAt_hasDerivAt_char {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    (t : ℝ) (w : Phase) (s : ℝ) :
    HasDerivAt (fun s => (c.pathAt t s w).1) (c.pathAt t s w).2 s ∧
      HasDerivAt (fun s => (c.pathAt t s w).2)
        (selfField c.ω c.f (t + s) (c.pathAt t s w).1) s := by
  have h0 : HasDerivAt (fun s => c.pathAt t s w)
      ((c.pathAt t s w).2, selfField c.ω c.f (t + s) (c.pathAt t s w).1) s := by
    have := HasDerivAt.comp_const_add t s (hchar.deriv t w (t + s))
    simpa [AvgCtx.pathAt] using this
  have h1 : HasDerivAt (Prod.fst ∘ fun s => c.pathAt t s w) (c.pathAt t s w).2 s :=
    HasFDerivAt.comp_hasDerivAt s (hasFDerivAt_fst (𝕜 := ℝ)) h0
  have h2 : HasDerivAt (Prod.snd ∘ fun s => c.pathAt t s w)
      (selfField c.ω c.f (t + s) (c.pathAt t s w).1) s :=
    HasFDerivAt.comp_hasDerivAt s (hasFDerivAt_snd (𝕜 := ℝ)) h0
  exact ⟨h1, h2⟩

/-- `R_0 = x - x'`. -/
theorem AvgCtx.relPos_zero_char {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ) (t : ℝ)
    (z z' : Phase) : c.relPos t 0 z z' = z.1 - z'.1 := by
  simp [AvgCtx.relPos, AvgCtx.pathAt, hchar.self]

/-- **Lower Lipschitz bound in the velocity**, for a field `L`-Lipschitz at times `t + σ`,
`σ ∈ [0, s]`: `s |v₁ - v₂| ≤ 2 |x_s(x, v₁) - x_s(x, v₂)|` when `L s² ≤ 1/4`. -/
theorem AvgCtx.pathAt_antiLip_gen {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t L s : ℝ} (hL : 0 ≤ L) (hs0 : 0 ≤ s)
    (hLip : ∀ σ ∈ Set.Icc (0 : ℝ) s, ∀ x y : Pos,
      ‖selfField c.ω c.f (t + σ) x - selfField c.ω c.f (t + σ) y‖ ≤ L * ‖x - y‖)
    (hLs : L * s ^ 2 ≤ 1 / 4) (x v₁ v₂ : Pos) :
    s * ‖v₁ - v₂‖ ≤ 2 * ‖(c.pathAt t s (x, v₁)).1 - (c.pathAt t s (x, v₂)).1‖ := by
  set z₁ : Phase := (x, v₁)
  set z₂ : Phase := (x, v₂)
  have hRd : ∀ σ, HasDerivAt (fun σ => c.relPos t σ z₁ z₂) (c.relVel t σ z₁ z₂) σ := fun σ =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t z₁ σ).1.sub
      (AvgCtx.pathAt_hasDerivAt_char hchar t z₂ σ).1
  have hWd : ∀ σ, HasDerivAt (fun σ => c.relVel t σ z₁ z₂)
      (selfField c.ω c.f (t + σ) (c.pathAt t σ z₁).1 -
        selfField c.ω c.f (t + σ) (c.pathAt t σ z₂).1) σ := fun σ =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t z₁ σ).2.sub
      (AvgCtx.pathAt_hasDerivAt_char hchar t z₂ σ).2
  have hD : ∀ σ ∈ Set.Icc (0 : ℝ) s,
      ‖selfField c.ω c.f (t + σ) (c.pathAt t σ z₁).1 -
        selfField c.ω c.f (t + σ) (c.pathAt t σ z₂).1‖ ≤ L * ‖c.relPos t σ z₁ z₂‖ :=
    fun σ hσ => hLip σ hσ _ _
  obtain ⟨m, hm1, hm2, -, hm4⟩ := visit_core _ _ _ L s hL hs0 hLs hRd hWd hD
  have hR0 : c.relPos t 0 z₁ z₂ = 0 := by
    rw [AvgCtx.relPos_zero_char hchar]; simp [z₁, z₂]
  have hW0 : c.relVel t 0 z₁ z₂ = v₁ - v₂ := by
    simp [AvgCtx.relVel, AvgCtx.pathAt, hchar.self, z₁, z₂]
  rw [hR0, hW0, norm_zero, zero_add] at hm2
  have h4 := hm4 s ⟨hs0, le_rfl⟩
  rw [hR0, hW0, sub_zero] at h4
  set u := ‖v₁ - v₂‖ with hu
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm1 0 ⟨le_rfl, hs0⟩)
  have h5 : L * s ^ 2 * m ≤ s * u / 2 := by
    have hu0 : 0 ≤ s * u := by positivity
    calc L * s ^ 2 * m ≤ L * s ^ 2 * (2 * (s * u)) := by gcongr
      _ = 2 * (L * s ^ 2) * (s * u) := by ring
      _ ≤ 2 * (1 / 4) * (s * u) := by gcongr
      _ = s * u / 2 := by ring
  have h6 : ‖s • (v₁ - v₂)‖ ≤ ‖c.relPos t s z₁ z₂‖ + ‖c.relPos t s z₁ z₂ - s • (v₁ - v₂)‖ := by
    calc ‖s • (v₁ - v₂)‖ = ‖c.relPos t s z₁ z₂ - (c.relPos t s z₁ z₂ - s • (v₁ - v₂))‖ := by
          congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg hs0] at h6
  have : c.relPos t s z₁ z₂ = (c.pathAt t s (x, v₁)).1 - (c.pathAt t s (x, v₂)).1 := rfl
  rw [← this]
  linarith


/-- Continuity of the path in the initial point. -/
theorem AvgCtx.continuous_pathAt_char {T L : ℝ} {c : AvgCtx} (h : ShiftHyp c T L) (t s : ℝ) :
    Continuous (c.pathAt t s) := by
  have := IsVlasovCharacteristic.continuous h.hω h.sol h.char
  exact this.comp (by fun_prop : Continuous fun z : Phase => (t + s, t, z))

/-- **Joint visits** (generic density): `μ_t{|R_0| ≤ r, |R_s| ≤ r'} ≤ K V r³ r'³/s³` for a
density `g_t ≤ K` and `L s² ≤ 1/4`. -/
theorem joint_ball_mass_gen :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (c : AvgCtx) (T L : ℝ), ShiftHyp c T L → ∀ (g : ℝ → Phase → ℝ) (K : ℝ),
      0 ≤ K → ∀ t s : ℝ, -1 ≤ t → t + s ≤ T + 1 → 0 < s → L * s ^ 2 ≤ 1 / 4 →
      (∀ z, g t z ≤ K) → ∀ (z : Phase) (r r' : ℝ), 0 ≤ r → 0 ≤ r' →
        vlasovMeasure g t {z' | ‖c.relPos t 0 z z'‖ ≤ r ∧ ‖c.relPos t s z z'‖ ≤ r'} ≤
          ENNReal.ofReal (K * V * r ^ 3 * r' ^ 3 / s ^ 3) := by
  set V₁ : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hV₁
  have hV₁0 : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have hV₁e : volume (Metric.ball (0 : Pos) 1) = ENNReal.ofReal V₁ := by
    rw [hV₁, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  refine ⟨64 * V₁ ^ 2, by positivity, ?_⟩
  intro c T L h g K hK t s ht hts hs0 hLs hg z r r' hr hr'
  have hpc : Continuous (c.pathAt t s) := AvgCtx.continuous_pathAt_char h t s
  set E : Set Phase := {z' | ‖c.relPos t 0 z z'‖ ≤ r ∧ ‖c.relPos t s z z'‖ ≤ r'} with hE
  have hE' : E = {z' : Phase | ‖z.1 - z'.1‖ ≤ r ∧
      ‖(c.pathAt t s z).1 - (c.pathAt t s z').1‖ ≤ r'} := by
    ext z'; simp only [hE, AvgCtx.relPos_zero_char h.char, Set.mem_ofPred_eq]; rfl
  have hEm : MeasurableSet E := by
    rw [hE', Set.ofPred_and]
    refine IsClosed.measurableSet (IsClosed.inter ?_ ?_)
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le ((continuous_const.sub (continuous_fst.comp hpc)).norm) continuous_const
  have hfle : ∀ z' : Phase, ENNReal.ofReal (g t z') ≤ ENNReal.ofReal K := fun z' =>
    ENNReal.ofReal_le_ofReal (hg z')
  have hstep1 : vlasovMeasure g t E ≤ ENNReal.ofReal K * volume E := by
    unfold vlasovMeasure
    rw [withDensity_apply _ hEm, ← setLIntegral_const]
    exact lintegral_mono fun z' => hfle z'
  set ρ : ℝ := 4 * r' / s with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hslice : ∀ x' : Pos, volume (Prod.mk x' ⁻¹' E) ≤
      (Metric.closedBall z.1 r).indicator (fun _ => volume (Metric.closedBall (0 : Pos) ρ)) x' := by
    intro x'
    by_cases hx : x' ∈ Metric.closedBall z.1 r
    · rw [Set.indicator_of_mem hx]
      by_cases hne : (Prod.mk x' ⁻¹' E).Nonempty
      · obtain ⟨v₀, hv₀⟩ := hne
        have hsub : Prod.mk x' ⁻¹' E ⊆ Metric.closedBall v₀ ρ := by
          intro v hv
          rw [hE'] at hv hv₀
          simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hv hv₀
          rw [Metric.mem_closedBall, dist_eq_norm]
          have h1 := AvgCtx.pathAt_antiLip_gen h.char h.L_nonneg hs0.le
            (fun σ hσ x y => h.lip (t + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ x y) hLs x' v v₀
          have h2 : ‖(c.pathAt t s (x', v)).1 - (c.pathAt t s (x', v₀)).1‖ ≤ 2 * r' := by
            calc ‖(c.pathAt t s (x', v)).1 - (c.pathAt t s (x', v₀)).1‖ =
                ‖((c.pathAt t s z).1 - (c.pathAt t s (x', v₀)).1) -
                  ((c.pathAt t s z).1 - (c.pathAt t s (x', v)).1)‖ := by congr 1; abel
              _ ≤ _ := norm_sub_le _ _
              _ ≤ r' + r' := add_le_add hv₀.2 hv.2
              _ = 2 * r' := by ring
          rw [hρ, le_div_iff₀ hs0]
          nlinarith
        refine (measure_mono hsub).trans (le_of_eq ?_)
        rw [Measure.addHaar_closedBall _ _ hρ0, Measure.addHaar_closedBall _ _ hρ0]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, measure_empty]; exact zero_le
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x' ⁻¹' E = ∅ := by
        ext v
        rw [hE']
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h; exfalso; apply hx
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h
      rw [this, measure_empty]
  have hstep2 : volume E ≤ volume (Metric.closedBall (0 : Pos) ρ) *
      volume (Metric.closedBall z.1 r) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hEm]
    calc ∫⁻ x', volume (Prod.mk x' ⁻¹' E) ≤ ∫⁻ x', (Metric.closedBall z.1 r).indicator
          (fun _ => volume (Metric.closedBall (0 : Pos) ρ)) x' := lintegral_mono hslice
      _ = _ := lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _
  have hstep3 : ENNReal.ofReal K * volume E ≤ ENNReal.ofReal K *
      (volume (Metric.closedBall (0 : Pos) ρ) * volume (Metric.closedBall z.1 r)) := by gcongr
  refine hstep1.trans (hstep3.trans (le_of_eq ?_))
  rw [Measure.addHaar_closedBall _ _ hρ0, Measure.addHaar_closedBall _ _ hr, hV₁e,
    finrank_euclideanSpace_fin, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hρ]
  field_simp
  ring


/-- **Transport of the reference density**: `φ_{t+s,t}` pushes `μ_t = g_t dz` to `μ_{t+s}` when
`g_τ = g_0 ∘ φ_{0,τ}` (Liouville with the field Lipschitz on `[-1, T+1]`). -/
theorem AvgCtx.map_pathAt_ref {c : AvgCtx} {T L : ℝ} (h : ShiftHyp c T L) (g : ℝ → Phase → ℝ)
    (g0 : Phase → ℝ) (hg : ∀ τ z, g τ z = g0 (c.φ 0 τ z)) {t s : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1)) (hts : t + s ∈ Set.Icc (-1 : ℝ) (T + 1)) :
    (vlasovMeasure g t).map (c.pathAt t s) = vlasovMeasure g (t + s) := by
  have hLip : ∀ σ ∈ Set.Icc (-1 : ℝ) (T + 1),
      LipschitzWith (Real.toNNReal L) (selfField c.ω c.f σ) := by
    intro σ hσ
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ h.L_nonneg]
    exact h.lip σ hσ x y
  have hω := h.hω
  have hcont : ∀ a b, Continuous (c.φ a b) := fun a b =>
    (IsVlasovCharacteristic.continuous hω h.sol h.char).comp
      (by fun_prop : Continuous fun z : Phase => (a, b, z))
  have hinv : ∀ a b z, c.φ b a (c.φ a b z) = z := fun a b z => by
    rw [IsVlasovCharacteristic.comp hω h.sol h.char b a b z, h.char.self]
  let e : Phase ≃ₜ Phase :=
    { toFun := c.φ (t + s) t, invFun := c.φ t (t + s), left_inv := hinv (t + s) t,
      right_inv := hinv t (t + s),
      continuous_toFun := hcont (t + s) t, continuous_invFun := hcont t (t + s) }
  unfold vlasovMeasure AvgCtx.pathAt
  rw [map_withDensity_of_measurePreserving
    (measurePreserving_characteristic_of_lipschitzOn hω h.sol hLip h.char hts ht)
    e.measurableEmbedding (hinv (t + s) t)]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [hg t, hg (t + s), IsVlasovCharacteristic.comp hω h.sol h.char 0 t (t + s) z]

/-- `μ_t = g_t dz` is a probability measure for a nonnegative `g_t` of integral one. -/
theorem vlasovMeasure_isProbability_of {g : ℝ → Phase → ℝ} {t : ℝ} (h0 : ∀ z, 0 ≤ g t z)
    (h1 : ∫ z, g t z = 1) : IsProbabilityMeasure (vlasovMeasure g t) := by
  have hint : Integrable (g t) := by
    by_contra hni
    rw [integral_undef hni] at h1
    exact zero_ne_one h1
  refine ⟨?_⟩
  unfold vlasovMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ h0), h1, ENNReal.ofReal_one]


/-- `μ(B × ℝ³) ≤ vol(B) · ∫ K ⟨v⟩^{-n}` for a density bounded by `K ⟨v⟩^{-n}`. -/
theorem vlasovMeasure_fst_le {g : ℝ → Phase → ℝ} {τ n K : ℝ} (hn : 3 < n)
    (hg : ∀ z, g τ z ≤ K * angleBr z.2 ^ (-n)) (B : Set Pos) (hB : MeasurableSet B) :
    vlasovMeasure g τ {w | w.1 ∈ B} ≤
      volume B * ∫⁻ v : Pos, ENNReal.ofReal (K * angleBr v ^ (-n)) := by
  have hBm : MeasurableSet {w : Phase | w.1 ∈ B} := hB.preimage measurable_fst
  unfold vlasovMeasure
  rw [withDensity_apply _ hBm]
  have hset : {w : Phase | w.1 ∈ B} = B ×ˢ (Set.univ : Set Pos) := by
    ext w; simp
  calc ∫⁻ w in {w : Phase | w.1 ∈ B}, ENNReal.ofReal (g τ w) ∂volume ≤
      ∫⁻ w in {w : Phase | w.1 ∈ B}, ENNReal.ofReal (K * angleBr w.2 ^ (-n)) ∂volume :=
        lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hg w)
    _ = volume B * ∫⁻ v : Pos, ENNReal.ofReal (K * angleBr v ^ (-n)) := by
        rw [hset, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        have hmeas : Measurable fun v : Pos => ENNReal.ofReal (K * angleBr v ^ (-n)) := by
          have : Measurable angleBr := angleBr_continuous.measurable
          fun_prop
        rw [lintegral_prod (fun w : Pos × Pos => ENNReal.ofReal (K * angleBr w.2 ^ (-n)))
          (hmeas.comp measurable_snd).aemeasurable]
        simp only []
        rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- **Mass of the `x`-ball pulled back by the path**, `μ_t{w : |x_s(w) - a| ≤ ρ} ≤ K M ρ³`, for the
reference density with `g_τ ≤ K ⟨v⟩^{-n}` on `[-1, T+1]`. -/
theorem path_ball_mass_gen {n : ℝ} (hn : 3 < n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (c : AvgCtx) (T L : ℝ), ShiftHyp c T L → ∀ (g : ℝ → Phase → ℝ)
      (g0 : Phase → ℝ), (∀ τ z, g τ z = g0 (c.φ 0 τ z)) → ∀ K : ℝ, 0 ≤ K →
      (∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, g τ z ≤ K * angleBr z.2 ^ (-n)) →
      ∀ t s : ℝ, t ∈ Set.Icc (-1 : ℝ) (T + 1) → t + s ∈ Set.Icc (-1 : ℝ) (T + 1) →
      ∀ (a : Pos) (ρ : ℝ), 0 ≤ ρ →
        vlasovMeasure g t {w | ‖(c.pathAt t s w).1 - a‖ ≤ ρ} ≤ ENNReal.ofReal (K * M * ρ ^ 3) := by
  set I : ℝ := ∫ v : Pos, angleBr v ^ (-n) with hI
  have hInt := vpLong_integrable_angleBr_rpow_neg hn
  have hI0 : 0 ≤ I := integral_nonneg fun v => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  set V₁ : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hV₁
  have hV₁0 : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have hV₁e : volume (Metric.ball (0 : Pos) 1) = ENNReal.ofReal V₁ := by
    rw [hV₁, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  refine ⟨I * V₁, by positivity, ?_⟩
  intro c T L h g g0 hg K hK hgw t s ht hts a ρ hρ
  have hpc : Continuous (c.pathAt t s) := AvgCtx.continuous_pathAt_char h t s
  have hBm : MeasurableSet {w : Phase | w.1 ∈ Metric.closedBall a ρ} :=
    Metric.isClosed_closedBall.measurableSet.preimage measurable_fst
  have hset : {w : Phase | ‖(c.pathAt t s w).1 - a‖ ≤ ρ} =
      c.pathAt t s ⁻¹' {w : Phase | w.1 ∈ Metric.closedBall a ρ} := by
    ext w; simp [dist_eq_norm]
  rw [hset, ← Measure.map_apply hpc.measurable hBm, AvgCtx.map_pathAt_ref h g g0 hg ht hts]
  refine (vlasovMeasure_fst_le hn (fun z => hgw _ hts z) _
    Metric.isClosed_closedBall.measurableSet).trans (le_of_eq ?_)
  rw [Measure.addHaar_closedBall _ _ hρ, finrank_euclideanSpace_fin, hV₁e]
  have hl : ∫⁻ v : Pos, ENNReal.ofReal (K * angleBr v ^ (-n)) = ENNReal.ofReal (K * I) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt.const_mul K)
      (ae_of_all _ fun v => mul_nonneg hK (Real.rpow_nonneg (Real.sqrt_nonneg _) _)),
      integral_const_mul]
  rw [hl, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring


/-- `γ = gammaExp β κ > 0` for `β ≥ 1/2`, `κ > 0`. -/
theorem gammaExp_pos {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 < κ) : 0 < gammaExp β κ := by
  unfold gammaExp aZero aStar yExp
  have h1 : (42 + 4 * (42 * β - 21)) / 11 ≤ max ((42 + 4 * (42 * β - 21)) / 11)
      ((29 * (42 * β - 21) - 21) / 10) := le_max_left _ _
  linarith

/-- `(log N)² ≤ C_σ L^σ`, `L = N^{1/42}`. -/
theorem log_sq_le_lScale {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → Real.log N ^ 2 ≤ C * lScale N ^ σ := by
  set η : ℝ := σ / 84 with hη
  have hη0 : 0 < η := by positivity
  refine ⟨(η ^ 2)⁻¹, by positivity, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 := Real.log_le_rpow_div hN0 hη0
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h2 : Real.log N ^ 2 ≤ ((N : ℝ) ^ η / η) ^ 2 := pow_le_pow_left₀ hl0 h1 2
  have h3 : ((N : ℝ) ^ η / η) ^ 2 = (η ^ 2)⁻¹ * (N : ℝ) ^ (σ / 42) := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN0]
    have : η * ((2 : ℕ) : ℝ) = σ / 42 := by rw [hη]; push_cast; ring
    rw [this]; ring
  have h4 : lScale N ^ σ = (N : ℝ) ^ (σ / 42) := by
    unfold lScale; rw [← Real.rpow_mul hN0]; congr 1; ring
  rw [h4]; exact h2.trans h3.le

/-- `2 τ log² N → 0`: for `δ > 0` and `γ = gammaExp β κ > 0`, eventually `2 τ log²N ≤ δ`. -/
theorem two_tau_log_sq_le {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 < κ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 * tauLong β κ N * Real.log N ^ 2 ≤ δ := by
  have hγ := gammaExp_pos hβ hκ
  set γ := gammaExp β κ with hγd
  set η : ℝ := γ / 168 with hη
  have hη0 : 0 < η := by positivity
  have hlim : Filter.Tendsto (fun x : ℝ => x ^ (-(γ / 84))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  have hev := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < δ * η ^ 2 / 2 by positivity)))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max X 1)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNX : max X 1 ≤ (N : ℝ) := hN₀.trans (by exact_mod_cast hN)
  have hN1 : (1 : ℝ) ≤ N := (le_max_right _ _).trans hNX
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hsmall := hX (N : ℝ) ((le_max_left _ _).trans hNX)
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h1 := Real.log_le_rpow_div hN0 hη0
  have h2 : Real.log N ^ 2 ≤ ((N : ℝ) ^ η / η) ^ 2 := pow_le_pow_left₀ hl0 h1 2
  have h3 : ((N : ℝ) ^ η / η) ^ 2 = (η ^ 2)⁻¹ * (N : ℝ) ^ (γ / 84) := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN0]
    have : η * ((2 : ℕ) : ℝ) = γ / 84 := by rw [hη]; push_cast; ring
    rw [this]; ring
  have hτ : tauLong β κ N = (N : ℝ) ^ (-(γ / 42)) := by
    unfold tauLong lScale; rw [← Real.rpow_mul hN0]; congr 1; ring
  have hprod : (N : ℝ) ^ (-(γ / 42)) * (N : ℝ) ^ (γ / 84) = (N : ℝ) ^ (-(γ / 84)) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have hNp : 0 ≤ (N : ℝ) ^ (-(γ / 42)) := Real.rpow_nonneg hN0 _
  calc 2 * tauLong β κ N * Real.log N ^ 2 ≤
      2 * (N : ℝ) ^ (-(γ / 42)) * ((η ^ 2)⁻¹ * (N : ℝ) ^ (γ / 84)) := by
        rw [hτ]; gcongr; exact h2.trans h3.le
    _ = 2 * (η ^ 2)⁻¹ * (N : ℝ) ^ (-(γ / 84)) := by rw [← hprod]; ring
    _ ≤ 2 * (η ^ 2)⁻¹ * (δ * η ^ 2 / 2) := by gcongr
    _ = δ := by field_simp

/-- Dyadic radii for `ε = N^{-β}`, `β ≤ 1`: some `J` with `2^J ε ≥ 1`, `J + 1 ≤ 4 log N`. -/
theorem dyadic_count_long {β : ℝ} (hβ : β ≤ 1) (hβ0 : 0 ≤ β) {N : ℕ} (hN : 3 ≤ N) :
    ∃ J : ℕ, 1 ≤ 2 ^ J * cutoffScale β N ∧ (J : ℝ) + 1 ≤ 4 * Real.log N := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog1 : 1 ≤ Real.log N := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) hN3)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hL0 : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) (by exact_mod_cast hN1)
  refine ⟨⌈Real.logb 2 N⌉₊, ?_, ?_⟩
  · have h1 : (N : ℝ) ≤ 2 ^ ⌈Real.logb 2 N⌉₊ := by
      have := Nat.le_ceil (Real.logb 2 N)
      calc (N : ℝ) = 2 ^ Real.logb 2 N := (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
        _ ≤ 2 ^ (⌈Real.logb 2 N⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) this
        _ = _ := Real.rpow_natCast _ _
    have h2 : 1 ≤ (N : ℝ) * cutoffScale β N := by
      have h3 : (N : ℝ) ^ (-1 : ℝ) ≤ cutoffScale β N := by
        unfold cutoffScale
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
      rw [Real.rpow_neg_one] at h3
      calc (1 : ℝ) = N * (N : ℝ)⁻¹ := (mul_inv_cancel₀ hNpos.ne').symm
        _ ≤ N * cutoffScale β N := mul_le_mul_of_nonneg_left h3 hNpos.le
    have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNpos _
    have : (N : ℝ) * cutoffScale β N ≤ 2 ^ ⌈Real.logb 2 N⌉₊ * cutoffScale β N :=
      mul_le_mul_of_nonneg_right h1 hε.le
    linarith
  · have h1 := Nat.ceil_lt_add_one hL0
    have h2 : Real.logb 2 N ≤ 2 * Real.log N := by
      rw [Real.logb, div_le_iff₀ hlog2pos]; nlinarith
    linarith


/-- Group law for the path: `z_{s'}(w) = (z_s(w))_{s' - s}` from base time `t + s`. -/
theorem AvgCtx.pathAt_rebase {T L : ℝ} {c : AvgCtx} (h : ShiftHyp c T L) (t s s' : ℝ) (w : Phase) :
    c.pathAt t s' w = c.pathAt (t + s) (s' - s) (c.pathAt t s w) := by
  unfold AvgCtx.pathAt
  rw [IsVlasovCharacteristic.comp h.hω h.sol h.char, show t + s + (s' - s) = t + s' by ring]

/-- `pathAt t 0 = id`. -/
theorem AvgCtx.pathAt_zero {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ) (t : ℝ)
    (w : Phase) : c.pathAt t 0 w = w := by
  simp [AvgCtx.pathAt, hchar.self]

/-- **The two-time integral for `s ≤ s'`** (rev3 `eq:two`, rebased at time `t + s`). -/
theorem two_time_ordered {n : ℝ} (hn : 3 < n) :
    ∃ M V : ℝ, 0 ≤ M ∧ 0 ≤ V ∧ ∀ (c : AvgCtx) (T L : ℝ), ShiftHyp c T L →
      ∀ (g : ℝ → Phase → ℝ) (g0 : Phase → ℝ), (∀ τ z, g τ z = g0 (c.φ 0 τ z)) →
      ∀ K : ℝ, 0 ≤ K → (∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, g τ z ≤ K * angleBr z.2 ^ (-n)) →
      (∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), IsProbabilityMeasure (vlasovMeasure g τ)) →
      ∀ t s s' : ℝ, t ∈ Set.Icc (-1 : ℝ) (T + 1) → -1 ≤ t + s → s ≤ s' → t + s' ≤ T + 1 →
      s' - s ≤ 1 → L * (s' - s) ^ 2 ≤ 1 / 4 →
      ∀ (ε : ℝ) (J : ℕ) (Λ : ℝ) (a b : ℕ), (a = 2 ∨ a = 3) → (b = 2 ∨ b = 3) → 0 < ε → ε ≤ 1 →
      1 ≤ 2 ^ J * ε → (J : ℝ) + 1 ≤ Λ → ∀ z : Phase,
        ∫ z', ((ε + ‖c.relPos t s z z'‖) ^ a)⁻¹ * ((ε + ‖c.relPos t s' z z'‖) ^ b)⁻¹
            ∂(vlasovMeasure g t) ≤
          (512 * (K * M + K * V) + 128 * (K * M + 1) + 8) * Λ ^ 2 *
            ((ε + (s' - s)) ^ (a + b - 3))⁻¹ := by
  obtain ⟨M, hM0, hBall⟩ := path_ball_mass_gen hn
  obtain ⟨V, hV0, hJoint⟩ := joint_ball_mass_gen
  refine ⟨M, V, hM0, hV0, ?_⟩
  intro c T L h g g0 hg K hK hgw hprob t s s' ht hts hss' hts' hd1 hLd ε J Λ a b ha hb hε hε1 hJ hΛ z
  have hT1 : t + s ≤ T + 1 := by linarith
  have ht1 : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨hts, hT1⟩
  have ht1' : t + s' ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith, hts'⟩
  set d := s' - s with hdd
  have hd0 : 0 ≤ d := by linarith
  have htd : t + s + d = t + s' := by rw [hdd]; ring
  set z₁ := c.pathAt t s z with hz₁
  have := hprob _ ht1
  have hpc : ∀ τ σ, Continuous (c.pathAt τ σ) := fun τ σ => AvgCtx.continuous_pathAt_char h τ σ
  -- rewrite the integrand as a function of `w = z_s(z')`
  set F : Phase → ℝ := fun w => ((ε + ‖z₁.1 - w.1‖) ^ a)⁻¹ *
      ((ε + ‖(c.pathAt (t + s) d z₁).1 - (c.pathAt (t + s) d w).1‖) ^ b)⁻¹ with hF
  have hint : ∀ z' : Phase, ((ε + ‖c.relPos t s z z'‖) ^ a)⁻¹ *
      ((ε + ‖c.relPos t s' z z'‖) ^ b)⁻¹ = F (c.pathAt t s z') := by
    intro z'
    simp only [hF, AvgCtx.relPos]
    rw [AvgCtx.pathAt_rebase h t s s' z, AvgCtx.pathAt_rebase h t s s' z']
  simp only [hint]
  set A : Phase → ℝ := fun w => ‖z₁.1 - w.1‖ with hA
  set B : Phase → ℝ := fun w => ‖(c.pathAt (t + s) d z₁).1 - (c.pathAt (t + s) d w).1‖ with hB
  have hAc : Continuous A := by simp only [hA]; fun_prop
  have hBc : Continuous B := by
    simp only [hB]
    exact (continuous_const.sub (continuous_fst.comp (hpc _ _))).norm
  have hFm : Measurable F := by
    simp only [hF]
    have := hAc.measurable; have := hBc.measurable
    fun_prop
  rw [← integral_map (hpc t s).aemeasurable hFm.aestronglyMeasurable,
    AvgCtx.map_pathAt_ref h g g0 hg ht ht1]
  have hK1 : ∀ z, g (t + s) z ≤ K := fun z => by
    refine (hgw _ ht1 z).trans ?_
    have h1 : angleBr z.2 ^ (-n) ≤ 1 := by
      have := Real.rpow_le_one_of_one_le_of_nonpos (one_le_angleBr z.2) (by linarith : -n ≤ 0)
      exact this
    exact mul_le_of_le_one_right hK h1
  have hball1 : ∀ ρ : ℝ, 0 ≤ ρ → (vlasovMeasure g (t + s)).real {w | A w ≤ ρ} ≤
      K * M * ρ ^ 3 := by
    intro ρ hρ
    have := hBall c T L h g g0 hg K hK hgw (t + s) 0 ht1 (by simpa using ht1) z₁.1 ρ hρ
    have hset : {w | A w ≤ ρ} = {w | ‖(c.pathAt (t + s) 0 w).1 - z₁.1‖ ≤ ρ} := by
      ext w
      simp only [hA, Set.mem_ofPred_eq, AvgCtx.pathAt_zero h.char, norm_sub_rev]
    rw [hset]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
  have hball2 : ∀ ρ : ℝ, 0 ≤ ρ → (vlasovMeasure g (t + s)).real {w | B w ≤ ρ} ≤
      K * M * ρ ^ 3 := by
    intro ρ hρ
    have := hBall c T L h g g0 hg K hK hgw (t + s) d ht1 (by rw [htd]; exact ht1')
      (c.pathAt (t + s) d z₁).1 ρ hρ
    have hset : {w | B w ≤ ρ} =
        {w | ‖(c.pathAt (t + s) d w).1 - (c.pathAt (t + s) d z₁).1‖ ≤ ρ} := by
      ext w
      simp only [hB, Set.mem_ofPred_eq, norm_sub_rev]
    rw [hset]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
  have hjoint : 0 < d → ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' →
      (vlasovMeasure g (t + s)).real {w | A w ≤ r ∧ B w ≤ r'} ≤ K * V * r ^ 3 * r' ^ 3 / d ^ 3 := by
    intro hd r r' hr hr'
    have := hJoint c T L h g K hK (t + s) d hts (by rw [htd]; exact hts') hd hLd (hK1)
      z₁ r r' hr hr'
    have hset : {w | A w ≤ r ∧ B w ≤ r'} =
        {w | ‖c.relPos (t + s) 0 z₁ w‖ ≤ r ∧ ‖c.relPos (t + s) d z₁ w‖ ≤ r'} := by
      ext w
      simp only [hA, hB, Set.mem_ofPred_eq, AvgCtx.relPos_zero_char h.char]
      rfl
    rw [hset]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
  have := twoTimeL_core (μ := vlasovMeasure g (t + s)) hAc.measurable hBc.measurable
    (fun w => norm_nonneg _) (fun w => norm_nonneg _) J a b ha hb hε hε1 hd0 hd1 hJ hΛ
    (by positivity) (by positivity) hball1 hball2 hjoint
  exact this

end CoulombCutoff
