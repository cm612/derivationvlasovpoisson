module

public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S4Average.Rows
public import CoulombCutoff.Short.S4Average.Visits

/-!
# The two-time integral

Realises rev4 L670-680 (node A.S4.18; R4.4.17a): with `k_a(s) := (ε + |R_s|)^{-a}`, for `a = 2, 3`
and `0 ≤ s ≤ τ`, `∫ k_2(0) k_a(s) dμ(z') ≲ (ε + s)^{1-a}`.  "Indeed the conditional probability of
visits to radii `r, r'` at times `0, s` is bounded by `C min(r³, r'³, r³ r'³/s³)`; for the last bound
use `∂_{v'} x'_s = s (Id + O(s²))` (`dvFlow_approx`) and bounded phase density.  Sum on dyadic radii
between `ε` and one, using the last bound when both radii are below `s`."
Lean form: for every `z`, `t ∈ [0,T]`, `s ∈ [0, τ]`, the integral in `z'` against `μ_t` is
`≤ C (log N)^κ (ε + s)^{1-a}` (the paper's `≲` with logs: the dyadic sum costs `log N`), `κ = 2`.

Route (the paper's, made explicit).
* `dyadic_inv_pow_le`: `(ε + A)^{-b} ≤ ∑_{j ≤ J} 2^b r_j^{-b} 1_{A ≤ r_j} + 1` for the radii
  `r_j = 2^j ε`, `2^J ε ≥ 1` (`dyadic_count`: `J + 1 ≤ 4 log N`); the product of two such bounds,
  integrated, is `integral_dyadic_pair_le` (the "sum on dyadic radii").
* The three bounds on `μ_t{|R_0| ≤ r, |R_s| ≤ r'}`: `≲ r³`, `≲ r'³` (`path_ball_mass`, bounded
  spatial density and transport), and `≲ r³ r'³/s³` (`joint_ball_mass`).
* `twoTime_pair_le`: each term `r^{-2} r'^{-a} μ{…}` is `≲ (ε + s)^{1-a}`, with the third bound
  when both radii are `≤ s` and the first two otherwise.
Differs from the paper: for the bound `r³ r'³/s³` the derivative form `∂_{v'} x'_s = s(Id + O(s²))`
(`dvFlow_approx`) is replaced by its integrated form, the lower Lipschitz bound
`s |v₁ - v₂| ≤ 2 |x_s(x', v₁) - x_s(x', v₂)|` (`AvgCtx.pathAt_antiLip`, from `visit_core`, i.e.
"integrating the Lipschitz field twice"), under `|∇E| s² ≤ 1/4`: then for fixed `x'` the set of
`v'` with `|x_s - x'_s| ≤ r'` lies in a ball of radius `4 r'/s`, and the phase density is `≤ |C|`.
(`dvFlow_approx` needs a field that is `C¹` with `‖∇E‖ ≤ L` for all times, while `eq:bounds`
holds only on `[-1, T+1]`.)  The dyadic sum runs over all `j ≤ J` with `2^J ε ≥ 1` (paper: radii
between `ε` and one) and the remainder `|R| > 2^J ε` is bounded by `1`.

Main declarations: `two_time_integral_le`, and `two_time_integral_le_nat` (the same bound with
natural powers, explicit `κ = 2` and `C₁₈ ≥ 0`, used by `CommonLabelAux.lean`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-! ### Dyadic layers -/

/-- Dyadic layer bound: for `A ≥ 0`, `b : ℕ` and radii `r_j = 2^j ε` with `2^J ε ≥ 1`,
`(ε + A)^{-b} ≤ ∑_{j ≤ J} 2^b r_j^{-b} 1_{A ≤ r_j} + 1` (the term of the smallest `j` with
`A ≤ r_j` dominates; for `A > r_J ≥ 1` the left side is `≤ 1`). -/
theorem dyadic_inv_pow_le {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (b J : ℕ)
    (hJ : 1 ≤ 2 ^ J * ε) :
    ((ε + A) ^ b)⁻¹ ≤ ∑ j ∈ Finset.range (J + 1),
      2 ^ b * ((2 ^ j * ε) ^ b)⁻¹ * (if A ≤ 2 ^ j * ε then (1 : ℝ) else 0) + 1 := by
  have hterm : ∀ j, 0 ≤ 2 ^ b * ((2 ^ j * ε) ^ b)⁻¹ * (if A ≤ 2 ^ j * ε then (1 : ℝ) else 0) := by
    intro j; split_ifs <;> positivity
  have hsum0 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (J + 1)) => hterm j)
  by_cases h : A ≤ 2 ^ J * ε
  · classical
    have hex : ∃ j, A ≤ 2 ^ j * ε := ⟨J, h⟩
    have hj₀J : Nat.find hex ≤ J := Nat.find_min' hex h
    have hAj : A ≤ 2 ^ Nat.find hex * ε := Nat.find_spec hex
    have hlow : 2 ^ Nat.find hex * ε ≤ 2 * (ε + A) := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0]; simp; linarith
      · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
        have hk' : ¬ A ≤ 2 ^ k * ε := Nat.find_min hex (by omega)
        rw [hk, pow_succ]; rw [not_le] at hk'; nlinarith
    have hone : ((ε + A) ^ b)⁻¹ ≤ 2 ^ b * ((2 ^ Nat.find hex * ε) ^ b)⁻¹ := by
      have e : 2 ^ b * ((2 ^ Nat.find hex * ε) ^ b)⁻¹ = (((2 ^ Nat.find hex * ε) / 2) ^ b)⁻¹ := by
        rw [div_pow, inv_div, div_eq_mul_inv]
      rw [e]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) b)
    have hsingle := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (J + 1)) => hterm j)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj₀J))
    simp only [hAj, ite_true, mul_one] at hsingle
    linarith
  · rw [not_le] at h
    have h1 : 1 ≤ (ε + A) ^ b := one_le_pow₀ (by linarith)
    have := inv_le_one_of_one_le₀ h1
    linarith

/-- The number of dyadic radii: some `J` with `2^J ε ≥ 1` and `J + 1 ≤ 4 log N` (`N ≥ 3`). -/
theorem dyadic_count {N : ℕ} (hN : 3 ≤ N) :
    ∃ J : ℕ, 1 ≤ 2 ^ J * shortCutoff N ∧ (J : ℝ) + 1 ≤ 4 * Real.log N := by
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
    have h2 : 1 ≤ (N : ℝ) * shortCutoff N := by
      have h3 : (N : ℝ) ^ (-1 : ℝ) ≤ shortCutoff N := by
        unfold shortCutoff
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
      rw [Real.rpow_neg_one] at h3
      calc (1 : ℝ) = N * (N : ℝ)⁻¹ := (mul_inv_cancel₀ hNpos.ne').symm
        _ ≤ N * shortCutoff N := mul_le_mul_of_nonneg_left h3 hNpos.le
    have hε := (Real.rpow_pos_of_pos hNpos (-(51 / 100 : ℝ)))
    have : (N : ℝ) * shortCutoff N ≤ 2 ^ ⌈Real.logb 2 N⌉₊ * shortCutoff N :=
      mul_le_mul_of_nonneg_right h1 hε.le
    linarith
  · have h1 := Nat.ceil_lt_add_one hL0
    have h2 : Real.logb 2 N ≤ 2 * Real.log N := by
      rw [Real.logb, div_le_iff₀ hlog2pos]; nlinarith
    linarith

/-- `u v ≤ S₁ S₂ + S₁ + S₂ + 1` from `0 ≤ u ≤ S₁ + 1`, `0 ≤ v ≤ S₂ + 1`. -/
theorem pair_le_expand {u v S₁ S₂ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h₁ : u ≤ S₁ + 1)
    (h₂ : v ≤ S₂ + 1) : u * v ≤ S₁ * S₂ + S₁ + S₂ + 1 := by
  have : u * v ≤ (S₁ + 1) * (S₂ + 1) :=
    mul_le_mul h₁ h₂ hv (hu.trans h₁)
  linarith

/-- **Sum on dyadic radii** (generic form): for a probability measure and nonnegative measurable
`A, B`, `∫ (ε + A)^{-b₁} (ε + B)^{-b₂}` is bounded by the dyadic double sum of
`2^{b₁} r_j^{-b₁} 2^{b₂} r_{j'}^{-b₂} μ{A ≤ r_j, B ≤ r_{j'}}`, the two single sums and `1`. -/
theorem integral_dyadic_pair_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {A B : α → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    (hA0 : ∀ x, 0 ≤ A x) (hB0 : ∀ x, 0 ≤ B x) {ε : ℝ} (hε : 0 < ε) (b₁ b₂ J : ℕ)
    (hJ : 1 ≤ 2 ^ J * ε) :
    ∫ x, ((ε + A x) ^ b₁)⁻¹ * ((ε + B x) ^ b₂)⁻¹ ∂μ ≤
      ∑ j ∈ Finset.range (J + 1), ∑ j' ∈ Finset.range (J + 1),
          (2 ^ b₁ * ((2 ^ j * ε) ^ b₁)⁻¹) * (2 ^ b₂ * ((2 ^ j' * ε) ^ b₂)⁻¹) *
            μ.real {x | A x ≤ 2 ^ j * ε ∧ B x ≤ 2 ^ j' * ε} +
        ∑ j ∈ Finset.range (J + 1), 2 ^ b₁ * ((2 ^ j * ε) ^ b₁)⁻¹ *
            μ.real {x | A x ≤ 2 ^ j * ε} +
        ∑ j ∈ Finset.range (J + 1), 2 ^ b₂ * ((2 ^ j * ε) ^ b₂)⁻¹ *
            μ.real {x | B x ≤ 2 ^ j * ε} + 1 := by
  classical
  set R := Finset.range (J + 1) with hR
  set a₁ : ℕ → ℝ := fun j => 2 ^ b₁ * ((2 ^ j * ε) ^ b₁)⁻¹ with ha₁
  set a₂ : ℕ → ℝ := fun j => 2 ^ b₂ * ((2 ^ j * ε) ^ b₂)⁻¹ with ha₂
  set E : ℕ → ℕ → Set α := fun j j' => {x | A x ≤ 2 ^ j * ε ∧ B x ≤ 2 ^ j' * ε} with hE
  set F : ℕ → Set α := fun j => {x | A x ≤ 2 ^ j * ε} with hF
  set G : ℕ → Set α := fun j => {x | B x ≤ 2 ^ j * ε} with hG
  have hFm : ∀ j, MeasurableSet (F j) := fun j => measurableSet_le hAm measurable_const
  have hGm : ∀ j, MeasurableSet (G j) := fun j => measurableSet_le hBm measurable_const
  have hEm : ∀ j j', MeasurableSet (E j j') := fun j j' => (hFm j).inter (hGm j')
  set g : α → ℝ := fun x => ∑ j ∈ R, ∑ j' ∈ R, a₁ j * a₂ j' * (E j j').indicator 1 x +
      ∑ j ∈ R, a₁ j * (F j).indicator 1 x + ∑ j ∈ R, a₂ j * (G j).indicator 1 x + 1 with hg
  have hind : ∀ (S : Set α), MeasurableSet S → Integrable (S.indicator (1 : α → ℝ)) μ :=
    fun S hS => (integrable_const (1 : ℝ)).indicator hS
  have hI1 : ∀ j ∈ R, Integrable (fun a => ∑ j' ∈ R, a₁ j * a₂ j' * (E j j').indicator 1 a) μ :=
    fun j _ => integrable_finsetSum R fun j' _ => (hind _ (hEm j j')).const_mul _
  have hS1 : Integrable (fun a => ∑ j ∈ R, ∑ j' ∈ R, a₁ j * a₂ j' * (E j j').indicator 1 a) μ :=
    integrable_finsetSum R hI1
  have hI2 : ∀ j ∈ R, Integrable (fun a => a₁ j * (F j).indicator 1 a) μ :=
    fun j _ => (hind _ (hFm j)).const_mul _
  have hS2 : Integrable (fun a => ∑ j ∈ R, a₁ j * (F j).indicator 1 a) μ :=
    integrable_finsetSum R hI2
  have hI3 : ∀ j ∈ R, Integrable (fun a => a₂ j * (G j).indicator 1 a) μ :=
    fun j _ => (hind _ (hGm j)).const_mul _
  have hS3 : Integrable (fun a => ∑ j ∈ R, a₂ j * (G j).indicator 1 a) μ :=
    integrable_finsetSum R hI3
  have hS12 : Integrable (fun a => ∑ j ∈ R, ∑ j' ∈ R, a₁ j * a₂ j' * (E j j').indicator 1 a +
      ∑ j ∈ R, a₁ j * (F j).indicator 1 a) μ := hS1.add hS2
  have hS123 : Integrable (fun a => ∑ j ∈ R, ∑ j' ∈ R, a₁ j * a₂ j' * (E j j').indicator 1 a +
      ∑ j ∈ R, a₁ j * (F j).indicator 1 a + ∑ j ∈ R, a₂ j * (G j).indicator 1 a) μ := hS12.add hS3
  have hgi : Integrable g μ := hS123.add (integrable_const 1)
  have hgint : ∫ x, g x ∂μ =
      ∑ j ∈ R, ∑ j' ∈ R, a₁ j * a₂ j' * μ.real (E j j') + ∑ j ∈ R, a₁ j * μ.real (F j) +
        ∑ j ∈ R, a₂ j * μ.real (G j) + 1 := by
    simp only [hg]
    rw [integral_add hS123 (integrable_const 1),
      integral_add hS12 hS3, integral_add hS1 hS2, integral_finsetSum R hI1,
      integral_finsetSum R hI2, integral_finsetSum R hI3, integral_const, probReal_univ, one_smul]
    congr 1; congr 1; congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j' _ => ?_
        rw [integral_const_mul, integral_indicator_one (hEm j j')]
      · exact fun j' _ => (hind _ (hEm j j')).const_mul _
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_indicator_one (hFm j)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_indicator_one (hGm j)]
  have hindF : ∀ j x, (F j).indicator (1 : α → ℝ) x = if A x ≤ 2 ^ j * ε then 1 else 0 := by
    intro j x; simp [hF, Set.indicator_apply]
  have hindG : ∀ j x, (G j).indicator (1 : α → ℝ) x = if B x ≤ 2 ^ j * ε then 1 else 0 := by
    intro j x; simp [hG, Set.indicator_apply]
  have hindE : ∀ j j' x, (E j j').indicator (1 : α → ℝ) x =
      (if A x ≤ 2 ^ j * ε then 1 else 0) * (if B x ≤ 2 ^ j' * ε then 1 else 0) := by
    intro j j' x
    by_cases h1 : A x ≤ 2 ^ j * ε <;> by_cases h2 : B x ≤ 2 ^ j' * ε <;>
      simp [hE, h1, h2]
  have hpt : ∀ x, ((ε + A x) ^ b₁)⁻¹ * ((ε + B x) ^ b₂)⁻¹ ≤ g x := by
    intro x
    have h1 := dyadic_inv_pow_le hε (hA0 x) b₁ J hJ
    have h2 := dyadic_inv_pow_le hε (hB0 x) b₂ J hJ
    have hA1 : 0 ≤ ε + A x := by linarith [hA0 x]
    have hB1 : 0 ≤ ε + B x := by linarith [hB0 x]
    have := pair_le_expand (by positivity) (by positivity) h1 h2
    refine this.trans (le_of_eq ?_)
    simp only [hg, hindE, hindF, hindG]
    rw [Finset.sum_mul_sum]
    congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    ring
  calc ∫ x, ((ε + A x) ^ b₁)⁻¹ * ((ε + B x) ^ b₂)⁻¹ ∂μ ≤ ∫ x, g x ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hgi (ae_of_all _ hpt)
        have hA1 : 0 ≤ ε + A x := by linarith [hA0 x]
        have hB1 : 0 ≤ ε + B x := by linarith [hB0 x]
        positivity
    _ = _ := hgint

/-- One-radius term: `r^{-b} m ≤ M_b + 1` when `m ≤ M_b r³`, `m ≤ 1`, `b ≤ 3`. -/
theorem twoTime_single_le {r m Mb : ℝ} (b : ℕ) (hb : b ≤ 3) (hr : 0 < r) (hMb : 0 ≤ Mb)
    (hm0 : 0 ≤ m) (hm1 : m ≤ Mb * r ^ 3) (hm2 : m ≤ 1) : (r ^ b)⁻¹ * m ≤ Mb + 1 := by
  rcases le_or_gt r 1 with h | h
  · have e : r ^ 3 = r ^ b * r ^ (3 - b) := by rw [← pow_add]; congr 1; omega
    calc (r ^ b)⁻¹ * m ≤ (r ^ b)⁻¹ * (Mb * r ^ 3) := by gcongr
      _ = Mb * r ^ (3 - b) := by rw [e]; field_simp
      _ ≤ Mb * 1 := by gcongr; exact pow_le_one₀ hr.le h
      _ ≤ Mb + 1 := by linarith
  · have h1 : (r ^ b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.le)
    calc (r ^ b)⁻¹ * m ≤ 1 * 1 := mul_le_mul h1 hm2 hm0 zero_le_one
      _ ≤ Mb + 1 := by linarith

/-- Two-radius term (`a = 2, 3`): with `m = μ{|R_0| ≤ r, |R_s| ≤ r'}` bounded by `M_b r³`,
`M_b r'³` and `K_j r³ r'³/s³`, `r^{-2} r'^{-a} m ≤ 4 (M_b + K_j) (ε + s)^{1-a}`: the third bound when
`r, r' ≤ s`, otherwise `min(r³, r'³) r^{-2} r'^{-a} ≤ max(r, r')^{1-a}` and `ε + s ≤ 2 max(r, r')`. -/
theorem twoTime_pair_le {ε s r r' m Mb Kj : ℝ} (a : ℕ) (ha : a = 2 ∨ a = 3) (hε : 0 < ε)
    (hs : 0 ≤ s) (hr : ε ≤ r) (hr' : ε ≤ r') (hMb : 0 ≤ Mb) (hKj : 0 ≤ Kj)
    (hm1 : m ≤ Mb * r ^ 3) (hm2 : m ≤ Mb * r' ^ 3) (hm3 : 0 < s → m ≤ Kj * r ^ 3 * r' ^ 3 / s ^ 3) :
    (r ^ 2)⁻¹ * (r' ^ a)⁻¹ * m ≤ 4 * (Mb + Kj) * ((ε + s) ^ (a - 1))⁻¹ := by
  have hr0 : 0 < r := hε.trans_le hr
  have hr'0 : 0 < r' := hε.trans_le hr'
  have hes : 0 < ε + s := by linarith
  by_cases hcase : r ≤ s ∧ r' ≤ s
  · obtain ⟨h1, h2⟩ := hcase
    have hs0 : 0 < s := hr0.trans_le h1
    have h3 := hm3 hs0
    have hes2 : ε + s ≤ 2 * s := by linarith
    rcases ha with rfl | rfl
    · calc (r ^ 2)⁻¹ * (r' ^ 2)⁻¹ * m ≤ (r ^ 2)⁻¹ * (r' ^ 2)⁻¹ * (Kj * r ^ 3 * r' ^ 3 / s ^ 3) := by
            gcongr
        _ = Kj * r * r' / s ^ 3 := by field_simp
        _ ≤ Kj * s * s / s ^ 3 := by gcongr
        _ = Kj / s := by field_simp
        _ = 2 * Kj / (2 * s) := by field_simp
        _ ≤ 2 * Kj / (ε + s) := by gcongr
        _ ≤ 4 * (Mb + Kj) * ((ε + s) ^ (2 - 1))⁻¹ := by
            rw [pow_one, ← div_eq_mul_inv]; gcongr <;> linarith
    · calc (r ^ 2)⁻¹ * (r' ^ 3)⁻¹ * m ≤ (r ^ 2)⁻¹ * (r' ^ 3)⁻¹ * (Kj * r ^ 3 * r' ^ 3 / s ^ 3) := by
            gcongr
        _ = Kj * r / s ^ 3 := by field_simp
        _ ≤ Kj * s / s ^ 3 := by gcongr
        _ = 4 * Kj / (2 * s) ^ 2 := by field_simp; ring
        _ ≤ 4 * Kj / (ε + s) ^ 2 := by gcongr
        _ ≤ 4 * (Mb + Kj) * ((ε + s) ^ (3 - 1))⁻¹ := by
            rw [show 3 - 1 = 2 from rfl, ← div_eq_mul_inv]; gcongr; linarith
  · rw [not_and_or, not_le, not_le] at hcase
    rcases le_total r r' with hrr | hrr
    · -- `ρ = r'`
      have hρ : s < r' := by rcases hcase with h | h <;> linarith
      have hes2 : ε + s ≤ 2 * r' := by linarith
      rcases ha with rfl | rfl
      · calc (r ^ 2)⁻¹ * (r' ^ 2)⁻¹ * m ≤ (r ^ 2)⁻¹ * (r' ^ 2)⁻¹ * (Mb * r ^ 3) := by gcongr
          _ = Mb * r / r' ^ 2 := by field_simp
          _ ≤ Mb * r' / r' ^ 2 := by gcongr
          _ = 2 * Mb / (2 * r') := by field_simp
          _ ≤ 2 * Mb / (ε + s) := by gcongr
          _ ≤ 4 * (Mb + Kj) * ((ε + s) ^ (2 - 1))⁻¹ := by
              rw [pow_one, ← div_eq_mul_inv]; gcongr <;> linarith
      · calc (r ^ 2)⁻¹ * (r' ^ 3)⁻¹ * m ≤ (r ^ 2)⁻¹ * (r' ^ 3)⁻¹ * (Mb * r ^ 3) := by gcongr
          _ = Mb * r / r' ^ 3 := by field_simp
          _ ≤ Mb * r' / r' ^ 3 := by gcongr
          _ = 4 * Mb / (2 * r') ^ 2 := by field_simp; ring
          _ ≤ 4 * Mb / (ε + s) ^ 2 := by gcongr
          _ ≤ 4 * (Mb + Kj) * ((ε + s) ^ (3 - 1))⁻¹ := by
              rw [show 3 - 1 = 2 from rfl, ← div_eq_mul_inv]; gcongr; linarith
    · -- `ρ = r`
      have hρ : s < r := by rcases hcase with h | h <;> linarith
      have hes2 : ε + s ≤ 2 * r := by linarith
      rcases ha with rfl | rfl
      · calc (r ^ 2)⁻¹ * (r' ^ 2)⁻¹ * m ≤ (r ^ 2)⁻¹ * (r' ^ 2)⁻¹ * (Mb * r' ^ 3) := by gcongr
          _ = Mb * r' / r ^ 2 := by field_simp
          _ ≤ Mb * r / r ^ 2 := by gcongr
          _ = 2 * Mb / (2 * r) := by field_simp
          _ ≤ 2 * Mb / (ε + s) := by gcongr
          _ ≤ 4 * (Mb + Kj) * ((ε + s) ^ (2 - 1))⁻¹ := by
              rw [pow_one, ← div_eq_mul_inv]; gcongr <;> linarith
      · calc (r ^ 2)⁻¹ * (r' ^ 3)⁻¹ * m ≤ (r ^ 2)⁻¹ * (r' ^ 3)⁻¹ * (Mb * r' ^ 3) := by gcongr
          _ = Mb / r ^ 2 := by field_simp
          _ = 4 * Mb / (2 * r) ^ 2 := by field_simp; ring
          _ ≤ 4 * Mb / (ε + s) ^ 2 := by gcongr
          _ ≤ 4 * (Mb + Kj) * ((ε + s) ^ (3 - 1))⁻¹ := by
              rw [show 3 - 1 = 2 from rfl, ← div_eq_mul_inv]; gcongr; linarith

/-- `R_0 = x - x'`. -/
theorem AvgCtx.relPos_zero {c : AvgCtx} {T c' C Ψ : ℝ} (adm : c.Admissible T c' C Ψ) (t : ℝ)
    (z z' : Phase) : c.relPos t 0 z z' = z.1 - z'.1 := by
  simp [AvgCtx.relPos, AvgCtx.pathAt, adm.char.self]

/-- **Lower Lipschitz bound in the velocity** (the integrated form of `∂_v x_s = s(Id + O(s²))`):
for two characteristics from `(x, v₁)`, `(x, v₂)` at time `t`, `s |v₁ - v₂| ≤ 2 |x_s - x'_s|`
when `|C| s² ≤ 1/4` (`visit_core` with `R_0 = 0`, `Ṙ_0 = v₁ - v₂`). -/
theorem AvgCtx.pathAt_antiLip {c : AvgCtx} {T c' C Ψ : ℝ} (adm : c.Admissible T c' C Ψ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hCs : |C| * s ^ 2 ≤ 1 / 4) (x v₁ v₂ : Pos) :
    s * ‖v₁ - v₂‖ ≤ 2 * ‖(c.pathAt t s (x, v₁)).1 - (c.pathAt t s (x, v₂)).1‖ := by
  set z₁ : Phase := (x, v₁)
  set z₂ : Phase := (x, v₂)
  have hRd : ∀ σ, HasDerivAt (fun σ => c.relPos t σ z₁ z₂) (c.relVel t σ z₁ z₂) σ := fun σ =>
    (AvgCtx.pathAt_hasDerivAt adm t z₁ σ).1.sub (AvgCtx.pathAt_hasDerivAt adm t z₂ σ).1
  have hWd : ∀ σ, HasDerivAt (fun σ => c.relVel t σ z₁ z₂)
      (selfField c.ω c.f (t + σ) (c.pathAt t σ z₁).1 -
        selfField c.ω c.f (t + σ) (c.pathAt t σ z₂).1) σ := fun σ =>
    (AvgCtx.pathAt_hasDerivAt adm t z₁ σ).2.sub (AvgCtx.pathAt_hasDerivAt adm t z₂ σ).2
  have hD : ∀ σ ∈ Set.Icc (0 : ℝ) s,
      ‖selfField c.ω c.f (t + σ) (c.pathAt t σ z₁).1 -
        selfField c.ω c.f (t + σ) (c.pathAt t σ z₂).1‖ ≤ |C| * ‖c.relPos t σ z₁ z₂‖ := by
    intro σ hσ
    have hmem : t + σ ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hσ.1], by linarith [ht.2, hσ.2]⟩
    exact field_lipschitz_of_vpBounds (adm.bounds _ hmem) _ _
  obtain ⟨m, hm1, hm2, -, hm4⟩ := visit_core _ _ _ |C| s (abs_nonneg _) hs0 hCs hRd hWd hD
  have hR0 : c.relPos t 0 z₁ z₂ = 0 := by
    rw [AvgCtx.relPos_zero adm]; simp [z₁, z₂]
  have hW0 : c.relVel t 0 z₁ z₂ = v₁ - v₂ := by
    simp [AvgCtx.relVel, AvgCtx.pathAt, adm.char.self, z₁, z₂]
  rw [hR0, hW0, norm_zero, zero_add] at hm2
  have h4 := hm4 s ⟨hs0, le_rfl⟩
  rw [hR0, hW0, sub_zero] at h4
  set u := ‖v₁ - v₂‖ with hu
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm1 0 ⟨le_rfl, hs0⟩)
  have h5 : |C| * s ^ 2 * m ≤ s * u / 2 := by
    have hu0 : 0 ≤ s * u := by positivity
    calc |C| * s ^ 2 * m ≤ |C| * s ^ 2 * (2 * (s * u)) := by gcongr
      _ = 2 * (|C| * s ^ 2) * (s * u) := by ring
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

/-- **Joint visits**: `μ_t{|R_0| ≤ r, |R_s| ≤ r'} ≤ K r³ r'³/s³` for `0 < s ≤ 1`, `|C| s² ≤ 1/4`
(bounded phase density `f_t ≤ |C|`; for fixed `x'` the admissible `v'` lie in a ball of radius
`4 r'/s` by `AvgCtx.pathAt_antiLip`; `x'` lies in a ball of radius `r`). -/
theorem joint_ball_mass {c' C : ℝ} (hc' : 0 < c') :
    ∃ Kj : ℝ, 0 ≤ Kj ∧ ∀ (c : AvgCtx) (T Ψ ω : ℝ), ω ∈ ({1, -1} : Set ℝ) → c.ω = ω →
      c.Admissible T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s : ℝ, 0 < s → s ≤ 1 →
      |C| * s ^ 2 ≤ 1 / 4 → ∀ (z : Phase) (r r' : ℝ), 0 ≤ r → 0 ≤ r' →
        vlasovMeasure c.f t {z' | ‖c.relPos t 0 z z'‖ ≤ r ∧ ‖c.relPos t s z z'‖ ≤ r'} ≤
          ENNReal.ofReal (Kj * r ^ 3 * r' ^ 3 / s ^ 3) := by
  set V₁ : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hV₁
  have hV₁0 : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have hV₁e : volume (Metric.ball (0 : Pos) 1) = ENNReal.ofReal V₁ := by
    rw [hV₁, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  refine ⟨|C| * 64 * V₁ ^ 2, by positivity, ?_⟩
  intro c T Ψ ω hω hcω adm t ht s hs0 hs1 hCs z r r' hr hr'
  have hpc : Continuous (c.pathAt t s) :=
    (AvgCtx.continuous_pathAt_joint hω hcω adm t).comp
      (Continuous.prodMk continuous_const continuous_id)
  set E : Set Phase := {z' | ‖c.relPos t 0 z z'‖ ≤ r ∧ ‖c.relPos t s z z'‖ ≤ r'} with hE
  have hE' : E = {z' : Phase | ‖z.1 - z'.1‖ ≤ r ∧
      ‖(c.pathAt t s z).1 - (c.pathAt t s z').1‖ ≤ r'} := by
    ext z'; simp only [hE, AvgCtx.relPos_zero adm, Set.mem_ofPred_eq]; rfl
  have hEm : MeasurableSet E := by
    rw [hE', Set.ofPred_and]
    refine IsClosed.measurableSet (IsClosed.inter ?_ ?_)
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le ((continuous_const.sub (continuous_fst.comp hpc)).norm) continuous_const
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb := adm.bounds t htm
  -- density bound
  have hfle : ∀ z' : Phase, ENNReal.ofReal (c.f t z') ≤ ENNReal.ofReal |C| := by
    intro z'
    refine ENNReal.ofReal_le_ofReal ((hb.decay z').trans ?_)
    have h1 : Real.exp (-(c' * ‖z'.2‖)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := norm_nonneg z'.2; nlinarith)
    have h2 := Real.exp_pos (-(c' * ‖z'.2‖))
    calc C * Real.exp (-(c' * ‖z'.2‖)) ≤ |C| * Real.exp (-(c' * ‖z'.2‖)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h2.le
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |C| := mul_one _
  have hstep1 : vlasovMeasure c.f t E ≤ ENNReal.ofReal |C| * volume E := by
    unfold vlasovMeasure
    rw [withDensity_apply _ hEm, ← setLIntegral_const]
    exact lintegral_mono fun z' => hfle z'
  -- slices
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
          have h1 := AvgCtx.pathAt_antiLip adm ht hs0.le hs1 hCs x' v v₀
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
  have hstep3 : ENNReal.ofReal |C| * volume E ≤ ENNReal.ofReal |C| *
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

/-- **Two-time integral with natural powers** (the content of A.S4.18): explicit `κ = 2` and
`C₁₈ ≥ 0`, `∫ k_2(0) k_a(s) dμ_t ≤ C₁₈ (log N)² (ε + s)^{-(a-1)}`. -/
theorem two_time_integral_le_nat :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₁₈ : ℝ, 0 ≤ C₁₈ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) (tauScale N), ∀ a : ℕ, (a = 2 ∨ a = 3) →
    ∀ z : Phase,
      ∫ z', ((shortCutoff N + ‖c.relPos t 0 z z'‖) ^ 2)⁻¹ *
          ((shortCutoff N + ‖c.relPos t s z z'‖) ^ a)⁻¹ ∂(vlasovMeasure c.f t) ≤
        C₁₈ * Real.log N ^ 2 * ((shortCutoff N + s) ^ (a - 1))⁻¹ := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Mb, hMb0, hMb⟩ := path_ball_mass (C := C) hc'
  obtain ⟨Kj, hKj0, hKj⟩ := joint_ball_mass (C := C) hc'
  obtain ⟨N₁, hN₁⟩ := tauScale_eventually_le (1 / (4 * (|C| + 1))) (by positivity)
  refine ⟨2048 * (Mb + Kj) + 192 * (Mb + 1) + 4, by positivity, max N₁ 3, ?_⟩
  intro N hN c hc t ht s hs a ha z
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  obtain ⟨-, hω', adm⟩ := hc
  have hε := shortCutoff_pos hN1
  have hε1 := shortCutoff_le_one hN1
  have hτ1 := tauScale_le_one hN1
  set ε := shortCutoff N with hεdef
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2.trans hτ1
  have hCs : |C| * s ^ 2 ≤ 1 / 4 := by
    have hτs : s ≤ 1 / (4 * (|C| + 1)) := hs.2.trans (hN₁ N hN1')
    rw [le_div_iff₀ (by positivity)] at hτs
    have h2 : s ^ 2 ≤ s := by nlinarith
    have h3 : |C| * s ^ 2 ≤ |C| * s := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    nlinarith [abs_nonneg C]
  obtain ⟨J, hJ, hJlog⟩ := dyadic_count hN3
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (adm.bounds t htm)
  set μ := vlasovMeasure c.f t with hμ
  have hcont : ∀ σ, Continuous (fun z' => ‖c.relPos t σ z z'‖) := by
    intro σ
    have hp : Continuous (c.pathAt t σ) :=
      (AvgCtx.continuous_pathAt_joint hω hω' adm t).comp
        (Continuous.prodMk continuous_const continuous_id)
    exact (continuous_const.sub (continuous_fst.comp hp)).norm
  refine (integral_dyadic_pair_le μ (hcont 0).measurable (hcont s).measurable
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hε 2 a J hJ).trans ?_
  -- measure bounds
  have hball : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ ρ : ℝ, 0 ≤ ρ →
      μ.real {x | ‖c.relPos t σ z x‖ ≤ ρ} ≤ Mb * ρ ^ 3 := by
    intro σ hσ ρ hρ
    have h := hMb c T Ψ ω hω hω' adm t ht σ hσ ((c.pathAt t σ z).1) ρ hρ
    have hset : {x | ‖c.relPos t σ z x‖ ≤ ρ} =
        {w | ‖(c.pathAt t σ w).1 - (c.pathAt t σ z).1‖ ≤ ρ} := by
      ext w; simp only [AvgCtx.relPos, Set.mem_ofPred_eq, norm_sub_rev]
    rw [hset]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have hr : ∀ j : ℕ, ε ≤ 2 ^ j * ε := fun j =>
    le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
  have hrpos : ∀ j : ℕ, 0 < 2 ^ j * ε := fun j => by positivity
  set X : ℝ := ((ε + s) ^ (a - 1))⁻¹ with hX
  have hX0 : 0 ≤ X := by positivity
  have hX4 : 1 ≤ 4 * X := by
    have h1 : ε + s ≤ 2 := by linarith
    have h2 : (ε + s) ^ (a - 1) ≤ 4 := by
      rcases ha with rfl | rfl
      · norm_num; linarith
      · norm_num; nlinarith
    have h3 : 0 < (ε + s) ^ (a - 1) := by positivity
    rw [hX, ← div_eq_mul_inv, le_div_iff₀ h3]; linarith
  have ha3 : a ≤ 3 := by rcases ha with rfl | rfl <;> norm_num
  have h2a : (2 : ℝ) ^ a ≤ 8 := by
    rcases ha with rfl | rfl <;> norm_num
  -- per-term bounds
  have tE : ∀ j j' : ℕ, (2 ^ 2 * ((2 ^ j * ε) ^ 2)⁻¹) * (2 ^ a * ((2 ^ j' * ε) ^ a)⁻¹) *
      μ.real {x | ‖c.relPos t 0 z x‖ ≤ 2 ^ j * ε ∧ ‖c.relPos t s z x‖ ≤ 2 ^ j' * ε} ≤
      128 * (Mb + Kj) * X := by
    intro j j'
    set m := μ.real {x | ‖c.relPos t 0 z x‖ ≤ 2 ^ j * ε ∧ ‖c.relPos t s z x‖ ≤ 2 ^ j' * ε}
    have hm0 : 0 ≤ m := measureReal_nonneg
    have hsub1 : {x | ‖c.relPos t 0 z x‖ ≤ 2 ^ j * ε ∧ ‖c.relPos t s z x‖ ≤ 2 ^ j' * ε} ⊆
        {x | ‖c.relPos t 0 z x‖ ≤ 2 ^ j * ε} := fun x hx => hx.1
    have hsub2 : {x | ‖c.relPos t 0 z x‖ ≤ 2 ^ j * ε ∧ ‖c.relPos t s z x‖ ≤ 2 ^ j' * ε} ⊆
        {x | ‖c.relPos t s z x‖ ≤ 2 ^ j' * ε} := fun x hx => hx.2
    have hm1 : m ≤ Mb * (2 ^ j * ε) ^ 3 :=
      (measureReal_mono hsub1).trans (hball 0 ⟨le_rfl, zero_le_one⟩ _ (hrpos j).le)
    have hm2 : m ≤ Mb * (2 ^ j' * ε) ^ 3 :=
      (measureReal_mono hsub2).trans (hball s ⟨hs0, hs1⟩ _ (hrpos j').le)
    have hm3 : 0 < s → m ≤ Kj * (2 ^ j * ε) ^ 3 * (2 ^ j' * ε) ^ 3 / s ^ 3 := fun hsp =>
      ENNReal.toReal_le_of_le_ofReal (by positivity)
        (hKj c T Ψ ω hω hω' adm t ht s hsp hs1 hCs z _ _ (hrpos j).le (hrpos j').le)
    have key := twoTime_pair_le a ha hε hs0 (hr j) (hr j') hMb0 hKj0 hm1 hm2 hm3
    have e : (2 ^ 2 * ((2 ^ j * ε) ^ 2)⁻¹) * (2 ^ a * ((2 ^ j' * ε) ^ a)⁻¹) * m =
        (2 ^ 2 * 2 ^ a) * (((2 ^ j * ε) ^ 2)⁻¹ * ((2 ^ j' * ε) ^ a)⁻¹ * m) := by ring
    rw [e]
    calc (2 ^ 2 * 2 ^ a : ℝ) * (((2 ^ j * ε) ^ 2)⁻¹ * ((2 ^ j' * ε) ^ a)⁻¹ * m) ≤
        (4 * 8) * (4 * (Mb + Kj) * X) := by
          have h48 : (2 ^ 2 * 2 ^ a : ℝ) ≤ 4 * 8 := by
            have : (2 : ℝ) ^ 2 = 4 := by norm_num
            rw [this]; linarith
          exact mul_le_mul h48 key (by have := hrpos j; have := hrpos j'; positivity)
            (by norm_num)
      _ = 128 * (Mb + Kj) * X := by ring
  have tF : ∀ j : ℕ, 2 ^ 2 * ((2 ^ j * ε) ^ 2)⁻¹ * μ.real {x | ‖c.relPos t 0 z x‖ ≤ 2 ^ j * ε} ≤
      16 * (Mb + 1) * X := by
    intro j
    have key := twoTime_single_le 2 (by norm_num) (hrpos j) hMb0 measureReal_nonneg
      (hball 0 ⟨le_rfl, zero_le_one⟩ _ (hrpos j).le) measureReal_le_one
    calc 2 ^ 2 * ((2 ^ j * ε) ^ 2)⁻¹ * μ.real {x | ‖c.relPos t 0 z x‖ ≤ 2 ^ j * ε} =
        4 * (((2 ^ j * ε) ^ 2)⁻¹ * μ.real {x | ‖c.relPos t 0 z x‖ ≤ 2 ^ j * ε}) := by ring
      _ ≤ 4 * ((Mb + 1) * (4 * X)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact key.trans (le_mul_of_one_le_right (by linarith) hX4)
      _ = 16 * (Mb + 1) * X := by ring
  have tG : ∀ j : ℕ, 2 ^ a * ((2 ^ j * ε) ^ a)⁻¹ * μ.real {x | ‖c.relPos t s z x‖ ≤ 2 ^ j * ε} ≤
      32 * (Mb + 1) * X := by
    intro j
    have key := twoTime_single_le a ha3 (hrpos j) hMb0 measureReal_nonneg
      (hball s ⟨hs0, hs1⟩ _ (hrpos j).le) measureReal_le_one
    have hk0 : 0 ≤ ((2 ^ j * ε) ^ a)⁻¹ * μ.real {x | ‖c.relPos t s z x‖ ≤ 2 ^ j * ε} := by
      have := (hrpos j); positivity
    calc 2 ^ a * ((2 ^ j * ε) ^ a)⁻¹ * μ.real {x | ‖c.relPos t s z x‖ ≤ 2 ^ j * ε} =
        2 ^ a * (((2 ^ j * ε) ^ a)⁻¹ * μ.real {x | ‖c.relPos t s z x‖ ≤ 2 ^ j * ε}) := by ring
      _ ≤ 8 * ((Mb + 1) * (4 * X)) := by
          exact mul_le_mul h2a (key.trans (le_mul_of_one_le_right (by linarith) hX4)) hk0
            (by norm_num)
      _ = 32 * (Mb + 1) * X := by ring
  -- sum up
  set R := Finset.range (J + 1) with hR
  have hcard : (R.card : ℝ) = J + 1 := by rw [hR, Finset.card_range]; push_cast; ring
  have s1 := Finset.sum_le_sum fun j (_ : j ∈ R) =>
    Finset.sum_le_sum fun j' (_ : j' ∈ R) => tE j j'
  have s2 := Finset.sum_le_sum fun j (_ : j ∈ R) => tF j
  have s3 := Finset.sum_le_sum fun j (_ : j ∈ R) => tG j
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at s1 s2 s3
  have hlog1 : 1 ≤ Real.log N := by
    have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) hN3')
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  set L := Real.log N with hL
  have hJL : (J : ℝ) + 1 ≤ 4 * L := hJlog
  have hMK : 0 ≤ Mb + Kj := by linarith
  have hM1 : 0 ≤ Mb + 1 := by linarith
  have b1 : ((J : ℝ) + 1) * (((J : ℝ) + 1) * (128 * (Mb + Kj) * X)) ≤
      2048 * (Mb + Kj) * L ^ 2 * X := by
    have : ((J : ℝ) + 1) * ((J : ℝ) + 1) ≤ 16 * L ^ 2 := by nlinarith
    calc ((J : ℝ) + 1) * (((J : ℝ) + 1) * (128 * (Mb + Kj) * X)) =
        (((J : ℝ) + 1) * ((J : ℝ) + 1)) * (128 * (Mb + Kj) * X) := by ring
      _ ≤ (16 * L ^ 2) * (128 * (Mb + Kj) * X) := by gcongr
      _ = _ := by ring
  have b2 : ((J : ℝ) + 1) * (16 * (Mb + 1) * X) + ((J : ℝ) + 1) * (32 * (Mb + 1) * X) ≤
      192 * (Mb + 1) * L ^ 2 * X := by
    have : (J : ℝ) + 1 ≤ 4 * L ^ 2 := by nlinarith
    calc ((J : ℝ) + 1) * (16 * (Mb + 1) * X) + ((J : ℝ) + 1) * (32 * (Mb + 1) * X) =
        ((J : ℝ) + 1) * (48 * (Mb + 1) * X) := by ring
      _ ≤ (4 * L ^ 2) * (48 * (Mb + 1) * X) := by gcongr
      _ = _ := by ring
  have b3 : (1 : ℝ) ≤ 4 * L ^ 2 * X := by nlinarith
  nlinarith

/-- **Two-time integral** (A.S4.18; R4.4.17a). -/
theorem two_time_integral_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₁₈ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) (tauScale N), ∀ a : ℕ, (a = 2 ∨ a = 3) →
    ∀ z : Phase,
      ∫ z', (shortCutoff N + ‖c.relPos t 0 z z'‖) ^ (-(2 : ℝ)) *
          (shortCutoff N + ‖c.relPos t s z z'‖) ^ (-(a : ℝ)) ∂(vlasovMeasure c.f t) ≤
        C₁₈ * Real.log N ^ κ * (shortCutoff N + s) ^ (1 - (a : ℝ)) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₁₈, -, N₀, h⟩ := two_time_integral_le_nat χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨C₁₈, 2, max N₀ 1, ?_⟩
  intro N hN c hc t ht s hs a ha z
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hε := shortCutoff_pos hN1
  set ε := shortCutoff N with hεdef
  have hint : ∀ z' : Phase, (ε + ‖c.relPos t 0 z z'‖) ^ (-(2 : ℝ)) *
      (ε + ‖c.relPos t s z z'‖) ^ (-(a : ℝ)) =
      ((ε + ‖c.relPos t 0 z z'‖) ^ 2)⁻¹ * ((ε + ‖c.relPos t s z z'‖) ^ a)⁻¹ := by
    intro z'
    have h1 : 0 ≤ ε + ‖c.relPos t 0 z z'‖ := by positivity
    have h2 : 0 ≤ ε + ‖c.relPos t s z z'‖ := by positivity
    rw [Real.rpow_neg h1, Real.rpow_neg h2, Real.rpow_two, Real.rpow_natCast]
  simp only [hint]
  have hs0 : 0 ≤ s := hs.1
  have hXeq : (ε + s) ^ (1 - (a : ℝ)) = ((ε + s) ^ (a - 1))⁻¹ := by
    rcases ha with rfl | rfl
    · norm_num; exact Real.rpow_neg_one _
    · rw [show (1 : ℝ) - ((3 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hXeq, Real.rpow_two]
  exact h N ((le_max_left _ _).trans hN) c hc t ht s hs a ha z

end CoulombCutoff
