module

public import CoulombCutoff.Long.S3Shift.QuadrowsAux
public import CoulombCutoff.Infra.Probability.BernsteinRow

/-!
# Auxiliary lemmas for the rows of the enlarged `H` (rev3 §3.3, B.3.9)

Pieces of the proof of `H_row_bound` (rev3 L1043-1050: "The enlarged kernel has row integral
`≾ m⁴/N` and supremum `≾ m³/(N ε²)` by `eq:bj`. Bernstein gives the assertion at the original
points"), for a kernel `G(y, y') = ∫ k(z, y) k(z, y') dμ(z)` built from a nonnegative symmetric
jointly measurable `k` (here `k = B⁺ + J⁺`, `H⁺ = N Λ² G`):

* `hrow_measurable_kernel`, `hrow_kernel_nonneg`: measurability and nonnegativity of `G`;
* `hrow_kernel_le_sq`: `G(y, y') ≤ 2X` if `∫ k(z, ·)² dμ ≤ X` for all `z` (the supremum, via
  `ab ≤ a² + b²` and symmetry);
* `hrow_kernel_row_le`: `∫ G(y, ·) dμ ≤ X²` if `∫ k(z, ·) dμ ≤ X` for all `z` (the row
  integral, via Tonelli and symmetry);
* `hrow_bernstein_rows`: conditional Bernstein (`bernstein_row_conditional`) for every row with a
  union bound over the `N` centres;
* `hrow_two_mul_le_exp`: `2N ≤ e^p` for large `N` (the union costs one unit of `A`);
* `hrow_le_ofReal_div`: `N^j Y ≤ X ⇒ Y ≤ X / N^j` in `ℝ≥0∞`.

Main declarations: `hrow_kernel_le_sq`, `hrow_kernel_row_le`, `hrow_bernstein_rows`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- `2N ≤ e^p` for large `N` (`p ≥ N^{1/11}`). -/
theorem hrow_two_mul_le_exp {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 ≤ κ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 * (N : ℝ) ≤ Real.exp (pLong β κ N) := by
  refine ⟨2 * Nat.factorial 22 + 1, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNr : (1 : ℝ) ≤ N := by
    have := Nat.factorial_pos 22
    exact_mod_cast (by omega : 1 ≤ N)
  have hp : (N : ℝ) ^ (1 / 11 : ℝ) ≤ pLong β κ N := by
    unfold pLong lScale
    rw [← Real.rpow_mul hN0]
    refine Real.rpow_le_rpow_of_exponent_le hNr ?_
    have h42 : 42 / 11 ≤ aZero β := by
      unfold aZero aStar yExp
      have h1 : 0 ≤ 42 * β - 21 := by linarith [hβ.1]
      exact le_trans (by linarith) (le_max_left _ _)
    unfold aExp
    linarith
  have hx0 : 0 ≤ (N : ℝ) ^ (1 / 11 : ℝ) := Real.rpow_nonneg hN0 _
  have h22 := Real.pow_div_factorial_le_exp _ hx0 22
  have hpow : ((N : ℝ) ^ (1 / 11 : ℝ)) ^ 22 = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_mul_natCast hN0, ← Real.rpow_natCast]
    norm_num
  rw [hpow] at h22
  have hF : (0 : ℝ) < (Nat.factorial 22 : ℝ) := by exact_mod_cast Nat.factorial_pos 22
  have hNF : 2 * (Nat.factorial 22 : ℝ) ≤ N := by
    exact_mod_cast (by omega : 2 * Nat.factorial 22 ≤ N)
  have : 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 / (Nat.factorial 22 : ℝ) := by
    rw [le_div_iff₀ hF]
    nlinarith
  exact this.trans (h22.trans (Real.exp_le_exp.2 hp))

/-- `N^j Y ≤ X ⇒ Y ≤ X / N^j` (`N > 0`). -/
theorem hrow_le_ofReal_div {N : ℕ} (hN : 0 < N) {Y : ℝ≥0∞} {X : ℝ} (j : ℕ)
    (h : (N : ℝ≥0∞) ^ j * Y ≤ ENNReal.ofReal X) : Y ≤ ENNReal.ofReal (X / (N : ℝ) ^ j) := by
  have hNj : (0 : ℝ) < (N : ℝ) ^ j := by positivity
  rw [ENNReal.ofReal_div_of_pos hNj, ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  have h0 : (N : ℝ≥0∞) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hN.ne')
  have ht : (N : ℝ≥0∞) ^ j ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top N)
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ht), mul_comm]
  exact h

section kernel

variable {α : Type*} [MeasurableSpace α]

/-- `(y, y') ↦ ∫ k(z, y) k(z, y') dμ(z)` is measurable. -/
theorem hrow_measurable_kernel (μ : Measure α) [SFinite μ] (k : α → α → ℝ)
    (hk : Measurable (Function.uncurry k)) :
    Measurable (fun p : α × α => ∫ z, k z p.1 * k z p.2 ∂μ) := by
  have h1 : Measurable fun x : (α × α) × α => k x.2 x.1.1 :=
    (hk.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)) :
      Measurable ((Function.uncurry k) ∘ fun x : (α × α) × α => (x.2, x.1.1)))
  have h2 : Measurable fun x : (α × α) × α => k x.2 x.1.2 :=
    (hk.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)) :
      Measurable ((Function.uncurry k) ∘ fun x : (α × α) × α => (x.2, x.1.2)))
  exact ((h1.mul h2).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- `∫ k(z, y) k(z, y') dμ(z) ≥ 0`. -/
theorem hrow_kernel_nonneg (μ : Measure α) (k : α → α → ℝ) (hk0 : ∀ z z', 0 ≤ k z z')
    (y y' : α) : 0 ≤ ∫ z, k z y * k z y' ∂μ :=
  integral_nonneg fun _z => mul_nonneg (hk0 _ _) (hk0 _ _)

/-- **Supremum** (rev3 L1047): if `∫ k(z, ·)² dμ ≤ X` for every `z`, then
`∫ k(z, y) k(z, y') dμ(z) ≤ 2X` (`ab ≤ a² + b²`, symmetry of `k`). -/
theorem hrow_kernel_le_sq (μ : Measure α) (k : α → α → ℝ) (hk : Measurable (Function.uncurry k))
    (hk0 : ∀ z z', 0 ≤ k z z') (hks : ∀ z z', k z z' = k z' z) {X : ℝ} (hX0 : 0 ≤ X)
    (hX : ∀ z, ∫⁻ w, ENNReal.ofReal (k z w ^ 2) ∂μ ≤ ENNReal.ofReal X) (y y' : α) :
    ∫ z, k z y * k z y' ∂μ ≤ 2 * X := by
  have hkm : ∀ y, Measurable fun z => k z y := fun y =>
    (hk.comp measurable_prodMk_right : Measurable ((Function.uncurry k) ∘ fun z => (z, y)))
  have hkm' : ∀ y, Measurable fun z => k y z := fun y => hk.comp measurable_prodMk_left
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => mul_nonneg (hk0 _ _) (hk0 _ _))
    ((hkm y).mul (hkm y')).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ z, ENNReal.ofReal (k z y * k z y') ∂μ
      ≤ ∫⁻ z, (ENNReal.ofReal (k y z ^ 2) + ENNReal.ofReal (k y' z ^ 2)) ∂μ := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hks y z, hks y' z]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_nonneg (k z y - k z y'), hk0 z y, hk0 z y']
    _ = ∫⁻ z, ENNReal.ofReal (k y z ^ 2) ∂μ + ∫⁻ z, ENNReal.ofReal (k y' z ^ 2) ∂μ :=
        lintegral_add_left (((hkm' y).pow_const 2).ennreal_ofReal) _
    _ ≤ ENNReal.ofReal X + ENNReal.ofReal X := add_le_add (hX y) (hX y')
    _ = ENNReal.ofReal (2 * X) := by rw [two_mul, ENNReal.ofReal_add hX0 hX0]

/-- **Row integral** (rev3 L1046-1047): if `∫ k(z, ·) dμ ≤ X` for every `z`, then
`∫ (∫ k(z, y) k(z, y') dμ(z)) dμ(y') ≤ X²` (Tonelli and symmetry of `k`). -/
theorem hrow_kernel_row_le (μ : Measure α) [SFinite μ] (k : α → α → ℝ)
    (hk : Measurable (Function.uncurry k)) (hk0 : ∀ z z', 0 ≤ k z z')
    (hks : ∀ z z', k z z' = k z' z) {X : ℝ} (hX0 : 0 ≤ X)
    (hX : ∀ z, ∫⁻ w, ENNReal.ofReal (k z w) ∂μ ≤ ENNReal.ofReal X) (y : α) :
    ∫ y', (∫ z, k z y * k z y' ∂μ) ∂μ ≤ X ^ 2 := by
  have hG := hrow_measurable_kernel μ k hk
  have hGy : Measurable fun y' => ∫ z, k z y * k z y' ∂μ :=
    (hG.comp measurable_prodMk_left : Measurable
      ((fun p : α × α => ∫ z, k z p.1 * k z p.2 ∂μ) ∘ fun y' => (y, y')))
  have hkm : ∀ y, Measurable fun z => k z y := fun y =>
    (hk.comp measurable_prodMk_right : Measurable ((Function.uncurry k) ∘ fun z => (z, y)))
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y' => hrow_kernel_nonneg μ k hk0 y y')
    hGy.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hF : Measurable (Function.uncurry fun (y' z : α) =>
      ENNReal.ofReal (k z y) * ENNReal.ofReal (k z y')) := by
    have h1 : Measurable fun p : α × α => k p.2 y := (hkm y).comp measurable_snd
    have h2 : Measurable fun p : α × α => k p.2 p.1 :=
      (hk.comp measurable_swap : Measurable ((Function.uncurry k) ∘ Prod.swap))
    exact h1.ennreal_ofReal.mul h2.ennreal_ofReal
  calc ∫⁻ y', ENNReal.ofReal (∫ z, k z y * k z y' ∂μ) ∂μ
      ≤ ∫⁻ y', ∫⁻ z, ENNReal.ofReal (k z y) * ENNReal.ofReal (k z y') ∂μ ∂μ := by
        refine lintegral_mono fun y' => ?_
        rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun z => mul_nonneg (hk0 _ _) (hk0 _ _))
          ((hkm y).mul (hkm y')).aestronglyMeasurable]
        exact ENNReal.ofReal_toReal_le.trans
          (le_of_eq (lintegral_congr fun z => ENNReal.ofReal_mul (hk0 _ _)))
    _ = ∫⁻ z, ∫⁻ y', ENNReal.ofReal (k z y) * ENNReal.ofReal (k z y') ∂μ ∂μ :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ z, ENNReal.ofReal (k z y) * ∫⁻ y', ENNReal.ofReal (k z y') ∂μ ∂μ :=
        lintegral_congr fun z => lintegral_const_mul _
          ((hk.comp measurable_prodMk_left).ennreal_ofReal)
    _ ≤ ∫⁻ z, ENNReal.ofReal (k z y) * ENNReal.ofReal X ∂μ := by
        refine lintegral_mono fun z => ?_
        gcongr
        exact hX z
    _ = (∫⁻ z, ENNReal.ofReal (k z y) ∂μ) * ENNReal.ofReal X :=
        lintegral_mul_const _ ((hkm y).ennreal_ofReal)
    _ ≤ ENNReal.ofReal X * ENNReal.ofReal X := by
        gcongr
        calc ∫⁻ z, ENNReal.ofReal (k z y) ∂μ = ∫⁻ z, ENNReal.ofReal (k y z) ∂μ :=
              lintegral_congr fun z => by rw [hks z y]
          _ ≤ _ := hX y
    _ = ENNReal.ofReal (X ^ 2) := by rw [sq, ENNReal.ofReal_mul hX0]

/-- **Bernstein for all rows** (rev3 L1047, "Bernstein gives the assertion"; R4.3.1): for
`0 ≤ h ≤ b` jointly measurable with `(N - 1) ∫ h(z, ·) dμ ≤ a` for every `z`, some row sum
`∑_{j ≠ i} h(z_i, z_j)` reaches `2(a + s b)` with probability at most `N e^{-s}`
(`bernstein_row_conditional` and a union bound over the centre `i`). -/
theorem hrow_bernstein_rows (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ} (h : α → α → ℝ)
    (b : ℝ) (hb : 0 < b) (hh : Measurable (Function.uncurry h))
    (h0 : ∀ z z', h z z' ∈ Set.Icc (0 : ℝ) b) (a : ℝ)
    (ha : ∀ z, ((N - 1 : ℕ) : ℝ) * ∫ z', h z z' ∂μ ≤ a) (s : ℝ) (hs : 0 ≤ s) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | ¬ ∀ i, ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j) < 2 * (a + s * b)} ≤
      N * ENNReal.ofReal (Real.exp (-s)) := by
  have hsub : {Z : Fin N → α | ¬ ∀ i, ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j) <
      2 * (a + s * b)} ⊆ ⋃ i, {Z | 2 * (((N - 1 : ℕ) : ℝ) * ∫ z', h (Z i) z' ∂μ + s * b) ≤
        ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j)} := by
    intro Z hZ
    have hZ' : ¬ ∀ i, ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j) < 2 * (a + s * b) := hZ
    push Not at hZ'
    obtain ⟨i, hi⟩ := hZ'
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    have := ha (Z i)
    show _ ≤ _
    linarith
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc ∑ i : Fin N, Measure.pi (fun _ : Fin N => μ)
        {Z | 2 * (((N - 1 : ℕ) : ℝ) * ∫ z', h (Z i) z' ∂μ + s * b) ≤
          ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j)}
      ≤ ∑ _i : Fin N, ENNReal.ofReal (Real.exp (-s)) :=
        Finset.sum_le_sum fun i _ => bernstein_row_conditional μ i h b hb hh h0 s hs
    _ = N * ENNReal.ofReal (Real.exp (-s)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end kernel

end CoulombCutoff
