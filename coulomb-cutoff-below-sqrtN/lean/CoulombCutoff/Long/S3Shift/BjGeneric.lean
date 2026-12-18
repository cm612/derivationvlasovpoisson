module

public import CoulombCutoff.Long.S3Shift.Defs
public import CoulombCutoff.Long.S3Shift.Two
public import CoulombCutoff.Infra.Probability.Norms

/-!
# `eq:bj` for a general support radius (rev3 §3.2, L959, L983-989)

The three bounds of `eq:bj` (`N ‖b‖_{row,1} ≾ m²`, `N² ‖b‖²_{row,2} ≾ m³/ε²`,
`N² ‖B‖²_{row,2} ≾ m`) for the kernels `B, J` of `eq:d` with the support `|R_{-s}| ≤ 4m` replaced
by `|R_{-s}| ≤ a m` for any fixed `a > 0` (rev3 L959: "we use the same estimates with any fixed
enlargement of the support"). The kernels are `AvgCtx.bPairR`, `AvgCtx.jPairR`; `bPair = bPairR 4`
and `bPairEnl = bPairR 8` hold by `rfl` (`AvgCtx.bPair_eq_bPairR` etc.).

Route (the paper's, made explicit).
* Single time (`row,1`): Tonelli in `(s, z')`; for `s ∈ [0, m]` the mass bound
  `μ_t{|R_{-s}| ≤ ρ} ≲ ρ³` (`bjR_setting`: `AvgCtx.map_pathAt_ref`, `path_ball_mass_gen`) and the
  dyadic layers `r_i = 2^i ε` up to the first radius `≥ a m` (`lintegral_dyadicR_mass_le`) give
  `∫ 1_{|R| ≤ am} k_2 dμ ≲ m` (geometric sum) and `∫ 1_{|R| ≤ am} k_3 dμ ≲ log N` (`O(log N)`
  layers, each `≲ 1`).
* Two times (`row,2`): `‖b(z, ·)‖² ≤ (‖B‖ + ‖J‖)²` expanded, Tonelli in `(s, s', z')`
  (`lintegral_mul_paths_le`) and `eq:two` (`two_time_integral_long`, window `s ≤ m ≤ τ`); the
  double integrals over `[0, m]²` of `(ε + |s - s'|)^{-p}` are bounded by dyadic layers in
  `|s - s'|` (`p = 3`: `≲ m ε^{-2}`, `p = 1`: `≲ m log N`) or crudely (`p = 1, 2`: `≤ m² ε^{-p}`).

Differs from the paper: the crude bounds `∬ (ε + |s - s'|)^{-p} ≤ m² ε^{-p}` for `p = 1, 2` in the
second bound (enough since `ε ≤ m`); the bounds are stated pointwise in the first point `z`
(the row norms are suprema over `z`), with `rowNormOne` unfolded.

Main declarations: `AvgCtx.bPairR`, `AvgCtx.jPairR`, `bjR_row_one`, `bjR_row_two_b`,
`bjR_row_two_B`, `mul_rowNorm_sq_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-! ### Dyadic layers with a truncation -/

/-- Truncated dyadic layer bound: for `A ≥ 0` and `R ≤ 2^J ε`,
`1_{A ≤ R} (ε + A)^{-b} ≤ ∑_{i ≤ J} 2^b r_i^{-b} 1_{A ≤ r_i}`, `r_i = 2^i ε`. -/
theorem dyadicR_ite_le {ε A R : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (b J : ℕ) (hJ : R ≤ 2 ^ J * ε) :
    (if A ≤ R then ((ε + A) ^ b)⁻¹ else 0) ≤ ∑ i ∈ Finset.range (J + 1),
      2 ^ b * ((2 ^ i * ε) ^ b)⁻¹ * (if A ≤ 2 ^ i * ε then (1 : ℝ) else 0) := by
  have hterm : ∀ j, 0 ≤ 2 ^ b * ((2 ^ j * ε) ^ b)⁻¹ * (if A ≤ 2 ^ j * ε then (1 : ℝ) else 0) := by
    intro j; split_ifs <;> positivity
  have hsum0 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (J + 1)) => hterm j)
  split_ifs with hAR
  · classical
    have h : A ≤ 2 ^ J * ε := hAR.trans hJ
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
  · exact hsum0

/-- Integrated truncated dyadic bound: `∫⁻ 1_{A ≤ R} (ε + A)^{-b} dμ ≤ ∑_{i ≤ J} 2^b r_i^{-b}
μ{A ≤ r_i}` for `R ≤ 2^J ε`. -/
theorem lintegral_dyadicR_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {A : α → ℝ}
    (hAm : Measurable A) (hA0 : ∀ x, 0 ≤ A x) {ε R : ℝ} (hε : 0 < ε) (b J : ℕ)
    (hJ : R ≤ 2 ^ J * ε) :
    ∫⁻ x, ENNReal.ofReal (if A x ≤ R then ((ε + A x) ^ b)⁻¹ else 0) ∂μ ≤
      ∑ i ∈ Finset.range (J + 1), ENNReal.ofReal (2 ^ b * ((2 ^ i * ε) ^ b)⁻¹) *
        μ {x | A x ≤ 2 ^ i * ε} := by
  have hS : ∀ i : ℕ, MeasurableSet {x | A x ≤ 2 ^ i * ε} :=
    fun i => measurableSet_le hAm measurable_const
  have hpt : ∀ x, ENNReal.ofReal (if A x ≤ R then ((ε + A x) ^ b)⁻¹ else 0) ≤
      ∑ i ∈ Finset.range (J + 1), ENNReal.ofReal (2 ^ b * ((2 ^ i * ε) ^ b)⁻¹) *
        {x | A x ≤ 2 ^ i * ε}.indicator 1 x := by
    intro x
    refine (ENNReal.ofReal_le_ofReal (dyadicR_ite_le hε (hA0 x) b J hJ)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by split_ifs <;> positivity)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : A x ≤ 2 ^ i * ε
    · have hx : x ∈ {x | A x ≤ 2 ^ i * ε} := h
      simp only [h, ↓reduceIte, mul_one, Set.indicator_of_mem hx, Pi.one_apply]
    · have hx : x ∉ {x | A x ≤ 2 ^ i * ε} := h
      simp only [h, ↓reduceIte, mul_zero, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  calc _ ≤ ∫⁻ x, ∑ i ∈ Finset.range (J + 1), ENNReal.ofReal (2 ^ b * ((2 ^ i * ε) ^ b)⁻¹) *
        {x | A x ≤ 2 ^ i * ε}.indicator 1 x ∂μ := lintegral_mono hpt
    _ = _ := by
      rw [lintegral_finsetSum _ (fun i _ => (measurable_one.indicator (hS i)).const_mul _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_const_mul _ (measurable_one.indicator (hS i)), lintegral_indicator_one (hS i)]

/-- Dyadic bound with a mass bound `μ{A ≤ ρ} ≤ K ρ^d`. -/
theorem lintegral_dyadicR_mass_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {A : α → ℝ}
    (hAm : Measurable A) (hA0 : ∀ x, 0 ≤ A x) {ε R : ℝ} (hε : 0 < ε) (b J : ℕ)
    (hJ : R ≤ 2 ^ J * ε) {K : ℝ} (d : ℕ) (hK : 0 ≤ K)
    (hmass : ∀ ρ : ℝ, 0 ≤ ρ → μ {x | A x ≤ ρ} ≤ ENNReal.ofReal (K * ρ ^ d)) :
    ∫⁻ x, ENNReal.ofReal (if A x ≤ R then ((ε + A x) ^ b)⁻¹ else 0) ∂μ ≤
      ENNReal.ofReal (∑ i ∈ Finset.range (J + 1),
        2 ^ b * ((2 ^ i * ε) ^ b)⁻¹ * (K * (2 ^ i * ε) ^ d)) := by
  refine (lintegral_dyadicR_le μ hAm hA0 hε b J hJ).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 ^ b * ((2 ^ i * ε) ^ b)⁻¹ by positivity)]
  exact mul_le_mul_right (hmass _ (by positivity)) _

/-- `∑_{i ≤ J} 2² r_i^{-2} K r_i³ ≤ 8 K 2^J ε`. -/
theorem dyadic_sum_two_three {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (J : ℕ) :
    ∑ i ∈ Finset.range (J + 1), 2 ^ 2 * ((2 ^ i * ε) ^ 2)⁻¹ * (K * (2 ^ i * ε) ^ 3) ≤
      8 * K * (2 ^ J * ε) := by
  have e : ∀ i : ℕ, 2 ^ 2 * ((2 ^ i * ε) ^ 2)⁻¹ * (K * (2 ^ i * ε) ^ 3) =
      4 * K * ε * (2 : ℝ) ^ i := by
    intro i; field_simp; ring
  simp only [e]
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  have h2 : (0 : ℝ) ≤ 2 ^ J := by positivity
  have : ((2 : ℝ) ^ (J + 1) - 1) / (2 - 1) ≤ 2 * 2 ^ J := by
    rw [pow_succ]; norm_num; linarith
  calc 4 * K * ε * (((2 : ℝ) ^ (J + 1) - 1) / (2 - 1)) ≤ 4 * K * ε * (2 * 2 ^ J) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- `∑_{i ≤ J} 2³ r_i^{-3} K r_i³ = 8 K (J + 1)`. -/
theorem dyadic_sum_three_three {ε K : ℝ} (hε : 0 < ε) (J : ℕ) :
    ∑ i ∈ Finset.range (J + 1), 2 ^ 3 * ((2 ^ i * ε) ^ 3)⁻¹ * (K * (2 ^ i * ε) ^ 3) =
      8 * K * ((J : ℝ) + 1) := by
  have e : ∀ i : ℕ, 2 ^ 3 * ((2 ^ i * ε) ^ 3)⁻¹ * (K * (2 ^ i * ε) ^ 3) = 8 * K := by
    intro i; field_simp; ring
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- `∑_{i ≤ J} 2³ r_i^{-3} K r_i ≤ 16 K ε^{-2}`. -/
theorem dyadic_sum_three_one {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (J : ℕ) :
    ∑ i ∈ Finset.range (J + 1), 2 ^ 3 * ((2 ^ i * ε) ^ 3)⁻¹ * (K * (2 ^ i * ε) ^ 1) ≤
      16 * K * (ε ^ 2)⁻¹ := by
  have e : ∀ i : ℕ, 2 ^ 3 * ((2 ^ i * ε) ^ 3)⁻¹ * (K * (2 ^ i * ε) ^ 1) =
      8 * K * (ε ^ 2)⁻¹ * ((1 / 4 : ℝ) ^ i) := by
    intro i
    have h4 : (1 / 4 : ℝ) ^ i = (((2 : ℝ) ^ i) ^ 2)⁻¹ := by
      rw [one_div_pow, one_div]; congr 1; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]; field_simp; ring
  simp only [e]
  rw [← Finset.mul_sum]
  have hg : ∑ i ∈ Finset.range (J + 1), (1 / 4 : ℝ) ^ i ≤ 2 :=
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by norm_num) (by norm_num) i).trans
      (sum_geometric_two_le (J + 1))
  calc 8 * K * (ε ^ 2)⁻¹ * ∑ i ∈ Finset.range (J + 1), (1 / 4 : ℝ) ^ i ≤
      8 * K * (ε ^ 2)⁻¹ * 2 := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring

/-- `∑_{i ≤ J} 2 r_i^{-1} K r_i = 2 K (J + 1)`. -/
theorem dyadic_sum_one_one {ε K : ℝ} (hε : 0 < ε) (J : ℕ) :
    ∑ i ∈ Finset.range (J + 1), 2 ^ 1 * ((2 ^ i * ε) ^ 1)⁻¹ * (K * (2 ^ i * ε) ^ 1) =
      2 * K * ((J : ℝ) + 1) := by
  have e : ∀ i : ℕ, 2 ^ 1 * ((2 ^ i * ε) ^ 1)⁻¹ * (K * (2 ^ i * ε) ^ 1) = 2 * K := by
    intro i; field_simp
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- The first dyadic radius above `R`: some `J` with `R ≤ 2^J ε ≤ ε + 2R`, minimal among the
`J'` with `R ≤ 2^{J'} ε`. -/
theorem exists_dyadic_min {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) :
    ∃ J : ℕ, R ≤ 2 ^ J * ε ∧ 2 ^ J * ε ≤ ε + 2 * R ∧ ∀ J' : ℕ, R ≤ 2 ^ J' * ε → J ≤ J' := by
  classical
  have hex : ∃ J : ℕ, R ≤ 2 ^ J * ε := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / ε) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨n, by rw [div_lt_iff₀ hε] at hn; exact hn.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_, fun J' hJ' => Nat.find_min' hex hJ'⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simp; linarith
  · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hk' : ¬ R ≤ 2 ^ k * ε := Nat.find_min hex (by omega)
    rw [hk, pow_succ]; rw [not_le] at hk'; nlinarith

/-- **Single-time bound, `j = 2`**: if `μ{A ≤ ρ} ≤ K ρ³`, then
`∫⁻ 1_{A ≤ R} (ε + A)^{-2} dμ ≤ 8 K (ε + 2R)`. -/
theorem lintegral_ite_inv_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {A : α → ℝ}
    (hAm : Measurable A) (hA0 : ∀ x, 0 ≤ A x) {ε R K : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (hK : 0 ≤ K) (hmass : ∀ ρ : ℝ, 0 ≤ ρ → μ {x | A x ≤ ρ} ≤ ENNReal.ofReal (K * ρ ^ 3)) :
    ∫⁻ x, ENNReal.ofReal (if A x ≤ R then ((ε + A x) ^ 2)⁻¹ else 0) ∂μ ≤
      ENNReal.ofReal (8 * K * (ε + 2 * R)) := by
  obtain ⟨J, hJ, hJ2, -⟩ := exists_dyadic_min hε hR
  refine (lintegral_dyadicR_mass_le μ hAm hA0 hε 2 J hJ 3 hK hmass).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (dyadic_sum_two_three hε hK J).trans ?_
  exact mul_le_mul_of_nonneg_left hJ2 (by positivity)

/-- **Single-time bound, `j = 3`**: if `μ{A ≤ ρ} ≤ K ρ³` and `R ≤ 2^J ε`, then
`∫⁻ 1_{A ≤ R} (ε + A)^{-3} dμ ≤ 8 K (J + 1)`. -/
theorem lintegral_ite_inv_cube_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {A : α → ℝ}
    (hAm : Measurable A) (hA0 : ∀ x, 0 ≤ A x) {ε R K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (J : ℕ)
    (hJ : R ≤ 2 ^ J * ε)
    (hmass : ∀ ρ : ℝ, 0 ≤ ρ → μ {x | A x ≤ ρ} ≤ ENNReal.ofReal (K * ρ ^ 3)) :
    ∫⁻ x, ENNReal.ofReal (if A x ≤ R then ((ε + A x) ^ 3)⁻¹ else 0) ∂μ ≤
      ENNReal.ofReal (8 * K * ((J : ℝ) + 1)) := by
  refine (lintegral_dyadicR_mass_le μ hAm hA0 hε 3 J hJ 3 hK hmass).trans
    (le_of_eq ?_)
  rw [dyadic_sum_three_three hε J]

/-! ### Double integrals over `[0, m]²` -/

/-- `|{s' : |s - s'| ≤ ρ}| ≤ 2ρ`, also for a restricted Lebesgue measure. -/
theorem volume_restrict_abs_sub_le (S : Set ℝ) (s ρ : ℝ) :
    (volume.restrict S) {s' : ℝ | |s - s'| ≤ ρ} ≤ ENNReal.ofReal (2 * ρ ^ 1) := by
  refine (Measure.restrict_apply_le _ _).trans (le_of_eq ?_)
  have : {s' : ℝ | |s - s'| ≤ ρ} = Metric.closedBall s ρ := by
    ext s'; simp [Real.dist_eq, abs_sub_comm]
  rw [this, Real.volume_closedBall, pow_one]

/-- On `(0, m]²`, `|s - s'| ≤ m`: the inner integral of `(ε + |s - s'|)^{-b}` is a truncated one. -/
theorem setLIntegral_Ioc_eq_ite {ε m s : ℝ} (hs : s ∈ Set.Ioc 0 m) (b : ℕ) :
    ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (((ε + |s - s'|) ^ b)⁻¹) =
      ∫⁻ s' in Set.Ioc 0 m,
        ENNReal.ofReal (if |s - s'| ≤ m then ((ε + |s - s'|) ^ b)⁻¹ else 0) := by
  refine setLIntegral_congr_fun measurableSet_Ioc fun s' hs' => ?_
  have h : |s - s'| ≤ m := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  simp only [h, ↓reduceIte]

/-- `∫_0^m (ε + |s - s'|)^{-3} ds' ≤ 32 ε^{-2}` for `s ∈ (0, m]` (dyadic layers in `|s - s'|`). -/
theorem setLIntegral_Ioc_inv_cube_le {ε m s : ℝ} (hε : 0 < ε) (hs : s ∈ Set.Ioc 0 m) :
    ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (((ε + |s - s'|) ^ 3)⁻¹) ≤
      ENNReal.ofReal (32 * (ε ^ 2)⁻¹) := by
  have hm : 0 ≤ m := hs.1.le.trans hs.2
  obtain ⟨J, hJ, -, -⟩ := exists_dyadic_min hε hm
  rw [setLIntegral_Ioc_eq_ite hs]
  refine (lintegral_dyadicR_mass_le (volume.restrict (Set.Ioc 0 m))
    (A := fun s' => |s - s'|) (continuous_const.sub continuous_id).abs.measurable
    (fun _ => abs_nonneg _) hε 3 J hJ 1 (by norm_num : (0 : ℝ) ≤ 2)
    (fun ρ _ => volume_restrict_abs_sub_le _ s ρ)).trans (ENNReal.ofReal_le_ofReal ?_)
  have := dyadic_sum_three_one hε (by norm_num : (0 : ℝ) ≤ 2) J
  linarith

/-- `∫_0^m (ε + |s - s'|)^{-1} ds' ≤ 4 (J + 1)` for `s ∈ (0, m]` and `m ≤ 2^J ε`. -/
theorem setLIntegral_Ioc_inv_le {ε m s : ℝ} (hε : 0 < ε) (hs : s ∈ Set.Ioc 0 m) (J : ℕ)
    (hJ : m ≤ 2 ^ J * ε) :
    ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (((ε + |s - s'|) ^ 1)⁻¹) ≤
      ENNReal.ofReal (4 * ((J : ℝ) + 1)) := by
  rw [setLIntegral_Ioc_eq_ite hs]
  refine (lintegral_dyadicR_mass_le (volume.restrict (Set.Ioc 0 m))
    (A := fun s' => |s - s'|) (continuous_const.sub continuous_id).abs.measurable
    (fun _ => abs_nonneg _) hε 1 J hJ 1 (by norm_num : (0 : ℝ) ≤ 2)
    (fun ρ _ => volume_restrict_abs_sub_le _ s ρ)).trans (le_of_eq ?_)
  rw [dyadic_sum_one_one hε J]; ring_nf

/-- Crude bound: `∫_0^m (ε + |s - s'|)^{-p} ds' ≤ m ε^{-p}`. -/
theorem setLIntegral_Ioc_inv_pow_crude {ε m s : ℝ} (hε : 0 < ε) (hm : 0 ≤ m) (p : ℕ) :
    ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (((ε + |s - s'|) ^ p)⁻¹) ≤
      ENNReal.ofReal (m * (ε ^ p)⁻¹) := by
  calc ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (((ε + |s - s'|) ^ p)⁻¹) ≤
      ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal ((ε ^ p)⁻¹) :=
        lintegral_mono fun s' => ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity)
          (pow_le_pow_left₀ hε.le (by linarith [abs_nonneg (s - s')]) p))
    _ = ENNReal.ofReal (m * (ε ^ p)⁻¹) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
          ← ENNReal.ofReal_mul hm]

/-- `∫_{(0, m]} F ≤ m C` if `F ≤ C` on `(0, m]`. -/
theorem setLIntegral_Ioc_le_of_forall {m C : ℝ} (hm : 0 ≤ m) {F : ℝ → ℝ≥0∞}
    (hF : ∀ s ∈ Set.Ioc 0 m, F s ≤ ENNReal.ofReal C) :
    ∫⁻ s in Set.Ioc 0 m, F s ≤ ENNReal.ofReal (m * C) := by
  calc ∫⁻ s in Set.Ioc 0 m, F s ≤ ∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal C :=
        lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hF)
    _ = ENNReal.ofReal (m * C) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm, ← ENNReal.ofReal_mul hm]

/-! ### Tonelli for products of path integrals -/

/-- **Two-time Tonelli**: if `∫ u(x, s) v(x, s') dμ(x) ≤ C h(s, s')` for `s, s' ∈ S`, then
`∫ (∫_S u(x, ·)) (∫_S v(x, ·)) dμ ≤ C ∬_{S²} h`. -/
theorem lintegral_mul_paths_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (S : Set ℝ) (hS : MeasurableSet S) {u v : α → ℝ → ℝ≥0∞}
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    {C : ℝ≥0∞} (hC : C ≠ ∞) (h : ℝ → ℝ → ℝ≥0∞)
    (huv : ∀ s ∈ S, ∀ s' ∈ S, ∫⁻ x, u x s * v x s' ∂μ ≤ C * h s s') :
    ∫⁻ x, (∫⁻ s in S, u x s) * (∫⁻ s' in S, v x s') ∂μ ≤
      C * ∫⁻ s in S, ∫⁻ s' in S, h s s' := by
  have hu1 : ∀ x, Measurable (u x) := fun x =>
    hu.comp (measurable_const.prodMk measurable_id)
  have hv1 : ∀ x, Measurable (v x) := fun x =>
    hv.comp (measurable_const.prodMk measurable_id)
  have e1 : ∀ x, (∫⁻ s in S, u x s) * (∫⁻ s' in S, v x s') =
      ∫⁻ s in S, ∫⁻ s' in S, u x s * v x s' := by
    intro x
    rw [← lintegral_mul_const _ (hu1 x)]
    refine lintegral_congr fun s => ?_
    rw [lintegral_const_mul _ (hv1 x)]
  have hF : Measurable (fun q : (α × ℝ) × ℝ => u q.1.1 q.1.2 * v q.1.1 q.2) :=
    (hu.comp (measurable_fst.comp measurable_fst |>.prodMk
      (measurable_snd.comp measurable_fst))).mul
      (hv.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hmeas : AEMeasurable (Function.uncurry fun (x : α) (s : ℝ) =>
      ∫⁻ (s' : ℝ), u x s * v x s' ∂(volume.restrict S)) (μ.prod (volume.restrict S)) :=
    (Measurable.lintegral_prod_right (ν := volume.restrict S)
      (f := fun (p : α × ℝ) (s' : ℝ) => u p.1 p.2 * v p.1 s') hF).aemeasurable
  rw [lintegral_congr e1, lintegral_lintegral_swap hmeas]
  calc ∫⁻ s in S, (∫⁻ x, (∫⁻ s' in S, u x s * v x s') ∂μ) =
      ∫⁻ s in S, ∫⁻ s' in S, (∫⁻ x, u x s * v x s' ∂μ) := by
        refine lintegral_congr fun s => ?_
        refine lintegral_lintegral_swap (μ := μ) (ν := volume.restrict S) ?_
        have hus : Measurable (fun p : α × ℝ => u p.1 s) :=
          hu.comp (measurable_fst.prodMk measurable_const)
        exact (hus.mul hv).aemeasurable
    _ ≤ ∫⁻ s in S, ∫⁻ s' in S, C * h s s' :=
        lintegral_mono_ae (ae_restrict_of_forall_mem hS fun s hs =>
          lintegral_mono_ae (ae_restrict_of_forall_mem hS fun s' hs' => huv s hs s' hs'))
    _ = C * ∫⁻ s in S, ∫⁻ s' in S, h s s' := by
        rw [← lintegral_const_mul' _ _ hC]
        refine lintegral_congr fun s => ?_
        rw [lintegral_const_mul' _ _ hC]

/-! ### The kernels with support radius `a m` -/

/-- `B_{ik}` with support `|R_{-s}| ≤ a m`: `(C/N) ∫₀^m 1_{|R_{-s}| ≤ am} k_2(-s) ds`
(rev3 `eq:d` and L959; `bPair = bPairR 4`, `bPairEnl = bPairR 8`). -/
noncomputable def AvgCtx.bPairR (c : AvgCtx) (a Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) : ℝ :=
  Cb / N * ∫ s in (0 : ℝ)..m,
    if ‖c.relPos t (-s) z z'‖ ≤ a * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(2 : ℝ)) else 0

/-- `J_{ik}` with support `|R_{-s}| ≤ a m`: `(C m/N) ∫₀^m 1_{|R_{-s}| ≤ am} k_3(-s) ds`
(rev3 `eq:d` and L959; `jPair = jPairR 4`, `jPairEnl = jPairR 8`). -/
noncomputable def AvgCtx.jPairR (c : AvgCtx) (a Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) : ℝ :=
  Cb * m / N * ∫ s in (0 : ℝ)..m,
    if ‖c.relPos t (-s) z z'‖ ≤ a * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(3 : ℝ)) else 0

/-- `B = B^{(4)}`. -/
theorem AvgCtx.bPair_eq_bPairR (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) :
    c.bPair Cb ε N m t = c.bPairR 4 Cb ε N m t := rfl

/-- `J = J^{(4)}`. -/
theorem AvgCtx.jPair_eq_jPairR (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) :
    c.jPair Cb ε N m t = c.jPairR 4 Cb ε N m t := rfl

/-- `B⁺ = B^{(8)}`. -/
theorem AvgCtx.bPairEnl_eq_bPairR (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) :
    c.bPairEnl Cb ε N m t = c.bPairR 8 Cb ε N m t := rfl

/-- `J⁺ = J^{(8)}`. -/
theorem AvgCtx.jPairEnl_eq_jPairR (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) :
    c.jPairEnl Cb ε N m t = c.jPairR 8 Cb ε N m t := rfl

/-- `x^{-j} = (x^j)⁻¹` for `x ≥ 0`, `j : ℕ`. -/
theorem rpow_neg_natCast_eq {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : x ^ (-(j : ℝ)) = (x ^ j)⁻¹ := by
  rw [Real.rpow_neg hx, Real.rpow_natCast]

/-- `‖C ∫₀^m q‖ₑ ≤ C ∫_{(0,m]} q` for `C ≥ 0`, `q ≥ 0`. -/
theorem eNorm_mul_intervalIntegral_le {C m : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m) {q : ℝ → ℝ}
    (hq : ∀ s, 0 ≤ q s) :
    ‖C * ∫ s in (0 : ℝ)..m, q s‖ₑ ≤ ENNReal.ofReal C * ∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal (q s) := by
  rw [eNorm_mul, Real.eNorm_eq_ofReal hC, intervalIntegral.integral_of_le hm]
  refine mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)) _
  exact lintegral_congr fun s => Real.eNorm_eq_ofReal (hq s)

/-- The truncated integrand `1_{r ≤ K} (ε + r)^{-p}` is nonnegative. -/
theorem ite_rpow_nonneg_R {ε K p r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r) :
    0 ≤ (if r ≤ K then (ε + r) ^ (-p) else 0) := by
  split_ifs
  · exact Real.rpow_nonneg (by positivity) _
  · exact le_rfl

/-- `‖B^{(a)}(z, z')‖ₑ ≤ (C/N) ∫_{(0,m]} 1_{|R_{-s}| ≤ am} (ε + |R_{-s}|)^{-2} ds`. -/
theorem AvgCtx.eNorm_bPairR_le (c : AvgCtx) {a Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (N : ℕ)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) :
    ‖c.bPairR a Cb ε N m t z z'‖ₑ ≤ ENNReal.ofReal (Cb / N) * ∫⁻ s in Set.Ioc 0 m,
      ENNReal.ofReal (if ‖c.relPos t (-s) z z'‖ ≤ a * m then
        ((ε + ‖c.relPos t (-s) z z'‖) ^ 2)⁻¹ else 0) := by
  unfold AvgCtx.bPairR
  refine (eNorm_mul_intervalIntegral_le (by positivity) hm
    (fun s => ite_rpow_nonneg_R hε (norm_nonneg _))).trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun s => ?_
  split_ifs
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_neg_natCast_eq (by positivity)]
  · rfl

/-- `‖J^{(a)}(z, z')‖ₑ ≤ (C m/N) ∫_{(0,m]} 1_{|R_{-s}| ≤ am} (ε + |R_{-s}|)^{-3} ds`. -/
theorem AvgCtx.eNorm_jPairR_le (c : AvgCtx) {a Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (N : ℕ)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) :
    ‖c.jPairR a Cb ε N m t z z'‖ₑ ≤ ENNReal.ofReal (Cb * m / N) * ∫⁻ s in Set.Ioc 0 m,
      ENNReal.ofReal (if ‖c.relPos t (-s) z z'‖ ≤ a * m then
        ((ε + ‖c.relPos t (-s) z z'‖) ^ 3)⁻¹ else 0) := by
  unfold AvgCtx.jPairR
  refine (eNorm_mul_intervalIntegral_le (by positivity) hm
    (fun s => ite_rpow_nonneg_R hε (norm_nonneg _))).trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun s => ?_
  split_ifs
  · rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_neg_natCast_eq (by positivity)]
  · rfl

/-- Joint continuity of `(z', s) ↦ R_{-s}(z, z')`. -/
theorem AvgCtx.continuous_relPos_neg (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (t : ℝ) (z : Phase) :
    Continuous fun p : Phase × ℝ => c.relPos t (-p.2) z p.1 := by
  unfold AvgCtx.relPos AvgCtx.pathAt
  have h1 : Continuous fun p : Phase × ℝ => c.φ (t + -p.2) t z :=
    hφ.comp (by fun_prop : Continuous fun p : Phase × ℝ => (t + -p.2, t, z))
  have h2 : Continuous fun p : Phase × ℝ => c.φ (t + -p.2) t p.1 :=
    hφ.comp (by fun_prop : Continuous fun p : Phase × ℝ => (t + -p.2, t, p.1))
  exact (continuous_fst.comp h1).sub (continuous_fst.comp h2)

/-- Strong measurability of a parametric interval integral in the parameter. -/
theorem stronglyMeasurable_pathIntegral {X : Type*} [MeasurableSpace X] {F : X × ℝ → ℝ}
    (hF : StronglyMeasurable F) {m : ℝ} (hm : 0 ≤ m) :
    StronglyMeasurable fun x : X => ∫ s in (0 : ℝ)..m, F (x, s) := by
  simp_rw [intervalIntegral.integral_of_le hm]
  exact hF.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 m))

/-- `z' ↦ B^{(a)}(z, z') + J^{(a)}(z, z')` and `z' ↦ B^{(a)}(z, z')` are measurable. -/
theorem AvgCtx.stronglyMeasurable_bjPairR (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (a Cb ε : ℝ) (N : ℕ)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z : Phase) :
    StronglyMeasurable (fun z' => c.bPairR a Cb ε N m t z z') ∧
      StronglyMeasurable (fun z' => c.bPairR a Cb ε N m t z z' + c.jPairR a Cb ε N m t z z') := by
  have hR : Measurable fun p : Phase × ℝ => c.relPos t (-p.2) z p.1 :=
    (c.continuous_relPos_neg hφ t z).measurable
  have hF : ∀ p : ℝ, StronglyMeasurable fun q : Phase × ℝ =>
      if ‖c.relPos t (-q.2) z q.1‖ ≤ a * m then (ε + ‖c.relPos t (-q.2) z q.1‖) ^ (-p) else 0 :=
    fun p => (Measurable.ite (measurableSet_le hR.norm measurable_const)
      ((measurable_const.add hR.norm).pow_const _) measurable_const).stronglyMeasurable
  have hB : StronglyMeasurable (fun z' => c.bPairR a Cb ε N m t z z') :=
    (stronglyMeasurable_pathIntegral (hF 2) hm).const_mul _
  have hJ : StronglyMeasurable (fun z' => c.jPairR a Cb ε N m t z z') :=
    (stronglyMeasurable_pathIntegral (hF 3) hm).const_mul _
  exact ⟨hB, hB.add hJ⟩

/-! ### Parameters -/

/-- `L = N^{1/42} ≥ 1` for `N ≥ 1`. -/
theorem lScale_one_le {N : ℕ} (hN : 1 ≤ N) : 1 ≤ lScale N := by
  unfold lScale
  exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

/-- `γ ≤ e` for `β ∈ [1/2, 14/25]`, `κ > 0` (so that `m ≤ τ`). -/
theorem gammaExp_le_eExp {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ) :
    gammaExp β κ ≤ eExp β κ := by
  unfold gammaExp eExp aZero eZero aStar yExp
  have h1 : 0 ≤ 42 * β - 21 := by linarith [hβ.1]
  have h2 : 42 * β - 21 ≤ 9 := by linarith [hβ.2]
  have : max ((42 + 4 * (42 * β - 21)) / 11) ((29 * (42 * β - 21) - 21) / 10) ≤
      max (21 - 3 * ((42 + 4 * (42 * β - 21)) / 11) / 2) ((21 + 3 * (42 * β - 21)) / 2) :=
    max_le (le_max_of_le_right (by linarith)) (le_max_of_le_right (by linarith))
  linarith

/-- `m ≤ τ` for `N ≥ 1`. -/
theorem mLong_le_tauLong {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ) {N : ℕ}
    (hN : 1 ≤ N) : mLong β κ N ≤ tauLong β κ N := by
  unfold mLong tauLong
  exact Real.rpow_le_rpow_of_exponent_le (lScale_one_le hN) (by linarith [gammaExp_le_eExp hβ hκ])

/-- `ε ≤ m`: `N^{-β} ≤ L^{-e}` for `N ≥ 1`. -/
theorem cutoffScale_le_mLong {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    cutoffScale β N ≤ mLong β κ N := by
  unfold cutoffScale mLong lScale
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [← Real.rpow_mul hN0]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) ?_
  unfold eExp eZero aStar yExp
  have h1 : 0 ≤ 42 * β - 21 := by linarith [hβ.1]
  have hκ1 := hκ.2
  have : max (21 - 3 * ((42 + 4 * (42 * β - 21)) / 11) / 2) ((21 + 3 * (42 * β - 21)) / 2) ≤
      42 * β - 12 * κ :=
    max_le (by linarith [hβ.1]) (by linarith [hβ.2])
  have h3 : -β ≤ 1 / 42 * -(max (21 - 3 * ((42 + 4 * (42 * β - 21)) / 11) / 2)
      ((21 + 3 * (42 * β - 21)) / 2) + 12 * κ) := by linarith
  exact h3

/-- `0 < m ≤ 1` and `0 < ε ≤ m` for `N ≥ 1`. -/
theorem bjR_scales {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    0 < cutoffScale β N ∧ cutoffScale β N ≤ mLong β κ N ∧ 0 < mLong β κ N ∧
      mLong β κ N ≤ 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hL := lScale_one_le hN
  refine ⟨Real.rpow_pos_of_pos hNpos _, cutoffScale_le_mLong hβ hκ hN,
    Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  unfold mLong
  exact Real.rpow_le_one_of_one_le_of_nonpos hL
    (by linarith [gammaExp_le_eExp hβ hκ.1, gammaExp_pos hβ.1 hκ.1])

/-! ### The setting: probability, continuity, mass of the path balls -/

/-- **Standing facts for `eq:bj`**: for the long-paper data there is `K ≥ 0` such that for every
solution, `N ≥ 2`, `t ∈ [0, T]`: `μ_t` is a probability measure, the characteristics are jointly
continuous, and `μ_t{z' : |R_s(z, z')| ≤ ρ} ≤ K ρ³` for `|s| ≤ 1` (`AvgCtx.map_pathAt_ref`,
`path_ball_mass_gen`, the density bound `g_τ ≲ ⟨v⟩^{-n}` of `eq:weight` and `eq:score`). -/
theorem bjR_setting :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsProbabilityMeasure (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) ∧
      Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) ∧
      ∀ s : ℝ, |s| ≤ 1 → ∀ z : Phase, ∀ ρ : ℝ, 0 ≤ ρ →
        vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t
          {z' | ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos t s z z'‖ ≤ ρ} ≤
          ENNReal.ofReal (K * ρ ^ 3) := by
  intro ω T β c κ W n fin ϕ Cg hD χ
  have hω := hD.sign
  have hT := hD.time_pos
  have hdat := hD.datum
  obtain ⟨C1, α, hV⟩ := vp_bounds_long ω hω T hT W n fin hdat
  obtain ⟨Cw, hCw0, hCw⟩ := weight_bound ω hω T hT W n fin hdat
  obtain ⟨Cr, Cs, Csα, hR⟩ :=
    referenceDensity_bounds hω hT hdat hD.mollifier hD.mollifierConstant
  obtain ⟨M, hM0, hball⟩ := path_ball_mass_gen hdat.n_gt
  set L : ℝ := |C1| with hLdef
  have hL0 : 0 ≤ L := abs_nonneg _
  set K : ℝ := |Cr| * Cw * Cw with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * M, by positivity, ?_⟩
  intro f φ hsol N hN t ht
  have hVB := hV f hsol.solution hsol.initial φ hsol.characteristic
  obtain ⟨-, -, hRt⟩ := hR f hsol.solution hsol.initial φ hsol.characteristic N hN
  set g := referenceDensity ϕ Cg W fin φ N with hgdef
  set c' := shiftCtx ω χ g f φ with hc'
  have hlip : ∀ σ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x y : Pos,
      ‖selfField ω f σ x - selfField ω f σ y‖ ≤ L * ‖x - y‖ := by
    intro σ hσ x y
    have hd : Differentiable ℝ (selfField ω f σ) :=
      (hVB.field_contDiff σ hσ).differentiable (by norm_num)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfField ω f σ) (s := Set.univ)
      (C := L) (fun x _ => hd x)
      (fun x _ => (hVB.fderiv_field_le σ hσ x).trans (le_abs_self C1))
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
  have hSH : ShiftHyp c' T L :=
    ⟨by simpa [hc', shiftCtx] using hω, hsol.solution, hsol.characteristic, hL0, hlip⟩
  have hgw : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z : Phase,
      g τ z ≤ K * angleBr z.2 ^ (-n) := by
    intro τ hτ z
    obtain ⟨-, -, -, -, -, -, hW, -, -⟩ := hRt τ hτ
    have h1 := hW z
    have h2 : g τ z ≤ Cr * transportedWeight W φ τ z := by
      have h3 : 0 ≤ ‖fderiv ℝ (g τ) z‖ := norm_nonneg _
      have h4 : 0 ≤ g τ z * ‖score g τ z‖ ^ 2 := by
        have := hRt τ hτ
        obtain ⟨-, hpos, -⟩ := this
        have := (hpos z).le
        positivity
      linarith
    obtain ⟨-, hwb1, hwb2⟩ := hCw f hsol.solution hsol.initial φ hsol.characteristic τ hτ z.1 z.2
    have hWt : transportedWeight W φ τ z ≤ Cw * (Cw * angleBr z.2 ^ (-n)) := by
      unfold transportedWeight
      have := mul_le_mul_of_nonneg_left hwb2 hCw0.le
      exact (by simpa using hwb1 : W (φ 0 τ z) ≤ Cw * W (z.1 - τ • z.2, z.2)).trans this
    have hWpos : 0 ≤ transportedWeight W φ τ z := (hdat.W_pos _).le
    calc g τ z ≤ Cr * transportedWeight W φ τ z := h2
      _ ≤ |Cr| * transportedWeight W φ τ z := by gcongr; exact le_abs_self _
      _ ≤ |Cr| * (Cw * (Cw * angleBr z.2 ^ (-n))) := by gcongr
      _ = K * angleBr z.2 ^ (-n) := by rw [hKdef]; ring
  have hg : ∀ τ z, g τ z = initialReference ϕ Cg W fin N (c'.φ 0 τ z) := fun τ z => rfl
  have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨?_, IsVlasovCharacteristic.continuous (by simpa using hω) hsol.solution
    hsol.characteristic, ?_⟩
  · obtain ⟨-, hpos, hint, -⟩ := hRt t ht'
    exact vlasovMeasure_isProbability_of (fun z => (hpos z).le) hint
  · intro s hs z ρ hρ
    have hts : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) := by
      rw [abs_le] at hs; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    have hb := hball c' T L hSH g (initialReference ϕ Cg W fin N) hg K hK0 hgw t s ht' hts
      ((c'.pathAt t s z).1) ρ hρ
    have hset : {z' | ‖c'.relPos t s z z'‖ ≤ ρ} =
        {w | ‖(c'.pathAt t s w).1 - (c'.pathAt t s z).1‖ ≤ ρ} := by
      ext w; simp only [Set.mem_ofPred_eq, AvgCtx.relPos]; rw [norm_sub_rev]
    rw [hset]; exact hb

/-- `z' ↦ R_u(z, z')` is continuous. -/
theorem AvgCtx.continuous_relPos_snd (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (t u : ℝ) (z : Phase) :
    Continuous fun z' => c.relPos t u z z' := by
  unfold AvgCtx.relPos AvgCtx.pathAt
  exact continuous_const.sub (continuous_fst.comp
    (hφ.comp (by fun_prop : Continuous fun z' : Phase => (t + u, t, z'))))

/-- **`eq:two` in the form used here** (two backward times `-s, -s'` with `s, s' ∈ [0, m]`, in
`ℝ≥0∞`): `∫ k_j(-s) k_l(-s') dμ ≤ C_σ L^σ (ε + |s - s'|)^{3-j-l}`. -/
theorem bjR_two_time :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ →
    ∀ σ : ℝ, 0 < σ → ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s s' : ℝ, 0 ≤ s → s ≤ mLong β κ N →
      0 ≤ s' → s' ≤ mLong β κ N → ∀ j l : ℕ, (j = 2 ∨ j = 3) → (l = 2 ∨ l = 3) → ∀ z : Phase,
      ∫⁻ z', ENNReal.ofReal (((cutoffScale β N +
          ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos t (-s) z z'‖) ^ j)⁻¹) *
        ENNReal.ofReal (((cutoffScale β N +
          ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos t (-s') z z'‖) ^ l)⁻¹)
          ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) ≤
        ENNReal.ofReal (Cσ * lScale N ^ σ) *
          ENNReal.ofReal (((cutoffScale β N + |s - s'|) ^ (j + l - 3))⁻¹) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ σ hσ
  obtain ⟨K, -, hset⟩ := bjR_setting ω T β c κ W n fin ϕ Cg hD χ
  obtain ⟨C, N₁, h2⟩ := two_time_integral_long ω T β c κ W n fin ϕ Cg hD χ hχ σ hσ
  refine ⟨max C 0, le_max_right _ _, max N₁ 3, ?_⟩
  intro f φ hsol N hN t ht s s' hs0 hsm hs0' hsm' j l hj hl z
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hprob, hφc, -⟩ := hset f φ hsol N (by omega) t ht
  obtain ⟨hε, -, -, -⟩ := bjR_scales hD.beta_mem hD.kappa_mem (N := N) (by omega)
  have hlog1 : 1 ≤ Real.log N := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  have hmτ : mLong β κ N ≤ tauLong β κ N :=
    mLong_le_tauLong hD.beta_mem hD.kappa_mem.1 (by omega)
  have hτ0 : 0 ≤ tauLong β κ N := Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  have hwin : ∀ u : ℝ, 0 ≤ u → u ≤ mLong β κ N →
      |-u| ≤ 2 * tauLong β κ N * Real.log N ^ 2 := by
    intro u hu0 hum
    rw [abs_neg, abs_of_nonneg hu0]
    have : (1 : ℝ) ≤ Real.log N ^ 2 := by nlinarith
    nlinarith
  have hb := h2 f φ hsol N ((le_max_left _ _).trans hN) t ht (-s) (-s') (hwin s hs0 hsm)
    (hwin s' hs0' hsm') j l hj hl z
  set g := referenceDensity ϕ Cg W fin φ N with hgdef
  set c' := shiftCtx ω χ g f φ with hc'
  set ε := cutoffScale β N with hεdef
  have hconv : ∀ (u : ℝ) (a : ℕ) (z' : Phase),
      (ε + ‖c'.relPos t u z z'‖) ^ (-(a : ℝ)) = ((ε + ‖c'.relPos t u z z'‖) ^ a)⁻¹ :=
    fun u a z' => rpow_neg_natCast_eq (by positivity) a
  have hexp : (ε + |-s - -s'|) ^ (3 - (j : ℝ) - l) = ((ε + |s - s'|) ^ (j + l - 3))⁻¹ := by
    have h3 : (3 - (j : ℝ) - l) = -((j + l - 3 : ℕ) : ℝ) := by
      rcases hj with rfl | rfl <;> rcases hl with rfl | rfl <;> norm_num
    rw [h3, rpow_neg_natCast_eq (by positivity), show -s - -s' = s' - s by ring, abs_sub_comm]
  simp only [hconv] at hb
  rw [hexp] at hb
  have hφc' : Continuous fun p : ℝ × ℝ × Phase => c'.φ p.1 p.2.1 p.2.2 := hφc
  have hc1 := c'.continuous_relPos_snd hφc' t (-s) z
  have hc2 := c'.continuous_relPos_snd hφc' t (-s') z
  have hmeas : Measurable fun z' => ((ε + ‖c'.relPos t (-s) z z'‖) ^ j)⁻¹ *
      ((ε + ‖c'.relPos t (-s') z z'‖) ^ l)⁻¹ :=
    (((measurable_const.add hc1.measurable.norm).pow_const j).inv).mul
      (((measurable_const.add hc2.measurable.norm).pow_const l).inv)
  have hbd : ∀ z', ‖((ε + ‖c'.relPos t (-s) z z'‖) ^ j)⁻¹ *
      ((ε + ‖c'.relPos t (-s') z z'‖) ^ l)⁻¹‖ ≤ (ε ^ j)⁻¹ * (ε ^ l)⁻¹ := by
    intro z'
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have n1 := norm_nonneg (c'.relPos t (-s) z z')
    have n2 := norm_nonneg (c'.relPos t (-s') z z')
    have h1 : ((ε + ‖c'.relPos t (-s) z z'‖) ^ j)⁻¹ ≤ (ε ^ j)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le (by linarith) j)
    have h2 : ((ε + ‖c'.relPos t (-s') z z'‖) ^ l)⁻¹ ≤ (ε ^ l)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le (by linarith) l)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hint : Integrable (fun z' => ((ε + ‖c'.relPos t (-s) z z'‖) ^ j)⁻¹ *
      ((ε + ‖c'.relPos t (-s') z z'‖) ^ l)⁻¹) (vlasovMeasure g t) :=
    Integrable.of_bound hmeas.aestronglyMeasurable _ (ae_of_all _ hbd)
  calc ∫⁻ z', ENNReal.ofReal (((ε + ‖c'.relPos t (-s) z z'‖) ^ j)⁻¹) *
        ENNReal.ofReal (((ε + ‖c'.relPos t (-s') z z'‖) ^ l)⁻¹) ∂(vlasovMeasure g t) =
      ∫⁻ z', ENNReal.ofReal (((ε + ‖c'.relPos t (-s) z z'‖) ^ j)⁻¹ *
        ((ε + ‖c'.relPos t (-s') z z'‖) ^ l)⁻¹) ∂(vlasovMeasure g t) :=
        lintegral_congr fun z' => (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (∫ z', ((ε + ‖c'.relPos t (-s) z z'‖) ^ j)⁻¹ *
        ((ε + ‖c'.relPos t (-s') z z'‖) ^ l)⁻¹ ∂(vlasovMeasure g t)) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z' => by positivity)).symm
    _ ≤ ENNReal.ofReal (C * lScale N ^ σ * ((ε + |s - s'|) ^ (j + l - 3))⁻¹) :=
        ENNReal.ofReal_le_ofReal hb
    _ ≤ ENNReal.ofReal (max C 0 * lScale N ^ σ * ((ε + |s - s'|) ^ (j + l - 3))⁻¹) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hL : 0 ≤ lScale N ^ σ :=
          Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
        have hX : 0 ≤ ((ε + |s - s'|) ^ (j + l - 3))⁻¹ := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hL) hX
    _ = _ := ENNReal.ofReal_mul (by
        have hL : 0 ≤ lScale N ^ σ :=
          Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
        exact mul_nonneg (le_max_right _ _) hL)

/-! ### The three bounds -/

/-- `1 ≤ log N` for `N ≥ 3`. -/
theorem one_le_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have h3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact h3.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))

/-- **`eq:bj`, first bound, support radius `a m`** (rev3 L983-989 with L959; B.3.5), for each
first point `z`: `N ∫ |B^{(a)} + J^{(a)}|(z, z') dμ_t(z') ≾ m²`. Route: Tonelli in `(s, z')`, the
single-time bounds `∫ 1_{|R_{-s}| ≤ am} k_2(-s) dμ ≤ 8K(ε + 2am)` and
`∫ 1_{|R_{-s}| ≤ am} k_3(-s) dμ ≤ 8K(J + 1)` (dyadic layers, `J ≲ log N`). -/
theorem bjR_row_one (a : ℝ) (ha : 0 < a) :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ σ : ℝ, 0 < σ → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      (N : ℝ≥0∞) * ∫⁻ z', ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPairR a Cb
          (cutoffScale β N) N (mLong β κ N) t z z' +
        (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jPairR a Cb (cutoffScale β N) N
          (mLong β κ N) t z z'‖ₑ ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) ≤
        ENNReal.ofReal (Cσ * lScale N ^ σ * mLong β κ N ^ 2) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  obtain ⟨K, hK0, hset⟩ := bjR_setting ω T β c κ W n fin ϕ Cg hD χ
  obtain ⟨Cl, hCl0, hCl⟩ := log_sq_le_lScale hσ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt a (one_lt_two : (1 : ℝ) < 2)
  have hβ1 : β ≤ 1 := by linarith [hD.beta_mem.2]
  have hβ0 : 0 ≤ β := by linarith [hD.beta_mem.1]
  refine ⟨Cb * (8 * K * (1 + 2 * a)) + Cb * (8 * K * (4 + k) * Cl), 3, ?_⟩
  intro f φ hsol N hN t ht z
  obtain ⟨hprob, hφc, hmass⟩ := hset f φ hsol N (by omega) t ht
  obtain ⟨hε, hεm, hm0, hm1⟩ := bjR_scales hD.beta_mem hD.kappa_mem (N := N) (by omega)
  obtain ⟨J₀, hJ₀, hJ₀log⟩ := dyadic_count_long hβ1 hβ0 hN
  have hlog1 := one_le_log_of_three_le hN
  have hL1 : 1 ≤ lScale N ^ σ := Real.one_le_rpow (lScale_one_le (by omega)) hσ.le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set g := referenceDensity ϕ Cg W fin φ N with hgdef
  set c' := shiftCtx ω χ g f φ with hc'
  set μ := vlasovMeasure g t with hμ
  set ε := cutoffScale β N with hεdef
  set m := mLong β κ N with hmdef
  -- the dyadic count for the radius `a m`
  obtain ⟨J, hJ, -, hJmin⟩ := exists_dyadic_min hε (show 0 ≤ a * m by positivity)
  have hJle : J ≤ J₀ + k := hJmin _ (by
    calc a * m ≤ a * 1 := by gcongr
      _ ≤ 2 ^ k := by linarith [hk]
      _ ≤ 2 ^ k * (2 ^ J₀ * ε) := le_mul_of_one_le_right (by positivity) hJ₀
      _ = 2 ^ (J₀ + k) * ε := by rw [pow_add]; ring)
  have hJlog : (J : ℝ) + 1 ≤ (4 + k) * Cl * lScale N ^ σ := by
    have h1 : (J : ℝ) ≤ (J₀ : ℝ) + k := by exact_mod_cast hJle
    have h2 : Real.log N ≤ Cl * lScale N ^ σ := by
      have := hCl N (by omega); nlinarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  -- measurability
  have hφc' : Continuous fun p : ℝ × ℝ × Phase => c'.φ p.1 p.2.1 p.2.2 := hφc
  have hR := (c'.continuous_relPos_neg hφc' t z).measurable
  set q : ℕ → Phase → ℝ → ℝ := fun j z' s => if ‖c'.relPos t (-s) z z'‖ ≤ a * m then
    ((ε + ‖c'.relPos t (-s) z z'‖) ^ j)⁻¹ else 0 with hq
  have hqm : ∀ j : ℕ, Measurable (Function.uncurry fun z' s => ENNReal.ofReal (q j z' s)) :=
    fun j => (Measurable.ite (measurableSet_le hR.norm measurable_const)
      (((measurable_const.add hR.norm).pow_const j).inv) measurable_const).ennreal_ofReal
  have hPm : ∀ j : ℕ, Measurable fun z' => ∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal (q j z' s) :=
    fun j => (hqm j).lintegral_prod_right
  -- the single-time bounds, integrated in `s`
  have hsingle : ∀ j : ℕ, ∀ C : ℝ, (∀ s ∈ Set.Ioc 0 m,
      ∫⁻ z', ENNReal.ofReal (q j z' s) ∂μ ≤ ENNReal.ofReal C) →
      ∫⁻ z', (∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal (q j z' s)) ∂μ ≤ ENNReal.ofReal (m * C) := by
    intro j C h
    rw [lintegral_lintegral_swap (hqm j).aemeasurable]
    exact setLIntegral_Ioc_le_of_forall hm0.le h
  have hmassA : ∀ s ∈ Set.Ioc 0 m, ∀ ρ : ℝ, 0 ≤ ρ →
      μ {z' | ‖c'.relPos t (-s) z z'‖ ≤ ρ} ≤ ENNReal.ofReal (K * ρ ^ 3) := by
    intro s hs ρ hρ
    exact hmass (-s) (by rw [abs_neg, abs_of_pos hs.1]; linarith [hs.2]) z ρ hρ
  have h2 : ∫⁻ z', (∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal (q 2 z' s)) ∂μ ≤
      ENNReal.ofReal (m * (8 * K * (ε + 2 * (a * m)))) :=
    hsingle 2 _ fun s hs => lintegral_ite_inv_sq_le μ
      (A := fun z' => ‖c'.relPos t (-s) z z'‖)
      ((c'.continuous_relPos_snd hφc' t (-s) z).measurable.norm) (fun _ => norm_nonneg _) hε
      (by positivity) hK0 (hmassA s hs)
  have h3 : ∫⁻ z', (∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal (q 3 z' s)) ∂μ ≤
      ENNReal.ofReal (m * (8 * K * ((J : ℝ) + 1))) :=
    hsingle 3 _ fun s hs => lintegral_ite_inv_cube_le μ
      (A := fun z' => ‖c'.relPos t (-s) z z'‖)
      ((c'.continuous_relPos_snd hφc' t (-s) z).measurable.norm) (fun _ => norm_nonneg _) hε
      hK0 J hJ (hmassA s hs)
  -- assembly
  have hpt : ∀ z', ‖c'.bPairR a Cb ε N m t z z' + c'.jPairR a Cb ε N m t z z'‖ₑ ≤
      ENNReal.ofReal (Cb / N) * (∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal (q 2 z' s)) +
        ENNReal.ofReal (Cb * m / N) * (∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal (q 3 z' s)) :=
    fun z' => (eNorm_add_le _ _).trans (add_le_add
      (c'.eNorm_bPairR_le (a := a) hCb.le hε.le N hm0.le t z z')
      (c'.eNorm_jPairR_le (a := a) hCb.le hε.le N hm0.le t z z'))
  have hint : ∫⁻ z', ‖c'.bPairR a Cb ε N m t z z' + c'.jPairR a Cb ε N m t z z'‖ₑ ∂μ ≤
      ENNReal.ofReal (Cb / N) * ENNReal.ofReal (m * (8 * K * (ε + 2 * (a * m)))) +
        ENNReal.ofReal (Cb * m / N) * ENNReal.ofReal (m * (8 * K * ((J : ℝ) + 1))) := by
    calc _ ≤ ∫⁻ z', (ENNReal.ofReal (Cb / N) * (∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal (q 2 z' s)) +
          ENNReal.ofReal (Cb * m / N) * (∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal (q 3 z' s))) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (Cb / N) * (∫⁻ z', (∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal (q 2 z' s)) ∂μ) +
          ENNReal.ofReal (Cb * m / N) *
            (∫⁻ z', (∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal (q 3 z' s)) ∂μ) := by
          rw [lintegral_add_left ((hPm 2).const_mul _), lintegral_const_mul _ (hPm 2),
            lintegral_const_mul _ (hPm 3)]
      _ ≤ _ := add_le_add (mul_le_mul_right h2 _) (mul_le_mul_right h3 _)
  have hCN : (0 : ℝ) ≤ Cb / N := by positivity
  have hCmN : (0 : ℝ) ≤ Cb * m / N := by positivity
  rw [← ENNReal.ofReal_mul hCN, ← ENNReal.ofReal_mul hCmN,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hint
  refine (mul_le_mul_right hint _).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (N : ℝ) * (Cb / N * (m * (8 * K * (ε + 2 * (a * m)))) +
      Cb * m / N * (m * (8 * K * ((J : ℝ) + 1)))) =
      Cb * (m * (8 * K * (ε + 2 * (a * m)))) + Cb * m * (m * (8 * K * ((J : ℝ) + 1))) := by
    field_simp
  have i1 : Cb * (m * (8 * K * (ε + 2 * (a * m)))) ≤
      Cb * (8 * K * (1 + 2 * a)) * lScale N ^ σ * m ^ 2 := by
    have : ε + 2 * (a * m) ≤ (1 + 2 * a) * m := by nlinarith
    calc Cb * (m * (8 * K * (ε + 2 * (a * m)))) ≤ Cb * (m * (8 * K * ((1 + 2 * a) * m))) := by
          gcongr
      _ = Cb * (8 * K * (1 + 2 * a)) * 1 * m ^ 2 := by ring
      _ ≤ Cb * (8 * K * (1 + 2 * a)) * lScale N ^ σ * m ^ 2 := by gcongr
  have i2 : Cb * m * (m * (8 * K * ((J : ℝ) + 1))) ≤
      Cb * (8 * K * (4 + k) * Cl) * lScale N ^ σ * m ^ 2 := by
    calc Cb * m * (m * (8 * K * ((J : ℝ) + 1))) = Cb * (8 * K) * m ^ 2 * ((J : ℝ) + 1) := by ring
      _ ≤ Cb * (8 * K) * m ^ 2 * ((4 + k) * Cl * lScale N ^ σ) := by gcongr
      _ = _ := by ring
  rw [e]
  calc _ ≤ Cb * (8 * K * (1 + 2 * a)) * lScale N ^ σ * m ^ 2 +
        Cb * (8 * K * (4 + k) * Cl) * lScale N ^ σ * m ^ 2 := add_le_add i1 i2
    _ = _ := by ring

/-- A bound on `c ‖H(z, ·)‖²_{L²(μ)}` uniform in `z` bounds `c ‖H‖²_{row,2}`. -/
theorem mul_rowNorm_sq_le {α : Type*} [MeasurableSpace α] [Nonempty α] (μ : Measure α)
    (H : α → α → ℝ) {c X : ℝ≥0∞} (h : ∀ z, c * eLpNorm (fun z' => H z z') 2 μ ^ 2 ≤ X) :
    c * rowNorm μ H ^ 2 ≤ X := by
  unfold rowNorm
  rw [ENNReal.iSup_pow, ENNReal.mul_iSup]
  exact iSup_le h

/-- `(u X + v Y)² = u² X X + 2uv X Y + v² Y Y` with real coefficients `u, v ≥ 0` in `ℝ≥0∞`. -/
theorem ofReal_lin_sq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (X Y : ℝ≥0∞) :
    (ENNReal.ofReal u * X + ENNReal.ofReal v * Y) ^ 2 = ENNReal.ofReal (u ^ 2) * (X * X) +
      ENNReal.ofReal (2 * u * v) * (X * Y) + ENNReal.ofReal (v ^ 2) * (Y * Y) := by
  rw [ENNReal.ofReal_pow hu, ENNReal.ofReal_pow hv, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  ring

/-- `ofReal x₁ ofReal y₁ + ofReal x₂ ofReal y₂ + ofReal x₃ ofReal y₃ = ofReal (∑ xᵢ yᵢ)`. -/
theorem ofReal_combo3 {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃)
    (k₁ : 0 ≤ y₁) (k₂ : 0 ≤ y₂) (k₃ : 0 ≤ y₃) :
    ENNReal.ofReal x₁ * ENNReal.ofReal y₁ + ENNReal.ofReal x₂ * ENNReal.ofReal y₂ +
      ENNReal.ofReal x₃ * ENNReal.ofReal y₃ = ENNReal.ofReal (x₁ * y₁ + x₂ * y₂ + x₃ * y₃) := by
  rw [← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul h₂, ← ENNReal.ofReal_mul h₃,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **`eq:bj`, second bound, support radius `a m`** (rev3 L983-989 with L959; B.3.5), for each
first point `z`: `N² ‖B^{(a)}(z, ·) + J^{(a)}(z, ·)‖²_{L²(μ_t)} ≾ m³/ε²`. Route:
`‖b‖ ≤ (C/N) Q₂ + (Cm/N) Q₃` with `Q_j = ∫₀^m k_j(-s) ds` (the indicator dropped), the square
expanded, `eq:two` under Tonelli (`lintegral_mul_paths_le`), `∬ (ε + |s - s'|)^{-3} ≤ 32 m ε^{-2}`
(dyadic) and `∬ (ε + |s - s'|)^{-p} ≤ m² ε^{-p}`, `p = 1, 2`; `ε ≤ m`. -/
theorem bjR_row_two_b (a : ℝ) :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ σ : ℝ, 0 < σ → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      (N : ℝ≥0∞) ^ 2 * eLpNorm (fun z' =>
          (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPairR a Cb
            (cutoffScale β N) N (mLong β κ N) t z z' +
          (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jPairR a Cb (cutoffScale β N) N
            (mLong β κ N) t z z') 2 (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) ^ 2 ≤
        ENNReal.ofReal (Cσ * lScale N ^ σ * (mLong β κ N ^ 3 / cutoffScale β N ^ 2)) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  obtain ⟨K, -, hset⟩ := bjR_setting ω T β c κ W n fin ϕ Cg hD χ
  obtain ⟨C2, hC2, N₁, h2t⟩ := bjR_two_time ω T β c κ W n fin ϕ Cg hD χ hχ σ hσ
  refine ⟨35 * Cb ^ 2 * C2, max N₁ 3, ?_⟩
  intro f φ hsol N hN t ht z
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  obtain ⟨hprob, hφc, -⟩ := hset f φ hsol N (by omega) t ht
  obtain ⟨hε, hεm, hm0, hm1⟩ := bjR_scales hD.beta_mem hD.kappa_mem (N := N) (by omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL0 : 0 ≤ lScale N ^ σ := Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  have hTT0 := fun s s' hs0 hsm hs0' hsm' j l hj hl =>
    h2t f φ hsol N hN1 t ht s s' hs0 hsm hs0' hsm' j l hj hl z
  set g := referenceDensity ϕ Cg W fin φ N with hgdef
  set c' := shiftCtx ω χ g f φ with hc'
  set μ := vlasovMeasure g t with hμ
  set ε := cutoffScale β N with hεdef
  set m := mLong β κ N with hmdef
  have hφc' : Continuous fun p : ℝ × ℝ × Phase => c'.φ p.1 p.2.1 p.2.2 := hφc
  have hR := (c'.continuous_relPos_neg hφc' t z).measurable
  set k : ℕ → Phase → ℝ → ℝ := fun j z' s => ((ε + ‖c'.relPos t (-s) z z'‖) ^ j)⁻¹ with hk
  have hkm : ∀ j : ℕ, Measurable (Function.uncurry fun z' s => ENNReal.ofReal (k j z' s)) :=
    fun j => (((measurable_const.add hR.norm).pow_const j).inv).ennreal_ofReal
  set Q : ℕ → Phase → ℝ≥0∞ := fun j z' => ∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal (k j z' s)
    with hQ
  have hQm : ∀ j : ℕ, Measurable (Q j) := fun j => (hkm j).lintegral_prod_right
  -- pointwise bounds on the kernels
  have hite : ∀ (j : ℕ) (z' : Phase) (s : ℝ), ENNReal.ofReal
      (if ‖c'.relPos t (-s) z z'‖ ≤ a * m then ((ε + ‖c'.relPos t (-s) z z'‖) ^ j)⁻¹ else 0) ≤
      ENNReal.ofReal (k j z' s) := by
    intro j z' s
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs
    · exact le_rfl
    · have := norm_nonneg (c'.relPos t (-s) z z'); simp only [hk]; positivity
  have hpt : ∀ z', ‖c'.bPairR a Cb ε N m t z z' + c'.jPairR a Cb ε N m t z z'‖ₑ ≤
      ENNReal.ofReal (Cb / N) * Q 2 z' + ENNReal.ofReal (Cb * m / N) * Q 3 z' := by
    intro z'
    refine (eNorm_add_le _ _).trans (add_le_add
      ((c'.eNorm_bPairR_le (a := a) hCb.le hε.le N hm0.le t z z').trans ?_)
      ((c'.eNorm_jPairR_le (a := a) hCb.le hε.le N hm0.le t z z').trans ?_))
    · exact mul_le_mul_right (lintegral_mono fun s => hite 2 z' s) _
    · exact mul_le_mul_right (lintegral_mono fun s => hite 3 z' s) _
  -- two-time integrals
  have hTT : ∀ j l : ℕ, (j = 2 ∨ j = 3) → (l = 2 ∨ l = 3) → ∀ D : ℝ, 0 ≤ D →
      ∫⁻ s in Set.Ioc 0 m, (∫⁻ s' in Set.Ioc 0 m,
        ENNReal.ofReal (((ε + |s - s'|) ^ (j + l - 3))⁻¹)) ≤ ENNReal.ofReal D →
      ∫⁻ z', Q j z' * Q l z' ∂μ ≤ ENNReal.ofReal (C2 * lScale N ^ σ * D) := by
    intro j l hj hl D hD0 hD
    refine (lintegral_mul_paths_le μ (Set.Ioc 0 m) measurableSet_Ioc (hkm j) (hkm l)
      ENNReal.ofReal_ne_top _ (fun s hs s' hs' =>
        hTT0 s s' hs.1.le hs.2 hs'.1.le hs'.2 j l hj hl)).trans ?_
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ C2 * lScale N ^ σ by positivity)]
    exact mul_le_mul_right hD _
  have hXX := hTT 2 2 (Or.inl rfl) (Or.inl rfl) _ (by positivity)
    (setLIntegral_Ioc_le_of_forall hm0.le fun s _ => setLIntegral_Ioc_inv_pow_crude hε hm0.le 1)
  have hXY := hTT 2 3 (Or.inl rfl) (Or.inr rfl) _ (by positivity)
    (setLIntegral_Ioc_le_of_forall hm0.le fun s _ => setLIntegral_Ioc_inv_pow_crude hε hm0.le 2)
  have hYY := hTT 3 3 (Or.inr rfl) (Or.inr rfl) _ (by positivity)
    (setLIntegral_Ioc_le_of_forall hm0.le fun s hs => setLIntegral_Ioc_inv_cube_le hε hs)
  -- assembly
  have hbm := ((c'.stronglyMeasurable_bjPairR hφc' a Cb ε N hm0.le t z).2).aestronglyMeasurable
    (μ := μ)
  rw [eLpNorm_two_sq μ _ hbm]
  have hCN : (0 : ℝ) ≤ Cb / N := by positivity
  have hCmN : (0 : ℝ) ≤ Cb * m / N := by positivity
  have hint : ∫⁻ z', ‖c'.bPairR a Cb ε N m t z z' + c'.jPairR a Cb ε N m t z z'‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal ((Cb / N) ^ 2 * (C2 * lScale N ^ σ * (m * (m * (ε ^ 1)⁻¹))) +
        (2 * (Cb / N) * (Cb * m / N)) * (C2 * lScale N ^ σ * (m * (m * (ε ^ 2)⁻¹))) +
        (Cb * m / N) ^ 2 * (C2 * lScale N ^ σ * (m * (32 * (ε ^ 2)⁻¹)))) := by
    calc _ ≤ ∫⁻ z', (ENNReal.ofReal (Cb / N) * Q 2 z' + ENNReal.ofReal (Cb * m / N) * Q 3 z') ^ 2
          ∂μ := lintegral_mono fun z' => pow_le_pow_left₀ (by positivity) (hpt z') 2
      _ = ∫⁻ z', (ENNReal.ofReal ((Cb / N) ^ 2) * (Q 2 z' * Q 2 z') +
          ENNReal.ofReal (2 * (Cb / N) * (Cb * m / N)) * (Q 2 z' * Q 3 z') +
          ENNReal.ofReal ((Cb * m / N) ^ 2) * (Q 3 z' * Q 3 z')) ∂μ :=
          lintegral_congr fun z' => ofReal_lin_sq hCN hCmN _ _
      _ = ENNReal.ofReal ((Cb / N) ^ 2) * (∫⁻ z', Q 2 z' * Q 2 z' ∂μ) +
          ENNReal.ofReal (2 * (Cb / N) * (Cb * m / N)) * (∫⁻ z', Q 2 z' * Q 3 z' ∂μ) +
          ENNReal.ofReal ((Cb * m / N) ^ 2) * (∫⁻ z', Q 3 z' * Q 3 z' ∂μ) := by
          have mm22 : Measurable fun z' => Q 2 z' * Q 2 z' := (hQm 2).mul (hQm 2)
          have mm23 : Measurable fun z' => Q 2 z' * Q 3 z' := (hQm 2).mul (hQm 3)
          have mm33 : Measurable fun z' => Q 3 z' * Q 3 z' := (hQm 3).mul (hQm 3)
          have m1 : Measurable fun z' => ENNReal.ofReal ((Cb / N) ^ 2) * (Q 2 z' * Q 2 z') :=
            ((hQm 2).mul (hQm 2)).const_mul _
          have m2 : Measurable fun z' =>
              ENNReal.ofReal (2 * (Cb / N) * (Cb * m / N)) * (Q 2 z' * Q 3 z') :=
            ((hQm 2).mul (hQm 3)).const_mul _
          have m12 : Measurable fun z' => ENNReal.ofReal ((Cb / N) ^ 2) * (Q 2 z' * Q 2 z') +
              ENNReal.ofReal (2 * (Cb / N) * (Cb * m / N)) * (Q 2 z' * Q 3 z') := m1.add m2
          rw [lintegral_add_left m12, lintegral_add_left m1,
            lintegral_const_mul _ mm22, lintegral_const_mul _ mm23, lintegral_const_mul _ mm33]
      _ ≤ _ := by
          rw [← ofReal_combo3 (by positivity) (by positivity) (by positivity) (by positivity)
            (by positivity) (by positivity)]
          gcongr
  refine (mul_le_mul_right hint _).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (N : ℝ) ^ 2 * ((Cb / N) ^ 2 * (C2 * lScale N ^ σ * (m * (m * (ε ^ 1)⁻¹))) +
        (2 * (Cb / N) * (Cb * m / N)) * (C2 * lScale N ^ σ * (m * (m * (ε ^ 2)⁻¹))) +
        (Cb * m / N) ^ 2 * (C2 * lScale N ^ σ * (m * (32 * (ε ^ 2)⁻¹)))) =
      Cb ^ 2 * C2 * lScale N ^ σ * (m ^ 2 / ε + 34 * (m ^ 3 / ε ^ 2)) := by
    field_simp; ring
  have hm2 : m ^ 2 / ε ≤ m ^ 3 / ε ^ 2 := by
    have : m ^ 3 / ε ^ 2 - m ^ 2 / ε = m ^ 2 * (m - ε) / ε ^ 2 := by
      field_simp
    have h0 : 0 ≤ m ^ 2 * (m - ε) / ε ^ 2 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hεm)) (sq_nonneg _)
    linarith
  rw [e]
  have hX : 0 ≤ Cb ^ 2 * C2 * lScale N ^ σ := by positivity
  calc Cb ^ 2 * C2 * lScale N ^ σ * (m ^ 2 / ε + 34 * (m ^ 3 / ε ^ 2)) ≤
      Cb ^ 2 * C2 * lScale N ^ σ * (m ^ 3 / ε ^ 2 + 34 * (m ^ 3 / ε ^ 2)) := by gcongr
    _ = _ := by ring

/-- **`eq:bj`, third bound, support radius `a m`** (rev3 L983-989 with L959; B.3.5), for each
first point `z`: `N² ‖B^{(a)}(z, ·)‖²_{L²(μ_t)} ≾ m`. Route: `‖B‖ ≤ (C/N) Q₂`, `eq:two` with
`j = l = 2` under Tonelli and `∬_{[0,m]²} (ε + |s - s'|)^{-1} ≤ 4 m (J + 1) ≲ m log N` (dyadic
layers in `|s - s'|`); `log N ≲ L^{σ/2}`. -/
theorem bjR_row_two_B (a : ℝ) :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ σ : ℝ, 0 < σ → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      (N : ℝ≥0∞) ^ 2 * eLpNorm (fun z' =>
          (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPairR a Cb
            (cutoffScale β N) N (mLong β κ N) t z z') 2
          (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) ^ 2 ≤
        ENNReal.ofReal (Cσ * lScale N ^ σ * mLong β κ N) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  have hσ2 : 0 < σ / 2 := by positivity
  obtain ⟨K, -, hset⟩ := bjR_setting ω T β c κ W n fin ϕ Cg hD χ
  obtain ⟨C2, hC2, N₁, h2t⟩ := bjR_two_time ω T β c κ W n fin ϕ Cg hD χ hχ (σ / 2) hσ2
  obtain ⟨Cl, hCl0, hCl⟩ := log_sq_le_lScale hσ2
  have hβ1 : β ≤ 1 := by linarith [hD.beta_mem.2]
  have hβ0 : 0 ≤ β := by linarith [hD.beta_mem.1]
  refine ⟨16 * Cb ^ 2 * C2 * Cl, max N₁ 3, ?_⟩
  intro f φ hsol N hN t ht z
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  obtain ⟨hprob, hφc, -⟩ := hset f φ hsol N (by omega) t ht
  obtain ⟨hε, hεm, hm0, hm1⟩ := bjR_scales hD.beta_mem hD.kappa_mem (N := N) (by omega)
  obtain ⟨J₀, hJ₀, hJ₀log⟩ := dyadic_count_long hβ1 hβ0 hN3
  have hlog1 := one_le_log_of_three_le hN3
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < lScale N := lt_of_lt_of_le one_pos (lScale_one_le (by omega))
  have hL0 : 0 ≤ lScale N ^ (σ / 2) := (Real.rpow_pos_of_pos hLpos _).le
  have hTT0 := fun s s' hs0 hsm hs0' hsm' j l hj hl =>
    h2t f φ hsol N hN1 t ht s s' hs0 hsm hs0' hsm' j l hj hl z
  set g := referenceDensity ϕ Cg W fin φ N with hgdef
  set c' := shiftCtx ω χ g f φ with hc'
  set μ := vlasovMeasure g t with hμ
  set ε := cutoffScale β N with hεdef
  set m := mLong β κ N with hmdef
  have hφc' : Continuous fun p : ℝ × ℝ × Phase => c'.φ p.1 p.2.1 p.2.2 := hφc
  have hR := (c'.continuous_relPos_neg hφc' t z).measurable
  set k : Phase → ℝ → ℝ := fun z' s => ((ε + ‖c'.relPos t (-s) z z'‖) ^ 2)⁻¹ with hk
  have hkm : Measurable (Function.uncurry fun z' s => ENNReal.ofReal (k z' s)) :=
    (((measurable_const.add hR.norm).pow_const 2).inv).ennreal_ofReal
  set Q : Phase → ℝ≥0∞ := fun z' => ∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal (k z' s) with hQ
  have hQm : Measurable Q := hkm.lintegral_prod_right
  have hpt : ∀ z', ‖c'.bPairR a Cb ε N m t z z'‖ₑ ≤ ENNReal.ofReal (Cb / N) * Q z' := by
    intro z'
    refine (c'.eNorm_bPairR_le (a := a) hCb.le hε.le N hm0.le t z z').trans
      (mul_le_mul_right (lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_) _)
    split_ifs
    · exact le_rfl
    · have := norm_nonneg (c'.relPos t (-s) z z'); simp only [hk]; positivity
  have hJm : m ≤ 2 ^ J₀ * ε := hm1.trans hJ₀
  have hXX : ∫⁻ z', Q z' * Q z' ∂μ ≤
      ENNReal.ofReal (C2 * lScale N ^ (σ / 2) * (m * (4 * ((J₀ : ℝ) + 1)))) := by
    refine (lintegral_mul_paths_le μ (Set.Ioc 0 m) measurableSet_Ioc hkm hkm
      ENNReal.ofReal_ne_top _ (fun s hs s' hs' =>
        hTT0 s s' hs.1.le hs.2 hs'.1.le hs'.2 2 2 (Or.inl rfl) (Or.inl rfl))).trans ?_
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ C2 * lScale N ^ (σ / 2) by positivity)]
    exact mul_le_mul_right (setLIntegral_Ioc_le_of_forall hm0.le fun s hs =>
      setLIntegral_Ioc_inv_le hε hs J₀ hJm) _
  have hbm := ((c'.stronglyMeasurable_bjPairR hφc' a Cb ε N hm0.le t z).1).aestronglyMeasurable
    (μ := μ)
  rw [eLpNorm_two_sq μ _ hbm]
  have hCN : (0 : ℝ) ≤ Cb / N := by positivity
  have hint : ∫⁻ z', ‖c'.bPairR a Cb ε N m t z z'‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal ((Cb / N) ^ 2 * (C2 * lScale N ^ (σ / 2) * (m * (4 * ((J₀ : ℝ) + 1))))) := by
    have mm : Measurable fun z' => Q z' * Q z' := hQm.mul hQm
    calc _ ≤ ∫⁻ z', (ENNReal.ofReal (Cb / N) * Q z') ^ 2 ∂μ :=
          lintegral_mono fun z' => pow_le_pow_left₀ (by positivity) (hpt z') 2
      _ = ∫⁻ z', ENNReal.ofReal ((Cb / N) ^ 2) * (Q z' * Q z') ∂μ := by
          refine lintegral_congr fun z' => ?_
          rw [ENNReal.ofReal_pow hCN]; ring
      _ = ENNReal.ofReal ((Cb / N) ^ 2) * ∫⁻ z', Q z' * Q z' ∂μ := lintegral_const_mul _ mm
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right hXX _
  refine (mul_le_mul_right hint _).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (N : ℝ) ^ 2 * ((Cb / N) ^ 2 * (C2 * lScale N ^ (σ / 2) * (m * (4 * ((J₀ : ℝ) + 1))))) =
      4 * Cb ^ 2 * C2 * lScale N ^ (σ / 2) * m * ((J₀ : ℝ) + 1) := by
    field_simp
  have hlog : (J₀ : ℝ) + 1 ≤ 4 * (Cl * lScale N ^ (σ / 2)) := by
    have := hCl N (by omega); nlinarith
  have hLL : lScale N ^ (σ / 2) * lScale N ^ (σ / 2) = lScale N ^ σ := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  rw [e]
  calc 4 * Cb ^ 2 * C2 * lScale N ^ (σ / 2) * m * ((J₀ : ℝ) + 1) ≤
      4 * Cb ^ 2 * C2 * lScale N ^ (σ / 2) * m * (4 * (Cl * lScale N ^ (σ / 2))) := by gcongr
    _ = 16 * Cb ^ 2 * C2 * Cl * (lScale N ^ (σ / 2) * lScale N ^ (σ / 2)) * m := by ring
    _ = _ := by rw [hLL]

end CoulombCutoff
