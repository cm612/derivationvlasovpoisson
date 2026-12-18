module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Dyadic chaining for continuous paths on `[0,T]` (infrastructure I7)

Auxiliary lemmas for `CoulombCutoff.modulus_of_kolmogorov` (node B.I7.3).

* `dyadicPt hT m k = k T 2^{-m}` (projected to `[0,T]`) and `dyadicIdx T m t = ⌊t 2^m / T⌋₊`,
  the index of the dyadic point of level `m` immediately left of `t`;
* `chaining_bound` (deterministic): if a continuous path `f : C([0,T], H)` has all increments
  between consecutive dyadic points of level `m ≥ m₀` bounded by `ρ^m` (`0 ≤ ρ < 1`), then
  `‖f t - f s‖ ≤ 2 ρ^{m₀} / (1 - ρ)` whenever `|t - s| ≤ T 2^{-m₀}`
  (Kallenberg, Foundations of Modern Probability, proof of Thm 4.23; Revuz–Yor, Thm I.2.1);
* `meas_lt_norm_sub_le` (Markov's inequality for an increment) and `meas_dyadic_tail_le`
  (union bound over all dyadic increments of level `≥ m₀`, under the Kolmogorov moment bound).

The chaining runs through the left dyadic approximations `π_m t = dyadicPt m (dyadicIdx m t)`:
`π_m t` and `π_{m+1} t` are equal or consecutive at level `m + 1`, `π_m t → t`, and for
`|t - s| ≤ T 2^{-m₀}` the points `π_{m₀} s`, `π_{m₀} t` are equal or consecutive at level `m₀`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- The dyadic point `k T 2^{-m}` of `[0,T]` (projected to `[0,T]`, which only matters for
`k > 2^m`). -/
noncomputable def dyadicPt {T : ℝ} (hT : 0 ≤ T) (m k : ℕ) : Set.Icc (0 : ℝ) T :=
  Set.projIcc 0 T hT (k * T / 2 ^ m)

/-- The index `⌊t 2^m / T⌋₊` of the dyadic point of level `m` immediately left of `t`. -/
noncomputable def dyadicIdx (T : ℝ) (m : ℕ) (t : Set.Icc (0 : ℝ) T) : ℕ :=
  ⌊(t : ℝ) * 2 ^ m / T⌋₊

/-- For `k ≤ 2^m` the dyadic point is `k T 2^{-m}`. -/
theorem dyadicPt_coe {T : ℝ} (hT : 0 < T) {m k : ℕ} (hk : k ≤ 2 ^ m) :
    (dyadicPt hT.le m k : ℝ) = k * T / 2 ^ m := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hk' : (k : ℝ) ≤ 2 ^ m := by exact_mod_cast hk
  have hmem : (k : ℝ) * T / 2 ^ m ∈ Set.Icc (0 : ℝ) T := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ h2]
    nlinarith
  simp [dyadicPt, Set.projIcc_of_mem hT.le hmem]

/-- `dyadicPt (m+1) (2k) = dyadicPt m k`. -/
theorem dyadicPt_two_mul {T : ℝ} (hT : 0 ≤ T) (m k : ℕ) :
    dyadicPt hT (m + 1) (2 * k) = dyadicPt hT m k := by
  unfold dyadicPt
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

/-- The dyadic index of level `m` is at most `2^m`. -/
theorem dyadicIdx_le {T : ℝ} (hT : 0 < T) (m : ℕ) (t : Set.Icc (0 : ℝ) T) :
    dyadicIdx T m t ≤ 2 ^ m := by
  unfold dyadicIdx
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ hT]
  push_cast
  have := t.2.2
  have h2 : (0 : ℝ) ≤ 2 ^ m := by positivity
  nlinarith

/-- The left dyadic approximation of level `m` is within `T 2^{-m}` of `t`. -/
theorem abs_sub_dyadicPt_dyadicIdx_le {T : ℝ} (hT : 0 < T) (m : ℕ) (t : Set.Icc (0 : ℝ) T) :
    |(t : ℝ) - dyadicPt hT.le m (dyadicIdx T m t)| ≤ T / 2 ^ m := by
  rw [dyadicPt_coe hT (dyadicIdx_le hT m t)]
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hx0 : 0 ≤ (t : ℝ) * 2 ^ m / T := div_nonneg (mul_nonneg t.2.1 h2.le) hT.le
  have hlo : (dyadicIdx T m t : ℝ) ≤ (t : ℝ) * 2 ^ m / T := Nat.floor_le hx0
  have hhi : (t : ℝ) * 2 ^ m / T < dyadicIdx T m t + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hT] at hlo
  rw [div_lt_iff₀ hT] at hhi
  have key : (t : ℝ) - dyadicIdx T m t * T / 2 ^ m = ((t : ℝ) * 2 ^ m - dyadicIdx T m t * T) / 2 ^ m := by
    field_simp
  rw [key, abs_div, abs_of_pos h2, div_le_div_iff_of_pos_right h2, abs_le]
  constructor <;> nlinarith

/-- The dyadic index of level `m + 1` is twice that of level `m`, or one more. -/
theorem dyadicIdx_succ {T : ℝ} (hT : 0 < T) (m : ℕ) (t : Set.Icc (0 : ℝ) T) :
    dyadicIdx T (m + 1) t = 2 * dyadicIdx T m t ∨
      dyadicIdx T (m + 1) t = 2 * dyadicIdx T m t + 1 := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  set x : ℝ := (t : ℝ) * 2 ^ m / T with hx
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg t.2.1 h2.le) hT.le
  have hx' : (t : ℝ) * 2 ^ (m + 1) / T = 2 * x := by rw [hx, pow_succ]; ring
  have hlo : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hhi : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one _
  have h1 : 2 * ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h3 : ⌊2 * x⌋₊ < 2 * ⌊x⌋₊ + 2 :=
    (Nat.floor_lt (by linarith)).2 (by push_cast; linarith)
  unfold dyadicIdx
  rw [hx', ← hx]
  omega

/-- If `s ≤ t ≤ s + T 2^{-m}`, the dyadic indices of level `m` of `s` and `t` are equal or
consecutive. -/
theorem dyadicIdx_adjacent {T : ℝ} (hT : 0 < T) (m : ℕ) {s t : Set.Icc (0 : ℝ) T}
    (hst : (s : ℝ) ≤ t) (h : (t : ℝ) - s ≤ T / 2 ^ m) :
    dyadicIdx T m t = dyadicIdx T m s ∨ dyadicIdx T m t = dyadicIdx T m s + 1 := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hs0 : 0 ≤ (s : ℝ) * 2 ^ m / T := div_nonneg (mul_nonneg s.2.1 h2.le) hT.le
  have hle : (s : ℝ) * 2 ^ m / T ≤ (t : ℝ) * 2 ^ m / T := by gcongr
  have hle' : (t : ℝ) * 2 ^ m / T ≤ (s : ℝ) * 2 ^ m / T + 1 := by
    rw [div_add_one hT.ne', div_le_div_iff_of_pos_right hT]
    rw [le_div_iff₀ h2] at h
    nlinarith
  have h1 : dyadicIdx T m s ≤ dyadicIdx T m t := Nat.floor_mono hle
  have h3 : dyadicIdx T m t ≤ dyadicIdx T m s + 1 := by
    unfold dyadicIdx
    rw [← Nat.floor_add_one hs0]
    exact Nat.floor_mono hle'
  omega

/-- The left dyadic approximations converge to the point. -/
theorem tendsto_dyadicPt_dyadicIdx {T : ℝ} (hT : 0 < T) (m₀ : ℕ) (t : Set.Icc (0 : ℝ) T) :
    Tendsto (fun j : ℕ => dyadicPt hT.le (j + m₀) (dyadicIdx T (j + m₀) t)) atTop (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun j : ℕ => T / 2 ^ (j + m₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat m₀))
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hlim
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  exact abs_sub_dyadicPt_dyadicIdx_le hT _ t

/-- A continuous path is within `ρ^{m₀+1} / (1 - ρ)` of its left dyadic approximation of level
`m₀`, if all its dyadic increments of level `m > m₀` are at most `ρ^m`. -/
theorem norm_sub_dyadic_approx_le {H : Type*} [NormedAddCommGroup H] {T : ℝ} (hT : 0 < T)
    (f : C(Set.Icc (0 : ℝ) T, H)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m₀ : ℕ)
    (hinc : ∀ m, m₀ ≤ m → ∀ k, k < 2 ^ m →
      ‖f (dyadicPt hT.le m (k + 1)) - f (dyadicPt hT.le m k)‖ ≤ ρ ^ m)
    (t : Set.Icc (0 : ℝ) T) :
    ‖f t - f (dyadicPt hT.le m₀ (dyadicIdx T m₀ t))‖ ≤ ρ ^ (m₀ + 1) / (1 - ρ) := by
  set a : ℕ → H := fun j => f (dyadicPt hT.le (j + m₀) (dyadicIdx T (j + m₀) t)) with ha
  have hstep : ∀ j, dist (a j) (a (j + 1)) ≤ ρ ^ (m₀ + 1) * ρ ^ j := by
    intro j
    have hpow : ρ ^ (m₀ + 1) * ρ ^ j = ρ ^ (j + m₀ + 1) := by rw [← pow_add]; ring_nf
    rw [hpow]
    have hj : j + 1 + m₀ = j + m₀ + 1 := by ring
    simp only [ha, hj]
    rcases dyadicIdx_succ hT (j + m₀) t with h | h
    · rw [h, dyadicPt_two_mul, dist_self]
      exact pow_nonneg hρ0 _
    · rw [h, dist_comm, dist_eq_norm]
      have hle := dyadicIdx_le hT (j + m₀ + 1) t
      rw [h] at hle
      have := hinc (j + m₀ + 1) (by omega) (2 * dyadicIdx T (j + m₀) t) (by omega)
      rwa [dyadicPt_two_mul] at this
  have hlim : Tendsto a atTop (𝓝 (f t)) :=
    (f.continuous.tendsto t).comp (tendsto_dyadicPt_dyadicIdx hT m₀ t)
  have := dist_le_of_le_geometric_of_tendsto₀ ρ (ρ ^ (m₀ + 1)) hρ1 hstep hlim
  rw [dist_comm, dist_eq_norm] at this
  simpa [ha] using this

/-- **Deterministic chaining** (Kallenberg Thm 4.23 proof; Revuz–Yor Thm I.2.1): if all dyadic
increments of level `m ≥ m₀` of a continuous path are at most `ρ^m` (`0 ≤ ρ < 1`), then
`‖f t - f s‖ ≤ 2 ρ^{m₀} / (1 - ρ)` whenever `|t - s| ≤ T 2^{-m₀}`. -/
theorem chaining_bound {H : Type*} [NormedAddCommGroup H] {T : ℝ} (hT : 0 < T)
    (f : C(Set.Icc (0 : ℝ) T, H)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m₀ : ℕ)
    (hinc : ∀ m, m₀ ≤ m → ∀ k, k < 2 ^ m →
      ‖f (dyadicPt hT.le m (k + 1)) - f (dyadicPt hT.le m k)‖ ≤ ρ ^ m)
    (s t : Set.Icc (0 : ℝ) T) (hst : |(t : ℝ) - s| ≤ T / 2 ^ m₀) :
    ‖f t - f s‖ ≤ 2 * ρ ^ m₀ / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  have hfin : ρ ^ (m₀ + 1) / (1 - ρ) + ρ ^ m₀ + ρ ^ (m₀ + 1) / (1 - ρ) ≤
      2 * ρ ^ m₀ / (1 - ρ) := by
    have hp : ρ ^ (m₀ + 1) ≤ ρ ^ m₀ := pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_succ m₀)
    rw [div_add' _ _ _ h1ρ.ne', ← add_div, div_le_div_iff_of_pos_right h1ρ]
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hρ1.le (pow_nonneg hρ0 m₀)]
  -- the case `s ≤ t`
  have key : ∀ s t : Set.Icc (0 : ℝ) T, (s : ℝ) ≤ t → (t : ℝ) - s ≤ T / 2 ^ m₀ →
      ‖f t - f s‖ ≤ 2 * ρ ^ m₀ / (1 - ρ) := by
    intro s t hle h
    set ps := f (dyadicPt hT.le m₀ (dyadicIdx T m₀ s))
    set pt := f (dyadicPt hT.le m₀ (dyadicIdx T m₀ t))
    have hs := norm_sub_dyadic_approx_le hT f hρ0 hρ1 m₀ hinc s
    have ht := norm_sub_dyadic_approx_le hT f hρ0 hρ1 m₀ hinc t
    have hmid : ‖pt - ps‖ ≤ ρ ^ m₀ := by
      rcases dyadicIdx_adjacent hT m₀ hle h with he | he
      · simp only [pt, ps, he, sub_self, norm_zero]
        exact pow_nonneg hρ0 _
      · have hk := dyadicIdx_le hT m₀ t
        simp only [pt, ps, he]
        exact hinc m₀ le_rfl _ (by omega)
    calc ‖f t - f s‖ = ‖(f t - pt) + (pt - ps) + (ps - f s)‖ := by abel_nf
      _ ≤ ‖f t - pt‖ + ‖pt - ps‖ + ‖ps - f s‖ := norm_add₃_le
      _ ≤ ρ ^ (m₀ + 1) / (1 - ρ) + ρ ^ m₀ + ρ ^ (m₀ + 1) / (1 - ρ) := by
          rw [norm_sub_rev ps]
          gcongr
      _ ≤ 2 * ρ ^ m₀ / (1 - ρ) := hfin
  rcases le_total (s : ℝ) t with hle | hle
  · exact key s t hle (le_trans (le_abs_self _) hst)
  · rw [norm_sub_rev]
    exact key t s hle (by rw [abs_sub_comm] at hst; exact le_trans (le_abs_self _) hst)

/-- **Markov's inequality for an increment**: if `E ‖Y(t) - Y(s)‖^a ≤ B` (lower integral), the
probability that the increment exceeds `c > 0` is at most `B / c^a`. -/
theorem meas_lt_norm_sub_le {H : Type*} [NormedAddCommGroup H] {T : ℝ}
    [MeasurableSpace C(Set.Icc (0 : ℝ) T, H)] [OpensMeasurableSpace C(Set.Icc (0 : ℝ) T, H)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → C(Set.Icc (0 : ℝ) T, H)}
    (hY : Measurable Y) {a c B : ℝ} (ha : 0 < a) (hc : 0 < c) (s t : Set.Icc (0 : ℝ) T)
    (h : ∫⁻ ω, ENNReal.ofReal (‖Y ω t - Y ω s‖ ^ a) ∂μ ≤ ENNReal.ofReal B) :
    μ {ω | c < ‖Y ω t - Y ω s‖} ≤ ENNReal.ofReal (B / c ^ a) := by
  have hcont : Continuous fun f : C(Set.Icc (0 : ℝ) T, H) => ENNReal.ofReal (‖f t - f s‖ ^ a) :=
    ENNReal.continuous_ofReal.comp
      (((continuous_eval_const t).sub (continuous_eval_const s)).norm.rpow_const
        fun _ => Or.inr ha.le)
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (‖Y ω t - Y ω s‖ ^ a)) μ :=
    (hcont.measurable.comp hY).aemeasurable
  have hpos : 0 < c ^ a := Real.rpow_pos_of_pos hc a
  have hsub : {ω | c < ‖Y ω t - Y ω s‖} ⊆
      {ω | ENNReal.ofReal (c ^ a) ≤ ENNReal.ofReal (‖Y ω t - Y ω s‖ ^ a)} := fun ω hω =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hc.le (le_of_lt hω) ha.le)
  calc μ {ω | c < ‖Y ω t - Y ω s‖}
      ≤ μ {ω | ENNReal.ofReal (c ^ a) ≤ ENNReal.ofReal (‖Y ω t - Y ω s‖ ^ a)} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal B / ENNReal.ofReal (c ^ a) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hpos))
          (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact (mul_meas_ge_le_lintegral₀ hmeas _).trans h
    _ = ENNReal.ofReal (B / c ^ a) := (ENNReal.ofReal_div_of_pos hpos).symm

/-- **Union bound at one dyadic level**: under the Kolmogorov moment bound, the probability that
some increment between consecutive dyadic points of level `m` exceeds `ρ^m` is at most
`2^m C (T 2^{-m})^{1+b} / ρ^{m a}`. -/
theorem meas_dyadic_level_le {H : Type*} [NormedAddCommGroup H] {T : ℝ} (hT : 0 < T)
    [MeasurableSpace C(Set.Icc (0 : ℝ) T, H)] [OpensMeasurableSpace C(Set.Icc (0 : ℝ) T, H)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → C(Set.Icc (0 : ℝ) T, H)}
    (hY : Measurable Y) {a b C : ℝ} (ha : 0 < a)
    (hkol : ∀ s t : Set.Icc (0 : ℝ) T,
      ∫⁻ ω, ENNReal.ofReal (‖Y ω t - Y ω s‖ ^ a) ∂μ ≤
        ENNReal.ofReal (C * |(t : ℝ) - s| ^ (1 + b)))
    {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    μ {ω | ∃ k < 2 ^ m, ρ ^ m < ‖Y ω (dyadicPt hT.le m (k + 1)) - Y ω (dyadicPt hT.le m k)‖} ≤
      ENNReal.ofReal (2 ^ m * (C * (T / 2 ^ m) ^ (1 + b) / (ρ ^ m) ^ a)) := by
  have hset : {ω | ∃ k < 2 ^ m,
      ρ ^ m < ‖Y ω (dyadicPt hT.le m (k + 1)) - Y ω (dyadicPt hT.le m k)‖} =
      ⋃ k ∈ Finset.range (2 ^ m),
        {ω | ρ ^ m < ‖Y ω (dyadicPt hT.le m (k + 1)) - Y ω (dyadicPt hT.le m k)‖} := by
    ext ω; simp
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (2 ^ m),
      μ {ω | ρ ^ m < ‖Y ω (dyadicPt hT.le m (k + 1)) - Y ω (dyadicPt hT.le m k)‖} ≤
        ENNReal.ofReal (C * (T / 2 ^ m) ^ (1 + b) / (ρ ^ m) ^ a) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hdiff : |(dyadicPt hT.le m (k + 1) : ℝ) - dyadicPt hT.le m k| = T / 2 ^ m := by
      rw [dyadicPt_coe hT (by omega), dyadicPt_coe hT hk.le]
      rw [show ((k + 1 : ℕ) : ℝ) * T / 2 ^ m - k * T / 2 ^ m = T / 2 ^ m by push_cast; ring]
      exact abs_of_pos (by positivity)
    have := hkol (dyadicPt hT.le m k) (dyadicPt hT.le m (k + 1))
    rw [hdiff] at this
    exact meas_lt_norm_sub_le hY ha (pow_pos hρ m) _ _ this
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  norm_cast

/-- The level bound in closed form: with `ρ = 2^{-b/(2a)}`,
`2^m C (T 2^{-m})^{1+b} / ρ^{m a} = C T^{1+b} (2^{-b/2})^m`. -/
theorem dyadic_level_bound_eq {a b C T : ℝ} (ha : 0 < a) (hT : 0 < T) (m : ℕ) :
    2 ^ m * (C * (T / 2 ^ m) ^ (1 + b) / (((2 : ℝ) ^ (-(b / (2 * a)))) ^ m) ^ a) =
      C * T ^ (1 + b) * ((2 : ℝ) ^ (-(b / 2))) ^ m := by
  have h2 : (0 : ℝ) < 2 := two_pos
  rw [Real.div_rpow hT.le (by positivity)]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(b / (2 * a)))) m, ← Real.rpow_mul h2.le,
    ← Real.rpow_mul h2.le, ← Real.rpow_natCast ((2 : ℝ) ^ (-(b / 2))) m,
    ← Real.rpow_mul h2.le, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul h2.le]
  have e : (2 : ℝ) ^ (m : ℝ) / 2 ^ ((m : ℝ) * (1 + b)) / 2 ^ (-(b / (2 * a)) * m * a) =
      2 ^ (-(b / 2) * m) := by
    rw [← Real.rpow_sub h2, ← Real.rpow_sub h2]
    congr 1
    field_simp
    ring
  calc (2 : ℝ) ^ (m : ℝ) * (C * (T ^ (1 + b) / 2 ^ ((m : ℝ) * (1 + b))) /
        2 ^ (-(b / (2 * a)) * m * a))
      = C * T ^ (1 + b) * ((2 : ℝ) ^ (m : ℝ) / 2 ^ ((m : ℝ) * (1 + b)) /
          2 ^ (-(b / (2 * a)) * m * a)) := by ring
    _ = C * T ^ (1 + b) * 2 ^ (-(b / 2) * m) := by rw [e]

/-- **Union bound over the levels `m ≥ m₀`**: with `ρ = 2^{-b/(2a)}` and `θ = 2^{-b/2}`, the
probability that some dyadic increment of some level `m ≥ m₀` exceeds `ρ^m` is at most
`C T^{1+b} θ^{m₀} / (1 - θ)`. -/
theorem meas_dyadic_tail_le {H : Type*} [NormedAddCommGroup H] {T : ℝ} (hT : 0 < T)
    [MeasurableSpace C(Set.Icc (0 : ℝ) T, H)] [OpensMeasurableSpace C(Set.Icc (0 : ℝ) T, H)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → C(Set.Icc (0 : ℝ) T, H)}
    (hY : Measurable Y) {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)
    (hkol : ∀ s t : Set.Icc (0 : ℝ) T,
      ∫⁻ ω, ENNReal.ofReal (‖Y ω t - Y ω s‖ ^ a) ∂μ ≤
        ENNReal.ofReal (C * |(t : ℝ) - s| ^ (1 + b)))
    (m₀ : ℕ) :
    μ {ω | ∃ m, m₀ ≤ m ∧ ∃ k < 2 ^ m, ((2 : ℝ) ^ (-(b / (2 * a)))) ^ m <
        ‖Y ω (dyadicPt hT.le m (k + 1)) - Y ω (dyadicPt hT.le m k)‖} ≤
      ENNReal.ofReal (C * T ^ (1 + b) * ((2 : ℝ) ^ (-(b / 2))) ^ m₀ /
        (1 - (2 : ℝ) ^ (-(b / 2)))) := by
  set ρ : ℝ := (2 : ℝ) ^ (-(b / (2 * a))) with hρ
  set θ : ℝ := (2 : ℝ) ^ (-(b / 2)) with hθ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [half_pos hb])
  set c : ℝ := C * T ^ (1 + b) with hcdef
  have hc : 0 ≤ c := mul_nonneg hC (Real.rpow_nonneg hT.le _)
  have hsub : {ω | ∃ m, m₀ ≤ m ∧ ∃ k < 2 ^ m,
      ρ ^ m < ‖Y ω (dyadicPt hT.le m (k + 1)) - Y ω (dyadicPt hT.le m k)‖} ⊆
      ⋃ j : ℕ, {ω | ∃ k < 2 ^ (j + m₀), ρ ^ (j + m₀) <
        ‖Y ω (dyadicPt hT.le (j + m₀) (k + 1)) - Y ω (dyadicPt hT.le (j + m₀) k)‖} := by
    rintro ω ⟨m, hm, hk⟩
    refine Set.mem_iUnion.2 ⟨m - m₀, ?_⟩
    rw [Nat.sub_add_cancel hm]
    exact hk
  have hsum : Summable fun j : ℕ => c * θ ^ (j + m₀) :=
    ((summable_geometric_of_lt_one hθ0.le hθ1).mul_left (c * θ ^ m₀)).congr
      fun j => by ring
  have htsum : ∑' j : ℕ, c * θ ^ (j + m₀) = c * θ ^ m₀ / (1 - θ) := by
    rw [show (fun j : ℕ => c * θ ^ (j + m₀)) = fun j => c * θ ^ m₀ * θ ^ j from
      funext fun j => by ring, tsum_mul_left, tsum_geometric_of_lt_one hθ0.le hθ1,
      div_eq_mul_inv]
  calc _ ≤ μ (⋃ j : ℕ, {ω | ∃ k < 2 ^ (j + m₀), ρ ^ (j + m₀) <
        ‖Y ω (dyadicPt hT.le (j + m₀) (k + 1)) - Y ω (dyadicPt hT.le (j + m₀) k)‖}) :=
        measure_mono hsub
    _ ≤ ∑' j : ℕ, μ {ω | ∃ k < 2 ^ (j + m₀), ρ ^ (j + m₀) <
        ‖Y ω (dyadicPt hT.le (j + m₀) (k + 1)) - Y ω (dyadicPt hT.le (j + m₀) k)‖} :=
        measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (c * θ ^ (j + m₀)) := by
        refine tsum_le_tsum fun j => ?_
        have := meas_dyadic_level_le hT hY ha hkol hρ0 (j + m₀)
        rwa [hρ, dyadic_level_bound_eq ha hT] at this
    _ = ENNReal.ofReal (∑' j : ℕ, c * θ ^ (j + m₀)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum).symm
    _ = _ := by rw [htsum]

end CoulombCutoff
