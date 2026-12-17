module

public import CoulombCutoff.Long.S5Paths.Pathtube
public import CoulombCutoff.Long.S2Law.OccupationAux
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# rev3 §5.2: low and mid speeds (node B.5.6)

Realises L1656-1670.  Contacts between groups at speeds below `L^δ η` involve at most `m_D`
partners (inverse stability, `L^δ η ≪ N^{-1/5}`), with impulse `≤ C_{m_D} η²/η_a`.  At speeds
`L^δ η ≲ W ≤ L^{-4.73}` the original characteristics must approach within `C η` with initial phase
distance `O(W)`; by `eq:pathtube` and binomial tails the impulse per particle is at most
`C_D ∑_W (η²/W)(N η² W⁴ + log N) ≲_D η(L^{-0.015} + L^{-δ} log N) = o(η)`, using `N η³ ≤ L^{14.175}`.

Lean form: `mid_speed_count` (the count of partners at dyadic speed `W` of reference paths
approaching within `C_c η` over `[0,T]` from the independent time-zero marks is
`≤ C_D (N η² W⁴ + log N)` outside probability `C_D N^{-D}`) and `low_mid_sum` (the arithmetic of the
sum over dyadic `W`, for `β ≤ 67/120`), `low_mid_sum_ext` (the same in the extended range
`67/120 < β ≤ 14/25`: threshold `L^{-4.77}`, gain `L^{-0.03}` from `N η³ ≤ L^{14.28}`, L1957-1959;
the exponents are `low_mid_exponent_std/ext` of B.5.12).  The low-speed clause is covered by
`initial_components_small` (B.5.3), clause 4 of `impulse_of_speed` (B.5.4) and the exponent
comparison `L^δ η ≤ N^{-1/5}` (`delta_eta`, B.5.12).
Differs from the paper: "`O(η)`-approach" is "within `C_c η`"; the dyadic speeds are
`W_k = L^δ η 2^k ≤ C_c L^{-eSlow}` in `MidSpeedCountStatement` (the factor `C_c ≥ 1` covers the
contacts at speed just below `L^{-eSlow}`, the lowest speed of `PathCountStatement`, whose initial
phase distance is up to `L_T L^{-eSlow}`, `L_T` the Lipschitz constant of the characteristics;
widened by the orchestrator, see DEVLOG) and `W_k = L^{-eSlow} 2^{-k} ≥ L^δ η` in the sums.

Main declarations: `MidSpeedCountStatement`, `mid_speed_count`, `low_mid_sum`, `low_mid_sum_ext`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Mid speeds** (rev3 L1662-1668; B.5.6); see the module docstring. -/
def MidSpeedCountStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ D Cc : ℝ, 0 < D → 1 ≤ Cc → ∃ CD : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε →
      initialLaw fin N {Z₀ | ∃ i : Fin N, ∃ k : ℕ,
          lScale N ^ deltaPath * etaScale β N * 2 ^ k ≤ Cc * lScale N ^ (-(rangeOf β).eSlow) ∧
          CD * ((N : ℝ) * etaScale β N ^ 2 * (lScale N ^ deltaPath * etaScale β N * 2 ^ k) ^ 4 +
              Real.log N) <
            (Set.ncard {j : Fin N | j ≠ i ∧
              lScale N ^ deltaPath * etaScale β N * 2 ^ k ≤ phaseDist (Z₀ i) (Z₀ j) ∧
              phaseDist (Z₀ i) (Z₀ j) ≤ 2 * (lScale N ^ deltaPath * etaScale β N * 2 ^ k) ∧
              ∃ s ∈ Set.Icc (0 : ℝ) T,
                ‖refPos φ 0 s (Z₀ i) - refPos φ 0 s (Z₀ j)‖ ≤ Cc * etaScale β N} : ℝ)} ≤
        ENNReal.ofReal (CD * (N : ℝ) ^ (-D))

/-- The pairs of marks at phase distance in `[W₀, 2W₀]` whose reference paths from time `0` come
within `C_c η` during `[0, T]` (the kernel of the mid-speed count). -/
def midPairs (φ : ℝ → ℝ → Phase → Phase) (β Cc T W₀ : ℝ) (N : ℕ) : Set (Phase × Phase) :=
  {q | W₀ ≤ phaseDist q.1 q.2 ∧ phaseDist q.1 q.2 ≤ 2 * W₀ ∧
    ∃ s ∈ Set.Icc (0 : ℝ) T, ‖refPos φ 0 s q.1 - refPos φ 0 s q.2‖ ≤ Cc * etaScale β N}

/-- **The kernel of the mid-speed count is measurable** (B.5.6, sub-lemma of `mid_speed_count`).
Informal proof: `(z, z', s) ↦ φ_{s,0} z - φ_{s,0} z'` is continuous (joint continuity of the
flow, `IsVlasovCharacteristic.continuous`), so the set of `(z, z', s)` with `s ∈ [0, T]` and
`‖·‖ ≤ C_c η` is closed; its projection along the compact factor `[0, T]` is closed
(`IsClosed.isClosedMap_snd_of_compactSpace`), and the phase-distance conditions are closed.
Risk: L. -/
theorem midPairs_measurable : ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ,
    ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Cc W₀ : ℝ, MeasurableSet (midPairs φ β Cc T W₀ N) := by
  sorry

/-- **One pair of the mid-speed count** (rev3 L1662-1666; B.5.6, from `eq:pathtube`): for a fixed
`z` and `W₀ ≥ η`, the `f_in dz`-mass of the marks `z'` at phase distance in `[W₀, 2W₀]` whose
reference path comes within `C_c η` of that of `z` during `[0, T]` is `≤ C η² W₀⁴`.
Informal proof: `f_in ≤ (1 + C_g) g_0` (from `MollifierConstant`: `|φ_h * f_in - f_in| ≤ C_g h W/2`
gives `g_0 ≥ f_in/(1 + C_g h)`), so it suffices to bound the `g_0`-mass; apply `pathtube_bound`
at `t₀ = 0`, `H = 1`, `L_J = T`, `e = 0`, `Cp = max(2, C_c, T)` (`l = C_c η ≤ Cp W₀`,
`d(z, z') ≤ 2W₀ ≤ Cp W₀`): `≤ C W₀ min(W₀³, 1) η² ≤ C W₀⁴ η²`.  Risk: L-M. -/
def MidKernelStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cc : ℝ, 1 ≤ Cc → ∃ Cm : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ z : Phase, ∀ W₀ : ℝ, etaScale β N ≤ W₀ →
      initialMeasure fin (Prod.mk z ⁻¹' midPairs φ β Cc T W₀ N) ≤
        ENNReal.ofReal (Cm * etaScale β N ^ 2 * W₀ ^ 4)

/-- rev3 L1662-1666 (B.5.6); see `MidKernelStatement`. -/
theorem mid_kernel_bound (hp : PathtubeStatement) : MidKernelStatement := by
  sorry

/-- `f_in dz` is a probability measure for a datum of `eq:data`. -/
theorem midAux_isProb {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) :
    IsProbabilityMeasure (initialMeasure fin) := by
  refine ⟨?_⟩
  unfold initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hD.integrable
      (Filter.Eventually.of_forall fun z => hD.nonneg z), hD.integral_eq_one]
  simp

open Classical in
/-- **Row count tail for a measurable kernel** (A.I6.2): if each section of `S` has
`f_in dz`-mass `≤ p`, then outside probability `N^{-A}` the number of `j ≠ i` with
`(Z_i, Z_j) ∈ S` is `< 2 (N p + A log N)`. -/
theorem row_count_tail {fin : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fin)] {N : ℕ}
    (hN : 1 ≤ N) (S : Set (Phase × Phase)) (hS : MeasurableSet S) {p : ℝ}
    (hp : ∀ z, initialMeasure fin (Prod.mk z ⁻¹' S) ≤ ENNReal.ofReal p) (hp0 : 0 ≤ p)
    (i : Fin N) {A : ℝ} (hA : 0 ≤ A) :
    initialLaw fin N {Z | 2 * ((N : ℝ) * p + A * Real.log N) ≤
        (((Finset.univ.erase i).filter (fun j => (Z i, Z j) ∈ S)).card : ℝ)} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-A)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  set h : Phase → Phase → ℝ := fun z z' => S.indicator 1 (z, z') with hh
  have hmeas : Measurable (Function.uncurry h) := by
    have : Function.uncurry h = S.indicator 1 := by funext q; rfl
    rw [this]; exact measurable_one.indicator hS
  have hmem : ∀ z z', h z z' ∈ Set.Icc (0 : ℝ) 1 := fun z z' => by
    by_cases hz : (z, z') ∈ S <;> simp [hh, hz]
  have hint : ∀ z, ∫ z', h z z' ∂(initialMeasure fin) ≤ p := fun z => by
    have e : (fun z' => h z z') = (Prod.mk z ⁻¹' S).indicator 1 := by
      funext z'; by_cases hz : (z, z') ∈ S <;> simp [hh, Set.indicator, hz]
    rw [e, integral_indicator_one (measurable_prodMk_left hS), measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hp0 (hp z)
  have hB := bernstein_row_conditional (initialMeasure fin) i h 1 one_pos hmeas hmem
    (A * Real.log N) (by positivity)
  refine le_trans (measure_mono ?_) (hB.trans (le_of_eq ?_))
  · intro Z hZ
    change 2 * ((N : ℝ) * p + A * Real.log N) ≤ _ at hZ
    change 2 * (((N - 1 : ℕ) : ℝ) * ∫ z', h (Z i) z' ∂(initialMeasure fin) + (A * Real.log N) * 1) ≤ _
    have hsum : ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j) =
        (((Finset.univ.erase i).filter (fun j => (Z i, Z j) ∈ S)).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun j _ => by by_cases hz : (Z i, Z j) ∈ S <;> simp [hh, hz]
    rw [hsum]
    refine le_trans ?_ hZ
    have hN' : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    have := hint (Z i)
    have h0 : 0 ≤ ∫ z', h (Z i) z' ∂(initialMeasure fin) :=
      integral_nonneg fun z' => (hmem _ _).1
    nlinarith
  · rw [Real.rpow_def_of_pos hN0]
    congr 2
    ring

/-- rev3 L1662-1668 (B.5.6). Route: `eq:pathtube` (`mid_kernel_bound`), binomial tails
(`row_count_tail`), union over `i` and the dyadic speeds. -/
theorem mid_speed_count : MidSpeedCountStatement := by
  classical
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP D Cc hD hCc
  obtain ⟨Cm, hCm⟩ := mid_kernel_bound pathtube_bound ω T β c C₀ κ χ W n fin ϕ Cg hP Cc hCc
  set A : ℝ := D + 3 with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; linarith
  set Cm' : ℝ := max Cm 0 with hCm'
  refine ⟨2 * Cm' + 2 * A + Cc + 2, fun f φ N Kε hsol => ?_⟩
  have hN2 : 2 ≤ N := hsol.two_le
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have : IsProbabilityMeasure (initialMeasure fin) := midAux_isProb hP.datum
  have hL1 : 1 ≤ lScale N := by
    unfold lScale; exact Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
  have hδ : 1 ≤ lScale N ^ deltaPath := Real.one_le_rpow hL1 (by unfold deltaPath; norm_num)
  have hη0 : 0 < etaScale β N := by
    unfold etaScale cutoffScale
    exact Real.rpow_pos_of_pos (by positivity) _
  have hη1 : (N : ℝ)⁻¹ ≤ etaScale β N := inv_le_etaScale (by linarith [hP.β_mem.1]) hN1
  have hSlow : lScale N ^ (-(rangeOf β).eSlow) ≤ 1 := by
    have : 0 ≤ (rangeOf β).eSlow := by unfold rangeOf; split_ifs <;> simp [stdRange, extRange] <;> norm_num
    exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  set Q : ℕ := ⌈Cc * N⌉₊ + 1 with hQ
  have hNr : (0 : ℝ) < (N : ℝ) ^ (-A) := Real.rpow_pos_of_pos hN0 _
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  -- the bad events
  set E : Fin N → ℕ → Set (Config N) := fun i k =>
    {Z | 2 * ((N : ℝ) * (Cm' * etaScale β N ^ 2 *
        (lScale N ^ deltaPath * etaScale β N * 2 ^ k) ^ 4) + A * Real.log N) ≤
      (((Finset.univ.erase i).filter (fun j => (Z i, Z j) ∈
        midPairs φ β Cc T (lScale N ^ deltaPath * etaScale β N * 2 ^ k) N)).card : ℝ)} with hE
  have hsub : {Z₀ : Config N | ∃ i : Fin N, ∃ k : ℕ,
      lScale N ^ deltaPath * etaScale β N * 2 ^ k ≤ Cc * lScale N ^ (-(rangeOf β).eSlow) ∧
      (2 * Cm' + 2 * A + Cc + 2) * ((N : ℝ) * etaScale β N ^ 2 *
          (lScale N ^ deltaPath * etaScale β N * 2 ^ k) ^ 4 + Real.log N) <
        (Set.ncard {j : Fin N | j ≠ i ∧
          lScale N ^ deltaPath * etaScale β N * 2 ^ k ≤ phaseDist (Z₀ i) (Z₀ j) ∧
          phaseDist (Z₀ i) (Z₀ j) ≤ 2 * (lScale N ^ deltaPath * etaScale β N * 2 ^ k) ∧
          ∃ s ∈ Set.Icc (0 : ℝ) T,
            ‖refPos φ 0 s (Z₀ i) - refPos φ 0 s (Z₀ j)‖ ≤ Cc * etaScale β N} : ℝ)} ⊆
      ⋃ i : Fin N, ⋃ k ∈ Finset.range Q, E i k := by
    rintro Z₀ ⟨i, k, hk, hbad⟩
    refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨?_, ?_⟩⟩⟩
    · rw [Finset.mem_range, hQ]
      have h2k : (2 : ℝ) ^ k ≤ Cc * N := by
        have h1 : (2 : ℝ) ^ k * (N : ℝ)⁻¹ ≤ Cc := by
          calc (2 : ℝ) ^ k * (N : ℝ)⁻¹ ≤ 2 ^ k * etaScale β N :=
                mul_le_mul_of_nonneg_left hη1 (by positivity)
            _ ≤ lScale N ^ deltaPath * etaScale β N * 2 ^ k := by
                nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hδ) hη0.le)
                  (pow_pos (two_pos : (0 : ℝ) < 2) k).le]
            _ ≤ Cc * lScale N ^ (-(rangeOf β).eSlow) := hk
            _ ≤ Cc * 1 := by gcongr
            _ = Cc := mul_one _
        calc (2 : ℝ) ^ k = 2 ^ k * (N : ℝ)⁻¹ * N := by field_simp
          _ ≤ Cc * N := mul_le_mul_of_nonneg_right h1 hN0.le
      have hk1 : (k : ℝ) ≤ ⌈Cc * N⌉₊ :=
        (show (k : ℝ) < 2 ^ k by exact_mod_cast Nat.lt_two_pow_self).le.trans
          (h2k.trans (Nat.le_ceil _))
      have : k ≤ ⌈Cc * N⌉₊ := by exact_mod_cast hk1
      omega
    · have hset : {j : Fin N | j ≠ i ∧
          lScale N ^ deltaPath * etaScale β N * 2 ^ k ≤ phaseDist (Z₀ i) (Z₀ j) ∧
          phaseDist (Z₀ i) (Z₀ j) ≤ 2 * (lScale N ^ deltaPath * etaScale β N * 2 ^ k) ∧
          ∃ s ∈ Set.Icc (0 : ℝ) T,
            ‖refPos φ 0 s (Z₀ i) - refPos φ 0 s (Z₀ j)‖ ≤ Cc * etaScale β N} =
          ↑((Finset.univ.erase i).filter (fun j => (Z₀ i, Z₀ j) ∈
            midPairs φ β Cc T (lScale N ^ deltaPath * etaScale β N * 2 ^ k) N)) := by
        ext j
        simp [midPairs, and_assoc]
      rw [hset, Set.ncard_coe_finset] at hbad
      change 2 * ((N : ℝ) * (Cm' * etaScale β N ^ 2 *
        (lScale N ^ deltaPath * etaScale β N * 2 ^ k) ^ 4) + A * Real.log N) ≤ _
      have hp : 0 ≤ (N : ℝ) * etaScale β N ^ 2 * (lScale N ^ deltaPath * etaScale β N * 2 ^ k) ^ 4 :=
        by positivity
      have hC0 : 0 ≤ Cm' := le_max_right _ _
      nlinarith [mul_nonneg hA0 hlog, mul_nonneg hC0 hp, mul_nonneg (by linarith : 0 ≤ Cc + 2) hp,
        mul_nonneg (by linarith : 0 ≤ Cc + 2) hlog]
  -- the union bound
  refine le_trans (measure_mono hsub) ?_
  refine le_trans (measure_iUnion_fintype_le _ _) ?_
  have hEb : ∀ i : Fin N, ∀ k : ℕ, initialLaw fin N (E i k) ≤ ENNReal.ofReal ((N : ℝ) ^ (-A)) := by
    intro i k
    refine row_count_tail hN1 _ (midPairs_measurable ω T β c C₀ κ χ W n fin ϕ Cg hP f φ N Kε hsol
      Cc _) (p := Cm' * etaScale β N ^ 2 * (lScale N ^ deltaPath * etaScale β N * 2 ^ k) ^ 4)
      (fun z => ?_) (by positivity) i hA0
    refine (hCm f φ N Kε hsol z _ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      calc etaScale β N = 1 * etaScale β N * 1 := by ring
        _ ≤ _ := by gcongr
    · have : 0 ≤ etaScale β N ^ 2 * (lScale N ^ deltaPath * etaScale β N * 2 ^ k) ^ 4 :=
        by positivity
      nlinarith [le_max_left Cm 0]
  calc ∑ i : Fin N, initialLaw fin N (⋃ k ∈ Finset.range Q, E i k)
      ≤ ∑ i : Fin N, ∑ k ∈ Finset.range Q, initialLaw fin N (E i k) :=
        Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ i : Fin N, ∑ k ∈ Finset.range Q, ENNReal.ofReal ((N : ℝ) ^ (-A)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hEb i k
    _ = ENNReal.ofReal ((N : ℝ) * (Q : ℝ) * (N : ℝ) ^ (-A)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
          nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hQle : (Q : ℝ) ≤ Cc * N + 2 := by
          rw [hQ]; push_cast
          have := Nat.ceil_lt_add_one (show 0 ≤ Cc * (N : ℝ) by positivity)
          linarith
        have hpow : (N : ℝ) ^ (-A) = (N : ℝ) ^ (-D) * ((N : ℝ) ^ (3 : ℕ))⁻¹ := by
          rw [hAdef, show -(D + 3) = -D + -(3 : ℝ) by ring, Real.rpow_add hN0,
            Real.rpow_neg hN0.le (3 : ℝ), Real.rpow_ofNat]
        have hND : 0 < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hN0 _
        have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        have h3 : (N : ℝ) * (Q : ℝ) ≤ (Cc + 2) * (N : ℝ) ^ (3 : ℕ) := by
          have : (N : ℝ) * (Q : ℝ) ≤ N * (Cc * N + 2) := by gcongr
          have hcb : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
            nlinarith [mul_nonneg (sub_nonneg.2 hN1r) (sq_nonneg (N : ℝ))]
          have hsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hcb (by linarith : 0 ≤ Cc)]
        rw [hpow]
        calc (N : ℝ) * Q * ((N : ℝ) ^ (-D) * ((N : ℝ) ^ (3 : ℕ))⁻¹)
            = ((N : ℝ) * Q) * ((N : ℝ) ^ (3 : ℕ))⁻¹ * (N : ℝ) ^ (-D) := by ring
          _ ≤ ((Cc + 2) * (N : ℝ) ^ (3 : ℕ)) * ((N : ℝ) ^ (3 : ℕ))⁻¹ * (N : ℝ) ^ (-D) := by
              gcongr
          _ = (Cc + 2) * (N : ℝ) ^ (-D) := by field_simp
          _ ≤ _ := by
              have : 0 ≤ Cm' := le_max_right _ _
              nlinarith

/-- The sum over dyadic speeds: for `β ≤ 67/120`,
`∑_W (η²/W)(N η² W⁴ + log N) ≤ C η (L^{-0.015} + L^{-δ} log N)` over `W_k = L^{-4.73} 2^{-k}`,
`W_k ≥ L^δ η`, using `N η³ ≤ L^{14.175}` (rev3 L1665-1668; B.5.6). -/
theorem low_mid_sum : ∃ C : ℝ, ∀ β ∈ Set.Icc (1 / 2 : ℝ) (67 / 120), ∀ N : ℕ, 2 ≤ N →
    ∑ k ∈ Finset.range ⌈Real.logb 2 (lScale N ^ (-(4.73 : ℝ)) /
        (lScale N ^ deltaPath * etaScale β N))⌉₊,
      (etaScale β N ^ 2 / (lScale N ^ (-(4.73 : ℝ)) / 2 ^ k)) *
        (N * etaScale β N ^ 2 * (lScale N ^ (-(4.73 : ℝ)) / 2 ^ k) ^ 4 + Real.log N) ≤
      C * etaScale β N * (lScale N ^ (-(0.015 : ℝ)) + lScale N ^ (-deltaPath) * Real.log N) := by
  sorry

/-- The sum over dyadic speeds in the extended range (rev3 L1957-1959: `4.73` replaced by `4.77`,
`N η³ ≤ L^{14.28}`): for `67/120 < β ≤ 14/25`,
`∑_W (η²/W)(N η² W⁴ + log N) ≤ C η (L^{-0.03} + L^{-δ} log N)` over `W_k = L^{-4.77} 2^{-k}`,
`W_k ≥ L^δ η` (B.5.6). -/
theorem low_mid_sum_ext : ∃ C : ℝ, ∀ β ∈ Set.Ioc (67 / 120 : ℝ) (14 / 25), ∀ N : ℕ, 2 ≤ N →
    ∑ k ∈ Finset.range ⌈Real.logb 2 (lScale N ^ (-(4.77 : ℝ)) /
        (lScale N ^ deltaPath * etaScale β N))⌉₊,
      (etaScale β N ^ 2 / (lScale N ^ (-(4.77 : ℝ)) / 2 ^ k)) *
        (N * etaScale β N ^ 2 * (lScale N ^ (-(4.77 : ℝ)) / 2 ^ k) ^ 4 + Real.log N) ≤
      C * etaScale β N * (lScale N ^ (-(0.03 : ℝ)) + lScale N ^ (-deltaPath) * Real.log N) := by
  sorry

end CoulombCutoff
