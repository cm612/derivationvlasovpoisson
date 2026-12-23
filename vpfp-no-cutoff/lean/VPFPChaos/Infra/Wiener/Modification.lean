module

public import VPFPChaos.Infra.Wiener.Limit
public import VPFPChaos.Infra.Wiener.Gauss
public import VPFPChaos.Infra.Wiener.Kolmogorov
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The continuous modification of a pre-Brownian process

Let `ω` be a path of a pre-Brownian process on `ℝ≥0`. Put `Gp ω x = ω (toNNReal x)`.
The set `goodSet` (dyadic increments of level `n` are eventually below `cR n`) has full
measure by Borel-Cantelli, using the fourth moments of Gaussian increments. On `goodSet` the
approximants of `Gp ω` converge to a continuous limit `Yb (Gp ω)`, which agrees with `ω` at
every fixed time almost surely. Setting `Zc ω := Yb (Gp ω)` on `goodSet` and `0` elsewhere gives
a measurable map into `C(ℝ≥0, ℝ)` with `Zc ω t = ω t` almost surely for each `t`.
-/

@[expose] public section

namespace VPFPChaos.Wiener

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- A path `ω` of a process on `ℝ≥0`, seen as a function on `ℝ`. -/
noncomputable def Gp (ω : ℝ≥0 → ℝ) : ℝ → ℝ := fun x => ω (Real.toNNReal x)

/-- The dyadic increment of `ω` of level `n` at index `k`. -/
noncomputable def incN (ω : ℝ≥0 → ℝ) (n k : ℕ) : ℝ :=
  ω (Real.toNNReal (((k : ℝ) + 1) / 2 ^ n)) - ω (Real.toNNReal ((k : ℝ) / 2 ^ n))

lemma inc_Gp_eq (ω : ℝ≥0 → ℝ) (n k : ℕ) : inc (Gp ω) n (k : ℤ) = incN ω n k := by
  unfold inc gridVal Gp incN
  push_cast
  rfl

/-- Summability of `(n+1)^k r^n` for `0 < r < 1`. -/
lemma summable_poly_mul_geom (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * r ^ n) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ k * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k
      (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
  have h2 := ((summable_nat_add_iff 1).mpr h).mul_left (1 / r)
  refine h2.congr (fun n => ?_)
  push_cast
  field_simp
  ring

lemma gaussFourth_nonneg : 0 ≤ gaussFourth :=
  integral_nonneg fun z => by positivity

/-- Tail bound for a difference of two values of a pre-Brownian process. -/
lemma tail_sub {P : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure P]
    (hX : IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) P) (s t : ℝ≥0) {c : ℝ}
    (hc : 0 < c) :
    P.real {ω | c ≤ |ω s - ω t|} ≤ ((s : ℝ) - t) ^ 2 * gaussFourth / c ^ 4 := by
  have h := measureReal_abs_ge_le_gaussian P (hX.hasLaw_sub s t) hc
  have hv : ((nnDist (s : ℝ) (t : ℝ) : ℝ≥0) : ℝ) ^ 2 = ((s : ℝ) - t) ^ 2 := by
    rw [coe_nnDist, Real.dist_eq, sq_abs]
  exact h.trans (le_of_eq (by rw [← hv]; rfl))

/-- The good event: for each `m`, eventually in `n`, all dyadic increments of level `n` with
index `k < m 2^n` are below `cR n` in absolute value. -/
def goodSet : Set (ℝ≥0 → ℝ) :=
  ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ k : ℕ, {ω | N ≤ n → k < m * 2 ^ n → |incN ω n k| < cR n}

lemma measurableSet_imp_mem {Ω : Type*} {mΩ : MeasurableSpace Ω} {p : Prop} {s : Set Ω}
    (hs : MeasurableSet s) : MeasurableSet {ω : Ω | p → ω ∈ s} := by
  by_cases hp : p <;> simp [hp, hs]

lemma measurableSet_goodSet : MeasurableSet goodSet := by
  unfold goodSet
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun k => ?_
  have hm : Measurable (fun ω : ℝ≥0 → ℝ => |incN ω n k|) := by
    unfold incN
    fun_prop
  have hT : MeasurableSet {ω : ℝ≥0 → ℝ | |incN ω n k| < cR n} :=
    measurableSet_lt hm measurable_const
  exact measurableSet_imp_mem (p := N ≤ n) (s := {ω : ℝ≥0 → ℝ | k < m * 2 ^ n → |incN ω n k| < cR n})
    (measurableSet_imp_mem (p := k < m * 2 ^ n) hT)

/-- Probability bound for the bad event of the level-`n` increments. -/
lemma prob_bad_le {P : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure P]
    (hX : IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) P) (m n : ℕ) :
    P {ω | ∃ k : ℕ, k < m * 2 ^ n ∧ cR n ≤ |incN ω n k|} ≤
      ENNReal.ofReal ((m : ℝ) * gaussFourth * (((n : ℝ) + 1) ^ 8 * (1 / 2 : ℝ) ^ n)) := by
  set B : ℕ → Set (ℝ≥0 → ℝ) := fun k => {ω | cR n ≤ |incN ω n k|} with hB
  have hcR : 0 < cR n := by unfold cR; positivity
  have hsub : {ω | ∃ k : ℕ, k < m * 2 ^ n ∧ cR n ≤ |incN ω n k|} ⊆
      ⋃ k ∈ Finset.range (m * 2 ^ n), B k := by
    intro ω hω
    obtain ⟨k, hk, h⟩ := hω
    exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, h⟩
  have hterm : ∀ k : ℕ, P (B k) ≤ ENNReal.ofReal (gaussFourth * (1 / 2 ^ n) ^ 2 * ((n : ℝ) + 1) ^ 8) := by
    intro k
    have hs : (((k : ℝ) + 1) / 2 ^ n : ℝ) ≥ 0 := by positivity
    have ht : ((k : ℝ) / 2 ^ n : ℝ) ≥ 0 := by positivity
    have h := tail_sub hX (Real.toNNReal (((k : ℝ) + 1) / 2 ^ n))
      (Real.toNNReal ((k : ℝ) / 2 ^ n)) hcR
    rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht] at h
    have e : ((((k : ℝ) + 1) / 2 ^ n) - (k : ℝ) / 2 ^ n) ^ 2 * gaussFourth / (cR n) ^ 4 =
        gaussFourth * (1 / 2 ^ n) ^ 2 * ((n : ℝ) + 1) ^ 8 := by
      unfold cR
      field_simp
      ring
    rw [e] at h
    have hq : 0 ≤ gaussFourth * (1 / 2 ^ n) ^ 2 * ((n : ℝ) + 1) ^ 8 := by
      have := gaussFourth_nonneg
      positivity
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq).2 h
  calc P {ω | ∃ k : ℕ, k < m * 2 ^ n ∧ cR n ≤ |incN ω n k|}
      ≤ P (⋃ k ∈ Finset.range (m * 2 ^ n), B k) := measure_mono hsub
    _ ≤ ∑ k ∈ Finset.range (m * 2 ^ n), P (B k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (m * 2 ^ n),
          ENNReal.ofReal (gaussFourth * (1 / 2 ^ n) ^ 2 * ((n : ℝ) + 1) ^ 8) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (m * 2 ^ n),
          gaussFourth * (1 / 2 ^ n) ^ 2 * ((n : ℝ) + 1) ^ 8) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro k _
        have := gaussFourth_nonneg
        positivity
    _ = ENNReal.ofReal ((m : ℝ) * gaussFourth * (((n : ℝ) + 1) ^ 8 * (1 / 2 : ℝ) ^ n)) := by
        congr 1
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        have key : (2 : ℝ) ^ n * (1 / 2 ^ n) ^ 2 = (1 / 2 : ℝ) ^ n := by
          rw [one_div_pow, one_div_pow]
          field_simp
        linear_combination ((m : ℝ) * gaussFourth * ((n : ℝ) + 1) ^ 8) * key

/-- Almost surely the good event holds. -/
lemma ae_mem_goodSet {P : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure P]
    (hX : IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) P) :
    ∀ᵐ ω ∂P, ω ∈ goodSet := by
  have hm : ∀ m : ℕ, ∀ᵐ ω ∂P, ω ∈ ⋃ N : ℕ, ⋂ n : ℕ, ⋂ k : ℕ,
      {ω | N ≤ n → k < m * 2 ^ n → |incN ω n k| < cR n} := by
    intro m
    have hsum : Summable (fun n : ℕ => (m : ℝ) * gaussFourth * (((n : ℝ) + 1) ^ 8 * (1 / 2 : ℝ) ^ n)) :=
      (summable_poly_mul_geom 8 (by norm_num) (by norm_num)).mul_left _
    have hbc := ae_eventually_notMem_of_summable P
      (fun n => {ω | ∃ k : ℕ, k < m * 2 ^ n ∧ cR n ≤ |incN ω n k|})
      (fun n => (m : ℝ) * gaussFourth * (((n : ℝ) + 1) ^ 8 * (1 / 2 : ℝ) ^ n)) hsum
      (fun n => by have := gaussFourth_nonneg; positivity)
      (fun n => prob_bad_le hX m n)
    filter_upwards [hbc] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    refine Set.mem_iUnion.2 ⟨N, Set.mem_iInter.2 fun n => Set.mem_iInter.2 fun k => ?_⟩
    intro hn hk
    have h := hN n hn
    by_contra hlt
    exact h ⟨k, hk, not_lt.mp hlt⟩
  filter_upwards [ae_all_iff.2 hm] with ω hω
  exact Set.mem_iInter.2 hω

/-- Paths in `goodSet` satisfy the summability hypothesis of the interpolation. -/
lemma goodPath_of_mem {ω : ℝ≥0 → ℝ} (h : ω ∈ goodSet) : GoodPath (Gp ω) := by
  intro m
  obtain ⟨N, hN⟩ := Set.mem_iUnion.1 (Set.mem_iInter.1 h m)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn i hi0 hi => ?_⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  rw [inc_Gp_eq]
  have hk' : (k : ℝ) < ((m * 2 ^ n : ℕ) : ℝ) := by
    have h1 : (((k : ℤ)) : ℝ) = (k : ℝ) := Int.cast_natCast k
    rw [h1] at hi
    push_cast
    exact hi
  have hk : k < m * 2 ^ n := by exact_mod_cast hk'
  exact le_of_lt (Set.mem_iInter.1 (Set.mem_iInter.1 hN n) k hn hk)

/-- Dyadic approximation of `t` from below at level `j`. -/
noncomputable def sdy (t : ℝ) (j : ℕ) : ℝ := (⌊t * 2 ^ j⌋ : ℝ) / 2 ^ j

lemma sdy_bounds (t : ℝ) (ht : 0 ≤ t) (j : ℕ) :
    0 ≤ sdy t j ∧ sdy t j ≤ t ∧ t - sdy t j ≤ (1 / 2 : ℝ) ^ j := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have hx0 : 0 ≤ t * 2 ^ j := by positivity
  have hf0 : (0 : ℝ) ≤ (⌊t * 2 ^ j⌋ : ℝ) := by
    have := Int.floor_nonneg.mpr hx0
    exact_mod_cast this
  have h1 : (⌊t * 2 ^ j⌋ : ℝ) ≤ t * 2 ^ j := Int.floor_le _
  have h2 : t * 2 ^ j < (⌊t * 2 ^ j⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨?_, ?_, ?_⟩
  · unfold sdy; positivity
  · unfold sdy
    rw [div_le_iff₀ hp]
    nlinarith
  · unfold sdy
    have e : (1 / 2 : ℝ) ^ j = 1 / 2 ^ j := by rw [one_div_pow]
    rw [e]
    have : t - (⌊t * 2 ^ j⌋ : ℝ) / 2 ^ j = (t * 2 ^ j - (⌊t * 2 ^ j⌋ : ℝ)) / 2 ^ j := by
      field_simp
    rw [this]
    apply div_le_div_of_nonneg_right _ hp.le
    linarith

/-- The increments of a pre-Brownian process along the grid `sdy t j` converge to zero a.s. -/
lemma ae_tendsto_sdy {P : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure P]
    (hX : IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) P) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ω (Real.toNNReal (sdy t j))) atTop
      (𝓝 (ω (Real.toNNReal t))) := by
  have hsum : Summable (fun j : ℕ => gaussFourth * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j)) :=
    (summable_poly_mul_geom 8 (by norm_num) (by norm_num)).mul_left _
  have hbc := ae_eventually_notMem_of_summable P
    (fun j => {ω | cR j ≤ |ω (Real.toNNReal (sdy t j)) - ω (Real.toNNReal t)|})
    (fun j => gaussFourth * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j)) hsum
    (fun j => by have := gaussFourth_nonneg; positivity)
    (fun j => by
      have hcR : 0 < cR j := by unfold cR; positivity
      have hb := sdy_bounds t ht j
      have h := tail_sub hX (Real.toNNReal (sdy t j)) (Real.toNNReal t) hcR
      rw [Real.coe_toNNReal _ hb.1, Real.coe_toNNReal _ ht] at h
      have hd : (t - sdy t j) ^ 2 ≤ ((1 / 2 : ℝ) ^ j) ^ 2 := by
        have h0 : 0 ≤ t - sdy t j := by linarith [hb.2.1]
        exact pow_le_pow_left₀ h0 hb.2.2 2
      have hcoe : ((sdy t j) - t) ^ 2 = (t - sdy t j) ^ 2 := by ring
      have e : ((1 / 2 : ℝ) ^ j) ^ 2 * gaussFourth / (cR j) ^ 4 =
          gaussFourth * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j) := by
        unfold cR
        have : ((1 / 2 : ℝ) ^ j) ^ 2 = (1 / 4 : ℝ) ^ j := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [this]
        field_simp
      have hfin : P.real {ω | cR j ≤ |ω (Real.toNNReal (sdy t j)) - ω (Real.toNNReal t)|} ≤
          gaussFourth * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j) := by
        refine h.trans ?_
        rw [hcoe]
        rw [← e]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right hd gaussFourth_nonneg
      have hq : 0 ≤ gaussFourth * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j) := by
        have := gaussFourth_nonneg
        positivity
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq).2 hfin)
  filter_upwards [hbc] with ω hω
  have hcR0 : Tendsto (fun j : ℕ => cR j) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => ?_) (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    · unfold cR; positivity
    · unfold cR
      apply one_div_le_one_div_of_le (by positivity)
      have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      nlinarith
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hcR0
  filter_upwards [hω] with j hj
  rw [Real.norm_eq_abs]
  exact le_of_lt (not_le.mp (show ¬ (cR j ≤ |ω (Real.toNNReal (sdy t j)) - ω (Real.toNNReal t)|) from hj))

/-- Along the dyadic approximations from below, `Yb G` converges to its value. -/
lemma tendsto_Yb_sdy (G : ℝ → ℝ) (hG : GoodPath G) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun j : ℕ => Yb G (sdy t j)) atTop (𝓝 (Yb G t)) := by
  have hcont : ContinuousWithinAt (Yb G) (Icc 0 ((⌈t⌉₊ : ℕ) : ℝ)) t :=
    (continuousOn_Yb G hG ⌈t⌉₊) t ⟨ht, Nat.le_ceil t⟩
  have h0 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl : Tendsto (fun j : ℕ => t - (1 / 2 : ℝ) ^ j) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub h0
  have hsl : Tendsto (sdy t) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun j => by have := (sdy_bounds t ht j).2.2; linarith)
      (fun j => (sdy_bounds t ht j).2.1)
  have hmem : ∀ᶠ j in atTop, sdy t j ∈ Icc (0 : ℝ) ((⌈t⌉₊ : ℕ) : ℝ) :=
    Eventually.of_forall fun j =>
      ⟨(sdy_bounds t ht j).1, (sdy_bounds t ht j).2.1.trans (Nat.le_ceil t)⟩
  have hs : Tendsto (sdy t) atTop (𝓝[Icc 0 ((⌈t⌉₊ : ℕ) : ℝ)] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsl hmem
  exact hcont.tendsto.comp hs

/-- On `goodSet`, the limit `Yb (Gp ω)` agrees with `ω` at each fixed time, almost surely. -/
lemma ae_Yb_eq {P : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure P]
    (hX : IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) P) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, ω ∈ goodSet → Yb (Gp ω) t = ω (Real.toNNReal t) := by
  filter_upwards [ae_tendsto_sdy hX t ht] with ω hω hmem
  have hG := goodPath_of_mem hmem
  have h1 := tendsto_Yb_sdy (Gp ω) hG t ht
  have h2 : (fun j : ℕ => Yb (Gp ω) (sdy t j)) =
      fun j : ℕ => ω (Real.toNNReal (sdy t j)) := by
    funext j
    exact Yb_dyadic (Gp ω) j ⌊t * 2 ^ j⌋
  rw [h2] at h1
  exact tendsto_nhds_unique h1 hω

/-- The limit `Yb G` is continuous on `ℝ≥0`. -/
lemma continuous_Yb_nnreal (G : ℝ → ℝ) (hG : GoodPath G) :
    Continuous (fun s : ℝ≥0 => Yb G (s : ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro s
  have hlt : (s : ℝ) < ((⌈(s : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (s : ℝ)]
  have hU : ContinuousOn (fun x : ℝ≥0 => Yb G (x : ℝ))
      ((fun x : ℝ≥0 => (x : ℝ)) ⁻¹' Icc 0 (((⌈(s : ℝ)⌉₊ + 1 : ℕ) : ℝ))) :=
    (continuousOn_Yb G hG (⌈(s : ℝ)⌉₊ + 1)).comp NNReal.continuous_coe.continuousOn
      (fun x hx => hx)
  have hnhds : ((fun x : ℝ≥0 => (x : ℝ)) ⁻¹' Icc 0 (((⌈(s : ℝ)⌉₊ + 1 : ℕ) : ℝ))) ∈ 𝓝 s := by
    apply Filter.mem_of_superset
      ((NNReal.continuous_coe.continuousAt (x := s)).preimage_mem_nhds (Iio_mem_nhds hlt))
    intro x hx
    exact ⟨NNReal.coe_nonneg x, le_of_lt hx⟩
  exact hU.continuousAt hnhds

open scoped Classical in
/-- The continuous modification: `Yb (Gp ω)` on `goodSet`, and `0` off it. -/
noncomputable def Zc (ω : ℝ≥0 → ℝ) : C(ℝ≥0, ℝ) :=
  if h : ω ∈ goodSet then
    ⟨fun s : ℝ≥0 => Yb (Gp ω) (s : ℝ), continuous_Yb_nnreal (Gp ω) (goodPath_of_mem h)⟩
  else 0

lemma Zc_of_mem {ω : ℝ≥0 → ℝ} (h : ω ∈ goodSet) (s : ℝ≥0) :
    Zc ω s = Yb (Gp ω) (s : ℝ) := by
  unfold Zc
  rw [dif_pos h]
  rfl

lemma Zc_of_not_mem {ω : ℝ≥0 → ℝ} (h : ω ∉ goodSet) (s : ℝ≥0) : Zc ω s = 0 := by
  unfold Zc
  rw [dif_neg h]
  rfl

lemma measurable_approx_Gp (n : ℕ) (t : ℝ) :
    Measurable (fun ω : ℝ≥0 → ℝ => approx (Gp ω) n t) := by
  unfold approx piLin gridVal Gp
  fun_prop

lemma measurable_Zc_eval (s : ℝ≥0) : Measurable (fun ω : ℝ≥0 → ℝ => Zc ω s) := by
  have hlim : ∀ ω : ℝ≥0 → ℝ, Tendsto
      (fun n : ℕ => goodSet.indicator (fun ω => approx (Gp ω) n (s : ℝ)) ω) atTop
      (𝓝 (Zc ω s)) := by
    intro ω
    by_cases h : ω ∈ goodSet
    · simp only [Set.indicator_of_mem h, Zc_of_mem h]
      exact tendsto_approx_Yb (Gp ω) (goodPath_of_mem h) (s : ℝ) (NNReal.coe_nonneg s)
    · simp only [Set.indicator_of_notMem h, Zc_of_not_mem h]
      exact tendsto_const_nhds
  refine measurable_of_tendsto_metrizable (f := fun n ω =>
    goodSet.indicator (fun ω => approx (Gp ω) n (s : ℝ)) ω) (fun n => ?_)
    (tendsto_pi_nhds.2 hlim)
  exact (measurable_approx_Gp n s).indicator measurableSet_goodSet

/-- The modification is measurable as a map into `C(ℝ≥0, ℝ)`. -/
lemma measurable_Zc : Measurable (fun ω : ℝ≥0 → ℝ => Zc ω) :=
  ContinuousMap.measurable_iff_eval.2 measurable_Zc_eval

/-- For each fixed time the modification agrees with the process, almost surely. -/
lemma ae_Zc_eq {P : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure P]
    (hX : IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) P) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, Zc ω s = ω s := by
  filter_upwards [ae_mem_goodSet hX, ae_Yb_eq hX (s : ℝ) (NNReal.coe_nonneg s)] with ω hmem hY
  rw [Zc_of_mem hmem, hY hmem, Real.toNNReal_coe]

end VPFPChaos.Wiener
