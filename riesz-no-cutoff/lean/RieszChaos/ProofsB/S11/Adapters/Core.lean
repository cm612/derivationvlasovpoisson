module
public import RieszChaos.ProofsB.S11.Weighted.Bounds
public import RieszChaos.ProofsB.ShlWeighted
public import RieszChaos.ProofsB.S11.Weighted.WeightedShell
public import RieszChaos.ProofsB.S11.Adapters.FiberZeroAux
/-! Weighted S11 fibre estimate at zero offset (no `S5FiberInput`). -/
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace
namespace RieszChaos.ProofsB.S11.Adapters
open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S7 RieszChaos.ProofsB.S11
/-- Constant in the zero-offset radial dyadic sum. -/
noncomputable def zeroDyadicConst (d : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 + d) * ((1 - (2 : ℝ) ^ (-1 + 2 * d))⁻¹ + 2 * (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹)
lemma zeroDyadicConst_nonneg {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) : 0 ≤ zeroDyadicConst d := by
  unfold zeroDyadicConst
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (1 + d) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (2 : ℝ) ^ (-1 + 2 * d) < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num); linarith
  have h3 : 0 < 1 - (2 : ℝ) ^ (-1 + 2 * d) := by linarith
  have h4 : (0 : ℝ) < (1 / 2 : ℝ) ^ (1 + d) := Real.rpow_pos_of_pos (by norm_num) _
  have h5 : (1 / 2 : ℝ) ^ (1 + d) < 1 := by
    apply Real.rpow_lt_one (by norm_num) (by norm_num); linarith
  have h6 : 0 < 1 - (1 / 2 : ℝ) ^ (1 + d) := by linarith
  positivity
lemma summable_dyadic_rpow_centre {a L d : ℝ} (ha : 0 < a) (hL : 0 < L) (hd0 : 0 ≤ d)
    (hd1 : d < 1 / 2) : Summable (fun k : ℕ =>
      (a + L * (1 / 2 : ℝ) ^ k) ^ (-(2 - d)) * (L * (1 / 2 : ℝ) ^ k) ^ (1 + d)) := by
  set q : ℝ := (1 / 2 : ℝ) with hq
  have hd1h : d < 1 / 2 := by have := hd1; rw [hq] at this; exact this
  set β : ℝ := 2 - d with hβ
  set s : ℝ := 1 + d with hs
  have hspos : 0 < s := by rw [hs]; linarith
  have hq0 : (0 : ℝ) ≤ q := by rw [hq]; norm_num
  have hgeom : Summable (fun k : ℕ => (q ^ s) ^ k) :=
    summable_geometric_of_lt_one (Real.rpow_nonneg hq0 s) (by rw [hq]; exact half_rpow_lt_one hspos)
  refine Summable.of_nonneg_of_le
    (f := fun k : ℕ => (a ^ (-β) * L ^ s) * (q ^ s) ^ k)
    (fun k => ?_) (fun k => ?_) (hgeom.mul_left _)
  · have hr : 0 ≤ L * q ^ k := mul_nonneg hL.le (pow_nonneg hq0 k)
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hr s)
  · have hr : 0 ≤ L * q ^ k := mul_nonneg hL.le (pow_nonneg hq0 k)
    have hbase : a ≤ a + L * q ^ k := by linarith
    have hβpos : 0 < β := by rw [hβ]; linarith [hd1h]
    have h1 : (a + L * q ^ k) ^ (-β) ≤ a ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos ha hbase (by linarith)
    have h2 : (L * q ^ k) ^ s = L ^ s * (q ^ s) ^ k := by
      rw [Real.mul_rpow hL.le (pow_nonneg hq0 k), ← half_pow_rpow s k, hq]
    calc (a + L * q ^ k) ^ (-β) * (L * q ^ k) ^ s
        ≤ a ^ (-β) * (L ^ s * (q ^ s) ^ k) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (a ^ (-β) * L ^ s) * (q ^ s) ^ k := by ring
lemma summable_dyadic_rpow_mul_rpow
    {a L d : ℝ} (ha : 0 < a) (hL : 0 < L) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) :
    Summable (fun k : ℕ =>
      (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-(2 - d)) *
        (L * (1 / 2 : ℝ) ^ k) ^ (1 + d)) := by
  set q : ℝ := (1 / 2 : ℝ) with hq
  set L1 : ℝ := L * q with hL1
  have hL1pos : 0 < L1 := by rw [hL1, hq]; positivity
  have hcentre := summable_dyadic_rpow_centre (a := a) (L := L1) (d := d) ha hL1pos hd0 hd1
  set s : ℝ := 1 + d with hs
  have hshift : (fun k : ℕ => (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-(2 - d)) *
        (L * (1 / 2 : ℝ) ^ k) ^ (1 + d)) =
      fun k : ℕ => (2 : ℝ) ^ s *
        ((a + L1 * q ^ k) ^ (-(2 - d)) * (L1 * q ^ k) ^ (1 + d)) := by
    funext k
    have hpow : L * (1 / 2 : ℝ) ^ (k + 1) = L1 * q ^ k := by
      rw [hq, hL1, pow_succ]; ring
    have hrad : L * (1 / 2 : ℝ) ^ k = 2 * (L1 * q ^ k) := by
      rw [hq, hL1]; ring
    have htwo : (L * (1 / 2 : ℝ) ^ k) ^ (1 + d) =
        2 ^ (1 + d) * (L1 * q ^ k) ^ (1 + d) := by
      rw [hrad, Real.mul_rpow (by norm_num) (mul_nonneg hL1pos.le (pow_nonneg (by rw [hq]; norm_num) k))]
    rw [hpow, htwo, hs]
    ring
  rw [hshift]
  exact hcentre.mul_left _
lemma tsum_dyadic_rpow_mul_rpow_le
    {a L d : ℝ} (ha : 0 < a) (hL : 0 < L) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) :
    (∑' k : ℕ,
      (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-(2 - d)) *
        (L * (1 / 2 : ℝ) ^ k) ^ (1 + d)) ≤
      zeroDyadicConst d * a ^ (-1 + 2 * d) := by
  set q : ℝ := (1 / 2 : ℝ) with hq
  have hd1h : d < 1 / 2 := by have := hd1; rw [hq] at this; exact this
  set L1 : ℝ := L * q with hL1
  set β : ℝ := 2 - d with hβ
  set s : ℝ := 1 + d with hs
  set τ : ℝ := s - β with hτ
  have hq0 : (0 : ℝ) ≤ q := by rw [hq]; norm_num
  have hL1pos : 0 < L1 := by rw [hL1, hq]; positivity
  have hspos : 0 < s := by rw [hs]; linarith
  have hsβ : s < β := by rw [hs, hβ]; linarith
  have hτeq : τ = -1 + 2 * d := by rw [hτ, hs, hβ]; ring
  have hβpos : 0 < β := by rw [hβ]; linarith [hd1h]
  -- the rescaled sequence
  let t : ℕ → ℝ := fun k => (a + L1 * q ^ k) ^ (-β) * (L1 * q ^ k) ^ s
  have hsumm_t : Summable t := by
    have hc := summable_dyadic_rpow_centre (a := a) (L := L1) (d := d) ha hL1pos hd0 hd1
    simpa [t, hβ, hs, hq] using hc
  let f : ℕ → ℝ := fun k => if a < L1 * q ^ k then t k else 0
  let g : ℕ → ℝ := fun k => if L1 * q ^ k ≤ a then t k else 0
  have ht_nn : ∀ k, 0 ≤ t k := by
    intro k
    have hr : 0 ≤ L1 * q ^ k := mul_nonneg hL1pos.le (pow_nonneg hq0 k)
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hr s)
  have hf_summ : Summable f := by
    refine Summable.of_nonneg_of_le (f := t) (fun k => ?_) (fun k => ?_) hsumm_t
    · by_cases h : a < L1 * q ^ k <;> simp [f, h, ht_nn k]
    · by_cases h : a < L1 * q ^ k <;> simp [f, h, ht_nn k]
  have hg_summ : Summable g := by
    refine Summable.of_nonneg_of_le (f := t) (fun k => ?_) (fun k => ?_) hsumm_t
    · by_cases h : L1 * q ^ k ≤ a <;> simp [g, h, ht_nn k]
    · by_cases h : L1 * q ^ k ≤ a <;> simp [g, h, ht_nn k]
  have hsplit : (∑' k, t k) = (∑' k, f k) + (∑' k, g k) := by
    have hsum_fg : (∑' k, (f k + g k)) = (∑' k, f k) + (∑' k, g k) :=
      hf_summ.tsum_add hg_summ
    rw [← hsum_fg]
    apply tsum_congr
    intro k
    by_cases h : a < L1 * q ^ k
    · have hnot : ¬ L1 * q ^ k ≤ a := not_le.mpr h
      simp [f, g, h, hnot]
    · have hle : L1 * q ^ k ≤ a := le_of_not_gt h
      simp [f, g, h, hle]
  -- prefix: `dyadic_rpow_tail_le`
  have hf_bound : (∑' k, f k) ≤
      ((1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹) * a ^ τ := by
    have h := dyadic_rpow_tail_le (a := a) (L := L1) (u := a) (s := s) (β := β)
      ha hL1pos ha hspos hsβ
    have hmax : max a a = a := max_self a
    rw [hmax] at h
    have hfeq : (∑' k, f k) = ∑' k : ℕ,
        if a < L1 * (1 / 2 : ℝ) ^ k then
          (a + L1 * (1 / 2 : ℝ) ^ k) ^ (-β) * (L1 * (1 / 2 : ℝ) ^ k) ^ s else 0 := by
      apply tsum_congr
      intro k
      simp [f, t, hq]
    rw [hfeq]
    exact h
  -- suffix: `dyadic_pow_cutoff_le`
  have hqsumm : Summable (fun k : ℕ => (q ^ s) ^ k) :=
    summable_geometric_of_lt_one (Real.rpow_nonneg hq0 s) (by
      rw [hq]; exact half_rpow_lt_one hspos)
  have hrad_summ : Summable (fun k : ℕ => (L1 * q ^ k) ^ s) := by
    have hmaj : Summable (fun k : ℕ => L1 ^ s * (q ^ s) ^ k) := hqsumm.mul_left _
    refine hmaj.congr (fun k => ?_)
    rw [Real.mul_rpow hL1pos.le (pow_nonneg hq0 k), ← half_pow_rpow s k, hq]
  let g0 : ℕ → ℝ := fun k => if L1 * q ^ k ≤ a then (L1 * q ^ k) ^ s else 0
  have hg0_summ : Summable g0 := by
    refine Summable.of_nonneg_of_le (f := fun k => (L1 * q ^ k) ^ s)
      (fun k => ?_) (fun k => ?_) hrad_summ
    · by_cases h : L1 * q ^ k ≤ a <;> simp [g0, h, Real.rpow_nonneg (mul_nonneg hL1pos.le (pow_nonneg hq0 k)) s]
    · by_cases h : L1 * q ^ k ≤ a <;> simp [g0, h, Real.rpow_nonneg (mul_nonneg hL1pos.le (pow_nonneg hq0 k)) s]
  have hg_le : ∀ k, g k ≤ a ^ (-β) * g0 k := by
    intro k
    by_cases h : L1 * q ^ k ≤ a
    · have hr : 0 ≤ L1 * q ^ k := mul_nonneg hL1pos.le (pow_nonneg hq0 k)
      have hbase : a ≤ a + L1 * q ^ k := by linarith
      have h1 : (a + L1 * q ^ k) ^ (-β) ≤ a ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos ha hbase (by linarith)
      have h2 : t k = (a + L1 * q ^ k) ^ (-β) * (L1 * q ^ k) ^ s := rfl
      have : g k = t k := by simp [g, h]
      rw [this, h2]
      simp [g0, h]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr s)
    · have : g k = 0 := by simp [g, h]
      rw [this]
      refine mul_nonneg (Real.rpow_nonneg ha.le _) ?_
      simp only [g0, h, if_false]
      exact le_rfl
  have hg_bound : (∑' k, g k) ≤ (1 - (1 / 2 : ℝ) ^ s)⁻¹ * a ^ τ := by
    have htsum_le : (∑' k, g k) ≤ ∑' k, a ^ (-β) * g0 k :=
      hg_summ.tsum_le_tsum hg_le (hg0_summ.mul_left _)
    have h0 := dyadic_pow_cutoff_le (L := L1) (M := a) (s := s) hL1pos ha hspos
    have h0' : (∑' k, g0 k) ≤ (1 - (1 / 2 : ℝ) ^ s)⁻¹ * a ^ s := by
      have hg0eq : g0 = fun k : ℕ =>
          if L1 * (1 / 2 : ℝ) ^ k ≤ a then (L1 * (1 / 2 : ℝ) ^ k) ^ s else 0 := by
        funext k; simp only [g0, hq]
      rw [hg0eq]
      exact h0
    calc (∑' k, g k) ≤ ∑' k, a ^ (-β) * g0 k := htsum_le
      _ = a ^ (-β) * ∑' k, g0 k := tsum_mul_left
      _ ≤ a ^ (-β) * ((1 - (1 / 2 : ℝ) ^ s)⁻¹ * a ^ s) :=
          mul_le_mul_of_nonneg_left h0' (Real.rpow_nonneg ha.le _)
      _ = (1 - (1 / 2 : ℝ) ^ s)⁻¹ * a ^ τ := by
          have hcomb : a ^ (-β) * a ^ s = a ^ τ := by
            rw [← Real.rpow_add ha]
            congr 1
            rw [hτ]; ring
          calc a ^ (-β) * ((1 - (1 / 2 : ℝ) ^ s)⁻¹ * a ^ s)
              = (1 - (1 / 2 : ℝ) ^ s)⁻¹ * (a ^ (-β) * a ^ s) := by ring
            _ = (1 - (1 / 2 : ℝ) ^ s)⁻¹ * a ^ τ := by rw [hcomb]
  -- combine
  have ht_bound : (∑' k, t k) ≤
      (((1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹) +
        (1 - (1 / 2 : ℝ) ^ s)⁻¹) * a ^ τ := by
    rw [hsplit]
    have hsum := add_le_add hf_bound hg_bound
    calc (∑' k, f k) + (∑' k, g k)
        ≤ (((1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹) * a ^ τ) +
            ((1 - (1 / 2 : ℝ) ^ s)⁻¹ * a ^ τ) := hsum
      _ = (((1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹) +
            (1 - (1 / 2 : ℝ) ^ s)⁻¹) * a ^ τ := by ring
  -- transport back to the unshifted radius `L * q^k`
  have hterm_eq : ∀ k : ℕ,
      (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-(2 - d)) *
          (L * (1 / 2 : ℝ) ^ k) ^ (1 + d) =
        (2 : ℝ) ^ s * t k := by
    intro k
    have hpow : L * (1 / 2 : ℝ) ^ (k + 1) = L1 * q ^ k := by
      rw [hq, hL1, pow_succ]; ring
    have hrad : L * (1 / 2 : ℝ) ^ k = 2 * (L1 * q ^ k) := by
      rw [hq, hL1]; ring
    have htwo : (L * (1 / 2 : ℝ) ^ k) ^ (1 + d) =
        2 ^ (1 + d) * (L1 * q ^ k) ^ (1 + d) := by
      rw [hrad, Real.mul_rpow (by norm_num) (mul_nonneg hL1pos.le (pow_nonneg hq0 k))]
    dsimp only [t]
    rw [hβ, hs, hpow, htwo]
    ring
  calc (∑' k : ℕ,
        (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-(2 - d)) *
          (L * (1 / 2 : ℝ) ^ k) ^ (1 + d))
      = ∑' k : ℕ, (2 : ℝ) ^ s * t k := by
        apply tsum_congr; intro k; exact hterm_eq k
    _ = (2 : ℝ) ^ s * ∑' k, t k := tsum_mul_left
    _ ≤ (2 : ℝ) ^ s * ((((1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹) +
          (1 - (1 / 2 : ℝ) ^ s)⁻¹) * a ^ τ) :=
        mul_le_mul_of_nonneg_left ht_bound (Real.rpow_nonneg (by norm_num) _)
    _ = zeroDyadicConst d * a ^ (-1 + 2 * d) := by
        unfold zeroDyadicConst
        rw [hτeq]
        have hsβeq : s - β = -1 + 2 * d := by rw [hτ] at hτeq; exact hτeq
        rw [hsβeq, hs]
        ring
lemma lintegral_ball_kernel_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hα : IsRieszExponent α) (hαd : α ≤ 2 - (row.d : ℝ))
    {Mρ : ℝ} (hMρ0 : 0 ≤ Mρ)
    (hMρ : ∀ x : Pos, ∫ v : Pos, f s (x, v) ∂(volume : Measure Pos) ≤ Mρ)
    (x0 ζ : Pos) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∫⁻ z : Phase,
      ENNReal.ofReal (Set.indicator {z : Phase | ‖position z - x0‖ ≤ r}
        (fun z => ‖rieszKernel α (position z - ζ)‖) z)
      ∂(oneParticleMeasure (f s))) ≤
    ENNReal.ofReal ((10 * Mρ * (1 + spatialShellConstant (row.d : ℝ))) *
      r ^ (1 + (row.d : ℝ))) := by
  classical
  set d : ℝ := (row.d : ℝ) with hd
  have hd0 : 0 ≤ d := by rw [hd]; exact predictionRow_d_nonneg hrow
  have hd1 : d < 1 / 2 := by rw [hd]; exact predictionRow_d_lt_half hrow
  have hαd' : α ≤ 2 - d := by rw [hd]; exact hαd
  set μ : Measure Phase := oneParticleMeasure (f s) with hμ
  let A : Set Phase := {z : Phase | ‖position z - x0‖ ≤ r}
  let B : ℕ → Set Phase := fun q => {z : Phase | ‖position z - ζ‖ ≤ (1 / 2 : ℝ) ^ q}
  let c : ℕ → ℝ := fun q => ((1 / 2 : ℝ) ^ (q + 1)) ^ (-(2 - d))
  have hAmeas : MeasurableSet A := by
    have h1 : Measurable (fun z : Phase => ‖position z - x0‖) :=
      (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
    exact measurableSet_le h1 measurable_const
  have hBmeas : ∀ q : ℕ, MeasurableSet (B q) := by
    intro q
    have h1 : Measurable (fun z : Phase => ‖position z - ζ‖) :=
      (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
    exact measurableSet_le h1 measurable_const
  have hpoint : ∀ z : Phase,
      A.indicator (fun z => ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) z ≤
        A.indicator (fun _ => ENNReal.ofReal (1 : ℝ)) z +
          ∑' q : ℕ, (A ∩ B q).indicator (fun _ => ENNReal.ofReal (c q)) z := by
    intro z
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      have key := kernel_shell_pointwise_one (α := α) (d := d) hα.pos hαd' hd1
        (position z - ζ)
      refine key.trans (add_le_add le_rfl (le_of_eq (tsum_congr fun q => ?_)))
      by_cases hq : z ∈ B q
      · have hmem : (position z - ζ) ∈ {y : Pos | ‖y‖ ≤ (1 / 2 : ℝ) ^ q} := hq
        have hmem2 : z ∈ A ∩ B q := ⟨hz, hq⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
      · have hnot : (position z - ζ) ∉ {y : Pos | ‖y‖ ≤ (1 / 2 : ℝ) ^ q} := hq
        have hnot2 : z ∉ A ∩ B q := fun h => hq h.2
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot2]
    · rw [Set.indicator_of_notMem hz]
      exact zero_le
  have hstep2 : (∫⁻ z : Phase,
        (A.indicator (fun _ => ENNReal.ofReal (1 : ℝ)) z +
          ∑' q : ℕ, (A ∩ B q).indicator (fun _ => ENNReal.ofReal (c q)) z) ∂μ) =
      (∫⁻ z : Phase, A.indicator (fun _ => ENNReal.ofReal (1 : ℝ)) z ∂μ) +
        ∫⁻ z : Phase, ∑' q : ℕ, (A ∩ B q).indicator (fun _ => ENNReal.ofReal (c q)) z ∂μ :=
    lintegral_add_left (measurable_const.indicator hAmeas) _
  have hstep3 : (∫⁻ z : Phase, A.indicator (fun _ => ENNReal.ofReal (1 : ℝ)) z ∂μ) =
      μ A := by
    rw [lintegral_indicator_const hAmeas (ENNReal.ofReal (1 : ℝ))]
    simp
  have hstep4 : (∫⁻ z : Phase,
        ∑' q : ℕ, (A ∩ B q).indicator (fun _ => ENNReal.ofReal (c q)) z ∂μ) =
      ∑' q : ℕ, ENNReal.ofReal (c q) * μ (A ∩ B q) := by
    rw [lintegral_tsum]
    · apply tsum_congr
      intro q
      exact lintegral_indicator_const (hAmeas.inter (hBmeas q)) (ENNReal.ofReal (c q))
    · intro q
      exact (measurable_const.indicator (hAmeas.inter (hBmeas q))).aemeasurable
  have hball_le : ∀ (center : Pos) {c0 : ℝ}, 0 ≤ c0 →
      μ {z : Phase | ‖position z - center‖ ≤ c0} ≤
        ENNReal.ofReal (10 * Mρ * c0 ^ 3) := by
    intro center c0 hc0
    have hset : {z : Phase | ‖position z - center‖ ≤ c0} =
        {z : Phase | position z ∈ Metric.closedBall center c0} := by
      ext z
      simp [Metric.mem_closedBall, dist_eq_norm]
    rw [hset]
    exact oneParticleMeasure_position_closedBall_le_of_density hf hs center hc0 hMρ0 hMρ
  have hμA : μ A ≤ ENNReal.ofReal (10 * Mρ * r ^ 3) := by
    exact hball_le x0 hr0.le
  have hμAB : ∀ q : ℕ,
      μ (A ∩ B q) ≤
        ENNReal.ofReal (10 * Mρ * min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3)) := by
    intro q
    have hq_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ q := pow_nonneg (by norm_num) q
    by_cases hrc : r ≤ (1 / 2 : ℝ) ^ q
    · have hsub : A ∩ B q ⊆ A := Set.inter_subset_left
      have hle := (measure_mono hsub).trans hμA
      have hmin : min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3) = r ^ 3 :=
        min_eq_left (pow_le_pow_left₀ hr0.le hrc 3)
      rwa [hmin]
    · have hcr : (1 / 2 : ℝ) ^ q < r := lt_of_not_ge hrc
      have hsub : A ∩ B q ⊆ B q := Set.inter_subset_right
      have hle := (measure_mono hsub).trans (hball_le ζ hq_nonneg)
      have hmin : min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3) = ((1 / 2 : ℝ) ^ q) ^ 3 :=
        min_eq_right (pow_le_pow_left₀ hq_nonneg hcr.le 3)
      rwa [hmin]
  have hsp_eq : ∀ q : ℕ,
      c q * min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3) = spatialSummand d r r q := by
    intro q
    unfold spatialSummand
    dsimp only [c]
    rw [show r ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3 / r ^ 3 = ((1 / 2 : ℝ) ^ q) ^ 3 by
      field_simp [hr0.ne']]
    rw [min_self]
  have hc_nn : ∀ q : ℕ, 0 ≤ c q := by
    intro q
    dsimp only [c]
    exact Real.rpow_nonneg (pow_nonneg (by norm_num) (q + 1)) _
  have hterm_le : ∀ q : ℕ,
      ENNReal.ofReal (c q) * μ (A ∩ B q) ≤
        ENNReal.ofReal (10 * Mρ * spatialSummand d r r q) := by
    intro q
    have hmin_nn : 0 ≤ min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3) := by
      apply le_min (pow_nonneg hr0.le 3)
      exact pow_nonneg (pow_nonneg (by norm_num) q) 3
    calc ENNReal.ofReal (c q) * μ (A ∩ B q)
        ≤ ENNReal.ofReal (c q) *
            ENNReal.ofReal (10 * Mρ * min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3)) :=
          mul_le_mul' le_rfl (hμAB q)
      _ = ENNReal.ofReal (c q * (10 * Mρ * min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3))) :=
          (ENNReal.ofReal_mul (hc_nn q)).symm
      _ = ENNReal.ofReal (10 * Mρ * (c q * min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3))) := by
          congr 1
          ring
      _ = ENNReal.ofReal (10 * Mρ * spatialSummand d r r q) := by rw [hsp_eq q]
  have hsum_sp : Summable (fun q : ℕ => spatialSummand d r r q) :=
    summable_spatialSummand hd0 hd1 hr0 hr0
  have hsum_bound :
      (∑' q : ℕ, ENNReal.ofReal (c q) * μ (A ∩ B q)) ≤
        ENNReal.ofReal (10 * Mρ *
          (spatialShellConstant d * (r ^ 3 * r ^ (-(2 - d))))) := by
    calc (∑' q : ℕ, ENNReal.ofReal (c q) * μ (A ∩ B q))
        ≤ ∑' q : ℕ, ENNReal.ofReal (10 * Mρ * spatialSummand d r r q) :=
          ENNReal.tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (∑' q : ℕ, 10 * Mρ * spatialSummand d r r q) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun q => mul_nonneg (by positivity) (spatialSummand_nonneg hr0.le hr0 q))
            (hsum_sp.mul_left _)).symm
      _ = ENNReal.ofReal (10 * Mρ * ∑' q : ℕ, spatialSummand d r r q) := by
          rw [tsum_mul_left]
      _ ≤ ENNReal.ofReal (10 * Mρ *
            (spatialShellConstant d * (r ^ 3 * r ^ (-(2 - d))))) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left
            (tsum_spatial_shell_le_of_le_u hd0 hd1 hr0 hr0 hr1 le_rfl)
            (by positivity)
  have hr_pow : r ^ 3 * r ^ (-(2 - d)) = r ^ (1 + d) := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr0]
    congr 1
    ring
  have hCspnn : 0 ≤ spatialShellConstant d := spatialShellConstant_nonneg hd0 hd1
  have h3le : r ^ 3 ≤ r ^ (1 + d) := by
    rw [show r ^ 3 = r ^ (3 : ℝ) from (Real.rpow_natCast r 3).symm]
    apply Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le
    norm_num
    linarith [hd1]
  have hcombine : 10 * Mρ * r ^ 3 +
      10 * Mρ * (spatialShellConstant d * r ^ (1 + d)) ≤
      10 * Mρ * (1 + spatialShellConstant d) * r ^ (1 + d) := by
    have h1 : 10 * Mρ * r ^ 3 ≤ 10 * Mρ * r ^ (1 + d) :=
      mul_le_mul_of_nonneg_left h3le (by positivity)
    have h2 : 10 * Mρ * (spatialShellConstant d * r ^ (1 + d)) =
        10 * Mρ * spatialShellConstant d * r ^ (1 + d) := by ring
    calc 10 * Mρ * r ^ 3 + 10 * Mρ * (spatialShellConstant d * r ^ (1 + d))
        ≤ 10 * Mρ * r ^ (1 + d) + 10 * Mρ * spatialShellConstant d * r ^ (1 + d) := by
          rw [h2]
          exact add_le_add h1 le_rfl
      _ = 10 * Mρ * (1 + spatialShellConstant d) * r ^ (1 + d) := by ring
  have hmain : (∫⁻ z : Phase,
        A.indicator (fun z => ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) z ∂μ) ≤
      ENNReal.ofReal (10 * Mρ * r ^ 3) +
        ENNReal.ofReal (10 * Mρ *
          (spatialShellConstant d * (r ^ 3 * r ^ (-(2 - d))))) := by
    calc (∫⁻ z : Phase,
          A.indicator (fun z => ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) z ∂μ)
        ≤ ∫⁻ z : Phase,
            (A.indicator (fun _ => ENNReal.ofReal (1 : ℝ)) z +
              ∑' q : ℕ, (A ∩ B q).indicator (fun _ => ENNReal.ofReal (c q)) z) ∂μ :=
          lintegral_mono hpoint
      _ = μ A + ∑' q : ℕ, ENNReal.ofReal (c q) * μ (A ∩ B q) := by
          rw [hstep2, hstep3, hstep4]
      _ ≤ ENNReal.ofReal (10 * Mρ * r ^ 3) +
            ENNReal.ofReal (10 * Mρ *
              (spatialShellConstant d * (r ^ 3 * r ^ (-(2 - d))))) :=
          add_le_add hμA hsum_bound
  have hLHS_eq : (∫⁻ z : Phase,
        ENNReal.ofReal (Set.indicator {z : Phase | ‖position z - x0‖ ≤ r}
          (fun z => ‖rieszKernel α (position z - ζ)‖) z) ∂(oneParticleMeasure (f s))) =
      ∫⁻ z : Phase,
        A.indicator (fun z => ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) z ∂μ := by
    rw [show μ = oneParticleMeasure (f s) from rfl]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ A
    · have hz' : z ∈ {z : Phase | ‖position z - x0‖ ≤ r} := hz
      rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
    · have hz' : z ∉ {z : Phase | ‖position z - x0‖ ≤ r} := hz
      rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
  rw [hLHS_eq]
  refine hmain.trans ?_
  have hnn1 : 0 ≤ 10 * Mρ * r ^ 3 := by positivity
  have hnn2 : 0 ≤ 10 * Mρ * (spatialShellConstant d * (r ^ 3 * r ^ (-(2 - d)))) := by
    have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr0.le 3
    have hrp : 0 ≤ r ^ (-(2 - d)) := Real.rpow_nonneg hr0.le _
    positivity
  rw [← ENNReal.ofReal_add hnn1 hnn2]
  apply ENNReal.ofReal_le_ofReal
  rw [hr_pow]
  exact hcombine
end RieszChaos.ProofsB.S11.Adapters
