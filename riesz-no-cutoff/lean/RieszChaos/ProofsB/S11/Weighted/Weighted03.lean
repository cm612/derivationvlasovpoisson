module

public import RieszChaos.ProofsB.S11.Weighted.Bounds
public import RieszChaos.ProofsB.ShlWeighted

public import RieszChaos.ProofsB.S11.Weighted.Weighted02

/-!
# S11 force-weighted estimate

Dyadic shifted cutoff/tail bounds and the proof of
`fiber_weighted_expect_bound`
(`E_j 1_G (u k_3 + k_2) |K(x_j - ζ)| ≲_* R_*^d (a + u)^{-1+d}`),
obtained from the two-parameter S7 bound `twopred_fiber_bound_uniform` and the
spatial shell decomposition of `|K|`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7
lemma lintegral_fiberGoodSingle_ball_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ} (Z : Config N)
    (hS5 : S5FiberInput α T f χ row flow n s N i j u Z)
    {l : ℝ} (hl : (row.d : ℝ) < l) (ζ : Pos) {c : ℝ} (hc : 0 ≤ c) {Ctp : ℝ}
    (hCtp : ∀ {r : ℝ}, 0 ≤ r →
      oneParticleMeasure (f s)
        {z : Phase | fiberGood α T f χ row flow n s N i j Z z ∧
          fiberRel α χ row flow n s N i j u Z z ≤ r ∧
          ‖position z - ζ‖ ≤ c} ≤
        ENNReal.ofReal (Ctp * min (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3)))) :
    (∫⁻ z : Phase, ENNReal.ofReal (fiberGoodSingle l α χ row flow n s N i j u Z z) *
        ({z : Phase | fiberGood α T f χ row flow n s N i j Z z} ∩
          {z : Phase | ‖position z - ζ‖ ≤ c}).indicator (fun _ => (1 : ℝ≥0∞)) z
        ∂(oneParticleMeasure (f s))) ≤
      ∑' k : ℕ, ENNReal.ofReal
          ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (k + 1)) ^ (-(l - (row.d : ℝ)))) *
        ENNReal.ofReal (Ctp * min (((2 * signRstar row N) * (1 / 2 : ℝ) ^ k) ^ 3)
          (min (c ^ 3) (((2 * signRstar row N) * (1 / 2 : ℝ) ^ k) ^ 3 * c ^ 3 / u ^ 3))) := by
  classical
  set μ : Measure Phase := oneParticleMeasure (f s) with hμ
  set G : Set Phase := {z : Phase | fiberGood α T f χ row flow n s N i j Z z} with hGdef
  set Y : Phase → ℝ := fiberRelGood α χ row flow n s N i j u Z with hYdef
  set B : Set Phase := {z : Phase | ‖position z - ζ‖ ≤ c} with hBdef
  set a : ℝ := signA row N with hadef
  set R : ℝ := signRstar row N with hRdef
  set L : ℝ := 2 * R with hLdef
  set β : ℝ := l - (row.d : ℝ) with hβdef
  have ha : 0 < a := by rw [hadef]; exact signA_pos row hN
  have hRpos : 0 < R := by rw [hRdef]; exact signRstar_pos row hN
  have hL : 0 < L := by rw [hLdef]; linarith
  have hβ : 0 < β := by rw [hβdef]; linarith
  have hBmeas : MeasurableSet B := by
    have hset : B = position ⁻¹' Metric.closedBall ζ c := by
      ext z; simp [B, Metric.mem_closedBall, dist_eq_norm]
    rw [hset]
    exact Metric.isClosed_closedBall.measurableSet.preimage continuous_fst.measurable
  have hG'meas : MeasurableSet (G ∩ B) := hS5.measurable_good.inter hBmeas
  have hYmeas : Measurable Y := by
    rw [hYdef]; exact measurable_fiberRelGood α χ row flow n s N i j u Z hS5
  have hYnn : ∀ z, 0 ≤ Y z := by
    intro z; rw [hYdef]; exact fiberRelGood_nonneg α χ row flow n s N i j u Z z
  have hset_eq : ∀ r : ℝ, (G ∩ B) ∩ {z : Phase | Y z ≤ r} =
      {z : Phase | fiberGood α T f χ row flow n s N i j Z z ∧
        fiberRel α χ row flow n s N i j u Z z ≤ r ∧ ‖position z - ζ‖ ≤ c} := by
    intro r
    ext z
    constructor
    · intro hz
      rcases hz with ⟨⟨hGz, hBz⟩, hYz⟩
      have hfg : fiberGood α T f χ row flow n s N i j Z z := by simpa [G] using hGz
      have hball : ‖position z - ζ‖ ≤ c := by simpa [B] using hBz
      have hrel : fiberRel α χ row flow n s N i j u Z z ≤ r := by
        have hYeq : Y z = fiberRel α χ row flow n s N i j u Z z :=
          fiberRelGood_eq_of_mem hfg
        have hYz' : Y z ≤ r := by simpa using hYz
        rw [hYeq] at hYz'
        exact hYz'
      exact ⟨hfg, hrel, hball⟩
    · intro hz
      rcases hz with ⟨hfg, hrel, hball⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show fiberGood α T f χ row flow n s N i j Z z
        exact hfg
      · show ‖position z - ζ‖ ≤ c
        exact hball
      · show fiberRelGood α χ row flow n s N i j u Z z ≤ r
        rw [fiberRelGood_eq_of_mem hfg]
        exact hrel
  have hzero : μ ((G ∩ B) ∩ {z : Phase | Y z ≤ 0}) = 0 := by
    have h0 := hCtp (r := 0) le_rfl
    rw [← hset_eq 0] at h0
    have hc3 : (0 : ℝ) ≤ c ^ 3 := by positivity
    have hinner : min (c ^ 3) ((0 : ℝ) ^ 3 * c ^ 3 / u ^ 3) = 0 := by
      have hzero : ((0 : ℝ) ^ 3 * c ^ 3 / u ^ 3) = 0 := by simp
      rw [hzero, min_eq_right hc3]
    have hz : ENNReal.ofReal (Ctp * min (0 ^ 3)
        (min (c ^ 3) (0 ^ 3 * c ^ 3 / u ^ 3))) = 0 := by
      have hzero0 : min ((0 : ℝ) ^ 3) (0 : ℝ) = 0 := by norm_num
      rw [hinner, hzero0, mul_zero, ENNReal.ofReal_zero]
    rw [hz] at h0
    exact le_antisymm h0 bot_le
  -- pointwise rewrite of the integrand
  have hpt : ∀ z : Phase,
      ENNReal.ofReal (fiberGoodSingle l α χ row flow n s N i j u Z z) *
          (G ∩ B).indicator (fun _ => (1 : ℝ≥0∞)) z =
      ENNReal.ofReal ((a + Y z) ^ (-β)) *
          ((G ∩ B) ∩ {z' : Phase | Y z' ≤ L}).indicator (fun _ => (1 : ℝ≥0∞)) z := by
    intro z
    have h1 := congrFun (ofReal_fiberGoodSingle_eq (l := l) (α := α) (T := T) (f := f)
      (χ := χ) (row := row) (flow := flow) (u := u) (Z := Z) (n := n) (s := s) (N := N)
      (i := i) (j := j)) z
    rw [h1]
    simp only [hadef, hLdef, hRdef, hβdef, ← hYdef, ← hGdef, ← hBdef]
    by_cases hGz : z ∈ G
    · have hGz' : fiberGood α T f χ row flow n s N i j Z z := hGz
      by_cases hBz : z ∈ B
      · by_cases hYz : Y z ≤ L
        · have hm1 : z ∈ G ∩ {z' : Phase | Y z' ≤ L} := ⟨hGz, hYz⟩
          have hm2 : z ∈ G ∩ B := ⟨hGz, hBz⟩
          have hm3 : z ∈ (G ∩ B) ∩ {z' : Phase | Y z' ≤ L} := ⟨hm2, hYz⟩
          rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2,
            Set.indicator_of_mem hm3]
          simp
        · have hn1 : z ∉ G ∩ {z' : Phase | Y z' ≤ L} := fun h => hYz h.2
          have hn3 : z ∉ (G ∩ B) ∩ {z' : Phase | Y z' ≤ L} := fun h => hYz h.2
          rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn3]
          simp
      · have hn2 : z ∉ G ∩ B := fun h => hBz h.2
        have hn3 : z ∉ (G ∩ B) ∩ {z' : Phase | Y z' ≤ L} := fun h => hBz h.1.2
        rw [Set.indicator_of_notMem hn2, Set.indicator_of_notMem hn3]
        simp
    · have hn1 : z ∉ G ∩ {z' : Phase | Y z' ≤ L} := fun h => hGz h.1
      have hn2 : z ∉ G ∩ B := fun h => hGz h.1
      have hn3 : z ∉ (G ∩ B) ∩ {z' : Phase | Y z' ≤ L} := fun h => hGz h.1.1
      rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2,
        Set.indicator_of_notMem hn3]
      simp
  have hrewrite : (∫⁻ z : Phase, ENNReal.ofReal (fiberGoodSingle l α χ row flow n s N i j u Z z) *
        (G ∩ B).indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ) =
      ∫⁻ z : Phase, ENNReal.ofReal ((a + Y z) ^ (-β)) *
        ((G ∩ B) ∩ {z' : Phase | Y z' ≤ L}).indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ := by
    apply lintegral_congr; intro z; exact hpt z
  rw [hrewrite]
  have hlin := lintegral_ofReal_rpow_indicator_le_tsum (μ := μ) (G := G ∩ B) hG'meas hYmeas hYnn
    (a := a) (L := L) (β := β) ha hL hβ hzero
  refine hlin.trans ?_
  apply tsum_le_tsum
  intro k
  have hr : 0 ≤ L * (1 / 2 : ℝ) ^ k := by positivity
  have hmeask := hCtp (r := L * (1 / 2 : ℝ) ^ k) hr
  rw [← hset_eq (L * (1 / 2 : ℝ) ^ k)] at hmeask
  calc ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
        μ ((G ∩ B) ∩ {z : Phase | Y z ≤ L * (1 / 2 : ℝ) ^ k})
      ≤ ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
          ENNReal.ofReal (Ctp * min ((L * (1 / 2 : ℝ) ^ k) ^ 3)
            (min (c ^ 3) ((L * (1 / 2 : ℝ) ^ k) ^ 3 * c ^ 3 / u ^ 3))) :=
        mul_le_mul' le_rfl hmeask
    _ = ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
          ENNReal.ofReal (Ctp * min ((L * (1 / 2 : ℝ) ^ k) ^ 3)
            (min (c ^ 3) ((L * (1 / 2 : ℝ) ^ k) ^ 3 * c ^ 3 / u ^ 3))) := rfl
    _ = ENNReal.ofReal
          ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (k + 1)) ^ (-(l - (row.d : ℝ)))) *
        ENNReal.ofReal (Ctp * min (((2 * signRstar row N) * (1 / 2 : ℝ) ^ k) ^ 3)
          (min (c ^ 3) (((2 * signRstar row N) * (1 / 2 : ℝ) ^ k) ^ 3 * c ^ 3 / u ^ 3))) := by
        rw [hadef, hLdef, hRdef, hβdef]

lemma spatialShellConstant_nonneg {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) :
    0 ≤ spatialShellConstant d := by
  unfold spatialShellConstant
  set β : ℝ := 2 - d with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  set R : ℝ := (1 / 2 : ℝ) ^ (-β) with hRdef
  have hR1 : 1 < R := dyadic_ratio_gt_one hβ
  have hRpos : 0 < R := by linarith
  have hpos1 : 0 < R / (R - 1) := by positivity
  have hpos2 : 0 < 1 / (1 - (1 / 2 : ℝ) ^ (1 + d)) := by
    have h := one_sub_half_rpow_pos (by linarith : 0 < 1 + d)
    positivity
  have : 0 < R * (R / (R - 1) + 1 / (1 - (1 / 2 : ℝ) ^ (1 + d))) := by positivity
  exact this.le

lemma weighted_double_sum_le
    {d a L u β : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (ha : 0 < a) (hL : 0 < L) (hL1 : L < 1) (hu : 0 < u) (hu1 : u < 1)
    (hβ0 : 0 < β) (hβ3 : β < 3) (htail : 1 + d < β) :
    (∑' j : ℕ, (a + L * (1 / 2 : ℝ) ^ (j + 1)) ^ (-β) *
      (∑' k : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ j) u k)) ≤
      spatialShellConstant d *
        (u ^ (-(2 - d)) *
            (8 * (2 : ℝ) ^ β * (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7)) *
            ((min L u) ^ 3 * (max a (min L u)) ^ (-β)) +
          ((2 : ℝ) ^ β * ((1 - (2 : ℝ) ^ ((1 + d) - β))⁻¹ +
              (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹)) *
            (max a u) ^ ((1 + d) - β)) := by
  set q : ℝ := 1 / 2 with hq
  have hq0 : (0 : ℝ) ≤ q := by rw [hq]; norm_num
  have hq1 : q < (1 : ℝ) := by rw [hq]; norm_num
  set Csp : ℝ := spatialShellConstant d with hCsp
  have hCsp_nn : 0 ≤ Csp := by rw [hCsp]; exact spatialShellConstant_nonneg hd0 hd1
  set r : ℕ → ℝ := fun j => L * q ^ j with hr
  set rv : ℕ → ℝ := fun j => (a + L * q ^ (j + 1)) ^ (-β) with hrv
  set W : ℕ → ℝ := fun j => ∑' k : ℕ, spatialSummand d (r j) u k with hW
  have hrpos : ∀ j, 0 < r j := fun j => mul_pos hL (pow_pos (by rw [hq]; norm_num) j)
  have hrlt1 : ∀ j, r j < 1 := by
    intro j
    have hqle : q ^ j ≤ 1 := pow_le_one₀ hq0 hq1.le
    have hle : r j ≤ L := by
      rw [hr]
      simpa [mul_one] using mul_le_mul_of_nonneg_left hqle hL.le
    linarith
  have hrv_nonneg : ∀ j, 0 ≤ rv j := by
    intro j; rw [hrv]; exact Real.rpow_nonneg (by positivity) _
  have hW_nonneg : ∀ j, 0 ≤ W j := by
    intro j; rw [hW]; exact tsum_nonneg fun k => spatialSummand_nonneg (hrpos j).le hu k
  -- bound each spatial sum
  have hWb : ∀ j, W j ≤
      Csp * (if r j ≤ u then r j ^ 3 * u ^ (-(2 - d)) else r j ^ (1 + d)) := by
    intro j
    by_cases hju : r j ≤ u
    · have h := tsum_spatial_shell_le_of_le_u (d := d) (r := r j) (u := u)
        hd0 hd1 (hrpos j) hu hu1 hju
      rw [if_pos hju]
      exact h.trans_eq (by rw [hCsp])
    · have hju' : u ≤ r j := le_of_not_ge hju
      have h := tsum_spatial_shell_le_of_ge_u (d := d) (r := r j) (u := u)
        hd0 hd1 (hrpos j) (hrlt1 j) hu hju'
      rw [if_neg hju]
      exact h.trans_eq (by rw [hCsp])
  -- tail exponent decomposition
  set A : ℕ → ℝ := fun j => if r j ≤ u then rv j * r j ^ 3 else 0 with hA
  set B : ℕ → ℝ := fun j => if u < r j then rv j * r j ^ (1 + d) else 0 with hB
  set g : ℕ → ℝ := fun j => u ^ (-(2 - d)) * A j + B j with hg
  have hA_nn : ∀ j, 0 ≤ A j := by
    intro j
    by_cases h : r j ≤ u
    · simp only [hA, if_pos h]
      exact mul_nonneg (hrv_nonneg j) (pow_nonneg (hrpos j).le 3)
    · simp only [hA, if_neg h]
      exact le_rfl
  have hB_nn : ∀ j, 0 ≤ B j := by
    intro j
    by_cases h : u < r j
    · simp only [hB, if_pos h]
      exact mul_nonneg (hrv_nonneg j) (Real.rpow_nonneg (hrpos j).le _)
    · simp only [hB, if_neg h]
      exact le_rfl
  have hg_nn : ∀ j, 0 ≤ g j := by
    intro j; rw [hg]
    have hu_nn : 0 ≤ u ^ (-(2 - d)) := Real.rpow_nonneg hu.le _
    exact add_nonneg (mul_nonneg hu_nn (hA_nn j)) (hB_nn j)
  -- summability of a geometric majorant
  have hgeom1 : Summable (fun j : ℕ => (1 / 8 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom2 : Summable (fun j : ℕ => (q ^ (1 + d)) ^ j) := by
    apply summable_geometric_of_lt_one (half_rpow_nonneg (1 + d))
    exact half_rpow_lt_one (by linarith)
  have hA_summ : Summable A := by
    refine Summable.of_nonneg_of_le (f := fun j : ℕ =>
      (a ^ (-β) * L ^ 3) * (1 / 8 : ℝ) ^ j) (fun j => hA_nn j) (fun j => ?_)
      (hgeom1.mul_left _)
    simp only [hA]
    by_cases h : r j ≤ u
    · rw [if_pos h]
      have hrvle : rv j ≤ a ^ (-β) := by
        rw [hrv]
        exact Real.rpow_le_rpow_of_nonpos ha (by
          have : 0 ≤ L * q ^ (j + 1) := mul_nonneg hL.le (pow_nonneg hq0 _)
          linarith) (by linarith)
      have hr3 : r j ^ 3 = L ^ 3 * (1 / 8 : ℝ) ^ j := by
        rw [hr, mul_pow, ← half_pow_cube]
      rw [hr3]
      calc rv j * (L ^ 3 * (1 / 8 : ℝ) ^ j)
          ≤ a ^ (-β) * (L ^ 3 * (1 / 8 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_right hrvle (by positivity)
        _ = (a ^ (-β) * L ^ 3) * (1 / 8 : ℝ) ^ j := by ring
    · rw [if_neg h]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _) (pow_nonneg hL.le 3))
        (pow_nonneg (by norm_num) j)
  have hB_summ : Summable B := by
    refine Summable.of_nonneg_of_le (f := fun j : ℕ =>
      (a ^ (-β) * L ^ (1 + d)) * (q ^ (1 + d)) ^ j) (fun j => hB_nn j) (fun j => ?_)
      (hgeom2.mul_left _)
    simp only [hB]
    by_cases h : u < r j
    · rw [if_pos h]
      have hrvle : rv j ≤ a ^ (-β) := by
        rw [hrv]
        exact Real.rpow_le_rpow_of_nonpos ha (by
          have : 0 ≤ L * q ^ (j + 1) := mul_nonneg hL.le (pow_nonneg hq0 _)
          linarith) (by linarith)
      have hpow : r j ^ (1 + d) = L ^ (1 + d) * (q ^ (1 + d)) ^ j := by
        rw [hr, Real.mul_rpow hL.le (pow_nonneg hq0 j), half_pow_rpow (1 + d) j]
      rw [hpow]
      calc rv j * (L ^ (1 + d) * (q ^ (1 + d)) ^ j)
          ≤ a ^ (-β) * (L ^ (1 + d) * (q ^ (1 + d)) ^ j) :=
            mul_le_mul_of_nonneg_right hrvle (by positivity)
        _ = (a ^ (-β) * L ^ (1 + d)) * (q ^ (1 + d)) ^ j := by ring
    · rw [if_neg h]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _)
        (Real.rpow_nonneg hL.le _)) (pow_nonneg (half_rpow_nonneg _) j)
  have hg_summ : Summable g := by
    have h := (hA_summ.mul_left (u ^ (-(2 - d)))).add hB_summ
    simpa [hg] using h
  -- identify `∑ g` with cutoff and tail sums
  have hg_eq : (∑' j : ℕ, g j) =
      u ^ (-(2 - d)) * (∑' j : ℕ, A j) + ∑' j : ℕ, B j := by
    have hA_mul : Summable (fun j : ℕ => u ^ (-(2 - d)) * A j) := hA_summ.mul_left _
    calc (∑' j : ℕ, g j)
        = ∑' j : ℕ, (u ^ (-(2 - d)) * A j + B j) := rfl
      _ = (∑' j : ℕ, u ^ (-(2 - d)) * A j) + ∑' j : ℕ, B j :=
          hA_mul.tsum_add hB_summ
      _ = u ^ (-(2 - d)) * (∑' j : ℕ, A j) + ∑' j : ℕ, B j := by rw [tsum_mul_left]
  have hA_bound : (∑' j : ℕ, A j) ≤
      8 * (2 : ℝ) ^ β * (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
        ((min L u) ^ 3 * (max a (min L u)) ^ (-β)) := by
    have h := tsum_shifted_cutoff_cube_le (a := a) (L := L) (u := u) (β := β)
      ha hL hu hβ0 hβ3
    simpa [hA, hrv, hr, hq] using h
  have hB_bound : (∑' j : ℕ, B j) ≤
      ((2 : ℝ) ^ β * ((1 - (2 : ℝ) ^ ((1 + d) - β))⁻¹ +
          (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹)) * (max a u) ^ ((1 + d) - β) := by
    have h := tsum_shifted_tail_le (a := a) (L := L) (u := u) (s := 1 + d) (β := β)
      ha hL hu (by linarith) htail
    simpa [hB, hrv, hr, hq] using h
  -- pointwise bound and summation
  have hterm : ∀ j : ℕ, rv j * W j ≤ Csp * g j := by
    intro j
    by_cases hju : r j ≤ u
    · have hWj := hWb j
      rw [if_pos hju] at hWj
      have h := mul_le_mul_of_nonneg_left hWj (hrv_nonneg j)
      rw [← mul_assoc, mul_comm (rv j) Csp, mul_assoc] at h
      have hgval : g j = rv j * (r j ^ 3 * u ^ (-(2 - d))) := by
        simp only [hg, hA, hB, if_pos hju, if_neg (not_lt.mpr hju)]
        ring
      rw [hgval]
      exact h
    · have hju' : u < r j := lt_of_not_ge hju
      have hWj := hWb j
      rw [if_neg hju] at hWj
      have h := mul_le_mul_of_nonneg_left hWj (hrv_nonneg j)
      rw [← mul_assoc, mul_comm (rv j) Csp, mul_assoc] at h
      have hgval : g j = rv j * r j ^ (1 + d) := by
        simp only [hg, hA, hB, if_neg hju, if_pos hju']
        ring
      rw [hgval]
      exact h
  have hrvW_summ : Summable (fun j : ℕ => rv j * W j) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hrv_nonneg j) (hW_nonneg j))
      (fun j => hterm j) (hg_summ.mul_left Csp)
  have hsum_le : (∑' j : ℕ, rv j * W j) ≤ Csp * (∑' j : ℕ, g j) := by
    have h := hrvW_summ.tsum_le_tsum (fun j => hterm j) (hg_summ.mul_left Csp)
    calc (∑' j : ℕ, rv j * W j) ≤ ∑' j : ℕ, Csp * g j := h
      _ = Csp * (∑' j : ℕ, g j) := tsum_mul_left
  calc (∑' j : ℕ, (a + L * (1 / 2 : ℝ) ^ (j + 1)) ^ (-β) *
        (∑' k : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ j) u k))
      = ∑' j : ℕ, rv j * W j := by
          apply tsum_congr; intro j; simp [hrv, hW, hr, hq]
    _ ≤ Csp * (∑' j : ℕ, g j) := hsum_le
    _ = Csp * (u ^ (-(2 - d)) * (∑' j : ℕ, A j) + ∑' j : ℕ, B j) := by rw [hg_eq]
    _ ≤ Csp * (u ^ (-(2 - d)) *
          (8 * (2 : ℝ) ^ β * (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
            ((min L u) ^ 3 * (max a (min L u)) ^ (-β))) +
          ((2 : ℝ) ^ β * ((1 - (2 : ℝ) ^ ((1 + d) - β))⁻¹ +
              (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹)) * (max a u) ^ ((1 + d) - β)) := by
        refine mul_le_mul_of_nonneg_left ?_ hCsp_nn
        exact add_le_add (mul_le_mul_of_nonneg_left hA_bound (Real.rpow_nonneg hu.le _))
          hB_bound
    _ = spatialShellConstant d *
        (u ^ (-(2 - d)) *
            (8 * (2 : ℝ) ^ β * (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7)) *
            ((min L u) ^ 3 * (max a (min L u)) ^ (-β)) +
          ((2 : ℝ) ^ β * ((1 - (2 : ℝ) ^ ((1 + d) - β))⁻¹ +
              (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹)) *
            (max a u) ^ ((1 + d) - β)) := by rw [hCsp]; ring


end RieszChaos.ProofsB.S11
