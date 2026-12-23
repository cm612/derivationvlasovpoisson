module

public import CoulombCutoff.Long.S1Intro.Defs
public import CoulombCutoff.Long.S6Visits.SharpnessDefs
public import CoulombCutoff.Long.S5Paths.MultNetAux
public import CoulombCutoff.Long.S2Law.VPLongDatum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Overlap counting for the cluster events (auxiliary to rev3 §6.2, `eq:lower`)

Pure combinatorics used by `trajectory_cluster_events` (B.6.7; rev3 L2176-2180): for `k`-subsets
`S` of `Fin N`, the number of `k`-subsets `S'` with `|S ∩ S'| = j` is at most `2^k N^{k-j}`, and a
sum over ordered pairs of distinct `k`-subsets of a function of `|S ∩ S'|` is bounded by
`2^k ∑_{j<k} N^{2k-j} g(j)`. These give the overlap sum of the leaf from pairwise bounds.
-/

@[expose] public section

namespace CoulombCutoff

open Finset

/-- The `k`-subsets `S'` of `Fin N` with `|S ∩ S'| = j` number at most `2^k N^{k-j}`, for a
`k`-set `S` and `j ≤ k` (auxiliary to B.6.7). -/
theorem sharp_card_inter_fiber_le {N k j : ℕ} (hjk : j ≤ k) (S : Finset (Fin N))
    (hS : S.card = k) :
    ((powersetCard k (univ : Finset (Fin N))).filter (fun S' => (S ∩ S').card = j)).card ≤
      2 ^ k * N ^ (k - j) := by
  have hsub : (powersetCard k (univ : Finset (Fin N))).filter (fun S' => (S ∩ S').card = j) ⊆
      ((powersetCard j S) ×ˢ (powersetCard (k - j) (univ \ S))).image
        (fun p => p.1 ∪ p.2) := by
    intro S' hS'
    rw [mem_filter, mem_powersetCard] at hS'
    obtain ⟨⟨_, hcard⟩, hint⟩ := hS'
    rw [mem_image]
    refine ⟨(S ∩ S', S' \ S), ?_, ?_⟩
    · rw [mem_product, mem_powersetCard, mem_powersetCard]
      refine ⟨⟨inter_subset_left, hint⟩,
        ⟨sdiff_subset_sdiff (subset_univ _) subset_rfl, ?_⟩⟩
      show (S' \ S).card = k - j
      have h1 := card_sdiff_add_card_inter S' S
      rw [inter_comm] at h1
      omega
    · ext x
      by_cases hx : x ∈ S <;> by_cases hx' : x ∈ S' <;> simp [hx, hx']
  have hcompl : (univ \ S).card = N - k := by
    rw [← compl_eq_univ_sdiff, card_compl, Fintype.card_fin, hS]
  have hch1 : (S.card).choose j ≤ 2 ^ k := by
    rw [hS]; exact (Nat.choose_le_two_pow k j)
  have hch2 : ((N - k).choose (k - j) : ℝ) ≤ (N : ℝ) ^ (k - j) := by
    have h1 := Nat.choose_le_pow_div (α := ℝ) (k - j) (N - k)
    have h2 : ((N - k : ℕ) : ℝ) ^ (k - j) ≤ (N : ℝ) ^ (k - j) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le N k) _
    have h3 : (1 : ℝ) ≤ ((k - j).factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc ((N - k).choose (k - j) : ℝ)
        ≤ ((N - k : ℕ) : ℝ) ^ (k - j) / ((k - j).factorial : ℝ) := h1
      _ ≤ ((N - k : ℕ) : ℝ) ^ (k - j) := div_le_self (by positivity) h3
      _ ≤ (N : ℝ) ^ (k - j) := h2
  have hch2' : (N - k).choose (k - j) ≤ N ^ (k - j) := by
    have : (((N - k).choose (k - j) : ℕ) : ℝ) ≤ ((N ^ (k - j) : ℕ) : ℝ) := by
      push_cast; exact hch2
    exact_mod_cast this
  calc ((powersetCard k (univ : Finset (Fin N))).filter (fun S' => (S ∩ S').card = j)).card
      ≤ (((powersetCard j S) ×ˢ (powersetCard (k - j) (univ \ S))).image
          (fun p => p.1 ∪ p.2)).card := card_le_card hsub
    _ ≤ ((powersetCard j S) ×ˢ (powersetCard (k - j) (univ \ S))).card := card_image_le
    _ = S.card.choose j * (univ \ S).card.choose (k - j) := by
        rw [card_product, card_powersetCard, card_powersetCard]
    _ = S.card.choose j * (N - k).choose (k - j) := by rw [hcompl]
    _ ≤ 2 ^ k * N ^ (k - j) := by
        rw [hS] at hch1 ⊢
        exact Nat.mul_le_mul hch1 hch2'

/-- `C(N, k) ≤ N^k` in `ℝ` (auxiliary to B.6.7). -/
theorem sharp_choose_le_pow_real (N k : ℕ) : ((N.choose k : ℕ) : ℝ) ≤ (N : ℝ) ^ k := by
  have h1 := Nat.choose_le_pow_div (α := ℝ) k N
  have h3 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact h1.trans (div_le_self (by positivity) h3)

/-- **Overlap sum over pairs** (auxiliary to B.6.7; rev3 L2176-2180): if `h S S' ≤ g(|S ∩ S'|)`
for ordered pairs of distinct `k`-subsets of `Fin N` and `g ≥ 0`, then the total
`∑_{S ≠ S'} h(S, S')` is at most `2^k ∑_{j<k} N^{2k-j} g(j)` (the `j`-th term counts the pairs
with `|S ∩ S'| = j`, of which there are `≤ 2^k N^{2k-j}`). -/
theorem sharp_overlap_sum_le {N k : ℕ} (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j)
    (h : Finset (Fin N) → Finset (Fin N) → ℝ)
    (hh : ∀ S ∈ powersetCard k (univ : Finset (Fin N)),
      ∀ S' ∈ (powersetCard k (univ : Finset (Fin N))).erase S, h S S' ≤ g (S ∩ S').card) :
    ∑ S ∈ powersetCard k (univ : Finset (Fin N)),
        ∑ S' ∈ (powersetCard k (univ : Finset (Fin N))).erase S, h S S' ≤
      2 ^ k * ∑ j ∈ range k, (N : ℝ) ^ (2 * k - j) * g j := by
  set pc := powersetCard k (univ : Finset (Fin N)) with hpc
  set B : ℝ := 2 ^ k * ∑ j ∈ range k, (N : ℝ) ^ (k - j) * g j with hB
  have hB0 : 0 ≤ B :=
    mul_nonneg (by positivity) (sum_nonneg fun j _ => mul_nonneg (by positivity) (hg j))
  have inner : ∀ S ∈ pc, ∑ S' ∈ pc.erase S, h S S' ≤ B := by
    intro S hS
    have hSk : S.card = k := (mem_powersetCard.mp hS).2
    have hmaps : ∀ S' ∈ pc.erase S, (S ∩ S').card ∈ range k := by
      intro S' hS'
      rw [mem_erase] at hS'
      have hS'pc := mem_powersetCard.mp hS'.2
      rw [mem_range]
      have hne : S ∩ S' ≠ S := by
        intro heq
        apply hS'.1
        have hsub : S ⊆ S' := by rw [← heq]; exact inter_subset_right
        exact (eq_of_subset_of_card_le hsub (by omega)).symm
      have hlt : S ∩ S' ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, hne⟩
      have := card_lt_card hlt
      omega
    calc ∑ S' ∈ pc.erase S, h S S' ≤ ∑ S' ∈ pc.erase S, g (S ∩ S').card :=
          sum_le_sum fun S' hS' => hh S hS S' hS'
      _ = ∑ j ∈ range k,
          ∑ S' ∈ (pc.erase S).filter (fun S' => (S ∩ S').card = j), g j := by
          rw [← sum_fiberwise_of_maps_to hmaps]
          exact sum_congr rfl fun j _ => sum_congr rfl fun S' hS' => by
            rw [(mem_filter.mp hS').2]
      _ ≤ ∑ j ∈ range k, (2 ^ k * (N : ℝ) ^ (k - j)) * g j := by
          refine sum_le_sum fun j hj => ?_
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hg j)
          have hjk : j ≤ k := (mem_range.mp hj).le
          have hc := sharp_card_inter_fiber_le hjk S hSk
          have hsub : (pc.erase S).filter (fun S' => (S ∩ S').card = j) ⊆
              pc.filter (fun S' => (S ∩ S').card = j) := by
            intro x hx
            rw [mem_filter, mem_erase] at hx
            exact mem_filter.mpr ⟨hx.1.2, hx.2⟩
          have hc' : (((pc.erase S).filter (fun S' => (S ∩ S').card = j)).card : ℝ) ≤
              ((2 ^ k * N ^ (k - j) : ℕ) : ℝ) := by
            exact_mod_cast (card_le_card hsub).trans hc
          push_cast at hc'
          exact hc'
      _ = B := by
          rw [hB, mul_sum]
          exact sum_congr rfl fun j _ => by ring
  have hcard : (pc.card : ℝ) ≤ (N : ℝ) ^ k := by
    rw [hpc, card_powersetCard, card_univ, Fintype.card_fin]
    exact sharp_choose_le_pow_real N k
  have hmain : (N : ℝ) ^ k * B = 2 ^ k * ∑ j ∈ range k, (N : ℝ) ^ (2 * k - j) * g j := by
    rw [hB, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjk : j < k := mem_range.mp hj
    have e : (N : ℝ) ^ (2 * k - j) = (N : ℝ) ^ k * (N : ℝ) ^ (k - j) := by
      rw [← pow_add]; congr 1; omega
    rw [e]; ring
  calc ∑ S ∈ pc, ∑ S' ∈ pc.erase S, h S S'
      ≤ ∑ S ∈ pc, B := sum_le_sum fun S hS => inner S hS
    _ = (pc.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ k * B := mul_le_mul_of_nonneg_right hcard hB0
    _ = _ := hmain

open MeasureTheory

/-- **Star formula** (auxiliary to B.6.7; rev3 L2163-2174): the initial-law probability that the
root `Z p` lies in `A` and every `Z i`, `i ∈ I` (`p ∉ I`), is related to it by `B i` equals
`∫⁻_{x ∈ A} ∏_{i ∈ I} μ{y | (x, y) ∈ B i} dμ(x)`
(Fubini: the coordinates of `I` are integrated first). -/
theorem sharp_star_eq {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (p : Fin N)
    (I : Finset (Fin N)) (hp : p ∉ I) (A : Set Phase) (hA : MeasurableSet A)
    (B : Fin N → Set (Phase × Phase)) (hB : ∀ i, MeasurableSet (B i)) :
    Measure.pi (fun _ : Fin N => μ) {Z | Z p ∈ A ∧ ∀ i ∈ I, (Z p, Z i) ∈ B i} =
      ∫⁻ x in A, ∏ i ∈ I, μ {y | (x, y) ∈ B i} ∂μ := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) (fun j => j ∈ I)
  set pp : {i // ¬ i ∈ I} := ⟨p, hp⟩ with hpp
  let Bs : Set ((∀ i : {i // i ∈ I}, Phase) × (∀ i : {i // ¬ i ∈ I}, Phase)) :=
    {q | q.2 pp ∈ A ∧ ∀ j : {i // i ∈ I}, (q.2 pp, q.1 j) ∈ B j.1}
  have hBs : MeasurableSet Bs := by
    have h1 : MeasurableSet {q : (∀ i : {i // i ∈ I}, Phase) × (∀ i : {i // ¬ i ∈ I}, Phase) |
        q.2 pp ∈ A} :=
      hA.preimage ((measurable_pi_apply pp).comp measurable_snd)
    have h2 : MeasurableSet (⋂ j : {i // i ∈ I},
        {q : (∀ i : {i // i ∈ I}, Phase) × (∀ i : {i // ¬ i ∈ I}, Phase) |
          (q.2 pp, q.1 j) ∈ B j.1}) := by
      refine MeasurableSet.iInter fun j => ?_
      have hm : Measurable fun q : (∀ i : {i // i ∈ I}, Phase) × (∀ i : {i // ¬ i ∈ I}, Phase) =>
          (q.2 pp, q.1 j) :=
        ((measurable_pi_apply pp).comp measurable_snd).prodMk
          ((measurable_pi_apply j).comp measurable_fst)
      exact hm (hB j.1)
    have h3 : Bs = {q : (∀ i : {i // i ∈ I}, Phase) × (∀ i : {i // ¬ i ∈ I}, Phase) |
        q.2 pp ∈ A} ∩ ⋂ j : {i // i ∈ I},
          {q : (∀ i : {i // i ∈ I}, Phase) × (∀ i : {i // ¬ i ∈ I}, Phase) |
            (q.2 pp, q.1 j) ∈ B j.1} := by
      ext q; simp [Bs]
    rw [h3]
    exact h1.inter h2
  have hset : {Z : Fin N → Phase | Z p ∈ A ∧ ∀ i ∈ I, (Z p, Z i) ∈ B i} =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Phase) (fun j => j ∈ I)) ⁻¹' Bs := by
    ext Z
    simp [Bs, pp, MeasurableEquiv.piEquivPiSubtypeProd]
  rw [hset, hmp.measure_preimage hBs.nullMeasurableSet, Measure.prod_apply_symm hBs]
  have hgm : Measurable (A.indicator (fun x => ∏ i ∈ I, μ {y | (x, y) ∈ B i})) := by
    refine Measurable.indicator ?_ hA
    exact Finset.measurable_prod _ fun i _ => measurable_measure_prodMk_left (hB i)
  have hinner : ∀ y : (∀ i : {i // ¬ i ∈ I}, Phase),
      (Measure.pi fun _ : {i // i ∈ I} => μ) ((fun x => (x, y)) ⁻¹' Bs) =
        A.indicator (fun x => ∏ i ∈ I, μ {w | (x, w) ∈ B i}) (y pp) := by
    intro y
    by_cases hy : y pp ∈ A
    · have hpre : ((fun x => (x, y)) ⁻¹' Bs) = Set.pi Set.univ
          (fun j : {i // i ∈ I} => {w | (y pp, w) ∈ B j.1}) := by
        ext x; simp [Bs, hy]
      rw [hpre, Measure.pi_pi, Set.indicator_of_mem hy]
      exact (Finset.prod_subtype I (fun _ => Iff.rfl) (fun i => μ {w | (y pp, w) ∈ B i})).symm
    · have hpre : ((fun x => (x, y)) ⁻¹' Bs) = ∅ := by
        ext x; simp [Bs, hy]
      rw [hpre, measure_empty, Set.indicator_of_notMem hy]
  calc _ = ∫⁻ y, A.indicator (fun x => ∏ i ∈ I, μ {w | (x, w) ∈ B i}) (y pp)
        ∂(Measure.pi fun _ : {i // ¬ i ∈ I} => μ) := by
          refine lintegral_congr fun y => ?_
          convert hinner y
    _ = _ := by
          have hev := (measurePreserving_eval (fun _ : {i // ¬ i ∈ I} => μ) pp).lintegral_comp hgm
          refine (hev.trans ?_)
          exact lintegral_indicator hA _

/-- The one-particle initial measure `f_in dz` is a probability measure (auxiliary to B.6.7; the
proof of `initialLaw_isProb_of_isLongDatum`). -/
theorem sharp_isProb {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (h : IsLongDatum W n fin) :
    IsProbabilityMeasure (initialMeasure fin) := by
  refine ⟨?_⟩
  unfold initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable
      (Filter.Eventually.of_forall fun z => h.nonneg z), h.integral_eq_one]
  simp

/-- `f_in` is continuous (auxiliary to B.6.7): `f_in = ((f_in/W)^{1/2})² W` with `W` of class `C²`
and `(f_in/W)^{1/2} ∈ C¹` (`IsLongDatum.holder`). -/
theorem sharp_fin_continuous {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (h : IsLongDatum W n fin) :
    Continuous fin := by
  have hg := (h.holder (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num)
    (by norm_num)).1.continuous
  have hW : Continuous W := h.W_contDiff.continuous
  have hsq : ∀ z, fin z = ((fin z / W z) ^ (1 / 2 : ℝ)) ^ 2 * W z := by
    intro z
    have hpos := h.W_pos z
    have hnn : 0 ≤ fin z / W z := div_nonneg (h.nonneg z) hpos.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num
    rw [div_mul_cancel₀ _ hpos.ne']
  exact Continuous.congr ((hg.pow 2).mul hW) (fun z => (hsq z).symm)

/-- `f_in` is bounded (auxiliary to B.6.7; from `f_in ≤ C W` and `W ≤ C ⟨v⟩^{-n}`, `n > 3`). -/
theorem sharp_fin_bdd {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (h : IsLongDatum W n fin) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, fin z ≤ K := by
  obtain ⟨C, hC0, hC⟩ := h.vpLong_fin_le
  obtain ⟨Cd, hCd⟩ := h.W_decay
  refine ⟨C * |Cd|, mul_nonneg hC0 (abs_nonneg _), fun z => ?_⟩
  have hbase : (1 : ℝ) ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ‖z.2‖ ^ 2 by nlinarith [sq_nonneg ‖z.2‖])
    rwa [Real.sqrt_one] at this
  have hs1 : Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith [h.n_gt])
  have hs0 : 0 ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) := by positivity
  have hWz : W z ≤ |Cd| :=
    calc W z ≤ Cd * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) := hCd z
      _ ≤ |Cd| * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hs0
      _ ≤ |Cd| := mul_le_of_le_one_right (abs_nonneg _) hs1
  exact (hC z).trans (mul_le_mul_of_nonneg_left hWz hC0)

/-- The constant `κ = vol(B_{ℝ³}(0,1))` (auxiliary to B.6.7). -/
noncomputable def sharpKappa : ℝ := (volume (Metric.closedBall (0 : Pos) 1)).toReal

theorem sharpKappa_pos : 0 < sharpKappa := by
  unfold sharpKappa
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : Pos) one_pos).ne'
    measure_closedBall_lt_top.ne

/-- Volume of a closed ball in `ℝ³` (auxiliary to B.6.7). -/
theorem sharp_vol_ball (x : Pos) {s : ℝ} (hs : 0 ≤ s) :
    volume (Metric.closedBall x s) = ENNReal.ofReal (s ^ 3 * sharpKappa) := by
  have hfin : volume (Metric.closedBall (0 : Pos) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [Measure.addHaar_closedBall' volume x hs, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (by positivity)]
  unfold sharpKappa
  rw [ENNReal.ofReal_toReal hfin]

/-- Volume of a product of two closed balls of `ℝ³` (auxiliary to B.6.7). -/
theorem sharp_vol_prod (x y : Pos) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume (Metric.closedBall x a ×ˢ Metric.closedBall y b) =
      ENNReal.ofReal (a ^ 3 * sharpKappa) * ENNReal.ofReal (b ^ 3 * sharpKappa) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, sharp_vol_ball x ha, sharp_vol_ball y hb]

/-- Volume of a closed ball of the phase space (auxiliary to B.6.7). -/
theorem sharp_vol_phase (z : Phase) {s : ℝ} (hs : 0 ≤ s) :
    volume (Metric.closedBall z s) =
      ENNReal.ofReal (s ^ 3 * sharpKappa) * ENNReal.ofReal (s ^ 3 * sharpKappa) := by
  have h := closedBall_prod_same z.1 z.2 s
  rw [Prod.mk.eta] at h
  rw [← h, sharp_vol_prod _ _ hs hs]

/-- Upper bound for the initial measure of a set, from `f_in ≤ K` (auxiliary to B.6.7). -/
theorem sharp_meas_le {fin : Phase → ℝ} {K : ℝ} (hK : ∀ z, fin z ≤ K) {B : Set Phase}
    (hB : MeasurableSet B) :
    initialMeasure fin B ≤ ENNReal.ofReal K * volume B := by
  unfold initialMeasure
  rw [withDensity_apply _ hB, ← setLIntegral_const]
  exact setLIntegral_mono measurable_const fun z _ => ENNReal.ofReal_le_ofReal (hK z)

/-- Lower bound for the initial measure of a set, from `f_in ≥ c` on it (auxiliary to B.6.7). -/
theorem sharp_meas_ge {fin : Phase → ℝ} {c : ℝ} {B : Set Phase} (hB : MeasurableSet B)
    (hc : ∀ z ∈ B, c ≤ fin z) :
    ENNReal.ofReal c * volume B ≤ initialMeasure fin B := by
  unfold initialMeasure
  rw [withDensity_apply _ hB, ← setLIntegral_const]
  exact setLIntegral_mono' hB fun z hz => ENNReal.ofReal_le_ofReal (hc z hz)

/-- The relation "`y` is within `a` in position of `x + off` and within `b` in velocity of `x`"
(auxiliary to B.6.7; the cell of a mark relative to its root, as in `sharpCluster`). -/
def sharpRel (off : Pos) (a b : ℝ) : Set (Phase × Phase) :=
  {q | ‖q.2.1 - q.1.1 - off‖ ≤ a ∧ ‖q.2.2 - q.1.2‖ ≤ b}

theorem sharpRel_measurable (off : Pos) (a b : ℝ) : MeasurableSet (sharpRel off a b) := by
  rw [sharpRel, Set.setOf_and]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const)

theorem sharpRel_section (off : Pos) (a b : ℝ) (x : Phase) :
    {y : Phase | (x, y) ∈ sharpRel off a b} =
      Metric.closedBall (x.1 + off) a ×ˢ Metric.closedBall x.2 b := by
  ext y
  simp only [sharpRel, Set.mem_setOf_eq, Set.mem_prod, Metric.mem_closedBall, dist_eq_norm,
    sub_sub]

/-- Norm of the offset `if i = q then (2ε) • e else 0` of `sharpCluster` (auxiliary to B.6.7). -/
theorem sharp_off_norm {N : ℕ} (q i : Fin N) {ε : ℝ} (hε : 0 < ε) {e : Pos} (he : ‖e‖ = 1) :
    ‖(if i = q then (2 * ε) • e else 0 : Pos)‖ ≤ 2 * ε := by
  split_ifs
  · rw [norm_smul, he, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
  · simp only [norm_zero]; positivity

/-- **Lower bound for the cluster event** (rev3 L2144-2149, B.6.7): the probability is at least
`c (ε³η³)^{k-1}`, with the root in a ball where `f_in ≥ c0 > 0` and all cells of volume `δ⁶ κ² ε³η³`
(auxiliary to B.6.7). The proof is the star formula `sharp_star_eq` with the cells of the
other `k-1` marks. -/
theorem sharp_cluster_lower : SharpClusterLower := by
  intro W n fin hD k hk δ hδ hδ1
  haveI hP : IsProbabilityMeasure (initialMeasure fin) := sharp_isProb hD
  have hcont := sharp_fin_continuous hD
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, 0 < fin z₀ := by
    by_contra hcon
    push_neg at hcon
    have h0 : fin = fun _ => 0 := funext fun z => le_antisymm (hcon z) (hD.nonneg z)
    have h1 := hD.integral_eq_one
    rw [h0] at h1
    simp at h1
  set c0 : ℝ := fin z₀ / 2 with hc0
  have hc0pos : 0 < c0 := by rw [hc0]; positivity
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt c0 hc0pos
  set r : ℝ := ρ / 4 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hgood : ∀ z ∈ Metric.closedBall z₀ (2 * r), c0 ≤ fin z := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    have hd : dist z z₀ < ρ := by linarith
    have h2 := abs_lt.mp (by rw [← Real.dist_eq]; exact hball hd : |fin z - fin z₀| < c0)
    linarith [h2.1]
  have hκ := sharpKappa_pos
  have hκ0 := hκ.le
  set κ := sharpKappa with hκdef
  set D0 : ℝ := c0 * δ ^ 6 * κ ^ 2 with hD0
  have hD0pos : 0 < D0 := by rw [hD0]; positivity
  refine ⟨z₀, r, c0 * r ^ 6 * κ ^ 2 * D0 ^ (k - 1), r / 3, hr0, by positivity, by positivity, ?_⟩
  intro N S hS p hpS q hqS hpq ε η hε hεh hη hηh e he
  have hpI : p ∉ S.erase p := Finset.notMem_erase p S
  have hcardI : (S.erase p).card = k - 1 := by
    rw [Finset.card_erase_of_mem hpS, hS]
  have hεδ : 0 ≤ δ * ε := by positivity
  have hηδ : 0 ≤ δ * η := by positivity
  have hε3 : 3 * ε ≤ r := by linarith
  have hη' : η ≤ r := by linarith
  -- the relation of the cells
  set B : Fin N → Set (Phase × Phase) :=
    fun i => sharpRel (if i = q then (2 * ε) • e else 0) (δ * ε) (δ * η) with hBdef
  have hset : sharpCluster z₀ r δ ε η e S p q =
      {Z | Z p ∈ Metric.closedBall z₀ r ∧ ∀ i ∈ S.erase p, (Z p, Z i) ∈ B i} := by
    ext Z
    simp only [sharpCluster, hBdef, sharpRel, Set.mem_setOf_eq, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i hi => ?_⟩
      exact ⟨h2 i hi.2 hi.1 |>.1, h2 i hi.2 hi.1 |>.2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i hi hip => ?_⟩
      exact h2 i ⟨hip, hi⟩
  rw [hset]
  show ENNReal.ofReal _ ≤ Measure.pi (fun _ : Fin N => initialMeasure fin) _
  rw [sharp_star_eq (initialMeasure fin) p (S.erase p) hpI (Metric.closedBall z₀ r)
    Metric.isClosed_closedBall.measurableSet B (fun i => sharpRel_measurable _ _ _)]
  have hδε : δ * ε ≤ ε := mul_le_of_le_one_left hε.le hδ1
  have hδη : δ * η ≤ η := mul_le_of_le_one_left hη.le hδ1
  have hc0nn : 0 ≤ c0 := hc0pos.le
  have hD0nn : 0 ≤ D0 := hD0pos.le
  have hgoodA : ∀ z ∈ Metric.closedBall z₀ r, c0 ≤ fin z := fun z hz =>
    hgood z (Metric.closedBall_subset_closedBall (by linarith) hz)
  -- the cells of the marks
  have hcell : ∀ x ∈ Metric.closedBall z₀ r, ∀ i : Fin N,
      ENNReal.ofReal (D0 * (ε ^ 3 * η ^ 3)) ≤ initialMeasure fin {y | (x, y) ∈ B i} := by
    intro x hx i
    set off : Pos := if i = q then (2 * ε) • e else 0 with hoff
    have hoffn : ‖off‖ ≤ 2 * ε := sharp_off_norm q i hε he
    have hset2 : {y | (x, y) ∈ B i} =
        Metric.closedBall (x.1 + off) (δ * ε) ×ˢ Metric.closedBall x.2 (δ * η) :=
      sharpRel_section off (δ * ε) (δ * η) x
    have hsub : Metric.closedBall (x.1 + off) (δ * ε) ×ˢ Metric.closedBall x.2 (δ * η) ⊆
        Metric.closedBall z₀ (2 * r) := by
      intro y hy
      obtain ⟨h1, h2⟩ := hy
      rw [Metric.mem_closedBall] at h1 h2
      have hxr := hx
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hxr
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
      have t1 := dist_triangle y.1 (x.1 + off) z₀.1
      have t2 := dist_triangle (x.1 + off) x.1 z₀.1
      have t3 : dist (x.1 + off) x.1 = ‖off‖ := by rw [dist_eq_norm]; simp
      have t4 := dist_triangle y.2 x.2 z₀.2
      constructor
      · linarith [hxr.1]
      · linarith [hxr.2]
    rw [hset2]
    have hlb := sharp_meas_ge ((Metric.isClosed_closedBall.prod
      Metric.isClosed_closedBall).measurableSet) (fun z hz => hgood z (hsub hz))
    rw [sharp_vol_prod _ _ (mul_nonneg hδ.le hε.le) (mul_nonneg hδ.le hη.le)] at hlb
    refine le_trans (le_of_eq ?_) hlb
    have hX : 0 ≤ (δ * ε) ^ 3 * κ := mul_nonneg (pow_nonneg (mul_nonneg hδ.le hε.le) 3) hκ0
    have hY : 0 ≤ (δ * η) ^ 3 * κ := mul_nonneg (pow_nonneg (mul_nonneg hδ.le hη.le) 3) hκ0
    rw [← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_mul hc0nn]
    congr 1
    rw [hD0]
    ring
  have hcellprod : ∀ x ∈ Metric.closedBall z₀ r,
      ENNReal.ofReal (D0 * (ε ^ 3 * η ^ 3)) ^ (k - 1) ≤
        ∏ i ∈ S.erase p, initialMeasure fin {y | (x, y) ∈ B i} := by
    intro x hx
    calc _ = ∏ i ∈ S.erase p, ENNReal.ofReal (D0 * (ε ^ 3 * η ^ 3)) := by
          rw [Finset.prod_const, hcardI]
      _ ≤ _ := Finset.prod_le_prod' fun i _ => hcell x hx i
  -- the root
  have hA : ENNReal.ofReal (c0 * r ^ 6 * κ ^ 2) ≤ initialMeasure fin (Metric.closedBall z₀ r) := by
    have hlb := sharp_meas_ge Metric.isClosed_closedBall.measurableSet hgoodA
    rw [sharp_vol_phase z₀ hr0.le] at hlb
    refine le_trans (le_of_eq ?_) hlb
    have hX : 0 ≤ r ^ 3 * κ := mul_nonneg (pow_nonneg hr0.le 3) hκ0
    rw [← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_mul hc0nn]
    congr 1
    ring
  have hDu : 0 ≤ D0 * (ε ^ 3 * η ^ 3) := mul_nonneg hD0nn (by positivity)
  calc ENNReal.ofReal (c0 * r ^ 6 * κ ^ 2 * D0 ^ (k - 1) * (ε ^ 3 * η ^ 3) ^ (k - 1))
      = ENNReal.ofReal (c0 * r ^ 6 * κ ^ 2) * ENNReal.ofReal (D0 * (ε ^ 3 * η ^ 3)) ^ (k - 1) := by
        rw [← ENNReal.ofReal_pow hDu, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow]
        ring
    _ ≤ initialMeasure fin (Metric.closedBall z₀ r) *
          ENNReal.ofReal (D0 * (ε ^ 3 * η ^ 3)) ^ (k - 1) := by gcongr
    _ = ∫⁻ x in Metric.closedBall z₀ r,
          ENNReal.ofReal (D0 * (ε ^ 3 * η ^ 3)) ^ (k - 1) ∂(initialMeasure fin) := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ _ := setLIntegral_mono' Metric.isClosed_closedBall.measurableSet hcellprod

/-- Upper bound for a product probability of a family of relations to one root (auxiliary to
B.6.7; `multNet_pi_event_le` with both roots equal). -/
theorem sharp_pi_upper (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ} (T : Finset (Fin N))
    (r : Fin N → Fin N) (hr : ∀ j ∈ T, r j ∉ T) (R : Set (Phase × Phase)) (hR : MeasurableSet R)
    (p : ℝ) (hP : ∀ x : Phase, μ {z | (x, z) ∈ R} ≤ ENNReal.ofReal p) :
    Measure.pi (fun _ : Fin N => μ) {Z | ∀ j ∈ T, (Z (r j), Z j) ∈ R} ≤
      ENNReal.ofReal p ^ T.card := by
  have hA : ∀ j ∈ T, MeasurableSet
      ({w : Phase × Phase × Phase | (w.1, w.2.2) ∈ R}) := fun j _ =>
    hR.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have h := multNet_pi_event_le μ T r r hr hr
        (fun _ => {w : Phase × Phase × Phase | (w.1, w.2.2) ∈ R})
    hA (fun _ => p) (fun j _ x y => hP x)
  simpa [Finset.prod_const] using h

/-- Cluster facts (auxiliary to B.6.7): on the cluster with root `p ∈ S`, every mark `i ∈ S` is
within `3ε` in position and `η` in velocity of the root. -/
theorem sharp_cluster_rel {N : ℕ} {z₀ : Phase} {r δ ε η : ℝ} {e : Pos} {S : Finset (Fin N)}
    {p q : Fin N} (hδ1 : δ ≤ 1) (_hδ0 : 0 ≤ δ) (hε : 0 < ε) (hη : 0 ≤ η) (he : ‖e‖ = 1)
    (hp : p ∈ S) {Z : Config N} (hZ : Z ∈ sharpCluster z₀ r δ ε η e S p q) :
    ∀ i ∈ S, ‖(Z i).1 - (Z p).1‖ ≤ 3 * ε ∧ ‖(Z i).2 - (Z p).2‖ ≤ η := by
  intro i hi
  simp only [sharpCluster, Set.mem_setOf_eq] at hZ
  by_cases hip : i = p
  · subst hip
    simp only [sub_self, norm_zero]
    exact ⟨by positivity, hη⟩
  · obtain ⟨h1, h2⟩ := hZ.2 i hi hip
    have hoff := sharp_off_norm q i hε he
    have hδε : δ * ε ≤ ε := mul_le_of_le_one_left hε.le hδ1
    have hδη : δ * η ≤ η := mul_le_of_le_one_left hη hδ1
    refine ⟨?_, h2.trans hδη⟩
    calc ‖(Z i).1 - (Z p).1‖
        = ‖((Z i).1 - (Z p).1 - (if i = q then (2 * ε) • e else 0)) +
            (if i = q then (2 * ε) • e else 0)‖ := by rw [sub_add_cancel]
      _ ≤ ‖(Z i).1 - (Z p).1 - (if i = q then (2 * ε) • e else 0)‖ +
            ‖(if i = q then (2 * ε) • e else 0)‖ := norm_add_le _ _
      _ ≤ 3 * ε := by linarith

/-- **Overlaps of two cluster events** (rev3 L2176-2180, B.6.7): the intersection of the clusters
of `S ≠ S'` costs `u^{2k-2}` if `S, S'` are disjoint and `u^{2k-j-1}` if they share `j ≥ 1` indices
(auxiliary to `trajectory_cluster_events`). Disjoint: the two clusters are products of relations to
their own roots (`multNet_pi_event_le`). Shared: all `2k-j` marks lie within `9ε, 9η` of the root of
`S`, so the bound is a product over `2k-j-1` marks. -/
theorem sharp_cluster_pair : SharpClusterPair := by
  intro W n fin hD k hk
  obtain ⟨K, hK0, hK⟩ := sharp_fin_bdd hD
  haveI : IsProbabilityMeasure (initialMeasure fin) := sharp_isProb hD
  have hκ0 := sharpKappa_pos.le
  set p0 : ℝ := K * 9 ^ 6 * sharpKappa ^ 2 with hp0
  have hp0nn : 0 ≤ p0 := by rw [hp0]; positivity
  refine ⟨(max 1 p0) ^ (2 * k), pow_nonneg (zero_le_one.trans (le_max_left _ _)) _, ?_⟩
  intro N S S' hS hS' hSS' p hp q hq p' hp' q' hq' z₀ r δ ε η hδ0 hδ1 hε hη e he
  set u : ℝ := ε ^ 3 * η ^ 3 with hu
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  set R9 : Set (Phase × Phase) := sharpRel 0 (9 * ε) (9 * η) with hR9
  have hR9m : MeasurableSet R9 := sharpRel_measurable _ _ _
  have hcellR9 : ∀ x : Phase, initialMeasure fin {z | (x, z) ∈ R9} ≤ ENNReal.ofReal (p0 * u) := by
    intro x
    have hsec : {z | (x, z) ∈ R9} =
        Metric.closedBall (x.1 + 0) (9 * ε) ×ˢ Metric.closedBall x.2 (9 * η) :=
      sharpRel_section 0 (9 * ε) (9 * η) x
    rw [hsec]
    refine (sharp_meas_le hK ((Metric.isClosed_closedBall.prod
      Metric.isClosed_closedBall).measurableSet)).trans ?_
    rw [sharp_vol_prod _ _ (by positivity) (by positivity)]
    have hX : 0 ≤ (9 * ε) ^ 3 * sharpKappa := by positivity
    have hY : 0 ≤ (9 * η) ^ 3 * sharpKappa := by positivity
    rw [← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_mul hK0]
    apply le_of_eq
    congr 1
    rw [hp0, hu]
    ring
  -- the bound for one event contained in a family of relations to roots
  have hchain : ∀ (E : Set (Config N)) (T : Finset (Fin N)) (r' : Fin N → Fin N) (m : ℕ),
      (∀ j ∈ T, r' j ∉ T) → E ⊆ {Z | ∀ j ∈ T, (Z (r' j), Z j) ∈ R9} → T.card = m → m ≤ 2 * k →
      initialLaw fin N E ≤ ENNReal.ofReal ((max 1 p0) ^ (2 * k) * u ^ m) := by
    intro E T r' m hr' hE hcard hm
    calc initialLaw fin N E
        ≤ initialLaw fin N {Z | ∀ j ∈ T, (Z (r' j), Z j) ∈ R9} := measure_mono hE
      _ ≤ ENNReal.ofReal (p0 * u) ^ T.card :=
          sharp_pi_upper (initialMeasure fin) T r' hr' R9 hR9m (p0 * u) hcellR9
      _ = ENNReal.ofReal ((p0 * u) ^ m) := by
          rw [ENNReal.ofReal_pow (mul_nonneg hp0nn hu0), hcard]
      _ ≤ ENNReal.ofReal ((max 1 p0) ^ (2 * k) * u ^ m) := by
          apply ENNReal.ofReal_le_ofReal
          rw [mul_pow]
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hu0 m)
          calc p0 ^ m ≤ (max 1 p0) ^ m := pow_le_pow_left₀ hp0nn (le_max_right _ _) m
            _ ≤ (max 1 p0) ^ (2 * k) :=
                pow_le_pow_right₀ (le_max_left _ _) (by omega)
  by_cases hdis : S ∩ S' = ∅
  · -- disjoint clusters: two independent families of relations to two roots
    rw [if_pos hdis]
    have hSd : Disjoint S S' := Finset.disjoint_iff_inter_eq_empty.mpr hdis
    have hdisj : Disjoint (S.erase p) (S'.erase p') :=
      Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hSd)
    set T : Finset (Fin N) := (S.erase p) ∪ (S'.erase p') with hT
    set r' : Fin N → Fin N := fun j => if j ∈ S then p else p' with hr'def
    have hpS' : p ∉ S' := fun h => (Finset.disjoint_left.mp hSd) hp h
    have hp'S : p' ∉ S := fun h => (Finset.disjoint_left.mp hSd) h hp'
    have hr' : ∀ j ∈ T, r' j ∉ T := by
      intro j _
      by_cases hjS : j ∈ S
      · have hr1 : r' j = p := if_pos hjS
        rw [hr1, hT, Finset.mem_union, not_or]
        exact ⟨fun h => (Finset.mem_erase.mp h).1 rfl, fun h => hpS' (Finset.mem_erase.mp h).2⟩
      · have hr1 : r' j = p' := if_neg hjS
        rw [hr1, hT, Finset.mem_union, not_or]
        exact ⟨fun h => hp'S (Finset.mem_erase.mp h).2, fun h => (Finset.mem_erase.mp h).1 rfl⟩
    have hcard : T.card = 2 * k - 2 := by
      rw [hT, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hp,
        Finset.card_erase_of_mem hp', hS, hS']
      omega
    have hcont : sharpCluster z₀ r δ ε η e S p q ∩ sharpCluster z₀ r δ ε η e S' p' q' ⊆
        {Z | ∀ j ∈ T, (Z (r' j), Z j) ∈ R9} := by
      rintro Z ⟨hZ1, hZ2⟩ j hj
      rw [hT, Finset.mem_union] at hj
      by_cases hjS : j ∈ S
      · have hr1 : r' j = p := if_pos hjS
        rw [hr1]
        have hjp : j ∈ S.erase p := by
          rcases hj with h | h
          · exact h
          · exact absurd (Finset.mem_erase.mp h).2 (Finset.disjoint_left.mp hSd hjS)
        obtain ⟨h1, h2⟩ :=
          sharp_cluster_rel hδ1 hδ0 hε hη.le he hp hZ1 j (Finset.mem_erase.mp hjp).2
        show ‖(Z j).1 - (Z p).1 - 0‖ ≤ 9 * ε ∧ ‖(Z j).2 - (Z p).2‖ ≤ 9 * η
        rw [sub_zero]
        exact ⟨by linarith, by linarith⟩
      · have hr1 : r' j = p' := if_neg hjS
        rw [hr1]
        have hjp : j ∈ S'.erase p' := by
          rcases hj with h | h
          · exact absurd ((Finset.mem_erase.mp h).2) hjS
          · exact h
        obtain ⟨h1, h2⟩ := sharp_cluster_rel hδ1 hδ0 hε hη.le he hp' hZ2 j
          (Finset.mem_erase.mp hjp).2
        show ‖(Z j).1 - (Z p').1 - 0‖ ≤ 9 * ε ∧ ‖(Z j).2 - (Z p').2‖ ≤ 9 * η
        rw [sub_zero]
        exact ⟨by linarith, by linarith⟩
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) (pow_nonneg hu0 _))
      (hchain _ T r' (2 * k - 2) hr' hcont hcard (by omega))
  · -- shared indices: all marks of `S ∪ S'` are close to the root `p` of `S`
    rw [if_neg hdis]
    have hne : (S ∩ S').Nonempty := Finset.nonempty_of_ne_empty hdis
    set T : Finset (Fin N) := (S ∪ S').erase p with hT
    have hpU : p ∈ S ∪ S' := Finset.mem_union_left _ hp
    have hcard : T.card = 2 * k - (S ∩ S').card - 1 := by
      rw [hT, Finset.card_erase_of_mem hpU]
      have := Finset.card_union_add_card_inter S S'
      omega
    have hcont : sharpCluster z₀ r δ ε η e S p q ∩ sharpCluster z₀ r δ ε η e S' p' q' ⊆
        {Z | ∀ j ∈ T, (Z ((fun _ : Fin N => p) j), Z j) ∈ R9} := by
      rintro Z ⟨hZ1, hZ2⟩ j hj
      have hjU : j ∈ S ∪ S' := (Finset.mem_erase.mp hj).2
      -- the root `p'` of `S'` is within `6ε, 2η` of `p`
      have hdiff : ‖(Z p').1 - (Z p).1‖ ≤ 6 * ε ∧ ‖(Z p').2 - (Z p).2‖ ≤ 2 * η := by
        by_cases hp'S : p' ∈ S
        · obtain ⟨a, b⟩ := sharp_cluster_rel hδ1 hδ0 hε hη.le he hp hZ1 p' hp'S
          exact ⟨by linarith, by linarith⟩
        · obtain ⟨m, hm⟩ := hne
          have hmS := Finset.mem_inter.mp hm
          obtain ⟨a1, b1⟩ := sharp_cluster_rel hδ1 hδ0 hε hη.le he hp hZ1 m hmS.1
          obtain ⟨a2, b2⟩ := sharp_cluster_rel hδ1 hδ0 hε hη.le he hp' hZ2 m hmS.2
          have t1 := norm_sub_le_norm_sub_add_norm_sub ((Z p').1) ((Z m).1) ((Z p).1)
          have t2 := norm_sub_le_norm_sub_add_norm_sub ((Z p').2) ((Z m).2) ((Z p).2)
          rw [norm_sub_rev ((Z p').1) ((Z m).1)] at t1
          rw [norm_sub_rev ((Z p').2) ((Z m).2)] at t2
          exact ⟨by linarith, by linarith⟩
      -- every mark of `S ∪ S'` is within `9ε, 9η` of `p`
      have hmark : ‖(Z j).1 - (Z p).1‖ ≤ 9 * ε ∧ ‖(Z j).2 - (Z p).2‖ ≤ 9 * η := by
        rcases Finset.mem_union.mp hjU with hjS | hjS'
        · obtain ⟨a, b⟩ := sharp_cluster_rel hδ1 hδ0 hε hη.le he hp hZ1 j hjS
          exact ⟨by linarith, by linarith⟩
        · obtain ⟨a, b⟩ := sharp_cluster_rel hδ1 hδ0 hε hη.le he hp' hZ2 j hjS'
          have t1 := norm_sub_le_norm_sub_add_norm_sub ((Z j).1) ((Z p').1) ((Z p).1)
          have t2 := norm_sub_le_norm_sub_add_norm_sub ((Z j).2) ((Z p').2) ((Z p).2)
          exact ⟨by linarith [hdiff.1], by linarith [hdiff.2]⟩
      show ‖(Z j).1 - (Z p).1 - 0‖ ≤ 9 * ε ∧ ‖(Z j).2 - (Z p).2‖ ≤ 9 * η
      rw [sub_zero]
      exact hmark
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) (pow_nonneg hu0 _))
      (hchain _ T (fun _ : Fin N => p) _ (fun j _ => Finset.notMem_erase p _) hcont hcard
        (by omega))
