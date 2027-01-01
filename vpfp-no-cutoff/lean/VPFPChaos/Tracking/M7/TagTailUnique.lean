module

public import VPFPChaos.Tracking.M7.TagTailBasic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Block L (m7): the unique-close-neighbour force-tail estimate

For a tag at position `x`, split the remaining `n + 1` particles into coordinate `0`
and the `n` coordinates `Fin n`.  On the event that coordinate `0` is in the closed
ball of radius `r` minus `{x}` and all other coordinates are outside, the tagged force
error equals `N⁻¹ K(x - X_0) + N⁻¹ ∑ g(X_k) - (2/N) E` with `N = n + 2`.
Chebyshev (`trkM7_sum_tail`) controls `∑ g(X_k)`, and the unique close neighbour gives
the lower bound `N⁻¹ r⁻²`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
/-- The unique-close-neighbour event with small truncated sum, summed over `j`. -/
lemma trkM7_unique_event_measure {n : ℕ} {μ : Measure Pos} [IsProbabilityMeasure μ]
    {B : Set Pos} (hB : MeasurableSet B) (x E : Pos) (S : ℝ) :
    (Measure.pi fun _ : Fin (n + 1) => μ)
        {ω | (∃! j : Fin (n + 1), ω j ∈ B) ∧
          ‖∑ k : Fin (n + 1), trkM7_g B x E (ω k)‖ < S}
      = ((n + 1 : ℕ) : ℝ≥0∞) *
          (Measure.pi fun _ : Fin (n + 1) => μ) (trkM7_tagEvent (n := n) B x E S 0) := by
  classical
  have hset : {ω : Fin (n + 1) → Pos | (∃! j : Fin (n + 1), ω j ∈ B) ∧
        ‖∑ k : Fin (n + 1), trkM7_g B x E (ω k)‖ < S}
      = ⋃ j : Fin (n + 1), trkM7_tagEvent (n := n) B x E S j := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, trkM7_tagEvent]
    constructor
    · rintro ⟨⟨j, hj, huniq⟩, hsum⟩
      refine ⟨j, hj, ?_, hsum⟩
      intro k hk
      by_contra hkmem
      exact hk (huniq k hkmem)
    · rintro ⟨j, hj, hall, hsum⟩
      refine ⟨⟨j, hj, ?_⟩, hsum⟩
      intro k hk
      have hkj : k = j := by
        by_contra hne
        exact hall k hne hk
      exact hkj
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun j : Fin (n + 1) => trkM7_tagEvent (n := n) B x E S j)) := by
    intro j k hjk
    refine Set.disjoint_left.mpr fun ω hj hk => ?_
    have hmemj : ω j ∈ B := hj.1
    have hnotj : ω j ∉ B := hk.2.1 j hjk
    exact hnotj hmemj
  rw [hset, measure_iUnion hdisj (fun j => trkM7_tagEvent_measurable hB x E S j)]
  simp only [tsum_fintype]
  have hsymm : ∀ j : Fin (n + 1),
      (Measure.pi fun _ : Fin (n + 1) => μ) (trkM7_tagEvent (n := n) B x E S j)
        = (Measure.pi fun _ : Fin (n + 1) => μ) (trkM7_tagEvent (n := n) B x E S 0) :=
    fun j => trkM7_tagEvent_measure_eq hB x E S j
  simp_rw [hsymm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Lower bound for the rest event from the Chebyshev tail -/

/-- The `n`-coordinate rest event has probability at least `1/2` if the sum tail is small. -/
lemma trkM7_restEvent_lower {n : ℕ} {μ : Measure Pos} [IsProbabilityMeasure μ]
    {B : Set Pos} (hB : MeasurableSet B) (x E : Pos) {S p qR : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_eq : μ B = ENNReal.ofReal p)
    (hq0 : 0 ≤ qR)
    (hbad : (Measure.pi fun _ : Fin n => μ)
      {f : Fin n → Pos | S ≤ ‖∑ k : Fin n, trkM7_g B x E (f k)‖} ≤ ENNReal.ofReal qR)
    (hsmall : (n : ℝ) * p + qR ≤ 1 / 2) :
    ENNReal.ofReal (1 / 2) ≤
      (Measure.pi fun _ : Fin n => μ) (trkM7_restEvent (n := n) B x E S) := by
  set ν : Measure (Fin n → Pos) := Measure.pi fun _ : Fin n => μ with hν
  have hBc : MeasurableSet Bᶜ := hB.compl
  -- the all-outside event
  let AllOut : Set (Fin n → Pos) := ⋂ k : Fin n, {f : Fin n → Pos | f k ∈ Bᶜ}
  have hAllOut_eq : AllOut = Set.univ.pi (fun _ : Fin n => Bᶜ) := by
    ext f
    simp [AllOut, Set.mem_pi]
  have hAllOut_meas : MeasurableSet AllOut := by
    refine MeasurableSet.iInter fun k => ?_
    exact (measurable_pi_apply (X := fun _ : Fin n => Pos) k) hBc
  have hμBc : μ Bᶜ = ENNReal.ofReal (1 - p) := by
    have hcompl : μ Bᶜ = 1 - μ B := by
      rw [measure_compl hB (measure_ne_top μ B), measure_univ]
    rw [hcompl, hp_eq]
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    have : ENNReal.ofReal (1 - p) = ENNReal.ofReal 1 - ENNReal.ofReal p := by
      rw [ENNReal.ofReal_sub 1 hp0]
    rw [this]
  have hAllOut_measure : ν AllOut = ENNReal.ofReal ((1 - p) ^ n) := by
    rw [hAllOut_eq, hν]
    rw [Measure.pi_pi]
    simp_rw [hμBc]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - p)]
  -- decompose the all-outside event by the good/bad sum
  let Good : Set (Fin n → Pos) := {f | ‖∑ k : Fin n, trkM7_g B x E (f k)‖ < S}
  let Bad : Set (Fin n → Pos) := {f | S ≤ ‖∑ k : Fin n, trkM7_g B x E (f k)‖}
  have hGood_meas : MeasurableSet Good := by
    have hsum : Measurable (fun f : Fin n → Pos =>
        ∑ k : Fin n, trkM7_g B x E (f k)) := trkM7_g_sum_measurable hB x E
    exact (isOpen_lt continuous_norm continuous_const).measurableSet.preimage hsum
  have hBad_meas : MeasurableSet Bad := by
    have hsum : Measurable (fun f : Fin n → Pos =>
        ∑ k : Fin n, trkM7_g B x E (f k)) := trkM7_g_sum_measurable hB x E
    exact (isClosed_le continuous_const continuous_norm).measurableSet.preimage hsum
  have hrest_eq : trkM7_restEvent (n := n) B x E S = AllOut ∩ Good := by
    ext f
    constructor
    · rintro ⟨hall, hsum⟩
      exact ⟨Set.mem_iInter.mpr fun k => hall k, hsum⟩
    · rintro ⟨hAll, hsum⟩
      exact ⟨fun k => Set.mem_iInter.mp hAll k, hsum⟩
  have hpartition : AllOut = (AllOut ∩ Bad) ∪ (AllOut ∩ Good) := by
    ext f
    constructor
    · intro hf
      by_cases h : S ≤ ‖∑ k : Fin n, trkM7_g B x E (f k)‖
      · exact Or.inl ⟨hf, h⟩
      · exact Or.inr ⟨hf, lt_of_not_ge h⟩
    · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
  have hdisj : Disjoint (AllOut ∩ Bad) (AllOut ∩ Good) := by
    refine Set.disjoint_left.mpr fun f h1 h2 => ?_
    have hb : S ≤ ‖∑ k : Fin n, trkM7_g B x E (f k)‖ := h1.2
    have hg : ‖∑ k : Fin n, trkM7_g B x E (f k)‖ < S := h2.2
    linarith
  have hmeas1 : MeasurableSet (AllOut ∩ Bad) := hAllOut_meas.inter hBad_meas
  have hmeas2 : MeasurableSet (AllOut ∩ Good) := hAllOut_meas.inter hGood_meas
  have hsum_measure : ν AllOut = ν (AllOut ∩ Bad) + ν (AllOut ∩ Good) := by
    rw [← measure_union hdisj hmeas2, ← hpartition]
  have hbad_le : ν (AllOut ∩ Bad) ≤ ENNReal.ofReal qR :=
    (measure_mono Set.inter_subset_right).trans hbad
  have hrest_ge : ENNReal.ofReal ((1 - p) ^ n) ≤
      ν (trkM7_restEvent (n := n) B x E S) + ENNReal.ofReal qR := by
    rw [← hAllOut_measure, hsum_measure, hrest_eq, add_comm (ν (AllOut ∩ Good))]
    exact add_le_add_left hbad_le (ν (AllOut ∩ Good))
  -- Bernoulli and the smallness condition
  have hbern : ENNReal.ofReal (1 - (n : ℝ) * p) ≤ ENNReal.ofReal ((1 - p) ^ n) :=
    ENNReal.ofReal_le_ofReal (trkM7_one_sub_pow_ge p hp0 hp1 n)
  have hhalf_real : 1 / 2 ≤ 1 - (n : ℝ) * p - qR := by linarith
  have hsplit_real : 1 - (n : ℝ) * p = (1 - (n : ℝ) * p - qR) + qR := by ring
  have hsplitENN : ENNReal.ofReal (1 - (n : ℝ) * p)
      = ENNReal.ofReal (1 - (n : ℝ) * p - qR) + ENNReal.ofReal qR := by
    nth_rw 1 [hsplit_real]
    rw [ENNReal.ofReal_add (by linarith) hq0]
  have hhalf_nonneg : (0 : ℝ) ≤ 1 - (n : ℝ) * p - qR := by linarith
  have hleft : ENNReal.ofReal (1 / 2) + ENNReal.ofReal qR ≤ ENNReal.ofReal (1 - (n : ℝ) * p) := by
    rw [hsplitENN]
    exact add_le_add_left (ENNReal.ofReal_le_ofReal hhalf_real) _
  have hle : ENNReal.ofReal (1 / 2) + ENNReal.ofReal qR ≤
      ν (trkM7_restEvent (n := n) B x E S) + ENNReal.ofReal qR :=
    hleft.trans (hbern.trans hrest_ge)
  exact ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal qR) ENNReal.ofReal_ne_top hle

/-! ## Lower bound for the unique-close-neighbour event -/

/-- **Unique-close-neighbour lower bound.** If the Chebyshev tail bound `qR` on the
remaining `n` coordinates is small enough that `n p + qR ≤ 1/2`, then the event that there
is a unique close neighbour and the truncated sum is smaller than `S` has probability at
least `((n+1) p) / 2`. -/
lemma trkM7_unique_event_lower {n : ℕ} {μ : Measure Pos} [IsProbabilityMeasure μ]
    {B : Set Pos} (hB : MeasurableSet B) (x E : Pos) {S p qR : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_eq : μ B = ENNReal.ofReal p)
    (hq0 : 0 ≤ qR)
    (hbad : (Measure.pi fun _ : Fin n => μ)
      {f : Fin n → Pos | S ≤ ‖∑ k : Fin n, trkM7_g B x E (f k)‖} ≤ ENNReal.ofReal qR)
    (hsmall : (n : ℝ) * p + qR ≤ 1 / 2) :
    ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * p / 2) ≤
      (Measure.pi fun _ : Fin (n + 1) => μ)
        {ω | (∃! j : Fin (n + 1), ω j ∈ B) ∧
          ‖∑ k : Fin (n + 1), trkM7_g B x E (ω k)‖ < S} := by
  have hrest := trkM7_restEvent_lower hB x E hp0 hp1 hp_eq hq0 hbad hsmall
  have hsum := trkM7_unique_event_measure (n := n) (μ := μ) hB x E S
  have htag := trkM7_tagEvent_zero_measure (n := n) (μ := μ) hB x E S
  rw [hsum, htag]
  set ν : Measure (Fin n → Pos) := Measure.pi fun _ : Fin n => μ with hν
  set m : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞) with hm
  have h1 : ENNReal.ofReal p * ENNReal.ofReal (1 / 2) ≤
      μ B * ν (trkM7_restEvent (n := n) B x E S) := by
    rw [hp_eq]
    exact mul_le_mul_right hrest (ENNReal.ofReal p)
  calc ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * p / 2)
      = m * (ENNReal.ofReal p * ENNReal.ofReal (1 / 2)) := by
        rw [hm, ← ENNReal.ofReal_natCast (n + 1), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)),
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * p)]
        congr 1
        push_cast
        ring
    _ ≤ m * (μ B * ν (trkM7_restEvent (n := n) B x E S)) :=
        mul_le_mul_right h1 m

/-! ## Deterministic implication: unique close neighbour forces a large tagged error -/

/-- `‖kC z‖ = ‖z‖^(-2)` in real `rpow` form. -/
lemma trkM7_norm_kC_eq_rpow (z : Pos) : ‖kC z‖ = ‖z‖ ^ (-2 : ℝ) := by
  rw [trkL_kC_norm_all]
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (norm_nonneg z)]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- On the unique-close-neighbour event with small truncated sum, the tagged error exceeds `t`. -/
lemma trkM7_tagError_ge_of_unique {n : ℕ} {B : Set Pos} {x E : Pos} {r t C_E : ℝ}
    (hBpos : ∀ y : Pos, y ∈ B → r ^ (-2 : ℝ) ≤ ‖kC (x - y)‖)
    (hE : ‖E‖ ≤ C_E)
    (hnum : (3 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) * t + 2 * C_E ≤ r ^ (-2 : ℝ))
    (ht : 0 ≤ t)
    (ω : Fin (n + 1) → Pos)
    (hω : ∃! j : Fin (n + 1), ω j ∈ B)
    (hsum : ‖∑ k : Fin (n + 1), trkM7_g B x E (ω k)‖ < ((n + 2 : ℕ) : ℝ) * t / 2) :
    t ≤ ‖(((n + 2 : ℕ) : ℝ)⁻¹) • (∑ k : Fin (n + 1), kC (x - ω k)) - E‖ := by
  obtain ⟨j0, hj0, huniq⟩ := hω
  set N : ℝ := ((n + 2 : ℕ) : ℝ) with hNdef
  have hNval : N = (n : ℝ) + 2 := by rw [hNdef]; push_cast; ring
  have hNpos : 0 < N := by rw [hNval]; positivity
  have hNne : N ≠ 0 := hNpos.ne'
  have hNinvs : (0 : ℝ) ≤ N⁻¹ := inv_nonneg.mpr hNpos.le
  set SK := ∑ k : Fin (n + 1), kC (x - ω k) with hSKdef
  set SG := ∑ k : Fin (n + 1), trkM7_g B x E (ω k) with hSGdef
  set K0 := kC (x - ω j0) with hK0def
  have hg0 : trkM7_g B x E (ω j0) = 0 := trkM7_g_of_mem hj0
  have hnotB : ∀ k : Fin (n + 1), k ≠ j0 → ω k ∉ B := by
    intro k hk hmem
    exact hk (huniq k hmem)
  have herase : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))).erase j0,
      trkM7_g B x E (ω k) = kC (x - ω k) - E := by
    intro k hk
    exact trkM7_g_of_not_mem (hnotB k (Finset.ne_of_mem_erase hk))
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).erase j0).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
    omega
  have hsum_erase : SG = ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).erase j0,
      trkM7_g B x E (ω k) := by
    rw [hSGdef]
    rw [← Finset.add_sum_erase Finset.univ (fun k : Fin (n + 1) => trkM7_g B x E (ω k))
      (Finset.mem_univ j0), hg0, zero_add]
  have hSG_eq : SG = (∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).erase j0,
      kC (x - ω k)) - (n : ℝ) • E := by
    rw [hsum_erase, Finset.sum_congr rfl herase, Finset.sum_sub_distrib,
      Finset.sum_const, hcard]
    rw [← Nat.cast_smul_eq_nsmul (R := ℝ) n E]
  have hSK_eq : SK = K0 + ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).erase j0,
      kC (x - ω k) := by
    rw [hSKdef, hK0def]
    exact (Finset.add_sum_erase Finset.univ (fun k : Fin (n + 1) => kC (x - ω k))
      (Finset.mem_univ j0)).symm
  have hSumErase : (∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).erase j0,
      kC (x - ω k)) = SG + (n : ℝ) • E := by
    rw [hSG_eq]
    abel
  have hcoef : N⁻¹ * (n : ℝ) - 1 = -(2 / N) := by
    rw [hNval]
    field_simp
    ring
  have hdecomp : N⁻¹ • SK - E = N⁻¹ • K0 + N⁻¹ • SG - (2 / N) • E := by
    rw [hSK_eq, hSumErase, smul_add, smul_add, smul_smul]
    have hA : N⁻¹ • K0 + (N⁻¹ • SG + (N⁻¹ * (n : ℝ)) • E) - E
        = N⁻¹ • K0 + N⁻¹ • SG + ((N⁻¹ * (n : ℝ)) • E - E) := by abel
    rw [hA]
    have hB : (N⁻¹ * (n : ℝ)) • E - E = (N⁻¹ * (n : ℝ) - 1) • E := by
      rw [sub_smul, one_smul]
    rw [hB, hcoef, neg_smul, sub_eq_add_neg]
  -- norm lower bound
  have hK0_norm : r ^ (-2 : ℝ) ≤ ‖K0‖ := by
    rw [hK0def]
    exact hBpos (ω j0) hj0
  have hSG_norm : ‖SG‖ < N * t / 2 := by
    rw [hSGdef, hNdef]
    exact hsum
  have hNinv_K0 : N⁻¹ * r ^ (-2 : ℝ) ≤ ‖N⁻¹ • K0‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNinvs]
    exact mul_le_mul_of_nonneg_left hK0_norm hNinvs
  have hNinv_SG : ‖N⁻¹ • SG‖ < N⁻¹ * (N * t / 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNinvs]
    exact mul_lt_mul_of_pos_left hSG_norm (inv_pos.mpr hNpos)
  have hNinv_E : ‖(2 / N) • E‖ ≤ (2 / N) * C_E := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / N)]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  have hrev : ‖N⁻¹ • K0‖ - ‖N⁻¹ • SG‖ ≤ ‖N⁻¹ • K0 + N⁻¹ • SG‖ := by
    have h := norm_sub_le (N⁻¹ • K0 + N⁻¹ • SG) (N⁻¹ • SG)
    rw [add_sub_cancel_right] at h
    linarith
  have htri : ‖N⁻¹ • K0 + N⁻¹ • SG‖ - ‖(2 / N) • E‖
      ≤ ‖N⁻¹ • K0 + N⁻¹ • SG - (2 / N) • E‖ := by
    have h := norm_add_le (N⁻¹ • K0 + N⁻¹ • SG - (2 / N) • E) ((2 / N) • E)
    rw [sub_add_cancel] at h
    linarith
  have hkey : t ≤ N⁻¹ * r ^ (-2 : ℝ) - N⁻¹ * (N * t / 2) - (2 / N) * C_E := by
    have hmul := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hNpos.le)
    have hsimp : N⁻¹ * ((3 / 2 : ℝ) * N * t + 2 * C_E)
        = (3 / 2 : ℝ) * t + (2 / N) * C_E := by
      field_simp
    have hhalf : N⁻¹ * (N * t / 2) = t / 2 := by
      field_simp
    rw [hsimp] at hmul
    rw [hhalf]
    linarith
  rw [hdecomp]
  have hSGbound : ‖N⁻¹ • SG‖ < t / 2 := by
    have hhalf : N⁻¹ * (N * t / 2) = t / 2 := by field_simp
    rwa [← hhalf]
  linarith [htri, hrev, hNinv_K0, hSGbound, hNinv_E, hkey]

end VPFPChaos.Tracking.M7
