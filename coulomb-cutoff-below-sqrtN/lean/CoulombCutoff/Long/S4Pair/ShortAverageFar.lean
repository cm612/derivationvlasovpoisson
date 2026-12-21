module

public import CoulombCutoff.Long.S4Pair.Cap
public import CoulombCutoff.Short.S4Average.TimeChange
public import CoulombCutoff.Long.S4Pair.ShortAverageDeterministic

/-! # Fixed-time clipping for the far/high-speed rows of the rev3 short average -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal Classical

set_option maxHeartbeats 1200000

/-- Clip the visit-time envelope before applying Bernstein. The clipped function can be
used for any subset of pairs on which the separate pointwise cap applies; the selecting
set itself need not be deterministic or measurable. Symmetry gives both orientations. -/
theorem shortAvg_clip_rows {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) (V : α → α → ℝ)
    (hV : Measurable (Function.uncurry V)) (hV0 : ∀ z z', 0 ≤ V z z')
    (hVb : ∀ z z', V z z' ≤ 1) {A B C a : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (ha : 0 ≤ a)
    (hmean : ∀ z, (N : ℝ) * ∫ z', V z z' ∂μ ≤ C) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ i : Fin N, 2 * (A * C + (a + Real.log N) * B) ≤
        ∑ j ∈ Finset.univ.erase i, min (A * V (Z i) (Z j)) B} ≤
      ENNReal.ofReal (Real.exp (-a)) := by
  let F (z z' : α) := min (A * V z z') B
  have hf : Measurable (Function.uncurry F) := (hV.const_mul A).min measurable_const
  have hf0 : ∀ z z', F z z' ∈ Icc (0 : ℝ) B :=
    fun z z' => ⟨le_min (mul_nonneg hA (hV0 z z')) hB.le, min_le_right _ _⟩
  apply pi_row_union_nonneg μ hN F hf B hB hf0 (A * C) _ a ha
  intro z
  have hv : Measurable (V z) := hV.comp (measurable_const.prodMk measurable_id)
  have hfv : Measurable (F z) := hf.comp (measurable_const.prodMk measurable_id)
  have hiV : Integrable (V z) μ := Integrable.of_bound hv.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hV0 z x)]
      exact hVb z x)
  have hiF : Integrable (F z) μ := Integrable.of_bound hfv.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 z x).1]
      exact (hf0 z x).2)
  have hi := integral_mono hiF (hiV.const_mul A) (fun x => min_le_left (A * V z x) B)
  rw [integral_const_mul] at hi
  calc (N : ℝ) * ∫ x, F z x ∂μ ≤ (N : ℝ) * (A * ∫ x, V z x ∂μ) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = A * ((N : ℝ) * ∫ x, V z x ∂μ) := by ring
    _ ≤ A * C := mul_le_mul_of_nonneg_left (hmean z) hA

/-- The visit kernel is jointly measurable in the starting time and both marks,
not just measurable in each row. This permits Bernstein followed by time integration. -/
theorem shortAvg_visitTime_measurable_time {c : AvgCtx}
    (hφ : Continuous (fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2))
    (ρ l : ℝ) :
    Measurable (fun p : ℝ × Phase × Phase => visitTimeR c ρ l p.1 p.2.1 p.2.2) := by
  let R (p : (ℝ × Phase × Phase) × ℝ) := c.relPos p.1.1 p.2 p.1.2.1 p.1.2.2
  have hc : Continuous R := by
    have h1 : Continuous (fun p : (ℝ × Phase × Phase) × ℝ =>
        c.φ (p.1.1 + p.2) p.1.1 p.1.2.1) :=
      hφ.comp (by fun_prop : Continuous (fun p : (ℝ × Phase × Phase) × ℝ =>
        ((p.1.1 + p.2, p.1.1, p.1.2.1) : ℝ × ℝ × Phase)))
    have h2 : Continuous (fun p : (ℝ × Phase × Phase) × ℝ =>
        c.φ (p.1.1 + p.2) p.1.1 p.1.2.2) :=
      hφ.comp (by fun_prop : Continuous (fun p : (ℝ × Phase × Phase) × ℝ =>
        ((p.1.1 + p.2, p.1.1, p.1.2.2) : ℝ × ℝ × Phase)))
    exact (continuous_fst.comp h1).sub (continuous_fst.comp h2)
  let S : Set ((ℝ × Phase × Phase) × ℝ) := {p | ‖R p‖ ≤ ρ} ∩ Prod.snd ⁻¹' Ioc 0 l
  have hs : MeasurableSet S := (isClosed_le hc.norm continuous_const).measurableSet.inter
    (measurable_snd measurableSet_Ioc)
  change Measurable (fun p : ℝ × Phase × Phase => (volume (Prod.mk p ⁻¹' S)).toReal)
  exact (measurable_measure_prodMk_left hs).ennreal_toReal

theorem shortAvg_visitTime_measurable {c : AvgCtx}
    (hφ : Continuous (fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2))
    (ρ l t : ℝ) :
    Measurable (fun zz : Phase × Phase => visitTimeR c ρ l t zz.1 zz.2) := by
  let R (p : (Phase × Phase) × ℝ) := c.relPos t p.2 p.1.1 p.1.2
  have hc : Continuous R := by
    have h1 : Continuous (fun p : (Phase × Phase) × ℝ => c.φ (t + p.2) t p.1.1) :=
      hφ.comp (by fun_prop :
        Continuous (fun p : (Phase × Phase) × ℝ => ((t + p.2, t, p.1.1) : ℝ × ℝ × Phase)))
    have h2 : Continuous (fun p : (Phase × Phase) × ℝ => c.φ (t + p.2) t p.1.2) :=
      hφ.comp (by fun_prop :
        Continuous (fun p : (Phase × Phase) × ℝ => ((t + p.2, t, p.1.2) : ℝ × ℝ × Phase)))
    exact (continuous_fst.comp h1).sub (continuous_fst.comp h2)
  let S : Set ((Phase × Phase) × ℝ) := {p | ‖R p‖ ≤ ρ} ∩ Prod.snd ⁻¹' Ioc 0 l
  have hs : MeasurableSet S := (isClosed_le hc.norm continuous_const).measurableSet.inter
    (measurable_snd measurableSet_Ioc)
  change Measurable (fun zz : Phase × Phase => (volume (Prod.mk zz ⁻¹' S)).toReal)
  exact (measurable_measure_prodMk_left hs).ennreal_toReal

/-- The enlarged visit kernel is symmetric: both row orientations count the
same underlying encounter. -/
theorem shortAvg_visitTime_symm (c : AvgCtx) (ρ l t : ℝ) (z z' : Phase) :
    visitTimeR c ρ l t z z' = visitTimeR c ρ l t z' z := by
  unfold visitTimeR
  congr 3
  ext s
  simp only [Set.mem_ofPred_eq, AvgCtx.relPos]
  rw [norm_sub_rev]

/-- A position error bounded on the inner window enlarges only the visit radius.
This allows the far/high row test to be made on unshifted marks. -/
theorem shortAvg_visitTime_compare (c : AvgCtx) {ρ l t d : ℝ} (z z' w w' : Phase)
    (hclose : ∀ s ∈ Set.Ioc (0 : ℝ) l,
      ‖c.relPos t s z z' - c.relPos t s w w'‖ ≤ d) :
    visitTimeR c ρ l t z z' ≤ visitTimeR c (ρ+d) l t w w' := by
  let S := {s : ℝ | ‖c.relPos t s z z'‖ ≤ ρ} ∩ Set.Ioc 0 l
  let H := {s : ℝ | ‖c.relPos t s w w'‖ ≤ ρ+d} ∩ Set.Ioc 0 l
  have hh : volume H ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.inter_subset_right)
  have hsub : S ⊆ H := by
    intro s hs
    refine ⟨?_, hs.2⟩
    have hc := norm_le_norm_add_norm_sub' (c.relPos t s w w') (c.relPos t s z z')
    rw [norm_sub_rev (c.relPos t s w w') (c.relPos t s z z')] at hc
    exact hc.trans (add_le_add hs.1 (hclose s hs.2))
  exact ENNReal.toReal_mono hh (measure_mono hsub)

/-- The expected visit duration at any enlarged radius follows from a spatial ball
bound for the propagated background law. No particular dyadic shell is required. -/
theorem shortAvg_visitTime_mean (c : AvgCtx) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (hφ : Continuous (fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2))
    {ρ l t C : ℝ} (hC : 0 ≤ C) (z : Phase)
    (hball : ∀ s ∈ Set.Ioc (0 : ℝ) l,
      μ {z' : Phase | ‖c.relPos t s z z'‖ ≤ ρ} ≤ ENNReal.ofReal C) :
    (∫⁻ z', ENNReal.ofReal (visitTimeR c ρ l t z z') ∂μ) ≤ ENNReal.ofReal (C * l) := by
  have hrel : Continuous (fun p : Phase × ℝ => c.relPos t p.2 z p.1) := by
    have h1 : Continuous (fun p : Phase × ℝ => c.φ (t+p.2) t z) :=
      hφ.comp (by fun_prop : Continuous (fun p : Phase × ℝ => ((t+p.2, t, z) : ℝ × ℝ × Phase)))
    have h2 : Continuous (fun p : Phase × ℝ => c.φ (t+p.2) t p.1) :=
      hφ.comp (by fun_prop : Continuous (fun p : Phase × ℝ => ((t+p.2, t, p.1) : ℝ × ℝ × Phase)))
    exact (continuous_fst.comp h1).sub (continuous_fst.comp h2)
  let S : Set (Phase × ℝ) := {p | ‖c.relPos t p.2 z p.1‖ ≤ ρ ∧ p.2 ∈ Set.Ioc 0 l}
  have hSm : MeasurableSet S := (isClosed_le hrel.norm continuous_const).measurableSet.inter
    (measurable_snd measurableSet_Ioc)
  have hsec : ∀ z', visitTimeR c ρ l t z z' = (volume (Prod.mk z' ⁻¹' S)).toReal := fun _ => rfl
  have hfin : ∀ z', volume (Prod.mk z' ⁻¹' S) ≤ ENNReal.ofReal l := fun z' =>
    (measure_mono (show Prod.mk z' ⁻¹' S ⊆ Set.Ioc 0 l from fun s hs => hs.2)).trans
      (by rw [Real.volume_Ioc, sub_zero])
  calc (∫⁻ z', ENNReal.ofReal (visitTimeR c ρ l t z z') ∂μ)
      = ∫⁻ z', volume (Prod.mk z' ⁻¹' S) ∂μ := by
        refine lintegral_congr fun z' => ?_
        rw [hsec, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfin z'))]
    _ = (μ.prod volume) S := (Measure.prod_apply hSm).symm
    _ = ∫⁻ s, μ ((fun z' => (z', s)) ⁻¹' S) := Measure.prod_apply_symm hSm
    _ ≤ ∫⁻ s, (Set.Ioc 0 l).indicator (fun _ => ENNReal.ofReal C) s := by
      refine lintegral_mono fun s => ?_
      by_cases hs : s ∈ Set.Ioc 0 l
      · rw [Set.indicator_of_mem hs]
        exact (measure_mono (show (fun z' => (z', s)) ⁻¹' S ⊆
          {z' | ‖c.relPos t s z z'‖ ≤ ρ} from fun _ hp => hp.1)).trans (hball s hs)
      · rw [Set.indicator_of_notMem hs]
        have he : (fun z' => (z', s)) ⁻¹' S = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          exact fun hh => hs hh.2
        rw [he, measure_empty]
    _ = ENNReal.ofReal C * volume (Set.Ioc (0 : ℝ) l) :=
      lintegral_indicator_const measurableSet_Ioc _
    _ = ENNReal.ofReal (C*l) := by rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hC]

section
attribute [local irreducible] visitTimeR

/-- Bernstein on an arbitrary phase-space visit radius, with row mean stated in
terms of its visit duration. -/
theorem shortAvg_visitTime_clip_rows (c : AvgCtx) (μ : Measure Phase) {N : ℕ} (hN : 1 ≤ N)
    (hφ : Continuous (fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2))
    {ρ l t A B C a : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hA : 0 ≤ A)
    (hB : 0 < B) (hC : 0 ≤ C) (ha : 0 ≤ a) [IsProbabilityMeasure μ]
    (hmean : ∀ z, ∫⁻ z', ENNReal.ofReal (visitTimeR c ρ l t z z') ∂μ ≤
      ENNReal.ofReal C) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ i : Fin N, 2 * (A * ((N : ℝ) * C) + (a + Real.log N) * B) ≤
        ∑ j ∈ Finset.univ.erase i, min (A * visitTimeR c ρ l t (Z i) (Z j)) B} ≤
      ENNReal.ofReal (Real.exp (-a)) := by
  let V : Phase → Phase → ℝ := visitTimeR c ρ l t
  have hVm : Measurable (Function.uncurry V) :=
    shortAvg_visitTime_measurable (c := c) hφ ρ l t
  have hb (z z' : Phase) : 0 ≤ V z z' ∧ V z z' ≤ l := by
    unfold V visitTimeR
    refine ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hl0 ?_⟩
    exact (measure_mono Set.inter_subset_right).trans (by rw [Real.volume_Ioc, sub_zero])
  have hI (z : Phase) : ∫ z', V z z' ∂μ ≤ C := by
    have hv : Measurable (V z) := hVm.of_uncurry_left (f := V) (x := z)
    have hi : Integrable (V z) μ := Integrable.of_bound
      hv.aestronglyMeasurable l (Filter.Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb z z').1]
        exact (hb z z').2)
    have hnon : 0 ≤ᵐ[μ] V z := Filter.Eventually.of_forall (fun z' => (hb z z').1)
    rw [integral_eq_lintegral_of_nonneg_ae (f := V z) hnon hi.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal hC] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmean z)
  exact shortAvg_clip_rows μ hN V hVm (fun z z' => (hb z z').1)
    (fun z z' => (hb z z').2.trans hl1) hA hB ha
    (fun z => mul_le_mul_of_nonneg_left (hI z) (by positivity))

end

/-- Above the velocity cut, a shell not in the far branch is small enough for
the inverse-speed part of the differentiated cap. -/
theorem shortAvg_far_fast_dichotomy {R r m U : ℝ} (u : Pos)
    (hRm : R ≤ m) (hm : 0 ≤ m) (h : R ≤ r ∨ U ≤ ‖u‖) :
    R ≤ r ∨ (r ≤ 2*m ∧ U ≤ angleBr u) := by
  by_cases hr : R ≤ r
  · exact Or.inl hr
  · have hu : U ≤ ‖u‖ := h.resolve_left hr
    refine Or.inr ⟨by linarith [lt_of_not_ge hr], hu.trans ?_⟩
    unfold angleBr
    exact Real.le_sqrt_of_sq_le (by linarith)

/-- A common cap for a pair in a far shell or with large velocity separation. The
undifferentiated and differentiated bounds share the velocity factor when `r ≤ 2m`. -/
theorem shortAvg_far_fast_cap {N m r R ε M Λ W U : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hr : 0 < r) (hR : 0 < R) (hε : 0 < ε)
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hW : 1 ≤ W) (hU : 0 < U)
    (hεr : ε ≤ r) (hMr : m ^ 2 * M ≤ r)
    {B X G : ℝ}
    (hB : B ≤ Λ / (N * m * r * W))
    (hgrad : X + m⁻¹ * G ≤ Λ / (N * r ^ 2))
    (hgradFast : r ≤ 2 * m → X + m⁻¹ * G ≤ Λ / (N * r ^ 2 * W))
    (hsplit : R ≤ r ∨ (r ≤ 2 * m ∧ U ≤ W)) :
    B + X * (m * M) + G * M ≤
      2 * Λ / (N * m * R) + 2 * Λ / (N * m * ε * U) := by
  have hleft : 0 ≤ 2 * Λ / (N * m * R) := by positivity
  have hright : 0 ≤ 2 * Λ / (N * m * ε * U) := by positivity
  have hfact : X * (m * M) + G * M = (X + m⁻¹ * G) * (m * M) := by
    field_simp
  have hcmp : Λ / (N * r ^ 2) * (m * M) ≤ Λ / (N * m * r) := by
    calc Λ / (N * r ^ 2) * (m * M) = (Λ / (N * m * r ^ 2)) * (m ^ 2 * M) := by
          field_simp
      _ ≤ (Λ / (N * m * r ^ 2)) * r := mul_le_mul_of_nonneg_left hMr (by positivity)
      _ = Λ / (N * m * r) := by field_simp
  rcases hsplit with hfar | ⟨hrm, hfast⟩
  · have hb := hB.trans (div_le_div_of_nonneg_left hΛ (by positivity)
      (le_mul_of_one_le_right (by positivity) hW))
    have hg := (mul_le_mul_of_nonneg_right hgrad (show 0 ≤ m * M by positivity)).trans hcmp
    have he : B + X * (m * M) + G * M ≤ 2 * Λ / (N * m * r) := by
      rw [add_assoc, hfact]
      calc _ ≤ Λ / (N * m * r) + Λ / (N * m * r) := add_le_add hb hg
        _ = _ := by ring
    exact he.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)).trans
      (le_add_of_nonneg_right hright))
  · have hcmp' : Λ / (N * r ^ 2 * W) * (m * M) ≤ Λ / (N * m * r * W) := by
      calc Λ / (N * r ^ 2 * W) * (m * M) =
          (Λ / (N * r ^ 2) * (m * M)) / W := by rw [← div_div, div_mul_eq_mul_div]
        _ ≤ (Λ / (N * m * r)) / W := div_le_div_of_nonneg_right hcmp (by linarith)
        _ = _ := by rw [div_div]
    have hg := (mul_le_mul_of_nonneg_right (hgradFast hrm)
      (show 0 ≤ m * M by positivity)).trans hcmp'
    have he : B + X * (m * M) + G * M ≤ 2 * Λ / (N * m * r * W) := by
      rw [add_assoc, hfact]
      calc _ ≤ Λ / (N * m * r * W) + Λ / (N * m * r * W) := add_le_add hB hg
        _ = _ := by ring
    exact he.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)).trans
      (le_add_of_nonneg_left hleft))

/-- The unlike large-shell and high-speed Bernstein powers have uniform slack over
the full rev3 parameter range. The second exponent uses the two competing maxima
jointly, not their separate maxima over the range. -/
theorem shortAvg_far_fast_exponents {β κ : ℝ}
    (hβ : β ∈ Icc (1 / 2 : ℝ) (14 / 25)) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 100000)) :
    aExp β κ + eExp β κ ≤ 20 ∧
    aExp β κ + eExp β κ + yExp β ≤ 1101 / 50 ∧ eExp β κ ≤ 20 := by
  obtain ⟨hl, hh⟩ := hβ
  obtain ⟨kl, kh⟩ := hκ
  unfold aExp eExp aZero eZero aStar yExp
  simp only [max_def]
  split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Dimensional form of the far/high-speed part of the Bernstein level. -/
theorem shortAvg_far_fast_scales {β κ : ℝ}
    (hβ : β ∈ Icc (1 / 2 : ℝ) (14 / 25)) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 100000))
    {N : ℕ} (hN : 1 ≤ N) :
    lScale N ^ (-20 : ℝ) ≤ mLong β κ N ∧
    pLong β κ N / ((N : ℝ) * mLong β κ N * lScale N ^ (-20 : ℝ)) ≤
      lScale N ^ (-2 : ℝ) ∧
    pLong β κ N / ((N : ℝ) * mLong β κ N * cutoffScale β N * lScale N ^ (11 / 10 : ℝ)) ≤
      lScale N ^ (-(2 / 25) : ℝ) := by
  obtain ⟨hae, haey, he⟩ := shortAvg_far_fast_exponents hβ hκ
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
    unfold lScale
    rw [← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  have hεL : cutoffScale β N = lScale N ^ (-(42 * β)) := by
    unfold cutoffScale lScale
    rw [← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1
    ring
  have hL1 := lScale_one_le hN
  have hL0 : 0 < lScale N := lt_of_lt_of_le zero_lt_one hL1
  refine ⟨?_, ?_, ?_⟩
  · unfold mLong
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  · unfold pLong mLong
    rw [hNL, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_sub hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  · unfold pLong mLong
    rw [hNL, hεL, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0,
      ← Real.rpow_sub hL0]
    unfold yExp at haey
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)

/-- Absolute visit envelope for `B + X (m M) + G M`, without the one-body pieces.
Its row mean is small even though the uncapped envelope can be large on a very short
encounter: the average visit duration contributes `m r³`. -/
noncomputable def shortAvgClipCoeff (N m r M Λ : ℝ) : ℝ :=
  Λ / (N * m * r ^ 2) + Λ * m * M / (N * r ^ 3) + Λ * M * (r + m) / (N * r ^ 3)

theorem shortAvg_clip_coeff_nonneg {N m r M Λ : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hr : 0 < r) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) :
    0 ≤ shortAvgClipCoeff N m r M Λ := by
  unfold shortAvgClipCoeff
  positivity

/-- Multiply the individual anchored Lipschitz bounds by the two configuration
weights. The latter may be smaller than their fixed-time upper bounds. -/
theorem shortAvg_weighted_local_to_visit {N m r M Λ V B X G b e : ℝ}
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hX : 0 ≤ X) (hG : 0 ≤ G)
    (hb : b ≤ m * M) (he : e ≤ M)
    (hB : B ≤ Λ * V / (N * m * r ^ 2))
    (hxl : X ≤ Λ * V / (N * r ^ 3))
    (hgl : G ≤ Λ * (r + m) * V / (N * r ^ 3)) :
    B + X * b + G * e ≤ shortAvgClipCoeff N m r M Λ * V := by
  calc B + X * b + G * e ≤ B + X * (m * M) + G * M := by gcongr
    _ ≤ Λ * V / (N * m * r ^ 2) + (Λ * V / (N * r ^ 3)) * (m * M) +
        (Λ * (r + m) * V / (N * r ^ 3)) * M :=
      add_le_add (add_le_add hB (mul_le_mul_of_nonneg_right hxl (mul_nonneg hm hM)))
        (mul_le_mul_of_nonneg_right hgl hM)
    _ = _ := by unfold shortAvgClipCoeff; ring

/-- Fixed-configuration reduction: apply the exact pointwise cap on the shifted
marks, and clip using the (possibly enlarged) unshifted visit duration. The
centering contribution is left separate from the clipped singular cost. -/
theorem shortAvg_far_fast_clip_pair {N m r R ε M Λ W U V V' : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hr : 0 < r) (hR : 0 < R) (hε : 0 < ε)
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hW : 1 ≤ W) (hU : 0 < U)
    (hεr : ε ≤ r) (hMr : m ^ 2 * M ≤ r) (hV : V ≤ V')
    {B X G b e : ℝ} (hX : 0 ≤ X) (hG : 0 ≤ G)
    (hb : b ≤ m * M) (he : e ≤ M)
    (hB : B ≤ Λ / (N * m * r * W))
    (hgrad : X + m⁻¹ * G ≤ Λ / (N * r ^ 2))
    (hgradFast : r ≤ 2 * m → X + m⁻¹ * G ≤ Λ / (N * r ^ 2 * W))
    (hBv : B ≤ Λ * V / (N * m * r ^ 2))
    (hXv : X ≤ Λ * V / (N * r ^ 3))
    (hGv : G ≤ Λ * (r + m) * V / (N * r ^ 3))
    (hsplit : R ≤ r ∨ (r ≤ 2 * m ∧ U ≤ W)) :
    B + X * b + G * e ≤ min (shortAvgClipCoeff N m r M Λ * V')
      (2 * Λ / (N * m * R) + 2 * Λ / (N * m * ε * U)) := by
  refine le_min ?_ ?_
  · exact (shortAvg_weighted_local_to_visit hm.le hM hX hG hb he hBv hXv hGv).trans
      (mul_le_mul_of_nonneg_left hV (shortAvg_clip_coeff_nonneg hN hm hr hM hΛ))
  · calc B + X * b + G * e ≤ B + X * (m * M) + G * M := by gcongr
      _ ≤ _ := shortAvg_far_fast_cap hN hm hr hR hε hM hΛ hW hU hεr hMr hB hgrad hgradFast hsplit

theorem shortAvg_clip_coeff_mean {N m r M Λ C : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hMm : m*M ≤ 1) :
    shortAvgClipCoeff N m r M Λ * (N * (C * m * r ^ 3)) ≤
      2 * Λ * C * (r + m ^ 2 * M) := by
  have her : shortAvgClipCoeff N m r M Λ * (N * (C * m * r ^ 3)) =
      (Λ * C) * (r + 2 * m ^ 2 * M + (m*M) * r) := by
    unfold shortAvgClipCoeff
    field_simp
    ring
  rw [her]
  have hmr := mul_le_mul_of_nonneg_right hMm hr.le
  simp only [one_mul] at hmr
  calc _ ≤ (Λ * C) * (r + 2 * m ^ 2 * M + r) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- Fixed-time Bernstein for the single-shell far/high envelope. This bound is valid for
all rows of the dominating clipped kernel, so can later be restricted to omissions or
to pairs satisfying the far/high dichotomy. -/
theorem shortAvg_radius_clip_cost_rows (c : AvgCtx) (μ : Measure Phase) {N : ℕ} (hN : 1 ≤ N)
    (hφ : Continuous (fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2))
    {ρ r m t M Λ B C a : ℝ} (hr : 0 < r) (hm : 0 < m) (hm1 : m ≤ 1)
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hB : 0 < B) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hMm : m*M ≤ 1) [IsProbabilityMeasure μ]
    (hmean : ∀ z, ∫⁻ z', ENNReal.ofReal (visitTimeR c ρ m t z z') ∂μ ≤
      ENNReal.ofReal (C * m * r ^ 3)) :
    let A := shortAvgClipCoeff N m r M Λ
    Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ i : Fin N, 2 * (2 * Λ * C * (r + m ^ 2 * M) + (a + Real.log N) * B) ≤
        ∑ j ∈ Finset.univ.erase i, min (A * visitTimeR c ρ m t (Z i) (Z j)) B} ≤
      ENNReal.ofReal (Real.exp (-a)) := by
  intro A
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hA : 0 ≤ A := shortAvg_clip_coeff_nonneg hN0 hm hr hM hΛ
  have hbern := shortAvg_visitTime_clip_rows c μ hN hφ hm.le hm1 hA hB
    (show 0 ≤ C * m * r ^ 3 by positivity) ha hmean
  refine (measure_mono ?_).trans hbern
  rintro Z ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have hc := shortAvg_clip_coeff_mean hN0 hm hr hΛ hC hMm
  change A * ((N : ℝ) * (C * m * r ^ 3)) ≤ _ at hc
  exact le_trans (by linarith) hi

/-- A symmetric row bound controls omitted rows *and* columns without
requiring the selected pairs or the omitted labels to be fixed in advance. -/
theorem shortAvg_clip_omitted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Finset ι) (V F : ι → ι → ℝ) (H : ι → ι → Prop) [DecidableRel H]
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hV0 : ∀ i j, 0 ≤ V i j) (hVsymm : ∀ i j, V i j = V j i)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, min (A * V i j) B ≤ D)
    (hvisit : ∀ i j, i ≠ j → H i j → F i j ≤ A * V i j)
    (hcap : ∀ i j, i ≠ j → H i j → F i j ≤ B) :
    (∑ i, ∑ j ∈ Finset.univ.erase i,
      if i ∈ G ∧ j ∈ G then 0 else if H i j then F i j else 0) ≤
      2 * D * (Gᶜ.card : ℝ) := by
  have hh := shortAvg_graph_omitted G (fun i j => min (A * V i j) B) hD
    (C := 1) zero_le_one (fun i j => le_min (mul_nonneg hA (hV0 i j)) hB)
    (fun i j => by rw [hVsymm i j]) hrow (fun i j => if H i j then F i j else 0)
    (fun i j hij => by
      rw [one_mul]
      by_cases h : H i j
      · rw [if_pos h]
        exact le_min (hvisit i j hij h) (hcap i j hij h)
      · rw [if_neg h]
        exact le_min (mul_nonneg hA (hV0 i j)) hB)
  simpa only [mul_one] using hh

/-- Add the good row levels across dyadic shells. The first-moment term uses
the sum of shell radii, while the pointwise cap is charged only logarithmically often. -/
theorem shortAvg_far_fast_sum_level {K : ℕ} (r f : ℕ → ℝ)
    {Λ C m M τ q b : ℝ} (hΛ : 0 ≤ Λ) (hC : 0 ≤ C)
    (hrs : ∑ k ∈ Finset.range K, r k ≤ 8*τ)
    (hF : ∀ k ∈ Finset.range K,
      f k ≤ 2 * (2 * Λ * C * (r k + m^2*M) + q*b)) :
    ∑ k ∈ Finset.range K, f k ≤
      32 * Λ * C * τ + (K : ℝ) * (4 * Λ * C * (m^2*M) + 2*q*b) := by
  calc ∑ k ∈ Finset.range K, f k ≤
      ∑ k ∈ Finset.range K, (4 * Λ * C * r k + (4 * Λ * C * (m^2*M) + 2*q*b)) :=
        Finset.sum_le_sum (fun k hk => (hF k hk).trans_eq (by ring))
    _ = 4 * Λ * C * (∑ k ∈ Finset.range K, r k) +
        (K : ℝ) * (4 * Λ * C * (m^2*M) + 2*q*b) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hrs (show 0 ≤ 4 * Λ * C by positivity)
      linarith

/-- The exponentially small product-law exceptional set uses (a = A p);
its Bernstein cap still leaves (L^{-2/25}) of decay before subpower losses. -/
theorem shortAvg_far_fast_bernstein_cap {β κ : ℝ}
    (hβ : β ∈ Icc (1 / 2 : ℝ) (14 / 25)) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 100000))
    {N : ℕ} (hN : 1 ≤ N) {A Λ : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (hlog : Real.log N ≤ pLong β κ N) :
    let L := lScale N
    let m := mLong β κ N
    let ε := cutoffScale β N
    let p := pLong β κ N
    (A*p + Real.log N) *
        (2*Λ / ((N : ℝ)*m*L^(-20 : ℝ)) + 2*Λ / ((N : ℝ)*m*ε*L^(11/10 : ℝ))) ≤
      4*(A+1)*Λ*L^(-(2/25) : ℝ) := by
  intro L m ε p
  obtain ⟨_, hfar, hfast⟩ := shortAvg_far_fast_scales hβ hκ hN
  have hL1 : 1 ≤ L := lScale_one_le hN
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hm : 0 < m := Real.rpow_pos_of_pos hL0 _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < ε := Real.rpow_pos_of_pos hN0 _
  have hfars : p / ((N : ℝ)*m*L^(-20 : ℝ)) ≤ L^(-(2/25) : ℝ) :=
    hfar.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have hfasts : p / ((N : ℝ)*m*ε*L^(11/10 : ℝ)) ≤ L^(-(2/25) : ℝ) := hfast
  let b := 2*Λ / ((N : ℝ)*m*L^(-20 : ℝ)) + 2*Λ / ((N : ℝ)*m*ε*L^(11/10 : ℝ))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  change (A*p + Real.log N) * b ≤ _
  calc (A*p + Real.log N)*b ≤ ((A+1)*p)*b :=
      mul_le_mul_of_nonneg_right (by linarith) hb
    _ = (2*(A+1)*Λ) *
        (p / ((N : ℝ)*m*L^(-20 : ℝ)) + p / ((N : ℝ)*m*ε*L^(11/10 : ℝ))) := by
          dsimp [b]
          ring
    _ ≤ (2*(A+1)*Λ) * (L^(-(2/25) : ℝ) + L^(-(2/25) : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hfars hfasts) (by positivity)
    _ = _ := by ring

end CoulombCutoff














