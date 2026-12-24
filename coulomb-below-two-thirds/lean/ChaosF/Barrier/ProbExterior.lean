module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.ProbBase
public import ChaosF.Barrier.ProbInv

/-! # Section 13, B4: fibre formula and the exterior event. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Finset
open scoped ENNReal

/-- Fibre formula: integrating a function of the configuration equals integrating, over one label
`i`, the average of the function over a fresh launch of that label, for a probability `ν`. -/
lemma pb_fibre {N : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν] (i : Fin N)
    (F : (Fin N → Phase) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ Y, F Y ∂(Measure.pi fun _ : Fin N => ν) =
      ∫⁻ Y, (∫⁻ z, F (Function.update Y i z) ∂ν) ∂(Measure.pi fun _ : Fin N => ν) := by
  set μ : Fin N → Measure Phase := fun _ => ν with hμ
  have hσ : ∀ j : Fin N, SigmaFinite (μ j) := fun _ => (show SigmaFinite ν by infer_instance)
  -- commutation of the marginal over `{i}` with the marginal over any `T ∋ i`
  have key : ∀ (G : (Fin N → Phase) → ℝ≥0∞), Measurable G → ∀ T : Finset (Fin N), i ∈ T →
      lmarginal μ T (lmarginal μ {i} G) = lmarginal μ {i} (lmarginal μ T G) := by
    intro G hG T hT
    have hT' : ({i} : Finset (Fin N)) ∪ T.erase i = T := by
      rw [← Finset.insert_eq, Finset.insert_erase hT]
    have hdisj : Disjoint ({i} : Finset (Fin N)) (T.erase i) :=
      Finset.disjoint_singleton_left.mpr (by simp)
    calc lmarginal μ T (lmarginal μ {i} G)
        = lmarginal μ ({i} ∪ T.erase i) (lmarginal μ {i} G) := by rw [hT']
      _ = lmarginal μ {i} (lmarginal μ (T.erase i) (lmarginal μ {i} G)) :=
          lmarginal_union μ _ (Measurable.lmarginal (μ := μ) hG) hdisj
      _ = lmarginal μ {i} (lmarginal μ T G) := by
          rw [← lmarginal_union' μ G hG hdisj, hT']
  have hG : (fun Y => ∫⁻ z, F (Function.update Y i z) ∂ν) = lmarginal μ {i} F := by
    rw [lmarginal_singleton]
  set c : ℝ≥0∞ := ∫⁻ Y, F Y ∂(Measure.pi fun _ : Fin N => ν) with hc
  have hunivF : lmarginal μ Finset.univ F = fun _ => c := by
    rw [lmarginal_univ]
  have hval : lmarginal μ {i} (fun _ => c) = fun _ => c := by
    rw [lmarginal_singleton]
    funext Y
    simp [hμ]
  have hA : lmarginal μ Finset.univ (lmarginal μ {i} F) = lmarginal μ {i} (lmarginal μ Finset.univ F) :=
    key F hF Finset.univ (Finset.mem_univ i)
  rw [hG]
  let x0 : Fin N → Phase := fun _ => 0
  calc ∫⁻ Y, F Y ∂(Measure.pi fun _ : Fin N => ν)
      = lmarginal μ Finset.univ F x0 := lintegral_eq_lmarginal_univ x0
    _ = lmarginal μ Finset.univ (lmarginal μ {i} F) x0 := by
        rw [hA, hunivF, hval]
    _ = ∫⁻ Y, lmarginal μ {i} F Y ∂(Measure.pi fun _ : Fin N => ν) :=
        (lintegral_eq_lmarginal_univ x0).symm

/-- The good set for one fresh label: speed at most `w`, outside the hole `4Rh` around `x₀`,
and at distance at least `4R` from the centres `Ys`. -/
def pbGood (x₀ : Pos) (R Rh w : ℝ) (Ys : Finset Pos) : Set Phase :=
  ({z : Phase | ‖z.2‖ ≤ w} ∩ {z : Phase | 4 * Rh ≤ ‖z.1 - x₀‖}) ∩ ⋂ p ∈ Ys, {z : Phase | 4 * R ≤ ‖z.1 - p‖}

lemma pbGood_mem {x₀ : Pos} {R Rh w : ℝ} {Ys : Finset Pos} {z : Phase} :
    z ∈ pbGood x₀ R Rh w Ys ↔ ‖z.2‖ ≤ w ∧ 4 * Rh ≤ ‖z.1 - x₀‖ ∧ ∀ p ∈ Ys, 4 * R ≤ ‖z.1 - p‖ := by
  simp only [pbGood, mem_inter_iff, mem_setOf_eq, mem_iInter, and_assoc]

lemma pbGood_measurable (x₀ : Pos) (R Rh w : ℝ) (Ys : Finset Pos) :
    MeasurableSet (pbGood x₀ R Rh w Ys) := by
  unfold pbGood
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
  · exact measurableSet_le (by fun_prop) (by fun_prop)
  · exact measurableSet_le (by fun_prop) (by fun_prop)
  · exact MeasurableSet.biInter Ys.countable_toSet fun p _ => measurableSet_le (by fun_prop) (by fun_prop)

/-- Mass of the good set: `ν(G) ≥ 1 - C (Rh³ + n R³ + e^{-c w})`, `#Ys ≤ n`. -/
lemma pb_good_mass (ν : Measure Phase) [IsProbabilityMeasure ν] {c' K_s K_b C : ℝ}
    (hKs : ∀ w : ℝ, 0 ≤ w → ν {z : Phase | w < ‖z.2‖} ≤ ENNReal.ofReal (K_s * Real.exp (-c' * w)))
    (hKb : ∀ (y : Pos) (r : ℝ), 0 ≤ r → ν {z : Phase | ‖z.1 - y‖ ≤ r} ≤ ENNReal.ofReal (K_b * r ^ 3))
    (hKs0 : 0 ≤ K_s) (hKb0 : 0 ≤ K_b) (hC_s : K_s ≤ C) (hC_b : 64 * K_b ≤ C) (hC0 : 0 ≤ C)
    (x₀ : Pos) (R Rh w n : ℝ) (Ys : Finset Pos) (hR : 0 ≤ R) (hRh : 0 ≤ Rh) (hw : 0 ≤ w)
    (hn : (Ys.card : ℝ) ≤ n) (hn0 : 0 ≤ n)
    (hη : C * (Rh ^ 3 + n * R ^ 3 + Real.exp (-c' * w)) ≤ 1) :
    ENNReal.ofReal (1 - C * (Rh ^ 3 + n * R ^ 3 + Real.exp (-c' * w))) ≤ ν (pbGood x₀ R Rh w Ys) := by
  set η := C * (Rh ^ 3 + n * R ^ 3 + Real.exp (-c' * w)) with hηdef
  have he0 : 0 ≤ Real.exp (-c' * w) := (Real.exp_pos _).le
  -- the complement is covered by three bad sets
  have hcov : (pbGood x₀ R Rh w Ys)ᶜ ⊆ {z : Phase | w < ‖z.2‖} ∪ {z : Phase | ‖z.1 - x₀‖ ≤ 4 * Rh} ∪
      ⋃ p ∈ Ys, {z : Phase | ‖z.1 - p‖ ≤ 4 * R} := by
    intro z hz
    rw [mem_compl_iff, pbGood_mem] at hz
    by_cases h1 : w < ‖z.2‖
    · exact Or.inl (Or.inl h1)
    · have h1' : ‖z.2‖ ≤ w := not_lt.mp h1
      by_cases h2 : 4 * Rh ≤ ‖z.1 - x₀‖
      · have hex : ∃ p ∈ Ys, ¬ (4 * R ≤ ‖z.1 - p‖) := by
          by_contra hcon
          push_neg at hcon
          exact hz ⟨h1', h2, fun p hp => by
            have := hcon p hp
            exact this⟩ |>.elim
        obtain ⟨p, hp, hlt⟩ := hex
        exact Or.inr (mem_iUnion₂.mpr ⟨p, hp, le_of_lt (not_le.mp hlt)⟩)
      · exact Or.inl (Or.inr (not_lt.mp (fun h => h2 (le_of_lt h))))
  have hS3 : ν (⋃ p ∈ Ys, {z : Phase | ‖z.1 - p‖ ≤ 4 * R}) ≤
      ENNReal.ofReal (Ys.card * (K_b * (4 * R) ^ 3)) := by
    refine (measure_biUnion_finset_le Ys _).trans ?_
    refine (Finset.sum_le_sum fun p _ => hKb p (4 * R) (by linarith)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have he0 : 0 ≤ Real.exp (-c' * w) := (Real.exp_pos _).le
  have hηnn : 0 ≤ η := mul_nonneg hC0 (add_nonneg (add_nonneg (pow_nonneg hRh 3)
    (mul_nonneg hn0 (pow_nonneg hR 3))) he0)
  have hbound : ν (pbGood x₀ R Rh w Ys)ᶜ ≤ ENNReal.ofReal η := by
    have hreal : K_s * Real.exp (-c' * w) + K_b * (4 * Rh) ^ 3 + Ys.card * (K_b * (4 * R) ^ 3) ≤ η := by
      have h1 : K_s * Real.exp (-c' * w) ≤ C * Real.exp (-c' * w) :=
        mul_le_mul_of_nonneg_right hC_s he0
      have h2 : K_b * (4 * Rh) ^ 3 ≤ C * Rh ^ 3 := by
        have : (4 * Rh) ^ 3 = 64 * Rh ^ 3 := by ring
        rw [this]; nlinarith [mul_le_mul_of_nonneg_right hC_b (pow_nonneg hRh 3)]
      have hX : K_b * (4 * R) ^ 3 ≤ C * R ^ 3 := by
        have : (4 * R) ^ 3 = 64 * R ^ 3 := by ring
        rw [this]; nlinarith [mul_le_mul_of_nonneg_right hC_b (pow_nonneg hR 3)]
      have h3 : (Ys.card : ℝ) * (K_b * (4 * R) ^ 3) ≤ n * (C * R ^ 3) :=
        mul_le_mul hn hX (mul_nonneg hKb0 (pow_nonneg (by linarith) 3)) hn0
      have hexp : η = C * Rh ^ 3 + C * (n * R ^ 3) + C * Real.exp (-c' * w) := by
        rw [hηdef]; ring
      nlinarith [h1, h2, h3, hexp]
    calc ν (pbGood x₀ R Rh w Ys)ᶜ
        ≤ ν ({z : Phase | w < ‖z.2‖} ∪ {z : Phase | ‖z.1 - x₀‖ ≤ 4 * Rh} ∪
            ⋃ p ∈ Ys, {z : Phase | ‖z.1 - p‖ ≤ 4 * R}) := measure_mono hcov
      _ ≤ ν {z : Phase | w < ‖z.2‖} + ν {z : Phase | ‖z.1 - x₀‖ ≤ 4 * Rh} +
            ν (⋃ p ∈ Ys, {z : Phase | ‖z.1 - p‖ ≤ 4 * R}) :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ ≤ ENNReal.ofReal (K_s * Real.exp (-c' * w)) + ENNReal.ofReal (K_b * (4 * Rh) ^ 3) +
            ENNReal.ofReal (Ys.card * (K_b * (4 * R) ^ 3)) := by
          gcongr
          · exact hKs w hw
          · exact hKb x₀ (4 * Rh) (by linarith)
      _ = ENNReal.ofReal (K_s * Real.exp (-c' * w) + K_b * (4 * Rh) ^ 3 +
            Ys.card * (K_b * (4 * R) ^ 3)) := by
          rw [ENNReal.ofReal_add, ENNReal.ofReal_add]
          all_goals first
            | positivity
            | exact mul_nonneg hKs0 he0
            | exact mul_nonneg hKb0 (pow_nonneg (by linarith) 3)
            | exact add_nonneg (mul_nonneg hKs0 he0) (mul_nonneg hKb0 (pow_nonneg (by linarith) 3))
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hreal
  have hsum : (1 : ℝ≥0∞) ≤ ν (pbGood x₀ R Rh w Ys) + ν (pbGood x₀ R Rh w Ys)ᶜ := by
    calc (1 : ℝ≥0∞) = ν Set.univ := (measure_univ).symm
      _ = ν (pbGood x₀ R Rh w Ys ∪ (pbGood x₀ R Rh w Ys)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ _ := measure_union_le _ _
  have htot : ENNReal.ofReal (1 - η) + ENNReal.ofReal η = 1 := by
    rw [← ENNReal.ofReal_add (by linarith [hη]) hηnn, sub_add_cancel, ENNReal.ofReal_one]
  refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal η) ENNReal.ofReal_ne_top ?_
  rw [htot]
  exact hsum.trans (by gcongr)

/-- The exterior event for the labels `X`: speeds, holes and spacing (no sum conditions). -/
def pbA {N : ℕ} (x₀ : Pos) (R Rh w : ℝ) (X : Finset (Fin N)) : Set (Config N) :=
  (⋂ i ∈ X, {Y : Config N | ‖(Y i).2‖ ≤ w ∧ 4 * Rh ≤ ‖(Y i).1 - x₀‖}) ∩
    ⋂ i ∈ X, ⋂ j ∈ X, ⋂ (_ : i ≠ j), {Y : Config N | 4 * R ≤ ‖(Y i).1 - (Y j).1‖}

lemma pbA_mem {N : ℕ} {x₀ : Pos} {R Rh w : ℝ} {X : Finset (Fin N)} {Y : Config N} :
    Y ∈ pbA x₀ R Rh w X ↔ (∀ i ∈ X, ‖(Y i).2‖ ≤ w ∧ 4 * Rh ≤ ‖(Y i).1 - x₀‖) ∧
      ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 4 * R ≤ ‖(Y i).1 - (Y j).1‖ := by
  simp only [pbA, mem_inter_iff, mem_iInter, mem_setOf_eq]

lemma pbA_measurable {N : ℕ} (x₀ : Pos) (R Rh w : ℝ) (X : Finset (Fin N)) :
    MeasurableSet (pbA x₀ R Rh w X) := by
  have m1 : ∀ i : Fin N, MeasurableSet {Y : Config N | ‖(Y i).2‖ ≤ w} := fun i =>
    measurableSet_le (by fun_prop) measurable_const
  have m2 : ∀ i : Fin N, MeasurableSet {Y : Config N | 4 * Rh ≤ ‖(Y i).1 - x₀‖} := fun i =>
    measurableSet_le measurable_const (by fun_prop)
  have m3 : ∀ i j : Fin N, MeasurableSet {Y : Config N | 4 * R ≤ ‖(Y i).1 - (Y j).1‖} := fun i j =>
    measurableSet_le measurable_const (by fun_prop)
  unfold pbA
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact (m1 i).inter (m2 i)
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => m3 i j

/-- Labels outside `X` do not affect the exterior event of `X`. -/
lemma pbA_update {N : ℕ} {x₀ : Pos} {R Rh w : ℝ} {X : Finset (Fin N)} {i : Fin N} (hi : i ∉ X)
    (Y : Config N) (z : Phase) :
    Function.update Y i z ∈ pbA x₀ R Rh w X ↔ Y ∈ pbA x₀ R Rh w X := by
  have hne : ∀ k ∈ X, k ≠ i := fun k hk h => hi (h ▸ hk)
  rw [pbA_mem, pbA_mem]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, fun a ha b hb hab => ?_⟩
    · simpa [Function.update_of_ne (hne k hk)] using h1 k hk
    · simpa [Function.update_of_ne (hne a ha), Function.update_of_ne (hne b hb)] using h2 a ha b hb hab
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, fun a ha b hb hab => ?_⟩
    · simpa [Function.update_of_ne (hne k hk)] using h1 k hk
    · simpa [Function.update_of_ne (hne a ha), Function.update_of_ne (hne b hb)] using h2 a ha b hb hab

/-- Pointwise step of `pb_E1`. -/
lemma pb_E1_pt {N : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν] (x₀ : Pos) (R Rh w n η : ℝ)
    (hmass : ∀ Ys : Finset Pos, (Ys.card : ℝ) ≤ n → ENNReal.ofReal (1 - η) ≤ ν (pbGood x₀ R Rh w Ys))
    (X : Finset (Fin N)) (i : Fin N) (hi : i ∉ X) (hcard : ((insert i X).card : ℝ) ≤ n)
    (Y : Config N) :
    ENNReal.ofReal (1 - η) * (pbA x₀ R Rh w X).indicator 1 Y ≤
      ∫⁻ z, (pbA x₀ R Rh w (insert i X)).indicator 1 (Function.update Y i z) ∂ν := by
  have hne : ∀ k ∈ X, k ≠ i := fun k hk h => hi (h ▸ hk)
  have hXc : (X.card : ℝ) ≤ n :=
    le_trans (by exact_mod_cast Finset.card_le_card (Finset.subset_insert i X)) hcard
  by_cases hY : Y ∈ pbA x₀ R Rh w X
  swap
  · rw [Set.indicator_of_notMem hY, mul_zero]; exact zero_le
  rw [Set.indicator_of_mem hY, Pi.one_apply, mul_one]
  set Ys : Finset Pos := X.image (fun j => (Y j).1) with hYs
  have hYc : (Ys.card : ℝ) ≤ n := le_trans (by exact_mod_cast Finset.card_image_le) hXc
  have hpt : ∀ z : Phase, (pbGood x₀ R Rh w Ys).indicator (1 : Phase → ℝ≥0∞) z ≤
      (pbA x₀ R Rh w (insert i X)).indicator 1 (Function.update Y i z) := by
    intro z
    by_cases hz : z ∈ pbGood x₀ R Rh w Ys
    · have hmem : Function.update Y i z ∈ pbA x₀ R Rh w (insert i X) := by
        obtain ⟨hs, hh, hsp⟩ := pbGood_mem.1 hz
        obtain ⟨hh1, hh2⟩ := pbA_mem.1 hY
        rw [pbA_mem]
        refine ⟨fun k hk => ?_, fun a ha b hb hab => ?_⟩
        · rcases Finset.mem_insert.1 hk with rfl | hk'
          · rw [Function.update_self]; exact ⟨hs, hh⟩
          · rw [Function.update_of_ne (hne k hk')]; exact hh1 k hk'
        · rcases Finset.mem_insert.1 ha with rfl | ha' <;>
            rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact absurd rfl hab
          · rw [Function.update_self, Function.update_of_ne (hne b hb')]
            exact hsp _ (Finset.mem_image_of_mem _ hb')
          · rw [Function.update_of_ne (hne a ha'), Function.update_self, norm_sub_rev]
            exact hsp _ (Finset.mem_image_of_mem _ ha')
          · rw [Function.update_of_ne (hne a ha'), Function.update_of_ne (hne b hb')]
            exact hh2 a ha' b hb' hab
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hmem]
      exact le_rfl
    · rw [Set.indicator_of_notMem hz]; exact zero_le
  calc ENNReal.ofReal (1 - η) ≤ ν (pbGood x₀ R Rh w Ys) := hmass Ys hYc
    _ = ∫⁻ z, (pbGood x₀ R Rh w Ys).indicator (1 : Phase → ℝ≥0∞) z ∂ν :=
        (lintegral_indicator_one (pbGood_measurable x₀ R Rh w Ys)).symm
    _ ≤ _ := lintegral_mono hpt

/-- One more exterior label costs at most the factor `1 - η`: `(1 - η) P(A X) ≤ P(A (insert i X))`. -/
lemma pb_E1 {N : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν] (x₀ : Pos) (R Rh w n η : ℝ)
    (hmass : ∀ Ys : Finset Pos, (Ys.card : ℝ) ≤ n → ENNReal.ofReal (1 - η) ≤ ν (pbGood x₀ R Rh w Ys))
    (X : Finset (Fin N)) (i : Fin N) (hi : i ∉ X) (hcard : ((insert i X).card : ℝ) ≤ n) :
    ENNReal.ofReal (1 - η) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) ≤
      Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w (insert i X)) := by
  have hSX := pbA_measurable x₀ R Rh w X
  have hS := pbA_measurable x₀ R Rh w (insert i X)
  have hJ : Measurable ((pbA x₀ R Rh w X).indicator (1 : Config N → ℝ≥0∞)) :=
    measurable_one.indicator hSX
  have hI : Measurable ((pbA x₀ R Rh w (insert i X)).indicator (1 : Config N → ℝ≥0∞)) :=
    measurable_one.indicator hS
  rw [← lintegral_indicator_one hSX, ← lintegral_indicator_one hS,
    ← lintegral_const_mul _ hJ]
  rw [pb_fibre ν i _ hI]
  exact lintegral_mono fun Y => pb_E1_pt ν x₀ R Rh w n η hmass X i hi hcard Y

/-- The unit-ball part of the inverse-square kernel, centred at `0`. -/
noncomputable def pbPsi (u : Pos) : ℝ≥0∞ := (Metric.ball (0 : Pos) 1).indicator (fun u => ENNReal.ofReal ((‖u‖ ^ 2)⁻¹)) u

lemma pbPsi_lintegral_lt_top : ∫⁻ u, pbPsi u < ⊤ := by
  unfold pbPsi
  rw [lintegral_indicator measurableSet_ball]
  exact pb_inv_sq_ball_lt_top

/-- Pointwise bound for the inverse-square kernel centred at `y`. -/
lemma pb_inv_pt (y x : Pos) (c : ℝ) (hc : 0 < c) :
    ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) * ENNReal.ofReal (Real.exp (-c * ‖x‖)) ≤
      pbPsi (x - y) + ENNReal.ofReal (Real.exp (-c * ‖x‖)) := by
  have he1 : ENNReal.ofReal (Real.exp (-c * ‖x‖)) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg x]))
  by_cases h : ‖x - y‖ < 1
  · have hmem : x - y ∈ Metric.ball (0 : Pos) 1 := by
      rw [mem_ball_zero_iff]; exact h
    have hpsi : pbPsi (x - y) = ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) := by
      unfold pbPsi; rw [Set.indicator_of_mem hmem]
    rw [hpsi]
    exact (mul_le_of_le_one_right zero_le he1).trans le_self_add
  · have hnot : x - y ∉ Metric.ball (0 : Pos) 1 := by
      rw [mem_ball_zero_iff]; exact h
    have hpsi : pbPsi (x - y) = 0 := by
      unfold pbPsi; rw [Set.indicator_of_notMem hnot]
    rw [hpsi, zero_add]
    have ha1 : ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) ≤ 1 := by
      apply ENNReal.ofReal_le_one.mpr
      have hn : 1 ≤ ‖x - y‖ := not_lt.mp h
      have : 1 ≤ ‖x - y‖ ^ 2 := by nlinarith
      exact inv_le_one_of_one_le₀ this
    exact mul_le_of_le_one_left zero_le ha1

/-- The inverse-square moment of the launch law is bounded uniformly in the centre. -/
lemma pb_inv_moment (g : Phase → ℝ) (hg : LaunchDensity g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : Pos,
      ∫⁻ z, ENNReal.ofReal ((‖z.1 - y‖ ^ 2)⁻¹) ∂(launchLaw g) ≤ ENNReal.ofReal K := by
  obtain ⟨C, c, hC, hc, hd⟩ := hg.decay
  have hfint : Integrable (fun x : Pos => Real.exp (-c * ‖x‖)) volume := pb_exp_integrable hc
  set I0 : ℝ := ∫ x : Pos, Real.exp (-c * ‖x‖) with hI0def
  have hI00 : 0 ≤ I0 := integral_nonneg fun x => (Real.exp_pos _).le
  have hI0 : ∫⁻ x : Pos, ENNReal.ofReal (Real.exp (-c * ‖x‖)) = ENNReal.ofReal I0 :=
    (ofReal_integral_eq_lintegral_ofReal hfint (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).symm
  set K1 : ℝ := (∫⁻ u, pbPsi u).toReal with hK1
  have hK10 : 0 ≤ K1 := ENNReal.toReal_nonneg
  have hK1' : ENNReal.ofReal K1 = ∫⁻ u, pbPsi u :=
    ENNReal.ofReal_toReal pbPsi_lintegral_lt_top.ne
  have hmeasE : Measurable (fun x : Pos => ENNReal.ofReal (Real.exp (-c * ‖x‖))) := by fun_prop
  have hmeasP : Measurable pbPsi := by
    unfold pbPsi
    exact Measurable.indicator (f := fun u : Pos => ENNReal.ofReal ((‖u‖ ^ 2)⁻¹))
      (by fun_prop) measurableSet_ball
  refine ⟨C * (K1 + I0) * I0, by positivity, fun y => ?_⟩
  -- the fibre bound
  have htrans : ∫⁻ x : Pos, pbPsi (x - y) = ∫⁻ u : Pos, pbPsi u := by
    have := lintegral_add_right_eq_self (μ := volume) pbPsi (-y)
    simpa [sub_eq_add_neg] using this
  have hfib : ∫⁻ x : Pos, ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) * ENNReal.ofReal (Real.exp (-c * ‖x‖))
      ≤ ENNReal.ofReal (K1 + I0) := by
    calc ∫⁻ x : Pos, ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) * ENNReal.ofReal (Real.exp (-c * ‖x‖))
        ≤ ∫⁻ x : Pos, (pbPsi (x - y) + ENNReal.ofReal (Real.exp (-c * ‖x‖))) :=
          lintegral_mono fun x => pb_inv_pt y x c hc
      _ = (∫⁻ x : Pos, pbPsi (x - y)) + ∫⁻ x : Pos, ENNReal.ofReal (Real.exp (-c * ‖x‖)) :=
          lintegral_add_right _ hmeasE
      _ = (∫⁻ u : Pos, pbPsi u) + ENNReal.ofReal I0 := by rw [htrans, hI0]
      _ = ENNReal.ofReal (K1 + I0) := by
          rw [ENNReal.ofReal_add hK10 hI00, hK1']
  -- density comparison
  have hdens : ∀ z : Phase, ENNReal.ofReal (g z) * ENNReal.ofReal ((‖z.1 - y‖ ^ 2)⁻¹) ≤
      ENNReal.ofReal C * (ENNReal.ofReal ((‖z.1 - y‖ ^ 2)⁻¹) * ENNReal.ofReal (Real.exp (-c * ‖z.1‖)) *
        ENNReal.ofReal (Real.exp (-c * ‖z.2‖))) := by
    intro z
    have hg' : ENNReal.ofReal (g z) ≤
        ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-c * ‖z.1‖)) * ENNReal.ofReal (Real.exp (-c * ‖z.2‖)) := by
      calc ENNReal.ofReal (g z) ≤ ENNReal.ofReal (C * (Real.exp (-c * ‖z.1‖) * Real.exp (-c * ‖z.2‖))) :=
            ENNReal.ofReal_le_ofReal (pb_density_prod hd z)
        _ = ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-c * ‖z.1‖)) * ENNReal.ofReal (Real.exp (-c * ‖z.2‖)) := by
            rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
    calc ENNReal.ofReal (g z) * ENNReal.ofReal ((‖z.1 - y‖ ^ 2)⁻¹)
        ≤ (ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-c * ‖z.1‖)) * ENNReal.ofReal (Real.exp (-c * ‖z.2‖))) *
            ENNReal.ofReal ((‖z.1 - y‖ ^ 2)⁻¹) := by gcongr
      _ = ENNReal.ofReal C * (ENNReal.ofReal ((‖z.1 - y‖ ^ 2)⁻¹) * ENNReal.ofReal (Real.exp (-c * ‖z.1‖)) *
            ENNReal.ofReal (Real.exp (-c * ‖z.2‖))) := by ring
  have hF : Measurable (fun x : Pos => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) * ENNReal.ofReal (Real.exp (-c * ‖x‖))) := by
    fun_prop
  have hdensm : Measurable (fun z : Phase => ENNReal.ofReal (g z)) := by
    exact (hg.cont.measurable).ennreal_ofReal
  have hG : Measurable (fun v : Pos => ENNReal.ofReal (Real.exp (-c * ‖v‖))) := by fun_prop
  have hprod : ∫⁻ z : Phase, (fun x : Pos => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) * ENNReal.ofReal (Real.exp (-c * ‖x‖))) z.1 *
      (fun v : Pos => ENNReal.ofReal (Real.exp (-c * ‖v‖))) z.2 =
      (∫⁻ x : Pos, ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) * ENNReal.ofReal (Real.exp (-c * ‖x‖))) *
        ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c * ‖v‖)) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_mul hF.aemeasurable hG.aemeasurable
  rw [launchLaw, lintegral_withDensity_eq_lintegral_mul volume hdensm
    (by fun_prop : Measurable fun z : Phase => ENNReal.ofReal ((‖z.1 - y‖ ^ 2)⁻¹))]
  simp only [Pi.mul_apply]
  calc ∫⁻ z : Phase, ENNReal.ofReal (g z) * ENNReal.ofReal ((‖z.1 - y‖ ^ 2)⁻¹)
      ≤ ∫⁻ z : Phase, ENNReal.ofReal C *
          ((fun x : Pos => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) * ENNReal.ofReal (Real.exp (-c * ‖x‖))) z.1 *
            (fun v : Pos => ENNReal.ofReal (Real.exp (-c * ‖v‖))) z.2) := lintegral_mono fun z => by
          have := hdens z
          calc _ ≤ _ := this
            _ = _ := by ring
    _ = ENNReal.ofReal C * ∫⁻ z : Phase,
          ((fun x : Pos => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) * ENNReal.ofReal (Real.exp (-c * ‖x‖))) z.1 *
            (fun v : Pos => ENNReal.ofReal (Real.exp (-c * ‖v‖))) z.2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal C * ((∫⁻ x : Pos, ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) * ENNReal.ofReal (Real.exp (-c * ‖x‖))) *
          ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c * ‖v‖))) := by rw [hprod]
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (K1 + I0) * ENNReal.ofReal I0) := by
        rw [hI0]; gcongr
    _ = ENNReal.ofReal (C * (K1 + I0) * I0) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring

/-- Removing a label from `X` keeps the exterior event (the removed label is then free). -/
lemma pbA_erase {N : ℕ} {x₀ : Pos} {R Rh w : ℝ} {X : Finset (Fin N)} {j : Fin N} (Y : Config N)
    (z : Phase) (h : Function.update Y j z ∈ pbA x₀ R Rh w X) : Y ∈ pbA x₀ R Rh w (X.erase j) := by
  rw [pbA_mem] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hne : ∀ k ∈ X.erase j, k ≠ j := fun k hk => Finset.ne_of_mem_erase hk
  refine ⟨fun k hk => ?_, fun a ha b hb hab => ?_⟩
  · have := h1 k (Finset.mem_of_mem_erase hk)
    simpa [Function.update_of_ne (hne k hk)] using this
  · have := h2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
    simpa [Function.update_of_ne (hne a ha), Function.update_of_ne (hne b hb)] using this

/-- Singular moment over the exterior event for the label `j ∈ X` against a centre `φ Y`
not depending on `Y j`: `∫_{A X} ‖x_j - φ‖⁻² dP ≤ K P(A (X.erase j))`. -/
lemma pb_sing {N : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν] (K : ℝ)
    (hK : ∀ y : Pos, ∫⁻ z, ENNReal.ofReal ((‖z.1 - y‖ ^ 2)⁻¹) ∂ν ≤ ENNReal.ofReal K)
    (x₀ : Pos) (R Rh w : ℝ) (X : Finset (Fin N)) (j : Fin N) (hj : j ∈ X)
    (φ : Config N → Pos) (hφm : Measurable φ) (hφ : ∀ (Y : Config N) (z : Phase), φ (Function.update Y j z) = φ Y) :
    ∫⁻ Y in pbA x₀ R Rh w X, ENNReal.ofReal ((‖(Y j).1 - φ Y‖ ^ 2)⁻¹) ∂(Measure.pi fun _ : Fin N => ν) ≤
      ENNReal.ofReal K * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w (X.erase j)) := by
  have hSX := pbA_measurable x₀ R Rh w X
  have hH : Measurable (fun Y : Config N => ENNReal.ofReal ((‖(Y j).1 - φ Y‖ ^ 2)⁻¹)) := by
    have : Measurable (fun Y : Config N => (Y j).1 - φ Y) :=
      ((measurable_pi_apply j).fst).sub hφm
    exact (Measurable.ennreal_ofReal (by fun_prop : Measurable fun u : Pos => (‖u‖ ^ 2)⁻¹)).comp this
  have hT : Measurable ((pbA x₀ R Rh w (X.erase j)).indicator (1 : Config N → ℝ≥0∞)) :=
    measurable_one.indicator (pbA_measurable x₀ R Rh w (X.erase j))
  have hF : Measurable (fun Y : Config N => (pbA x₀ R Rh w X).indicator (1 : Config N → ℝ≥0∞) Y *
      ENNReal.ofReal ((‖(Y j).1 - φ Y‖ ^ 2)⁻¹)) := (measurable_one.indicator hSX).mul hH
  rw [← lintegral_indicator hSX]
  calc ∫⁻ Y, (pbA x₀ R Rh w X).indicator (fun Y => ENNReal.ofReal ((‖(Y j).1 - φ Y‖ ^ 2)⁻¹)) Y
        ∂(Measure.pi fun _ : Fin N => ν)
      = ∫⁻ Y, (pbA x₀ R Rh w X).indicator (1 : Config N → ℝ≥0∞) Y *
          ENNReal.ofReal ((‖(Y j).1 - φ Y‖ ^ 2)⁻¹) ∂(Measure.pi fun _ : Fin N => ν) := by
        refine lintegral_congr fun Y => ?_
        by_cases hY : Y ∈ pbA x₀ R Rh w X
        · simp only [Set.indicator_of_mem hY, Pi.one_apply, one_mul]
        · simp only [Set.indicator_of_notMem hY, zero_mul]
    _ = ∫⁻ Y, (∫⁻ z, (pbA x₀ R Rh w X).indicator (1 : Config N → ℝ≥0∞) (Function.update Y j z) *
          ENNReal.ofReal ((‖z.1 - φ Y‖ ^ 2)⁻¹) ∂ν) ∂(Measure.pi fun _ : Fin N => ν) := by
        rw [pb_fibre ν j _ hF]
        refine lintegral_congr fun Y => lintegral_congr fun z => ?_
        simp only [Function.update_self, hφ]
    _ ≤ ∫⁻ Y, (pbA x₀ R Rh w (X.erase j)).indicator (1 : Config N → ℝ≥0∞) Y *
          ENNReal.ofReal K ∂(Measure.pi fun _ : Fin N => ν) := by
        refine lintegral_mono fun Y => ?_
        have hin : ∫⁻ z, (pbA x₀ R Rh w X).indicator (1 : Config N → ℝ≥0∞) (Function.update Y j z) *
            ENNReal.ofReal ((‖z.1 - φ Y‖ ^ 2)⁻¹) ∂ν ≤
            (pbA x₀ R Rh w (X.erase j)).indicator (1 : Config N → ℝ≥0∞) Y *
              ∫⁻ z, ENNReal.ofReal ((‖z.1 - φ Y‖ ^ 2)⁻¹) ∂ν := by
          rw [← lintegral_const_mul _ (by fun_prop : Measurable fun z : Phase => ENNReal.ofReal ((‖z.1 - φ Y‖ ^ 2)⁻¹))]
          refine lintegral_mono fun z => ?_
          by_cases hmem : Function.update Y j z ∈ pbA x₀ R Rh w X
          · have hY' : Y ∈ pbA x₀ R Rh w (X.erase j) := pbA_erase Y z hmem
            simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hY', Pi.one_apply, one_mul, le_refl]
          · rw [Set.indicator_of_notMem hmem, zero_mul]; exact zero_le
        refine hin.trans ?_
        by_cases hY' : Y ∈ pbA x₀ R Rh w (X.erase j)
        · simp only [Set.indicator_of_mem hY', Pi.one_apply, one_mul]
          exact hK _
        · rw [Set.indicator_of_notMem hY', zero_mul]; exact zero_le
    _ = (∫⁻ Y, (pbA x₀ R Rh w (X.erase j)).indicator (1 : Config N → ℝ≥0∞) Y ∂(Measure.pi fun _ : Fin N => ν)) *
          ENNReal.ofReal K := lintegral_mul_const _ (measurable_one.indicator (pbA_measurable x₀ R Rh w (X.erase j)))
    _ = ENNReal.ofReal K * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w (X.erase j)) := by
        rw [lintegral_indicator_one (pbA_measurable x₀ R Rh w (X.erase j)), mul_comm]

lemma pbA_empty {N : ℕ} (x₀ : Pos) (R Rh w : ℝ) : pbA x₀ R Rh w (∅ : Finset (Fin N)) = Set.univ := by
  ext Y
  simp [pbA_mem]

/-- Chain bound: `(1 - η)^{#X} ≤ P(A X)`. -/
lemma pb_chain {N : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν] (x₀ : Pos) (R Rh w n η : ℝ)
    (hmass : ∀ Ys : Finset Pos, (Ys.card : ℝ) ≤ n → ENNReal.ofReal (1 - η) ≤ ν (pbGood x₀ R Rh w Ys))
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (X : Finset (Fin N)) :
    (X.card : ℝ) ≤ n → ENNReal.ofReal ((1 - η) ^ X.card) ≤ Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) := by
  induction X using Finset.induction_on with
  | empty =>
    intro _
    rw [pbA_empty, measure_univ]
    simp
  | insert i X hi ih =>
    intro hcard
    have hXc : (X.card : ℝ) ≤ n :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.subset_insert i X)) hcard
    have h1 := ih hXc
    have h2 := pb_E1 ν x₀ R Rh w n η hmass X i hi hcard
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    have h0 : (0 : ℝ) ≤ 1 - η := by linarith
    calc ENNReal.ofReal ((1 - η) ^ X.card * (1 - η))
        = ENNReal.ofReal (1 - η) * ENNReal.ofReal ((1 - η) ^ X.card) := by
          rw [← ENNReal.ofReal_mul h0, mul_comm]
      _ ≤ ENNReal.ofReal (1 - η) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) := by gcongr
      _ ≤ _ := h2

lemma pb_exp_le (η : ℝ) (h0 : 0 ≤ η) (h : η ≤ 1 / 2) (k : ℕ) :
    Real.exp (-(2 * k * η)) ≤ (1 - η) ^ k := by
  have e1 : Real.exp (-(2 * η)) ≤ 1 - η := by
    have hA := Real.add_one_le_exp (2 * η)
    have hpos : 0 < 1 + 2 * η := by linarith
    have h2 : Real.exp (-(2 * η)) ≤ (1 + 2 * η)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hpos (by linarith)
    refine h2.trans ?_
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  have e2 : Real.exp (-(2 * k * η)) = Real.exp (-(2 * η)) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e2]
  exact pow_le_pow_left₀ (Real.exp_pos _).le e1 k

/-- Markov inequality on an event `A`, with the threshold as a real function. -/
lemma pb_markov {N : ℕ} (μ : Measure (Config N)) (A : Set (Config N)) (hA : MeasurableSet A)
    (F : Config N → ℝ) (hF : Measurable F) (hF0 : ∀ Y, 0 ≤ F Y) (a : ℝ) (ha : 0 < a) (M : ℝ≥0∞)
    (hM : ∫⁻ Y in A, ENNReal.ofReal (F Y) ∂μ ≤ M) :
    ENNReal.ofReal a * μ {Y | Y ∈ A ∧ a ≤ F Y} ≤ M := by
  set f : Config N → ℝ≥0∞ := A.indicator (fun Y => ENNReal.ofReal (F Y)) with hfdef
  have hf : Measurable f := (hF.ennreal_ofReal).indicator hA
  have hsub : {Y | Y ∈ A ∧ a ≤ F Y} ⊆ {Y | ENNReal.ofReal a ≤ f Y} := by
    rintro Y ⟨hY, hle⟩
    simp only [mem_setOf_eq, hfdef, Set.indicator_of_mem hY]
    exact ENNReal.ofReal_le_ofReal hle
  calc ENNReal.ofReal a * μ {Y | Y ∈ A ∧ a ≤ F Y}
      ≤ ENNReal.ofReal a * μ {Y | ENNReal.ofReal a ≤ f Y} := by gcongr
    _ ≤ ∫⁻ Y, f Y ∂μ := mul_meas_ge_le_lintegral₀ hf.aemeasurable _
    _ = ∫⁻ Y in A, ENNReal.ofReal (F Y) ∂μ := lintegral_indicator hA _
    _ ≤ M := hM

/-- Single-label bound with the constant `2K` after one reduction step. -/
lemma pb_sing2 {N : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν] (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ y : Pos, ∫⁻ z, ENNReal.ofReal ((‖z.1 - y‖ ^ 2)⁻¹) ∂ν ≤ ENNReal.ofReal K)
    (x₀ : Pos) (R Rh w n η : ℝ)
    (hmass : ∀ Ys : Finset Pos, (Ys.card : ℝ) ≤ n → ENNReal.ofReal (1 - η) ≤ ν (pbGood x₀ R Rh w Ys))
    (hη : η ≤ 1 / 2) (X : Finset (Fin N)) (j : Fin N) (hj : j ∈ X) (hcardX : (X.card : ℝ) ≤ n)
    (φ : Config N → Pos) (hφm : Measurable φ) (hφ : ∀ (Y : Config N) (z : Phase), φ (Function.update Y j z) = φ Y) :
    ∫⁻ Y in pbA x₀ R Rh w X, ENNReal.ofReal ((‖(Y j).1 - φ Y‖ ^ 2)⁻¹) ∂(Measure.pi fun _ : Fin N => ν) ≤
      ENNReal.ofReal (2 * K) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) := by
  have hE := pb_E1 ν x₀ R Rh w n η hmass (X.erase j) j (Finset.notMem_erase j X)
    (by rw [Finset.insert_erase hj]; exact hcardX)
  rw [Finset.insert_erase hj] at hE
  have hhalf : ENNReal.ofReal (1 / 2) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w (X.erase j)) ≤
      Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) := by
    have h12 : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 - η) := ENNReal.ofReal_le_ofReal (by linarith)
    refine le_trans ?_ hE
    gcongr
  have hPE : Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w (X.erase j)) ≤
      ENNReal.ofReal 2 * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) := by
    calc Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w (X.erase j))
        = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w (X.erase j))) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
      _ ≤ ENNReal.ofReal 2 * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) := by gcongr
  have hsing := pb_sing ν K hK x₀ R Rh w X j hj φ hφm hφ
  calc ∫⁻ Y in pbA x₀ R Rh w X, ENNReal.ofReal ((‖(Y j).1 - φ Y‖ ^ 2)⁻¹) ∂(Measure.pi fun _ : Fin N => ν)
      ≤ ENNReal.ofReal K * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w (X.erase j)) := hsing
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal 2 * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X)) := by gcongr
    _ = ENNReal.ofReal (2 * K) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hK0]
          ring_nf

lemma pb_meas_single {N : ℕ} (i : Fin N) (x₀ : Pos) :
    Measurable fun Y : Config N => ENNReal.ofReal ((‖(Y i).1 - x₀‖ ^ 2)⁻¹) := by
  have h1 : Measurable fun Y : Config N => (Y i).1 - x₀ :=
    ((measurable_fst.comp (measurable_pi_apply i))).sub_const x₀
  exact Measurable.ennreal_ofReal ((h1.norm.pow_const 2).inv)

lemma pb_meas_pair {N : ℕ} (i j : Fin N) :
    Measurable fun Y : Config N => ENNReal.ofReal ((‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹) := by
  have h1 : Measurable fun Y : Config N => (Y i).1 - (Y j).1 :=
    (measurable_fst.comp (measurable_pi_apply i)).sub (measurable_fst.comp (measurable_pi_apply j))
  exact Measurable.ennreal_ofReal ((h1.norm.pow_const 2).inv)

/-- First sum condition: `∫_{A X} ofReal(∑_i ‖x_i - x₀‖⁻²) ≤ ofReal(2 K s) P(A X)`. -/
lemma pb_S1_int {N : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν] (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ y : Pos, ∫⁻ z, ENNReal.ofReal ((‖z.1 - y‖ ^ 2)⁻¹) ∂ν ≤ ENNReal.ofReal K)
    (x₀ : Pos) (R Rh w n η : ℝ)
    (hmass : ∀ Ys : Finset Pos, (Ys.card : ℝ) ≤ n → ENNReal.ofReal (1 - η) ≤ ν (pbGood x₀ R Rh w Ys))
    (hη : η ≤ 1 / 2) (X : Finset (Fin N)) (hcardX : (X.card : ℝ) ≤ n) (hn0 : 0 ≤ n) :
    ∫⁻ Y in pbA x₀ R Rh w X, ENNReal.ofReal (∑ i ∈ X, (‖(Y i).1 - x₀‖ ^ 2)⁻¹)
        ∂(Measure.pi fun _ : Fin N => ν) ≤
      ENNReal.ofReal (2 * K * n) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) := by
  have hsum : ∀ Y : Config N, ENNReal.ofReal (∑ i ∈ X, (‖(Y i).1 - x₀‖ ^ 2)⁻¹) =
      ∑ i ∈ X, ENNReal.ofReal ((‖(Y i).1 - x₀‖ ^ 2)⁻¹) := fun Y =>
    ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity
  have hc : (X.card : ℝ≥0∞) ≤ ENNReal.ofReal n := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcardX
  simp_rw [hsum]
  rw [lintegral_finsetSum _ fun i _ => pb_meas_single i x₀]
  calc ∑ i ∈ X, ∫⁻ Y in pbA x₀ R Rh w X, ENNReal.ofReal ((‖(Y i).1 - x₀‖ ^ 2)⁻¹)
          ∂(Measure.pi fun _ : Fin N => ν)
      ≤ ∑ i ∈ X, ENNReal.ofReal (2 * K) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) :=
        Finset.sum_le_sum fun i hi =>
          pb_sing2 ν K hK0 hK x₀ R Rh w n η hmass hη X i hi hcardX (fun _ => x₀) measurable_const
            (fun _ _ => rfl)
    _ = (X.card : ℝ≥0∞) * (ENNReal.ofReal (2 * K) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal n * (ENNReal.ofReal (2 * K) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X)) := by
        gcongr
    _ = ENNReal.ofReal (2 * K * n) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) := by
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * K)]
        ring

/-- Pair bound: `∫_{A X} ofReal(‖x_i - x_j‖⁻²) ≤ ofReal(2K) P(A X)` for `i ≠ j`, `j ∈ X`. -/
lemma pb_pair_int {N : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν] (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ y : Pos, ∫⁻ z, ENNReal.ofReal ((‖z.1 - y‖ ^ 2)⁻¹) ∂ν ≤ ENNReal.ofReal K)
    (x₀ : Pos) (R Rh w n η : ℝ)
    (hmass : ∀ Ys : Finset Pos, (Ys.card : ℝ) ≤ n → ENNReal.ofReal (1 - η) ≤ ν (pbGood x₀ R Rh w Ys))
    (hη : η ≤ 1 / 2) (X : Finset (Fin N)) (hcardX : (X.card : ℝ) ≤ n)
    (i j : Fin N) (hij : i ≠ j) (hj : j ∈ X) :
    ∫⁻ Y in pbA x₀ R Rh w X, ENNReal.ofReal ((‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹) ∂(Measure.pi fun _ : Fin N => ν) ≤
      ENNReal.ofReal (2 * K) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) := by
  have key := pb_sing2 ν K hK0 hK x₀ R Rh w n η hmass hη X j hj hcardX (fun Y => (Y i).1)
    (by fun_prop) (fun Y z => by
      show (Function.update Y j z i).1 = (Y i).1
      rw [Function.update_of_ne hij])
  calc ∫⁻ Y in pbA x₀ R Rh w X, ENNReal.ofReal ((‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹) ∂(Measure.pi fun _ : Fin N => ν)
      = ∫⁻ Y in pbA x₀ R Rh w X, ENNReal.ofReal ((‖(Y j).1 - (Y i).1‖ ^ 2)⁻¹)
          ∂(Measure.pi fun _ : Fin N => ν) := lintegral_congr fun Y => by rw [norm_sub_rev]
    _ ≤ _ := key

/-- Second sum condition: `∫_{A X} ofReal(∑_{i≠j} ‖x_i - x_j‖⁻²) ≤ ofReal(2K s²) P(A X)`. -/
lemma pb_S2_int {N : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν] (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ y : Pos, ∫⁻ z, ENNReal.ofReal ((‖z.1 - y‖ ^ 2)⁻¹) ∂ν ≤ ENNReal.ofReal K)
    (x₀ : Pos) (R Rh w n η : ℝ)
    (hmass : ∀ Ys : Finset Pos, (Ys.card : ℝ) ≤ n → ENNReal.ofReal (1 - η) ≤ ν (pbGood x₀ R Rh w Ys))
    (hη : η ≤ 1 / 2) (X : Finset (Fin N)) (hcardX : (X.card : ℝ) ≤ n) (hn0 : 0 ≤ n) :
    ∫⁻ Y in pbA x₀ R Rh w X, ENNReal.ofReal (∑ i ∈ X, ∑ j ∈ X.erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹)
        ∂(Measure.pi fun _ : Fin N => ν) ≤
      ENNReal.ofReal (2 * K * n ^ 2) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) := by
  have hsum : ∀ Y : Config N, ENNReal.ofReal (∑ i ∈ X, ∑ j ∈ X.erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹) =
      ∑ i ∈ X, ∑ j ∈ X.erase i, ENNReal.ofReal ((‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹) := fun Y => by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity
  have hc : (X.card : ℝ≥0∞) ≤ ENNReal.ofReal n := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcardX
  simp_rw [hsum]
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => pb_meas_pair i j]
  have hinner : ∀ i ∈ X, ∫⁻ Y in pbA x₀ R Rh w X,
      ∑ j ∈ X.erase i, ENNReal.ofReal ((‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹) ∂(Measure.pi fun _ : Fin N => ν) ≤
      (X.card : ℝ≥0∞) * (ENNReal.ofReal (2 * K) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X)) := by
    intro i hi
    rw [lintegral_finsetSum _ fun j _ => pb_meas_pair i j]
    calc ∑ j ∈ X.erase i, ∫⁻ Y in pbA x₀ R Rh w X, ENNReal.ofReal ((‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹)
            ∂(Measure.pi fun _ : Fin N => ν)
        ≤ ∑ j ∈ X.erase i, ENNReal.ofReal (2 * K) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) :=
          Finset.sum_le_sum fun j hj =>
            pb_pair_int ν K hK0 hK x₀ R Rh w n η hmass hη X hcardX i j
              (Finset.ne_of_mem_erase hj).symm (Finset.mem_of_mem_erase hj)
      _ = ((X.erase i).card : ℝ≥0∞) * (ENNReal.ofReal (2 * K) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X.card : ℝ≥0∞) * (ENNReal.ofReal (2 * K) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X)) := by
          gcongr
          exact Finset.erase_subset i X
  calc ∑ i ∈ X, ∫⁻ Y in pbA x₀ R Rh w X, ∑ j ∈ X.erase i, ENNReal.ofReal ((‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹)
          ∂(Measure.pi fun _ : Fin N => ν)
      ≤ ∑ i ∈ X, (X.card : ℝ≥0∞) * (ENNReal.ofReal (2 * K) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X)) :=
        Finset.sum_le_sum fun i hi => hinner i hi
    _ = (X.card : ℝ≥0∞) * ((X.card : ℝ≥0∞) * (ENNReal.ofReal (2 * K) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal n * (ENNReal.ofReal n * (ENNReal.ofReal (2 * K) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X))) := by
        gcongr
    _ = ENNReal.ofReal (2 * K * n ^ 2) * Measure.pi (fun _ : Fin N => ν) (pbA x₀ R Rh w X) := by
        rw [show 2 * K * n ^ 2 = (2 * K) * n * n by ring, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * K * n),
          ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * K)]
        ring

lemma pb_launch_prob (g : Phase → ℝ) (hg : LaunchDensity g) : IsProbabilityMeasure (launchLaw g) := by
  constructor
  rw [launchLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg.integrable
      (Filter.Eventually.of_forall fun z => (hg.pos z).le), hg.mass, ENNReal.ofReal_one]

lemma pbES_meas {N : ℕ} (x₀ : Pos) (R Rh w C₁ s : ℝ) (X : Finset (Fin N)) :
    MeasurableSet {Y : Config N | ∑ i ∈ X, (‖(Y i).1 - x₀‖ ^ 2)⁻¹ ≤ C₁ * s} := by
  refine measurableSet_le ?_ measurable_const
  refine Finset.measurable_sum X fun i _ => ?_
  have h1 : Measurable fun Y : Config N => (Y i).1 - x₀ :=
    ((measurable_fst.comp (measurable_pi_apply i))).sub_const x₀
  exact ((h1.norm.pow_const 2).inv)

/-- Cancellation: from a Markov bound with a threshold `a` and a constant `M ≤ a/4`, the tail is
at most a quarter of the event. -/
lemma pb_quarter (B PA : ℝ≥0∞) (a M : ℝ) (ha : 0 < a) (hMa : M ≤ a / 4)
    (hM : ENNReal.ofReal a * B ≤ ENNReal.ofReal M * PA) :
    B ≤ ENNReal.ofReal (1 / 4) * PA := by
  have hpos : ENNReal.ofReal a ≠ 0 := by simpa using ha
  refine (ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top).mp ?_
  calc ENNReal.ofReal a * B ≤ ENNReal.ofReal M * PA := hM
    _ ≤ ENNReal.ofReal (a / 4) * PA := by gcongr
    _ = ENNReal.ofReal a * (ENNReal.ofReal (1 / 4) * PA) := by
        rw [show a / 4 = a * (1 / 4) by ring, ENNReal.ofReal_mul ha.le, mul_assoc]

lemma pbS2_meas {N : ℕ} (x₀ : Pos) (X : Finset (Fin N)) :
    Measurable fun Y : Config N => ∑ i ∈ X, ∑ j ∈ X.erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ := by
  refine Finset.measurable_sum X fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have h1 : Measurable fun Y : Config N => (Y i).1 - (Y j).1 :=
    (measurable_fst.comp (measurable_pi_apply i)).sub (measurable_fst.comp (measurable_pi_apply j))
  exact ((h1.norm.pow_const 2).inv)

lemma pbS1_meas {N : ℕ} (x₀ : Pos) (X : Finset (Fin N)) :
    Measurable fun Y : Config N => ∑ i ∈ X, (‖(Y i).1 - x₀‖ ^ 2)⁻¹ := by
  refine Finset.measurable_sum X fun i _ => ?_
  have h1 : Measurable fun Y : Config N => (Y i).1 - x₀ :=
    ((measurable_fst.comp (measurable_pi_apply i))).sub_const x₀
  exact ((h1.norm.pow_const 2).inv)

/-- The exterior event of the launch: constants `C₁`, `C`, `c` depend only on the density. -/
lemma pb_exterior_subset (g : Phase → ℝ) (hg : LaunchDensity g) :
    ∃ C₁ C c : ℝ, 1 ≤ C₁ ∧ 0 < C ∧ 0 < c ∧ ∀ (N : ℕ) (X : Finset (Fin N)) (n : ℝ) (x₀ : Pos) (R Rh w : ℝ),
      (X.card : ℝ) ≤ n → 0 < n → 0 < R → R ≤ Rh → 0 ≤ w →
      C * (Rh ^ 3 + n * R ^ 3 + Real.exp (-c * w)) ≤ 1 / 2 →
      MeasurableSet {Y : Config N | ExteriorStart X n x₀ R Rh w C₁ Y} ∧
      ENNReal.ofReal (1 / 2 * Real.exp (-(2 * (X.card : ℝ) * (C * (Rh ^ 3 + n * R ^ 3 + Real.exp (-c * w)))))) ≤
        Measure.pi (fun _ : Fin N => launchLaw g) {Y : Config N | ExteriorStart X n x₀ R Rh w C₁ Y} := by
  obtain ⟨K, hK0, hK⟩ := pb_inv_moment g hg
  obtain ⟨Ks, cs, hKs0, hcs, hKs⟩ := pb_speed_tail g hg
  obtain ⟨Kb, hKb0, hKb⟩ := pb_ball_le g hg
  haveI := pb_launch_prob g hg
  refine ⟨8 * K + 1, Ks + 64 * Kb + 1, cs, by linarith, by linarith, hcs, ?_⟩
  intro N X n x₀ R Rh w hcard hn0 hR hRh hw hη
  have hRh0 : 0 ≤ Rh := by linarith
  have he0 : 0 ≤ Real.exp (-cs * w) := (Real.exp_pos _).le
  have hη0 : 0 ≤ (Ks + 64 * Kb + 1) * (Rh ^ 3 + n * R ^ 3 + Real.exp (-cs * w)) :=
    mul_nonneg (by linarith) (add_nonneg (add_nonneg (pow_nonneg hRh0 3)
      (mul_nonneg hn0.le (pow_nonneg hR.le 3))) he0)
  have hmass : ∀ Ys : Finset Pos, (Ys.card : ℝ) ≤ n →
      ENNReal.ofReal (1 - (Ks + 64 * Kb + 1) * (Rh ^ 3 + n * R ^ 3 + Real.exp (-cs * w))) ≤
        launchLaw g (pbGood x₀ R Rh w Ys) := fun Ys hYs =>
    pb_good_mass (launchLaw g) hKs hKb hKs0 hKb0 (by linarith) (by linarith) (by linarith) x₀ R Rh w n Ys
      hR.le hRh0 hw hYs hn0.le (by linarith)
  set η := (Ks + 64 * Kb + 1) * (Rh ^ 3 + n * R ^ 3 + Real.exp (-cs * w)) with hηdef
  have hηh : η ≤ 1 / 2 := by rw [hηdef]; linarith
  set A := pbA x₀ R Rh w X with hAdef
  set P := Measure.pi (fun _ : Fin N => launchLaw g) with hPdef
  set ES := {Y : Config N | ExteriorStart X n x₀ R Rh w (8 * K + 1) Y} with hESdef
  have hES : ES = (A ∩ {Y : Config N | ∑ i ∈ X, (‖(Y i).1 - x₀‖ ^ 2)⁻¹ ≤ (8 * K + 1) * n}) ∩
      {Y : Config N | ∑ i ∈ X, ∑ j ∈ X.erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤ (8 * K + 1) * n ^ 2} := by
    ext Y
    constructor
    · intro h
      exact ⟨⟨pbA_mem.2 ⟨fun i hi => ⟨h.speed i hi, h.hole i hi⟩, h.spacing⟩, h.sum_one⟩, h.sum_two⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨hs, hsp⟩ := pbA_mem.1 h1
      exact ⟨fun i hi => (hs i hi).1, fun i hi => (hs i hi).2, hsp, h2, h3⟩
  have hESmeas : MeasurableSet ES := by
    rw [hES]
    exact ((pbA_measurable x₀ R Rh w X).inter (measurableSet_le (pbS1_meas x₀ X) measurable_const)).inter
      (measurableSet_le (pbS2_meas x₀ X) measurable_const)
  refine ⟨hESmeas, ?_⟩
  have hAmeas : MeasurableSet A := pbA_measurable x₀ R Rh w X
  have hS1 := pb_S1_int (launchLaw g) K hK0 hK x₀ R Rh w n η hmass hηh X hcard hn0.le
  have hS2 := pb_S2_int (launchLaw g) K hK0 hK x₀ R Rh w n η hmass hηh X hcard hn0.le
  have hpos1 : 0 < (8 * K + 1) * n := mul_pos (by linarith) hn0
  have hpos2 : 0 < (8 * K + 1) * n ^ 2 := mul_pos (by linarith) (pow_pos hn0 2)
  have hB1 := pb_quarter (P {Y : Config N | Y ∈ A ∧ (8 * K + 1) * n ≤ ∑ i ∈ X, (‖(Y i).1 - x₀‖ ^ 2)⁻¹})
    (P A) ((8 * K + 1) * n) (2 * K * n) hpos1 (by nlinarith)
    (pb_markov P A hAmeas (fun Y => ∑ i ∈ X, (‖(Y i).1 - x₀‖ ^ 2)⁻¹) (pbS1_meas x₀ X)
      (fun Y => Finset.sum_nonneg fun i _ => by positivity) _ hpos1 _ hS1)
  have hB2 := pb_quarter (P {Y : Config N | Y ∈ A ∧ (8 * K + 1) * n ^ 2 ≤
      ∑ i ∈ X, ∑ j ∈ X.erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹})
    (P A) ((8 * K + 1) * n ^ 2) (2 * K * n ^ 2) hpos2 (by nlinarith)
    (pb_markov P A hAmeas (fun Y => ∑ i ∈ X, ∑ j ∈ X.erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹) (pbS2_meas x₀ X)
      (fun Y => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity) _ hpos2 _ hS2)
  have hcover : A ⊆ ES ∪ {Y : Config N | Y ∈ A ∧ (8 * K + 1) * n ≤ ∑ i ∈ X, (‖(Y i).1 - x₀‖ ^ 2)⁻¹} ∪
      {Y : Config N | Y ∈ A ∧ (8 * K + 1) * n ^ 2 ≤ ∑ i ∈ X, ∑ j ∈ X.erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹} := by
    intro Y hY
    by_cases h1 : ∑ i ∈ X, (‖(Y i).1 - x₀‖ ^ 2)⁻¹ ≤ (8 * K + 1) * n
    · by_cases h2 : ∑ i ∈ X, ∑ j ∈ X.erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤ (8 * K + 1) * n ^ 2
      · exact Or.inl (Or.inl (by rw [hES]; exact ⟨⟨hY, h1⟩, h2⟩))
      · exact Or.inr ⟨hY, (not_le.1 h2).le⟩
    · exact Or.inl (Or.inr ⟨hY, (not_le.1 h1).le⟩)
  have hcov := (measure_mono hcover : P A ≤ _)
  have hsum3 : P A ≤ P ES + ENNReal.ofReal (1 / 4) * P A + ENNReal.ofReal (1 / 4) * P A := by
    calc P A ≤ P (ES ∪ {Y : Config N | Y ∈ A ∧ (8 * K + 1) * n ≤ ∑ i ∈ X, (‖(Y i).1 - x₀‖ ^ 2)⁻¹} ∪
            {Y : Config N | Y ∈ A ∧ (8 * K + 1) * n ^ 2 ≤ ∑ i ∈ X, ∑ j ∈ X.erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹}) :=
          hcov
      _ ≤ P (ES ∪ {Y : Config N | Y ∈ A ∧ (8 * K + 1) * n ≤ ∑ i ∈ X, (‖(Y i).1 - x₀‖ ^ 2)⁻¹}) +
            P {Y : Config N | Y ∈ A ∧ (8 * K + 1) * n ^ 2 ≤ ∑ i ∈ X, ∑ j ∈ X.erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹} :=
          measure_union_le _ _
      _ ≤ (P ES + P {Y : Config N | Y ∈ A ∧ (8 * K + 1) * n ≤ ∑ i ∈ X, (‖(Y i).1 - x₀‖ ^ 2)⁻¹}) +
            P {Y : Config N | Y ∈ A ∧ (8 * K + 1) * n ^ 2 ≤ ∑ i ∈ X, ∑ j ∈ X.erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹} := by
          gcongr
          exact measure_union_le _ _
      _ ≤ P ES + ENNReal.ofReal (1 / 4) * P A + ENNReal.ofReal (1 / 4) * P A := by
          gcongr
  have hPA1 : P A ≤ 1 := prob_le_one
  have hfin_eq : P A = ENNReal.ofReal (1 / 2) * P A + ENNReal.ofReal (1 / 2) * P A := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hq : ENNReal.ofReal (1 / 4) * P A + ENNReal.ofReal (1 / 4) * P A = ENNReal.ofReal (1 / 2) * P A := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hhalf : ENNReal.ofReal (1 / 2) * P A + ENNReal.ofReal (1 / 2) * P A ≤
      P ES + ENNReal.ofReal (1 / 2) * P A := by
    calc _ = P A := hfin_eq.symm
      _ ≤ P ES + ENNReal.ofReal (1 / 4) * P A + ENNReal.ofReal (1 / 4) * P A := hsum3
      _ = P ES + (ENNReal.ofReal (1 / 4) * P A + ENNReal.ofReal (1 / 4) * P A) := by rw [add_assoc]
      _ = P ES + ENNReal.ofReal (1 / 2) * P A := by rw [hq]
  have hlow : ENNReal.ofReal (1 / 2) * P A ≤ P ES :=
    ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hhalf
  have hexp_le : ENNReal.ofReal (Real.exp (-(2 * (X.card : ℝ) * η))) ≤ P A :=
    (ENNReal.ofReal_le_ofReal (pb_exp_le η hη0 hηh X.card)).trans
      (pb_chain (launchLaw g) x₀ R Rh w n η hmass hη0 hηh X hcard)
  calc ENNReal.ofReal (1 / 2 * Real.exp (-(2 * (X.card : ℝ) * η)))
      = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.exp (-(2 * (X.card : ℝ) * η))) :=
        ENNReal.ofReal_mul (by norm_num)
    _ ≤ ENNReal.ofReal (1 / 2) * P A := by gcongr
    _ ≤ P ES := hlow

/-- Exterior probability (plan statement, `B4`): `n` labels, scale `N`, all labels exterior. -/
theorem exterior_probability (g : Phase → ℝ) (hg : LaunchDensity g) :
    ∃ C₁ C c : ℝ, 1 ≤ C₁ ∧ 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (N : ℝ) (x₀ : Pos) (R Rh w : ℝ), (n : ℝ) ≤ N → 0 < R → R ≤ Rh → 0 ≤ w →
      C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w)) ≤ 1 / 2 →
      MeasurableSet {Y : Config n | ExteriorStart Finset.univ N x₀ R Rh w C₁ Y} ∧
      ENNReal.ofReal (1 / 2 * Real.exp (-(2 * n * (C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w)))))) ≤
        (Measure.pi fun _ : Fin n => launchLaw g) {Y : Config n | ExteriorStart Finset.univ N x₀ R Rh w C₁ Y} := by
  obtain ⟨C₁, C, c, hC₁, hC, hc, h⟩ := pb_exterior_subset g hg
  refine ⟨C₁, C, c, hC₁, hC, hc, fun n N x₀ R Rh w hnN hR hRh hw hη => ?_⟩
  haveI := pb_launch_prob g hg
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have hall : {Y : Config 0 | ExteriorStart Finset.univ N x₀ R Rh w C₁ Y} = Set.univ := by
      ext Y
      simp only [mem_setOf_eq, mem_univ, iff_true]
      refine ⟨fun i _ => i.elim0, fun i _ => i.elim0, fun i _ => i.elim0, ?_, ?_⟩
      · simp only [Finset.univ_eq_empty, Finset.sum_empty]
        have : (0 : ℝ) ≤ N := by simpa using hnN
        positivity
      · simp only [Finset.univ_eq_empty, Finset.sum_empty]
        have : (0 : ℝ) ≤ N := by simpa using hnN
        positivity
    rw [hall, measure_univ]
    simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero]
    exact ⟨MeasurableSet.univ, by norm_num⟩
  · have hc : ((Finset.univ : Finset (Fin n)).card : ℝ) = n := by simp
    have hNpos : 0 < N := lt_of_lt_of_le (by exact_mod_cast hpos) hnN
    obtain ⟨h1, h2⟩ := h n Finset.univ N x₀ R Rh w (by rw [hc]; exact hnN) hNpos hR hRh hw hη
    rw [hc] at h2
    exact ⟨h1, h2⟩

end ChaosF.BarrierProofs
