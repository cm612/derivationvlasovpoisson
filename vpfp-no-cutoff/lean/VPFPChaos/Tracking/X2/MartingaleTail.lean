module

public import VPFPChaos.Tracking.X2.MartingaleMax

/-!
# X2: Gaussian tails and moments from conditional MGF bounds

From the conditional exponential-moment hypothesis `trkX2_CondMGF` with total variance
budget `V = ∑_{i<n} v i`, this file proves the two-sided Gaussian tail bound for the
running maximum of the absolute value of the sequence and converts it into an `L^r`
moment bound via the layer-cake lemma `trkX2_moment_le_of_tail`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal
/-- One-sided tail bound for the running maximum of a sequence with conditional MGF bound. -/
theorem trkX2_max_tail_of_condMGF {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {v : ℕ → ℝ}
    (hM0 : ∀ ω, M 0 ω = 0)
    (hada : StronglyAdapted ℱ M)
    (hIntExp : ∀ (k : ℕ) (lam : ℝ), Integrable (fun ω => Real.exp (lam * M k ω)) P)
    (hIntIncr : ∀ (k : ℕ) (lam : ℝ),
      Integrable (fun ω => Real.exp (lam * (M (k + 1) ω - M k ω))) P)
    (hMGF : trkX2_CondMGF P ℱ M v) (hv : ∀ k, 0 ≤ v k)
    {n : ℕ} {r : ℝ} (hr : 0 < r) (hV : 0 < ∑ i ∈ Finset.range n, v i) :
    P {ω | ∃ k, k ≤ n ∧ r ≤ M k ω} ≤
      ENNReal.ofReal (Real.exp (-(r ^ 2) / (2 * ∑ i ∈ Finset.range n, v i))) := by
  set V : ℝ := ∑ i ∈ Finset.range n, v i with hVdef
  set lam : ℝ := r / V with hlamdef
  have hVpos : 0 < V := hV
  have hlampos : 0 < lam := div_pos hr hVpos
  set Z : ℕ → Ω → ℝ := fun k ω =>
    Real.exp (lam * M k ω - (lam ^ 2 / 2) * ∑ i ∈ Finset.range k, v i) with hZdef
  have hsup : Supermartingale Z ℱ P :=
    trkX2_exp_supermartingale hada hIntExp hIntIncr hMGF lam
  have hZ0 : ∫ ω, Z 0 ω ∂P = 1 := by
    have hfun : Z 0 = fun _ : Ω => (1 : ℝ) := by
      funext ω
      simp [hZdef, hM0]
    rw [hfun]
    simp
  set ε : ℝ := Real.exp (lam * r - (lam ^ 2 / 2) * V) with hεdef
  have hεpos : 0 < ε := Real.exp_pos _
  have hA : MeasurableSet {ω | ∃ k, k ≤ n ∧ r ≤ M k ω} := by
    have heq : {ω | ∃ k, k ≤ n ∧ r ≤ M k ω} =
        ⋃ k : Fin (n + 1), {ω | r ≤ M (k : ℕ) ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨k, hk, h⟩
        exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, h⟩
      · rintro ⟨k, h⟩
        exact ⟨(k : ℕ), Nat.lt_succ_iff.mp k.isLt, h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_le measurable_const (((hada (k : ℕ)).mono (ℱ.le (k : ℕ))).measurable)
  -- the estimate from the supermartingale maximal inequality
  have hmax := trkX2_supermartingale_max_le hsup
    (f := Z) (fun k ω => (Real.exp_pos _).le) hεpos n
  rw [hZ0] at hmax
  -- reduce `{r ≤ M k}` to `{ε ≤ Z k}`
  have hsub : {ω | ∃ k, k ≤ n ∧ r ≤ M k ω} ⊆
      {ω | ε ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => Z k ω} := by
    rintro ω ⟨k, hk, hrk⟩
    have hSk : ∑ i ∈ Finset.range k, v i ≤ V := by
      rw [hVdef]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
        (fun i _ _ => hv i)
    have hZle : ε ≤ Z k ω := by
      rw [hZdef, hεdef]
      apply Real.exp_le_exp.2
      have h1 : lam * r ≤ lam * M k ω := mul_le_mul_of_nonneg_left hrk hlampos.le
      have h2 : (lam ^ 2 / 2) * (∑ i ∈ Finset.range k, v i) ≤ (lam ^ 2 / 2) * V :=
        mul_le_mul_of_nonneg_left hSk (by positivity)
      linarith
    exact le_trans hZle (Finset.le_sup' (fun k => Z k ω)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
  set A2 : Set Ω := {ω | ε ≤ (Finset.range (n + 1)).sup'
    Finset.nonempty_range_add_one fun k => Z k ω} with hA2def
  have hA2fin : P A2 ≠ ∞ := measure_ne_top P A2
  have hreal : ε * P.real A2 ≤ 1 := by
    have hmax' : ENNReal.ofReal ε * P A2 ≤ ENNReal.ofReal (1 : ℝ) := by
      simpa using hmax
    rw [← ofReal_measureReal hA2fin, ← ENNReal.ofReal_mul hεpos.le] at hmax'
    have h1 : ε * P.real A2 ≤ 1 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hmax'
    exact h1
  have hreal2 : P.real A2 ≤ ε⁻¹ := by
    calc P.real A2 = ε⁻¹ * (ε * P.real A2) := by
          field_simp [hεpos.ne']
      _ ≤ ε⁻¹ * 1 := mul_le_mul_of_nonneg_left hreal (inv_nonneg.2 hεpos.le)
      _ = ε⁻¹ := mul_one _
  have hbound : P A2 ≤ ENNReal.ofReal ε⁻¹ := by
    rw [← ofReal_measureReal hA2fin]
    exact ENNReal.ofReal_le_ofReal hreal2
  have hfinal := (measure_mono hsub).trans hbound
  have hεinv : ε⁻¹ = Real.exp (-(lam * r) + (lam ^ 2 / 2) * V) := by
    rw [hεdef, ← Real.exp_neg]
    congr 1
    ring
  have hexp : -(lam * r) + (lam ^ 2 / 2) * V = -(r ^ 2) / (2 * V) := by
    rw [hlamdef]
    field_simp [hVpos.ne']
    ring
  rw [hεinv, hexp] at hfinal
  exact hfinal


/-- The maximal absolute value of a finite sequence. -/
noncomputable def trkX2_maxAbs {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => |M k ω|)

/-- The finite maximal absolute value is nonnegative. -/
lemma trkX2_maxAbs_nonneg {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ trkX2_maxAbs M n ω := by
  unfold trkX2_maxAbs
  exact le_trans (abs_nonneg _) (Finset.le_sup' (fun k => |M k ω|)
    (Finset.mem_range.2 (Nat.zero_lt_succ n)))

/-- Membership in the upper interval of the finite maximal absolute value. -/
lemma trkX2_maxAbs_eq_sup {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {u : ℝ} :
    u ≤ trkX2_maxAbs M n ω ↔ ∃ k, k ≤ n ∧ u ≤ |M k ω| := by
  unfold trkX2_maxAbs
  rw [Finset.le_sup'_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), h⟩

/-- The Gaussian maximal moment constant for a sequence with total bracket `V`. -/
noncomputable def trkX2_gaussMaxMomentBound (r V : ℝ) : ℝ :=
  (r + 1) * 1 ^ r + 2 * (r * 2 ^ r * 1 ^ r + r * (1 / 2) * Real.Gamma (r / 2) *
    ((1 / (2 * V)) / 2) ^ (-(r / 2)))

/-- The Gaussian maximal moment constant is nonnegative. -/
lemma trkX2_gaussMaxMomentBound_nonneg {r V : ℝ} (hr : 1 ≤ r) (hV : 0 < V) :
    0 ≤ trkX2_gaussMaxMomentBound r V := by
  unfold trkX2_gaussMaxMomentBound
  have hγ : 0 ≤ Real.Gamma (r / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hpow : 0 ≤ ((1 / (2 * V)) / 2) ^ (-(r / 2)) :=
    Real.rpow_nonneg (by positivity) _
  have h1r : (1 : ℝ) ^ r = 1 := Real.one_rpow r
  rw [h1r]
  positivity

/-- Conditional MGF bound for the negated sequence. -/
lemma trkX2_CondMGF_neg {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {v : ℕ → ℝ}
    (hMGF : trkX2_CondMGF P ℱ M v) :
    trkX2_CondMGF P ℱ (fun k ω => -M k ω) v := by
  intro k lam
  filter_upwards [hMGF k (-lam)] with ω hω
  have hfun : (fun ω' : Ω => Real.exp (lam * ((-M (k + 1) ω') - (-M k ω')))) =
      fun ω' : Ω => Real.exp ((-lam) * (M (k + 1) ω' - M k ω')) := by
    funext ω'
    rw [show lam * ((-M (k + 1) ω') - (-M k ω')) =
      (-lam) * (M (k + 1) ω' - M k ω') by ring]
  rw [hfun]
  have hsq : v k * (-lam) ^ 2 / 2 = v k * lam ^ 2 / 2 := by ring
  rwa [hsq] at hω

/-- Two-sided Gaussian tail bound for the maximal absolute value. -/
theorem trkX2_abs_tail_of_condMGF {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {v : ℕ → ℝ}
    (hM0 : ∀ ω, M 0 ω = 0)
    (hada : StronglyAdapted ℱ M)
    (hIntExp : ∀ (k : ℕ) (lam : ℝ), Integrable (fun ω => Real.exp (lam * M k ω)) P)
    (hIntIncr : ∀ (k : ℕ) (lam : ℝ),
      Integrable (fun ω => Real.exp (lam * (M (k + 1) ω - M k ω))) P)
    (hMGF : trkX2_CondMGF P ℱ M v) (hv : ∀ k, 0 ≤ v k)
    {n : ℕ} {r : ℝ} (hr : 0 < r) (hV : 0 < ∑ i ∈ Finset.range n, v i) :
    P {ω | r ≤ trkX2_maxAbs M n ω} ≤
      ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (2 * ∑ i ∈ Finset.range n, v i))) := by
  have hpos := trkX2_max_tail_of_condMGF hM0 hada hIntExp hIntIncr hMGF hv hr hV
  have hneg_intexp : ∀ (k : ℕ) (lam : ℝ),
      Integrable (fun ω => Real.exp (lam * (fun k ω => -M k ω) k ω)) P := by
    intro k lam
    have h := hIntExp k (-lam)
    have hfun : (fun ω => Real.exp (lam * -M k ω)) =
        fun ω => Real.exp ((-lam) * M k ω) := by
      funext ω
      rw [show lam * -M k ω = (-lam) * M k ω by ring]
    simpa [hfun] using h
  have hneg_intincr : ∀ (k : ℕ) (lam : ℝ),
      Integrable (fun ω => Real.exp (lam * ((fun k ω => -M k ω) (k + 1) ω -
        (fun k ω => -M k ω) k ω))) P := by
    intro k lam
    have h := hIntIncr k (-lam)
    have hfun : (fun ω => Real.exp (lam * (-M (k + 1) ω - -M k ω))) =
        fun ω => Real.exp (-lam * (M (k + 1) ω - M k ω)) := by
      funext ω
      rw [show lam * (-M (k + 1) ω - -M k ω) =
        (-lam) * (M (k + 1) ω - M k ω) by ring]
    rw [hfun]
    exact h
  have hadaNeg : StronglyAdapted ℱ (fun k ω => -M k ω) := fun k => (hada k).neg
  have hM0neg : ∀ ω, (fun k ω => -M k ω) 0 ω = 0 := by intro ω; simp [hM0]
  have hneg := trkX2_max_tail_of_condMGF (M := fun k ω => -M k ω) hM0neg hadaNeg
    hneg_intexp hneg_intincr (trkX2_CondMGF_neg hMGF) hv hr hV
  have hsub : {ω | r ≤ trkX2_maxAbs M n ω} ⊆
      {ω | ∃ k, k ≤ n ∧ r ≤ M k ω} ∪ {ω | ∃ k, k ≤ n ∧ r ≤ -M k ω} := by
    intro ω hω
    have hle : r ≤ trkX2_maxAbs M n ω := hω
    rw [trkX2_maxAbs_eq_sup] at hle
    obtain ⟨k, hk, hkabs⟩ := hle
    rcases le_total 0 (M k ω) with hMk | hMk
    · left
      refine ⟨k, hk, ?_⟩
      rwa [abs_of_nonneg hMk] at hkabs
    · right
      refine ⟨k, hk, ?_⟩
      have : |M k ω| = -M k ω := abs_of_nonpos hMk
      rwa [this] at hkabs
  calc P {ω | r ≤ trkX2_maxAbs M n ω}
      ≤ P ({ω | ∃ k, k ≤ n ∧ r ≤ M k ω} ∪ {ω | ∃ k, k ≤ n ∧ r ≤ -M k ω}) :=
        measure_mono hsub
    _ ≤ P {ω | ∃ k, k ≤ n ∧ r ≤ M k ω} + P {ω | ∃ k, k ≤ n ∧ r ≤ -M k ω} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(r ^ 2) / (2 * ∑ i ∈ Finset.range n, v i))) +
        ENNReal.ofReal (Real.exp (-(r ^ 2) / (2 * ∑ i ∈ Finset.range n, v i))) :=
        add_le_add hpos hneg
    _ = ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (2 * ∑ i ∈ Finset.range n, v i))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

/-- `L^r` moment bound for the maximal absolute value from the conditional MGF bound. -/
theorem trkX2_maxAbs_moment_of_condMGF {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {v : ℕ → ℝ}
    (hM0 : ∀ ω, M 0 ω = 0)
    (hada : StronglyAdapted ℱ M)
    (hIntExp : ∀ (k : ℕ) (lam : ℝ), Integrable (fun ω => Real.exp (lam * M k ω)) P)
    (hIntIncr : ∀ (k : ℕ) (lam : ℝ),
      Integrable (fun ω => Real.exp (lam * (M (k + 1) ω - M k ω))) P)
    (hMGF : trkX2_CondMGF P ℱ M v) (hv : ∀ k, 0 ≤ v k)
    {n : ℕ} {r : ℝ} (hr : 1 ≤ r) (hV : 0 < ∑ i ∈ Finset.range n, v i) :
    ∫⁻ ω, ENNReal.ofReal ((trkX2_maxAbs M n ω) ^ r) ∂P ≤
      ENNReal.ofReal (trkX2_gaussMaxMomentBound r (∑ i ∈ Finset.range n, v i)) := by
  have hXm : AEMeasurable (trkX2_maxAbs M n) P := by
    have hmeas : ∀ k, Measurable (fun ω => |M k ω|) := fun k =>
      continuous_abs.measurable.comp ((hada k).mono (ℱ.le k)).measurable
    have hsup : Measurable (fun ω : Ω => (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one (fun k => |M k ω|)) :=
      Finset.measurable_range_sup'' (f := fun k ω => |M k ω|) (n := n)
        (fun k _ => hmeas k)
    unfold trkX2_maxAbs
    exact hsup.aemeasurable
  have hXnn : ∀ ω, 0 ≤ trkX2_maxAbs M n ω := trkX2_maxAbs_nonneg M n
  have hr0 : 0 < r := by linarith
  have hV := hV
  have hVpos : 0 < ∑ i ∈ Finset.range n, v i := hV
  refine trkX2_moment_le_of_tail hXm hXnn hr (a := 1 / (2 * ∑ i ∈ Finset.range n, v i))
    (u0 := 1) (M := 2) (by positivity) le_rfl (by norm_num) ?_
  intro u hu
  have hu0 : 0 < u := by linarith
  have htail := trkX2_abs_tail_of_condMGF hM0 hada hIntExp hIntIncr hMGF hv hu0 hV
  refine htail.trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.2
  have ha : 0 < 1 / (2 * ∑ i ∈ Finset.range n, v i) := by positivity
  have hsq : 1 ≤ u ^ 2 := by nlinarith
  have : (1 / (2 * ∑ i ∈ Finset.range n, v i)) * (u ^ 2 - 1) ≤
      (1 / (2 * ∑ i ∈ Finset.range n, v i)) * u ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ ha.le
    linarith
  calc -(u ^ 2) / (2 * ∑ i ∈ Finset.range n, v i)
      = -((1 / (2 * ∑ i ∈ Finset.range n, v i)) * u ^ 2) := by field_simp
    _ ≤ -((1 / (2 * ∑ i ∈ Finset.range n, v i)) * (u ^ 2 - 1)) := by linarith
    _ = -((1 / (2 * ∑ i ∈ Finset.range n, v i)) * (u ^ 2 - 1 ^ 2)) := by ring_nf

end VPFPChaos.Tracking.X2
