module

public import VPFPChaos.Tracking.X2.AnalyticBase
public import VPFPChaos.Tracking.X2.MartingaleAdapted

/-!
# X2: continuous-supremum tails and moments from marginal MGF bounds

This file derives a.e. measurability of the dyadic and continuous suprema of a
path functional from a.e. measurability of its time slices, and transfers the
chaining tail estimate to a moment bound for `trkX2_supOn`.  Only marginal MGF
bounds and a.e. continuity are used; no adaptedness hypothesis is required.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Set Classical Filter Topology
open scoped NNReal ENNReal

/-- `trkX2_maxAbs` satisfies a one-step recursion. -/
lemma trkX2_maxAbs_succ {Ω : Type*} (Mseq : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    trkX2_maxAbs Mseq (n + 1) ω =
      max (trkX2_maxAbs Mseq n ω) |Mseq (n + 1) ω| := by
  unfold trkX2_maxAbs
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k hk => ?_
    have hk' : k < n + 1 + 1 := Finset.mem_range.mp hk
    by_cases hkn : k ≤ n
    · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
      exact (Finset.le_sup' (fun k => |Mseq k ω|) hmem).trans (le_max_left _ _)
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      exact le_max_right _ _
  · refine max_le ?_ ?_
    · refine Finset.sup'_le _ _ fun k hk => ?_
      have hmem : k ∈ Finset.range (n + 1 + 1) := by
        rw [Finset.mem_range] at hk ⊢
        omega
      exact Finset.le_sup' (fun k => |Mseq k ω|) hmem
    · refine Finset.le_sup' (fun k => |Mseq k ω|) ?_
      rw [Finset.mem_range]
      omega

/-- Finite maximal value of an a.e. measurable sequence is a.e. measurable. -/
lemma trkX2_maxAbs_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Mseq : ℕ → Ω → ℝ} (h : ∀ k : ℕ, AEMeasurable (Mseq k) P) (n : ℕ) :
    AEMeasurable (trkX2_maxAbs Mseq n) P := by
  induction n with
  | zero =>
      have hfun : trkX2_maxAbs Mseq 0 = fun ω => |Mseq 0 ω| := by
        funext ω
        have hrec := trkX2_maxAbs_succ Mseq 0 ω
        -- direct evaluation on `range 1`
        unfold trkX2_maxAbs
        simp
      rw [hfun]
      exact continuous_abs.measurable.comp_aemeasurable (h 0)
  | succ n ih =>
      have hfun : trkX2_maxAbs Mseq (n + 1) =
          fun ω => max (trkX2_maxAbs Mseq n ω) |Mseq (n + 1) ω| := by
        funext ω; exact trkX2_maxAbs_succ Mseq n ω
      rw [hfun]
      exact ih.max (continuous_abs.measurable.comp_aemeasurable (h (n + 1)))

/-- A.e. measurability of the dyadic supremum from a.e. measurability of time slices. -/
lemma trkX2_dyadicSup_aemeasurable {N : ℕ} {Tnn : ℝ≥0}
    {P : Measure (Config N × Noise N)} {M : ℝ → (Config N × Noise N) → ℝ}
    (hmeas : ∀ t : ℝ, 0 ≤ t → t ≤ (Tnn : ℝ) → AEStronglyMeasurable (M t) P) :
    AEMeasurable (trkX2_dyadicSup N Tnn M) P := by
  unfold trkX2_dyadicSup
  refine AEMeasurable.iSup fun m => ?_
  have hslice : ∀ k : ℕ, AEMeasurable
      (fun ω : Config N × Noise N => trkX2_meshSeq M Tnn (2 ^ m) k ω) P := by
    intro k
    have hk : trkX2_meshTime Tnn (2 ^ m) k ≤ Tnn := trkX2_meshTime_le Tnn (2 ^ m) k
    have h := hmeas ((trkX2_meshTime Tnn (2 ^ m) k : ℝ≥0) : ℝ)
      (NNReal.coe_nonneg _) (by exact_mod_cast hk)
    exact h.aemeasurable
  have hmax : AEMeasurable
      (trkX2_maxAbs (trkX2_meshSeq M Tnn (2 ^ m)) (2 ^ m)) P :=
    trkX2_maxAbs_aemeasurable hslice (2 ^ m)
  exact ENNReal.measurable_ofReal.comp_aemeasurable hmax

/-- A.e. measurability of the chaining dyadic supremum. -/
lemma trkX2_dyadicMax_aemeasurable {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {P : Measure (Config N × Noise N)} {M : ℝ → (Config N × Noise N) → ℝ}
    (hmeas : ∀ t : ℝ, 0 ≤ t → t ≤ T → AEStronglyMeasurable (M t) P) :
    AEMeasurable (trkX2_dyadicMax M T) P := by
  rw [trkX2_dyadicMax_eq_dyadicSup M hT]
  refine trkX2_dyadicSup_aemeasurable (Tnn := Real.toNNReal T) fun t ht0 htT => ?_
  have hTcoe : ((Real.toNNReal T : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hT
  exact hmeas t ht0 (by rwa [hTcoe] at htT)

/-- Marginal MGF bounds imply a.e. strong measurability of every time slice. -/
lemma trkX2_aestronglyMeasurable_of_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℝ → Ω → ℝ} {T V : ℝ}
    (hM0 : ∀ ω, M 0 ω = 0)
    (hmgf : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ lam : ℝ,
      Integrable (fun ω => Real.exp (lam * (M t ω - M s ω))) P ∧
      ∫ ω, Real.exp (lam * (M t ω - M s ω)) ∂P ≤ Real.exp (V * lam ^ 2 * (t - s)))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    AEStronglyMeasurable (fun ω => M t ω) P := by
  by_cases ht : t = 0
  · subst ht
    have hfun : (fun ω => M 0 ω) = fun _ : Ω => (0 : ℝ) := by
      funext ω; exact hM0 ω
    rw [hfun]
    exact aestronglyMeasurable_const
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have h := (hmgf 0 t le_rfl ht0 htT 1).1
    have hExp : Integrable (fun ω => Real.exp (M t ω)) P := by
      refine h.congr ?_
      filter_upwards with ω
      rw [show (1 : ℝ) * (M t ω - M 0 ω) = M t ω by rw [hM0 ω]; ring]
    have hlog : AEMeasurable (fun ω => Real.log (Real.exp (M t ω))) P :=
      Real.measurable_log.comp_aemeasurable hExp.aemeasurable
    have hEq : (fun ω => Real.log (Real.exp (M t ω))) = fun ω => M t ω := by
      funext ω
      exact Real.log_exp (M t ω)
    rw [hEq] at hlog
    exact hlog.aestronglyMeasurable

/-- Tail bound for `trkX2_supOn` from a marginal MGF bound with variance rate `V`. -/
theorem trkX2_supOn_tail_of_mgf {N : ℕ} {P : Measure (Config N × Noise N)}
    [IsProbabilityMeasure P] {M : ℝ → (Config N × Noise N) → ℝ} {T V : ℝ}
    (hT : 0 < T) (hV : 0 < V)
    (hM0 : ∀ ω, M 0 ω = 0)
    (hmgf : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ lam : ℝ,
      Integrable (fun ω => Real.exp (lam * (M t ω - M s ω))) P ∧
      ∫ ω, Real.exp (lam * (M t ω - M s ω)) ∂P ≤ Real.exp (V * lam ^ 2 * (t - s)))
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t => M t ω) (Icc (0 : ℝ) T))
    {u : ℝ} (hu : 0 < u) :
    P {ω | ENNReal.ofReal u ≤ trkX2_supOn M T ω} ≤
      ENNReal.ofReal
        (16 * Real.exp (-(trkX2_chainA V T * (u ^ 2 - (trkX2_chainU0 V T) ^ 2)))) := by
  have hmeas : ∀ t : ℝ, 0 ≤ t → t ≤ T → AEStronglyMeasurable (fun ω => M t ω) P :=
    fun t ht0 htT => trkX2_aestronglyMeasurable_of_mgf hM0 hmgf ht0 htT
  have hsub_ae : {ω | ENNReal.ofReal u ≤ trkX2_supOn M T ω} ≤ᵐ[P]
      {ω | ENNReal.ofReal u ≤ trkX2_dyadicMax M T ω} := by
    filter_upwards [hcont] with ω hω hmem
    have hle : trkX2_supOn M T ω ≤ trkX2_dyadicMax M T ω := by
      rw [trkX2_dyadicMax_eq_dyadicSup M hT.le]
      exact trkX2_supOn_le_dyadicSup M (Real.toNNReal T)
        (Real.coe_toNNReal T (le_of_lt hT)) hT.le ω hω
    exact hmem.trans hle
  exact (measure_mono_ae hsub_ae).trans
    (trkX2_chain_tail_le hT hV hM0 hmgf hmeas hu)

/-- A.e. measurability of the continuous supremum from a marginal MGF bound. -/
lemma trkX2_supOn_aemeasurable_of_mgf {N : ℕ} {P : Measure (Config N × Noise N)}
    [IsProbabilityMeasure P] {M : ℝ → (Config N × Noise N) → ℝ} {T V : ℝ}
    (hT : 0 < T)
    (hM0 : ∀ ω, M 0 ω = 0)
    (hmgf : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ lam : ℝ,
      Integrable (fun ω => Real.exp (lam * (M t ω - M s ω))) P ∧
      ∫ ω, Real.exp (lam * (M t ω - M s ω)) ∂P ≤ Real.exp (V * lam ^ 2 * (t - s)))
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t => M t ω) (Icc (0 : ℝ) T)) :
    AEMeasurable (trkX2_supOn M T) P := by
  have hmeas : ∀ t : ℝ, 0 ≤ t → t ≤ T → AEStronglyMeasurable (fun ω => M t ω) P :=
    fun t ht0 htT => trkX2_aestronglyMeasurable_of_mgf hM0 hmgf ht0 htT
  have hdyMeas : AEMeasurable (trkX2_dyadicSup N (Real.toNNReal T) M) P :=
    trkX2_dyadicSup_aemeasurable (Tnn := Real.toNNReal T) fun t ht0 htT => by
      have hTcoe : ((Real.toNNReal T : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T (le_of_lt hT)
      exact hmeas t ht0 (by rwa [hTcoe] at htT)
  have hsup_eq : trkX2_supOn M T =ᵐ[P] trkX2_dyadicSup N (Real.toNNReal T) M := by
    filter_upwards [hcont] with ω hω
    exact le_antisymm
      (trkX2_supOn_le_dyadicSup M (Real.toNNReal T) (Real.coe_toNNReal T (le_of_lt hT)) hT.le ω hω)
      (trkX2_dyadicSup_le_supOn M (Real.toNNReal T) (Real.coe_toNNReal T (le_of_lt hT)) ω)
  exact hdyMeas.congr hsup_eq.symm

/-- The explicit moment bound obtained from the chaining tail with variance rate `V`. -/
noncomputable def trkX2_chainMomentBound (r V T : ℝ) : ℝ :=
  (r + 1) * (trkX2_chainU0 V T) ^ r +
    16 * (r * 2 ^ r * (trkX2_chainU0 V T) ^ r +
      r * (1 / 2) * Real.Gamma (r / 2) *
        (trkX2_chainA V T / 2) ^ (-(r / 2)))

/-- The chaining moment bound is nonnegative for `r ≥ 1`, `V > 0`, `T > 0`. -/
lemma trkX2_chainMomentBound_nonneg {r V T : ℝ} (hr : 1 ≤ r) (hV : 0 < V) (hT : 0 < T) :
    0 ≤ trkX2_chainMomentBound r V T := by
  unfold trkX2_chainMomentBound
  have hU : 1 ≤ trkX2_chainU0 V T := by
    unfold trkX2_chainU0; exact le_max_left _ _
  have hUr : 0 ≤ (trkX2_chainU0 V T) ^ r := Real.rpow_nonneg (by linarith) _
  have hA : 0 < trkX2_chainA V T := trkX2_chainA_pos hV hT
  have hgamma : 0 ≤ Real.Gamma (r / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hpow : 0 ≤ (trkX2_chainA V T / 2) ^ (-(r / 2)) :=
    Real.rpow_nonneg (by positivity) _
  have h2r : 0 ≤ (2 : ℝ) ^ r := Real.rpow_nonneg (by norm_num) _
  positivity

/-- Moment bound for `trkX2_supOn` from a marginal MGF bound with variance rate `V`. -/
theorem trkX2_supOn_moment_of_mgf {N : ℕ} {P : Measure (Config N × Noise N)}
    [IsProbabilityMeasure P] {M : ℝ → (Config N × Noise N) → ℝ} {T V : ℝ}
    (hT : 0 < T) (hV : 0 < V)
    (hM0 : ∀ ω, M 0 ω = 0)
    (hmgf : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ lam : ℝ,
      Integrable (fun ω => Real.exp (lam * (M t ω - M s ω))) P ∧
      ∫ ω, Real.exp (lam * (M t ω - M s ω)) ∂P ≤ Real.exp (V * lam ^ 2 * (t - s)))
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t => M t ω) (Icc (0 : ℝ) T))
    {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ ω, (trkX2_supOn M T ω) ^ r ∂P ≤
      ENNReal.ofReal (trkX2_chainMomentBound r V T) := by
  set U : ℝ := trkX2_chainU0 V T with hU
  set A : ℝ := trkX2_chainA V T with hA
  have hApos : 0 < A := by rw [hA]; exact trkX2_chainA_pos hV hT
  have hU1 : 1 ≤ U := by rw [hU]; unfold trkX2_chainU0; exact le_max_left _ _
  have hmeas : ∀ t : ℝ, 0 ≤ t → t ≤ T → AEStronglyMeasurable (fun ω => M t ω) P :=
    fun t ht0 htT => trkX2_aestronglyMeasurable_of_mgf hM0 hmgf ht0 htT
  have hdyMeas : AEMeasurable (trkX2_dyadicSup N (Real.toNNReal T) M) P :=
    trkX2_dyadicSup_aemeasurable (Tnn := Real.toNNReal T) fun t ht0 htT => by
      have hTcoe : ((Real.toNNReal T : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T (le_of_lt hT)
      exact hmeas t ht0 (by rwa [hTcoe] at htT)
  have hsup_eq : trkX2_supOn M T =ᵐ[P] trkX2_dyadicSup N (Real.toNNReal T) M := by
    filter_upwards [hcont] with ω hω
    exact le_antisymm
      (trkX2_supOn_le_dyadicSup M (Real.toNNReal T) (Real.coe_toNNReal T (le_of_lt hT)) hT.le ω hω)
      (trkX2_dyadicSup_le_supOn M (Real.toNNReal T) (Real.coe_toNNReal T (le_of_lt hT)) ω)
  have hsupMeas : AEMeasurable (trkX2_supOn M T) P :=
    hdyMeas.congr hsup_eq.symm
  set X : Config N × Noise N → ℝ := fun ω => (trkX2_supOn M T ω).toReal with hXdef
  have hfin : ∀ᵐ ω ∂P, trkX2_supOn M T ω ≠ ⊤ := by
    filter_upwards [hcont] with ω hω
    exact trkX2_supOn_ne_top_of_continuous M ω hT hω
  have hXmeas : AEMeasurable X P :=
    (ENNReal.measurable_toReal.comp_aemeasurable hsupMeas).congr (Filter.Eventually.of_forall fun _ => rfl)
  have hXnn : ∀ ω, 0 ≤ X ω := fun ω => ENNReal.toReal_nonneg
  have htail : ∀ u : ℝ, U ≤ u →
      P {ω | u ≤ X ω} ≤
        ENNReal.ofReal (16 * Real.exp (-(A * (u ^ 2 - U ^ 2)))) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (by linarith) hu
    have hcongr : {ω | u ≤ X ω} =ᵐ[P] {ω | ENNReal.ofReal u ≤ trkX2_supOn M T ω} := by
      filter_upwards [hfin] with ω hω
      have hof : ENNReal.ofReal (X ω) = trkX2_supOn M T ω := by
        simpa [hXdef] using ENNReal.ofReal_toReal hω
      constructor
      · intro huX
        rw [← hof]
        exact ENNReal.ofReal_le_ofReal huX
      · intro huS
        rw [← hof] at huS
        exact (ENNReal.ofReal_le_ofReal_iff (by simp [hXnn ω])).mp huS
    rw [measure_congr hcongr]
    exact trkX2_supOn_tail_of_mgf hT hV hM0 hmgf hcont hu0
  have hXmom := trkX2_moment_le_of_tail hXmeas hXnn hr
    (a := A) (u0 := U) (M := 16) hApos hU1 (by norm_num) htail
  have hlin_eq : (∫⁻ ω, (trkX2_supOn M T ω) ^ r ∂P) =
      ∫⁻ ω, ENNReal.ofReal (X ω ^ r) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfin] with ω hω
    have hof : ENNReal.ofReal (X ω) = trkX2_supOn M T ω := by
      simpa [hXdef] using ENNReal.ofReal_toReal hω
    rw [← hof]
    exact ENNReal.ofReal_rpow_of_nonneg (hXnn ω) (by linarith)
  rw [hlin_eq]
  simpa [trkX2_chainMomentBound, U, A] using hXmom

end VPFPChaos.Tracking.X2
