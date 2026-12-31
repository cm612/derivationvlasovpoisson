module

public import VPFPChaos.Tracking.X2.MartingaleApp
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# X2: maximal `sqrt(H_J)` martingale over the initial components

The fifth summand of `trkX2_D` is the supremum over all components `J_i` of particle `i`
of the `sqrt(H_{J_i})` martingale.  This file reduces its moment bound to the per-component
`trkX2_MartMeshHyp` hypotheses and the matching a.e. continuity hypotheses, using a finite
union bound over `i : Fin N` and a tail-to-moment estimate with threshold `u0 ~ log(e+N)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Set Classical Filter Topology
open scoped NNReal ENNReal

/-- The pathwise martingale of `sqrt(H_J)` with `J` the initial component of particle `i`. -/
noncomputable def trkX2_martHJRandFunc (ν R : ℝ) {N : ℕ}
    (Z : Config N × Noise N → ℝ → Config N) (i : Fin N) :
    ℝ → (Config N × Noise N) → ℝ :=
  fun t ω => trkX2_mart ν
    (fun z : Config N => Real.sqrt (trkX2_H N (trkX2_component R (trkX2_initX ω) i) z))
    (Z ω) t

/-- The supremum over `i : Fin N` of the continuous sup of the component martingales. -/
noncomputable def trkX2_martHJMaxSup (ν R T : ℝ) {N : ℕ}
    (Z : Config N × Noise N → ℝ → Config N) (ω : Config N × Noise N) : ℝ≥0∞ :=
  ⨆ i : Fin N, trkX2_supOn (trkX2_martHJRandFunc ν R Z i) T ω

/-- `trkX2_L N = log(e+N)` is at least one. -/
lemma trkX2_L_ge_one' (N : ℕ) : 1 ≤ trkX2_L N := by
  unfold trkX2_L
  have h1 : Real.exp 1 ≤ Real.exp 1 + (N : ℝ) := by
    have : (0 : ℝ) ≤ N := by positivity
    linarith
  have h2 := Real.log_le_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

/-- For a finite nonempty index type, an inequality against a supremum is witnessed by one index. -/
lemma trkX2_exists_le_of_le_iSup_fin {N : ℕ} (hN : 0 < N) {f : Fin N → ℝ≥0∞} {a : ℝ≥0∞}
    (ha : a ≤ ⨆ i, f i) : ∃ i, a ≤ f i := by
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hnonempty : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  have hsup : (⨆ i, f i) = (Finset.univ : Finset (Fin N)).sup' hnonempty f := by
    refine le_antisymm ?_ ?_
    · exact iSup_le fun i => Finset.le_sup' f (Finset.mem_univ i)
    · exact Finset.sup'_le hnonempty f fun i _ => le_iSup (fun i => f i) i
  rw [hsup] at ha
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hnonempty f
  exact ⟨i, by rwa [hi] at ha⟩

/-- A finite supremum of finite extended nonnegative reals is finite. -/
lemma trkX2_iSup_fin_ne_top {N : ℕ} (hN : 0 < N) {f : Fin N → ℝ≥0∞}
    (hf : ∀ i, f i ≠ ⊤) : (⨆ i, f i) ≠ ⊤ := by
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hnonempty : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  have hsup : (⨆ i, f i) = (Finset.univ : Finset (Fin N)).sup' hnonempty f := by
    refine le_antisymm ?_ ?_
    · exact iSup_le fun i => Finset.le_sup' f (Finset.mem_univ i)
    · exact Finset.sup'_le hnonempty f fun i _ => le_iSup (fun i => f i) i
  rw [hsup]
  have hlt : (Finset.univ : Finset (Fin N)).sup' hnonempty f < ⊤ := by
    rw [Finset.sup'_lt_iff]
    intro i _
    exact lt_top_iff_ne_top.mpr (hf i)
  exact ne_of_lt hlt

/-- The threshold `u0 = (1 + 2 V) log(e + N)` used for the maximal component martingale. -/
noncomputable def trkX2_logMaxU0 (V : ℝ) (N : ℕ) : ℝ :=
  (1 + 2 * V) * trkX2_L N

/-- The log threshold is at least one. -/
lemma trkX2_one_le_logMaxU0 {V : ℝ} (hV : 0 < V) (N : ℕ) :
    1 ≤ trkX2_logMaxU0 V N := by
  unfold trkX2_logMaxU0
  have hL := trkX2_L_ge_one' N
  have hcoef : 1 ≤ 1 + 2 * V := by linarith
  nlinarith

/-- The moment bound resulting from the finite union bound with threshold `trkX2_logMaxU0`. -/
noncomputable def trkX2_logMaxMomentBound (r V : ℝ) (N : ℕ) : ℝ :=
  (r + 1) * (trkX2_logMaxU0 V N) ^ r +
    2 * (r * 2 ^ r * (trkX2_logMaxU0 V N) ^ r +
      r * (1 / 2) * Real.Gamma (r / 2) * ((1 / (2 * V)) / 2) ^ (-(r / 2)))

/-- Moment bound for the maximal component `sqrt(H_J)` martingale, with generic bracket rate `C`. -/
theorem trkX2_martHJMax_lintegral {N : ℕ} {Tnn : ℝ≥0}
    {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {ν R C : ℝ} {T : ℝ} {Z : Config N × Noise N → ℝ → Config N}
    (hN : 0 < N) (hC : 0 ≤ C) (hCpos : 0 < C) (hTnn : (Tnn : ℝ) = T) (hTpos : 0 < T)
    (h : ∀ i : Fin N, trkX2_MartMeshHyp N Tnn P (trkX2_martHJRandFunc ν R Z i) C)
    (hcont : ∀ᵐ ω ∂P, ∀ i : Fin N,
      ContinuousOn (fun t => trkX2_martHJRandFunc ν R Z i t ω) (Icc 0 T))
    {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ ω, (trkX2_martHJMaxSup ν R T Z ω) ^ r ∂P ≤
      ENNReal.ofReal (trkX2_logMaxMomentBound r (C * T) N) := by
  have hVpos : 0 < C * T := mul_pos hCpos hTpos
  have hcont_i : ∀ i : Fin N, ∀ᵐ ω ∂P,
      ContinuousOn (fun t => trkX2_martHJRandFunc ν R Z i t ω) (Icc 0 T) := by
    intro i
    filter_upwards [hcont] with ω hω
    exact hω i
  -- finite union tail bound for the supremum over components
  have htailUnion : ∀ u : ℝ, 1 ≤ u →
      P {ω | ENNReal.ofReal u ≤ trkX2_martHJMaxSup ν R T Z ω} ≤
        ENNReal.ofReal ((N : ℝ) * (2 * Real.exp (-(u ^ 2) / (2 * C * T)))) := by
    intro u hu
    have hset : {ω | ENNReal.ofReal u ≤ trkX2_martHJMaxSup ν R T Z ω} =
        ⋃ i : Fin N, {ω | ENNReal.ofReal u ≤
          trkX2_supOn (trkX2_martHJRandFunc ν R Z i) T ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, trkX2_martHJMaxSup]
      constructor
      · intro hmem
        exact trkX2_exists_le_of_le_iSup_fin hN hmem
      · rintro ⟨i, hi⟩
        exact hi.trans (le_iSup (fun i : Fin N =>
          trkX2_supOn (trkX2_martHJRandFunc ν R Z i) T ω) i)
    rw [hset]
    refine (measure_iUnion_fintype_le P _).trans ?_
    have hsum : (∑ i : Fin N, P {ω | ENNReal.ofReal u ≤
        trkX2_supOn (trkX2_martHJRandFunc ν R Z i) T ω}) ≤
        ∑ _i : Fin N, ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / (2 * C * T))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact trkX2_supOn_tail (h i) hC hTnn hTpos hCpos hu (hcont_i i)
    refine hsum.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  -- finiteness of the maximal supremum on the continuity event
  have hfinMax : ∀ᵐ ω ∂P, trkX2_martHJMaxSup ν R T Z ω ≠ ⊤ := by
    filter_upwards [hcont] with ω hω
    refine trkX2_iSup_fin_ne_top hN (f := fun i : Fin N =>
      trkX2_supOn (trkX2_martHJRandFunc ν R Z i) T ω) ?_
    intro i
    exact trkX2_supOn_ne_top_of_continuous _ ω hTpos (hω i)
  -- pass to the real-valued supremum `Xmax`
  set Xmax : Config N × Noise N → ℝ := fun ω => (trkX2_martHJMaxSup ν R T Z ω).toReal
    with hXmaxdef
  have hXmeas : AEMeasurable Xmax P := by
    -- a.e. equality with the supremum of the measurable dyadic suprema
    have hdyMeas : ∀ i : Fin N, Measurable (trkX2_dyadicSup N Tnn
        (trkX2_martHJRandFunc ν R Z i)) := fun i =>
      trkX2_dyadicSup_measurable_of_hyp (h i)
    have hsup_eq : ∀ᵐ ω ∂P, trkX2_martHJMaxSup ν R T Z ω =
        ⨆ i : Fin N, trkX2_dyadicSup N Tnn (trkX2_martHJRandFunc ν R Z i) ω := by
      filter_upwards [hcont] with ω hω
      unfold trkX2_martHJMaxSup
      refine iSup_congr fun i => ?_
      exact le_antisymm (trkX2_supOn_le_dyadicSup _ Tnn hTnn hTpos.le ω (hω i))
        (trkX2_dyadicSup_le_supOn _ Tnn hTnn ω)
    have hmeasSup : Measurable (fun ω : Config N × Noise N =>
        (⨆ i : Fin N, trkX2_dyadicSup N Tnn (trkX2_martHJRandFunc ν R Z i) ω).toReal) := by
      have h1 : Measurable (fun ω : Config N × Noise N =>
          ⨆ i : Fin N, trkX2_dyadicSup N Tnn (trkX2_martHJRandFunc ν R Z i) ω) :=
        Measurable.iSup hdyMeas
      exact ENNReal.measurable_toReal.comp h1
    have hX_ae : Xmax =ᵐ[P] fun ω => (⨆ i : Fin N,
        trkX2_dyadicSup N Tnn (trkX2_martHJRandFunc ν R Z i) ω).toReal := by
      filter_upwards [hsup_eq] with ω hω
      simp [hXmaxdef, hω]
    exact hmeasSup.aemeasurable.congr hX_ae.symm
  have hXnn : ∀ ω, 0 ≤ Xmax ω := fun ω => ENNReal.toReal_nonneg
  -- tail bound for `Xmax`
  have htailX : ∀ u : ℝ, trkX2_logMaxU0 (C * T) N ≤ u →
      P {ω | u ≤ Xmax ω} ≤
        ENNReal.ofReal (2 * Real.exp (-((1 / (2 * C * T)) * (u ^ 2 -
          (trkX2_logMaxU0 (C * T) N) ^ 2)))) := by
    intro u hu
    have hcongr : {ω | u ≤ Xmax ω} =ᵐ[P]
        {ω | ENNReal.ofReal u ≤ trkX2_martHJMaxSup ν R T Z ω} := by
      filter_upwards [hfinMax] with ω hω
      have hof : ENNReal.ofReal (Xmax ω) = trkX2_martHJMaxSup ν R T Z ω := by
        simpa [hXmaxdef] using ENNReal.ofReal_toReal hω
      constructor
      · intro huX
        rw [← hof]
        exact ENNReal.ofReal_le_ofReal huX
      · intro huS
        rw [← hof] at huS
        exact (ENNReal.ofReal_le_ofReal_iff (by simp [hXnn ω])).mp huS
    have hu1 : 1 ≤ u := le_trans (trkX2_one_le_logMaxU0 hVpos N) hu
    have hU := htailUnion u hu1
    have hEq : {ω | u ≤ Xmax ω} =ᵐ[P]
        {ω | ENNReal.ofReal u ≤ trkX2_martHJMaxSup ν R T Z ω} := hcongr
    rw [measure_congr hEq]
    refine hU.trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hL := trkX2_L_ge_one' N
    have hlogN : (N : ℝ) ≤ Real.exp (trkX2_L N) := by
      unfold trkX2_L
      rw [Real.exp_log (by positivity : (0 : ℝ) < Real.exp 1 + N)]
      linarith [Real.exp_pos 1]
    have hu0sq : trkX2_L N ≤ (1 / (2 * C * T)) * (trkX2_logMaxU0 (C * T) N) ^ 2 := by
      set V : ℝ := C * T with hVdef
      have hV : 0 < V := hVpos
      have hL0 : 0 ≤ trkX2_L N := by linarith
      have h2V : (0 : ℝ) < 2 * V := by positivity
      have hcoef : 1 ≤ (1 + 2 * V) ^ 2 / (2 * V) := by
        rw [one_le_div h2V]
        nlinarith [sq_nonneg V]
      have hLs : trkX2_L N ≤ trkX2_L N ^ 2 := by nlinarith
      calc trkX2_L N ≤ trkX2_L N ^ 2 := hLs
        _ ≤ ((1 + 2 * V) ^ 2 / (2 * V)) * trkX2_L N ^ 2 := by
            have hLsq : 0 ≤ trkX2_L N ^ 2 := sq_nonneg _
            nlinarith
        _ = (1 / (2 * V)) * ((1 + 2 * V) * trkX2_L N) ^ 2 := by ring
        _ = (1 / (2 * C * T)) * (trkX2_logMaxU0 (C * T) N) ^ 2 := by
            rw [hVdef]
            unfold trkX2_logMaxU0
            ring
    have hexp_le : (N : ℝ) * Real.exp (-(u ^ 2) / (2 * C * T)) ≤
        Real.exp (-((1 / (2 * C * T)) * (u ^ 2 -
          (trkX2_logMaxU0 (C * T) N) ^ 2))) := by
      have ha : 0 < 1 / (2 * C * T) := by positivity
      have h1 : (N : ℝ) ≤ Real.exp ((1 / (2 * C * T)) *
          (trkX2_logMaxU0 (C * T) N) ^ 2) :=
        le_trans hlogN (Real.exp_le_exp.mpr hu0sq)
      have h2 : Real.exp (-(u ^ 2) / (2 * C * T)) =
          Real.exp (-((1 / (2 * C * T)) * u ^ 2)) := by
        congr 1
        field_simp
      rw [h2]
      calc (N : ℝ) * Real.exp (-((1 / (2 * C * T)) * u ^ 2))
          ≤ Real.exp ((1 / (2 * C * T)) * (trkX2_logMaxU0 (C * T) N) ^ 2) *
              Real.exp (-((1 / (2 * C * T)) * u ^ 2)) := by
            exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-((1 / (2 * C * T)) * (u ^ 2 -
              (trkX2_logMaxU0 (C * T) N) ^ 2))) := by
            rw [← Real.exp_add]
            congr 1
            ring
    calc (N : ℝ) * (2 * Real.exp (-(u ^ 2) / (2 * C * T)))
        = 2 * ((N : ℝ) * Real.exp (-(u ^ 2) / (2 * C * T))) := by ring
      _ ≤ 2 * Real.exp (-((1 / (2 * C * T)) * (u ^ 2 -
            (trkX2_logMaxU0 (C * T) N) ^ 2))) := by
          exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  -- layer-cake moment bound
  have hXmom := trkX2_moment_le_of_tail hXmeas hXnn hr
    (a := 1 / (2 * C * T)) (u0 := trkX2_logMaxU0 (C * T) N) (M := 2)
    (by positivity) (trkX2_one_le_logMaxU0 hVpos N) (by norm_num) htailX
  -- transfer from `Xmax` back to the extended-real supremum
  have hlin_eq : (∫⁻ ω, (trkX2_martHJMaxSup ν R T Z ω) ^ r ∂P) =
      ∫⁻ ω, ENNReal.ofReal (Xmax ω ^ r) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfinMax] with ω hω
    have hof : ENNReal.ofReal (Xmax ω) = trkX2_martHJMaxSup ν R T Z ω := by
      simpa [hXmaxdef] using ENNReal.ofReal_toReal hω
    rw [← hof]
    exact ENNReal.ofReal_rpow_of_nonneg (hXnn ω) (by linarith)
  rw [hlin_eq]
  convert hXmom using 1
  unfold trkX2_logMaxMomentBound
  congr 1
  ring_nf
/-- The log-threshold moment constant is nonnegative. -/
lemma trkX2_logMaxMomentBound_nonneg {r V : ℝ} (hr : 1 ≤ r) (hV : 0 < V) (N : ℕ) :
    0 ≤ trkX2_logMaxMomentBound r V N := by
  unfold trkX2_logMaxMomentBound
  have hu0 := trkX2_one_le_logMaxU0 hV N
  have hγ : 0 ≤ Real.Gamma (r / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hpow : 0 ≤ ((1 / (2 * V)) / 2) ^ (-(r / 2)) :=
    Real.rpow_nonneg (by positivity) _
  have hu0pow : 0 ≤ (trkX2_logMaxU0 V N) ^ r :=
    Real.rpow_nonneg (by linarith) _
  positivity

/-- The `L^r` budget for the maximal component martingale. -/
noncomputable def trkX2_logMaxBudget (r V : ℝ) (N : ℕ) : ℝ :=
  (trkX2_logMaxMomentBound r V N) ^ (1 / r)

/-- The `r`-th power of the log budget is the log-threshold moment constant. -/
lemma trkX2_logMaxBudget_rpow {r V : ℝ} (hr : 1 ≤ r) (hV : 0 < V) (N : ℕ) :
    (trkX2_logMaxBudget r V N) ^ r = trkX2_logMaxMomentBound r V N := by
  unfold trkX2_logMaxBudget
  have hB := trkX2_logMaxMomentBound_nonneg hr hV N
  rw [← Real.rpow_mul hB]
  have hmul : (1 / r) * r = 1 := by
    field_simp [ne_of_gt (by linarith : 0 < r)]
  rw [hmul, Real.rpow_one]

/-- `lpNorm` bound for the maximal component `sqrt(H_J)` martingale. -/
theorem trkX2_martHJMax_lpNorm {N : ℕ} {Tnn : ℝ≥0}
    {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {ν R C : ℝ} {T : ℝ} {Z : Config N × Noise N → ℝ → Config N}
    (hN : 0 < N) (hC : 0 ≤ C) (hCpos : 0 < C) (hTnn : (Tnn : ℝ) = T) (hTpos : 0 < T)
    (h : ∀ i : Fin N, trkX2_MartMeshHyp N Tnn P (trkX2_martHJRandFunc ν R Z i) C)
    (hcont : ∀ᵐ ω ∂P, ∀ i : Fin N,
      ContinuousOn (fun t => trkX2_martHJRandFunc ν R Z i t ω) (Icc 0 T))
    {r : ℝ} (hr : 1 ≤ r) :
    lpNorm P r (trkX2_martHJMaxSup ν R T Z) ≤
      ENNReal.ofReal (trkX2_logMaxBudget r (C * T) N) := by
  have hVpos : 0 < C * T := mul_pos hCpos hTpos
  have hlin := trkX2_martHJMax_lintegral hN hC hCpos hTnn hTpos h hcont hr
  have hbud : (trkX2_logMaxBudget r (C * T) N) ^ r =
      trkX2_logMaxMomentBound r (C * T) N :=
    trkX2_logMaxBudget_rpow hr hVpos N
  exact trkX2_lpNorm_le_of_lintegral_le P hr
    (Real.rpow_nonneg (trkX2_logMaxMomentBound_nonneg hr hVpos N) _)
    (by simpa [hbud] using hlin)

/-- Specialisation of `trkX2_martHJMax_lintegral` to the bracket-rate bound `C = 2`. -/
theorem trkX2_martHJMax_lintegral_C2 {N : ℕ} {Tnn : ℝ≥0}
    {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {ν R : ℝ} {T : ℝ} {Z : Config N × Noise N → ℝ → Config N}
    (hN : 0 < N) (hTnn : (Tnn : ℝ) = T) (hTpos : 0 < T)
    (h : ∀ i : Fin N, trkX2_MartMeshHyp N Tnn P (trkX2_martHJRandFunc ν R Z i) 2)
    (hcont : ∀ᵐ ω ∂P, ∀ i : Fin N,
      ContinuousOn (fun t => trkX2_martHJRandFunc ν R Z i t ω) (Icc 0 T))
    {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ ω, (trkX2_martHJMaxSup ν R T Z ω) ^ r ∂P ≤
      ENNReal.ofReal (trkX2_logMaxMomentBound r (2 * T) N) :=
  trkX2_martHJMax_lintegral hN (by norm_num) (by norm_num) hTnn hTpos h hcont hr

/-- Specialisation of `trkX2_martHJMax_lpNorm` to the bracket-rate bound `C = 2`. -/
theorem trkX2_martHJMax_lpNorm_C2 {N : ℕ} {Tnn : ℝ≥0}
    {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {ν R : ℝ} {T : ℝ} {Z : Config N × Noise N → ℝ → Config N}
    (hN : 0 < N) (hTnn : (Tnn : ℝ) = T) (hTpos : 0 < T)
    (h : ∀ i : Fin N, trkX2_MartMeshHyp N Tnn P (trkX2_martHJRandFunc ν R Z i) 2)
    (hcont : ∀ᵐ ω ∂P, ∀ i : Fin N,
      ContinuousOn (fun t => trkX2_martHJRandFunc ν R Z i t ω) (Icc 0 T))
    {r : ℝ} (hr : 1 ≤ r) :
    lpNorm P r (trkX2_martHJMaxSup ν R T Z) ≤
      ENNReal.ofReal (trkX2_logMaxBudget r (2 * T) N) :=
  trkX2_martHJMax_lpNorm hN (by norm_num) (by norm_num) hTnn hTpos h hcont hr

/-- The auxiliary stop `trkX2_stop` lies in `[0,T]`. -/
lemma trkX2_stop_mem_Icc (c T : ℝ) (hT : 0 ≤ T) (N : ℕ)
    (Z : Config N × Noise N → ℝ → Config N) (ω : Config N × Noise N) :
    0 ≤ trkX2_stop c T N Z ω ∧ trkX2_stop c T N Z ω ≤ T := by
  unfold trkX2_stop
  split_ifs with h
  · set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ T ∧
      ∃ i : Fin N, trkX2_R c N / 4 ≤ ‖(Z ω t i).1 - (Z ω 0 i).1‖} with hS
    have hbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
    constructor
    · refine le_csInf h fun t ht => ht.1
    · rcases h with ⟨t, ht⟩
      exact le_trans (csInf_le hbdd ht) ht.2.1
  · exact ⟨hT, le_rfl⟩

/-- The stopped component martingale term is dominated by `trkX2_martHJMaxSup`. -/
lemma trkX2_martHJ_stopped_le_MaxSup (ν c T : ℝ) (hT : 0 ≤ T) {N : ℕ}
    (Z : Config N × Noise N → ℝ → Config N) (ω : Config N × Noise N) :
    (⨆ i : Fin N, ⨆ t ∈ Icc (0 : ℝ) (trkX2_stop c T N Z ω),
        ENNReal.ofReal
          |trkX2_mart ν (fun z : Config N => Real.sqrt (trkX2_H N
              (trkX2_component (trkX2_R c N) (trkX2_initX ω) i) z)) (Z ω) t|)
      ≤ trkX2_martHJMaxSup ν (trkX2_R c N) T Z ω := by
  unfold trkX2_martHJMaxSup
  refine iSup_le fun i => ?_
  refine iSup_le fun t => iSup_le fun ht => ?_
  have hsub : Icc (0 : ℝ) (trkX2_stop c T N Z ω) ⊆ Icc (0 : ℝ) T :=
    Icc_subset_Icc le_rfl (trkX2_stop_mem_Icc c T hT N Z ω).2
  have hmem : t ∈ Icc (0 : ℝ) T := hsub ht
  have hterm : ENNReal.ofReal
      |trkX2_mart ν (fun z : Config N => Real.sqrt (trkX2_H N
          (trkX2_component (trkX2_R c N) (trkX2_initX ω) i) z)) (Z ω) t|
      ≤ trkX2_supOn (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) T ω := by
    exact le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) T) =>
      ENNReal.ofReal |trkX2_mart ν (fun z : Config N => Real.sqrt (trkX2_H N
        (trkX2_component (trkX2_R c N) (trkX2_initX ω) i) z)) (Z ω) t|) t hmem
  exact hterm.trans (le_iSup (fun i : Fin N =>
    trkX2_supOn (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) T ω) i)

end VPFPChaos.Tracking.X2
