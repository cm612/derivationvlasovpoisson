module

public import VPFPChaos.Tracking.X2.AnalyticRandomH
public import VPFPChaos.Tracking.X2.AnalyticBudget
public import VPFPChaos.Tracking.X2.MartingaleComp

/-!
# X2: analytic tail and moment bounds for the maximal component martingale

Combining the random-component MGF bound with the chaining tail and a finite
union bound over the `N` particles yields a Gaussian tail and an `L^r` moment
bound for `trkX2_martHJMaxSup` whose constant is controlled by
`trkX2_unionMomentBound`, hence by `C * log(e + N)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.S1
  VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- `trkX2_martHJRandFunc` vanishes at time zero. -/
lemma trkX2_martHJRandFunc_zero (ν R : ℝ) {N : ℕ}
    (Z : Config N × Noise N → ℝ → Config N) (i : Fin N)
    (ω : Config N × Noise N) :
    trkX2_martHJRandFunc ν R Z i 0 ω = 0 := by
  unfold trkX2_martHJRandFunc trkX2_mart
  simp

/-- Marginal MGF bound for the random-component martingale with variance rate `1`. -/
lemma trkX2_random_H_mgf_V1
    {T C0 m κ L0 ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {Eref : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} (hN : 2 ≤ N) (hRange : InRange L0 ν N)
    (c : ℝ) (i : Fin N) (s t : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (Z : Config N × Noise N → ℝ → Config N) (hSol : Solves T ν fIn W Z) (lam : ℝ) :
    Integrable (fun ω => Real.exp (lam *
        (trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω -
          trkX2_martHJRandFunc ν (trkX2_R c N) Z i s ω))) (sampleLaw N fIn W) ∧
    ∫ ω, Real.exp (lam *
        (trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω -
          trkX2_martHJRandFunc ν (trkX2_R c N) Z i s ω))
        ∂(sampleLaw N fIn W) ≤ Real.exp (1 * lam ^ 2 * (t - s)) := by
  obtain ⟨hInt, hbound⟩ := trkX2_random_H_mgf hT hm hκ hν hν1 hData hN hRange
    c i s t hs0 hst htT Z hSol lam
  refine ⟨hInt, hbound.trans ?_⟩
  apply Real.exp_le_exp.mpr
  have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg _
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hprod : 0 ≤ lam ^ 2 * (t - s) := mul_nonneg hlam2 hts
  calc ν * lam ^ 2 * (t - s) = ν * (lam ^ 2 * (t - s)) := by ring
    _ ≤ 1 * (lam ^ 2 * (t - s)) := mul_le_mul_of_nonneg_right hν1 hprod
    _ = 1 * lam ^ 2 * (t - s) := by ring

/-- Tail bound for one component of the maximal component martingale. -/
theorem trkX2_random_H_supOn_tail
    {T C0 m κ L0 ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {Eref : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} (hN : 2 ≤ N) (hRange : InRange L0 ν N)
    (c : ℝ) (i : Fin N) (Z : Config N × Noise N → ℝ → Config N)
    (hSol : Solves T ν fIn W Z) {u : ℝ} (hu : 0 < u) :
    (sampleLaw N fIn W) {ω | ENNReal.ofReal u ≤
        trkX2_supOn (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) T ω} ≤
      ENNReal.ofReal (16 * Real.exp (-(trkX2_chainA 1 T *
        (u ^ 2 - (trkX2_chainU0 1 T) ^ 2)))) := by
  let P : Measure (Config N × Noise N) := sampleLaw N fIn W
  haveI : IsProbabilityMeasure P := by
    dsimp [P, sampleLaw]
    haveI : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
    infer_instance
  have hM0 : ∀ ω, trkX2_martHJRandFunc ν (trkX2_R c N) Z i 0 ω = 0 :=
    trkX2_martHJRandFunc_zero ν (trkX2_R c N) Z i
  have hmgf : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ lam : ℝ,
      Integrable (fun ω => Real.exp (lam *
        (trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω -
          trkX2_martHJRandFunc ν (trkX2_R c N) Z i s ω))) P ∧
      ∫ ω, Real.exp (lam *
        (trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω -
          trkX2_martHJRandFunc ν (trkX2_R c N) Z i s ω)) ∂P ≤
        Real.exp (1 * lam ^ 2 * (t - s)) :=
    fun s t hs0 hst htT lam =>
      trkX2_random_H_mgf_V1 hT hm hκ hν hν1 hData hN hRange c i s t
        hs0 hst htT Z hSol lam
  have hcont : ∀ᵐ ω ∂P, ContinuousOn
      (fun t => trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω) (Icc (0 : ℝ) T) := by
    have h := trkX2_solves_martHJ_continuousOn_ae hSol c
    filter_upwards [h] with ω hω
    exact hω i
  exact trkX2_supOn_tail_of_mgf (V := 1) hT (by norm_num) hM0 hmgf hcont hu

/-- A.e. measurability of the maximal component martingale supremum. -/
lemma trkX2_random_H_max_aemeasurable
    {T C0 m κ L0 ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {Eref : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} (hN : 2 ≤ N) (hRange : InRange L0 ν N)
    (c : ℝ) (Z : Config N × Noise N → ℝ → Config N)
    (hSol : Solves T ν fIn W Z) :
    AEMeasurable (trkX2_martHJMaxSup ν (trkX2_R c N) T Z)
      (sampleLaw N fIn W) := by
  let P : Measure (Config N × Noise N) := sampleLaw N fIn W
  haveI : IsProbabilityMeasure P := by
    dsimp [P, sampleLaw]
    haveI : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
    infer_instance
  have hsup_i_aemeas : ∀ i : Fin N,
      AEMeasurable (trkX2_supOn (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) T) P := by
    intro i
    have hM0 : ∀ ω, trkX2_martHJRandFunc ν (trkX2_R c N) Z i 0 ω = 0 :=
      trkX2_martHJRandFunc_zero ν (trkX2_R c N) Z i
    have hmgf : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ lam : ℝ,
        Integrable (fun ω => Real.exp (lam *
          (trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω -
            trkX2_martHJRandFunc ν (trkX2_R c N) Z i s ω))) P ∧
        ∫ ω, Real.exp (lam *
          (trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω -
            trkX2_martHJRandFunc ν (trkX2_R c N) Z i s ω)) ∂P ≤
          Real.exp (1 * lam ^ 2 * (t - s)) :=
      fun s t hs0 hst htT lam =>
        trkX2_random_H_mgf_V1 hT hm hκ hν hν1 hData hN hRange c i s t
          hs0 hst htT Z hSol lam
    have hcont : ∀ᵐ ω ∂P, ContinuousOn
        (fun t => trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω) (Icc (0 : ℝ) T) := by
      have h := trkX2_solves_martHJ_continuousOn_ae hSol c
      filter_upwards [h] with ω hω
      exact hω i
    exact trkX2_supOn_aemeasurable_of_mgf hT hM0 hmgf hcont
  unfold trkX2_martHJMaxSup
  exact AEMeasurable.iSup fun i => hsup_i_aemeas i

/-- Union-bound tail for the maximal component martingale. -/
lemma trkX2_random_H_max_tail
    {T C0 m κ L0 ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {Eref : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} (hN : 2 ≤ N) (hRange : InRange L0 ν N)
    (c : ℝ) (Z : Config N × Noise N → ℝ → Config N)
    (hSol : Solves T ν fIn W Z) {u : ℝ} (hu : trkX2_unionU T N ≤ u) :
    (sampleLaw N fIn W) {ω | ENNReal.ofReal u ≤
        trkX2_martHJMaxSup ν (trkX2_R c N) T Z ω} ≤
      ENNReal.ofReal (16 * Real.exp (-(trkX2_chainA 1 T *
        (u ^ 2 - (trkX2_unionU T N) ^ 2)))) := by
  let P : Measure (Config N × Noise N) := sampleLaw N fIn W
  have hNpos : 0 < N := by omega
  set A : ℝ := trkX2_chainA 1 T with hA
  have hApos : 0 < A := by rw [hA]; exact trkX2_chainA_pos (by norm_num) hT
  set U0 : ℝ := trkX2_chainU0 1 T with hU0
  have hU1 : 1 ≤ trkX2_unionU T N := trkX2_one_le_unionU hT N
  have hu0 : 0 < u := lt_of_lt_of_le (by linarith) hu
  have hset : {ω | ENNReal.ofReal u ≤ trkX2_martHJMaxSup ν (trkX2_R c N) T Z ω} =
      ⋃ i : Fin N, {ω | ENNReal.ofReal u ≤
        trkX2_supOn (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) T ω} := by
    ext ω
    constructor
    · intro hmem
      have hmem' : ENNReal.ofReal u ≤ ⨆ i : Fin N,
          trkX2_supOn (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) T ω := by
        simpa [trkX2_martHJMaxSup] using hmem
      obtain ⟨i, hi⟩ := trkX2_exists_le_of_le_iSup_fin hNpos hmem'
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro hmem
      rw [Set.mem_iUnion] at hmem
      obtain ⟨i, hi⟩ := hmem
      have hle : trkX2_supOn (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) T ω ≤
          trkX2_martHJMaxSup ν (trkX2_R c N) T Z ω := by
        unfold trkX2_martHJMaxSup
        exact le_iSup (fun i : Fin N =>
          trkX2_supOn (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) T ω) i
      exact hi.trans hle
  rw [hset]
  have hsum : P (⋃ i : Fin N, {ω | ENNReal.ofReal u ≤
      trkX2_supOn (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) T ω}) ≤
      ∑ i : Fin N, P {ω | ENNReal.ofReal u ≤
        trkX2_supOn (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) T ω} :=
    measure_iUnion_fintype_le P _
  have hterm : ∀ i : Fin N,
      P {ω | ENNReal.ofReal u ≤
        trkX2_supOn (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) T ω} ≤
        ENNReal.ofReal (16 * Real.exp (-(A * (u ^ 2 - U0 ^ 2)))) := by
    intro i
    have h := trkX2_random_H_supOn_tail hT hm hκ hν hν1 hData hN hRange
      c i Z hSol hu0
    simpa [P, A, U0, hA, hU0] using h
  have hsum2 : (∑ i : Fin N, P {ω | ENNReal.ofReal u ≤
      trkX2_supOn (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) T ω}) ≤
      ENNReal.ofReal ((N : ℝ) * (16 * Real.exp (-(A * (u ^ 2 - U0 ^ 2))))) := by
    calc (∑ i : Fin N, P {ω | ENNReal.ofReal u ≤
          trkX2_supOn (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) T ω})
        ≤ ∑ _i : Fin N, ENNReal.ofReal (16 * Real.exp (-(A * (u ^ 2 - U0 ^ 2)))) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ENNReal.ofReal ((N : ℝ) * (16 * Real.exp (-(A * (u ^ 2 - U0 ^ 2))))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hlog := trkX2_unionU_log_le hT hN
  have hfactor : (N : ℝ) * Real.exp (-(A * (u ^ 2 - U0 ^ 2))) ≤
      Real.exp (-(A * (u ^ 2 - (trkX2_unionU T N) ^ 2))) := by
    rw [← Real.exp_log hNposR, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← hA, ← hU0] at hlog
    have hsub : Real.log (N : ℝ) ≤
        A * (u ^ 2 - U0 ^ 2) - A * (u ^ 2 - (trkX2_unionU T N) ^ 2) := by
      have heq : A * (u ^ 2 - U0 ^ 2) - A * (u ^ 2 - (trkX2_unionU T N) ^ 2) =
          A * ((trkX2_unionU T N) ^ 2 - U0 ^ 2) := by ring
      rw [heq]
      exact hlog
    linarith
  have hfinal : ENNReal.ofReal ((N : ℝ) * (16 * Real.exp (-(A * (u ^ 2 - U0 ^ 2))))) ≤
      ENNReal.ofReal (16 * Real.exp (-(A * (u ^ 2 - (trkX2_unionU T N) ^ 2)))) := by
    apply ENNReal.ofReal_le_ofReal
    calc (N : ℝ) * (16 * Real.exp (-(A * (u ^ 2 - U0 ^ 2))))
        = 16 * ((N : ℝ) * Real.exp (-(A * (u ^ 2 - U0 ^ 2)))) := by ring
      _ ≤ 16 * Real.exp (-(A * (u ^ 2 - (trkX2_unionU T N) ^ 2))) :=
          mul_le_mul_of_nonneg_left hfactor (by norm_num)
  exact (hsum.trans hsum2).trans hfinal

/-- Analytic `L^r` moment bound for the maximal component martingale. -/
theorem trkX2_random_H_max_moment
    {T C0 m κ L0 ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {Eref : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} (hN : 2 ≤ N) (hRange : InRange L0 ν N)
    (c : ℝ) (Z : Config N × Noise N → ℝ → Config N)
    (hSol : Solves T ν fIn W Z) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ ω, (trkX2_martHJMaxSup ν (trkX2_R c N) T Z ω) ^ r
        ∂(sampleLaw N fIn W) ≤
      ENNReal.ofReal (trkX2_unionMomentBound r T N) := by
  let P : Measure (Config N × Noise N) := sampleLaw N fIn W
  haveI : IsProbabilityMeasure P := by
    dsimp [P, sampleLaw]
    haveI : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
    infer_instance
  set A : ℝ := trkX2_chainA 1 T with hA
  have hApos : 0 < A := by rw [hA]; exact trkX2_chainA_pos (by norm_num) hT
  set UN : ℝ := trkX2_unionU T N with hUN
  have hUN1 : 1 ≤ UN := by rw [hUN]; exact trkX2_one_le_unionU hT N
  have hsup_i_aemeas : ∀ i : Fin N,
      AEMeasurable (trkX2_supOn (trkX2_martHJRandFunc ν (trkX2_R c N) Z i) T) P := by
    intro i
    have hM0 : ∀ ω, trkX2_martHJRandFunc ν (trkX2_R c N) Z i 0 ω = 0 :=
      trkX2_martHJRandFunc_zero ν (trkX2_R c N) Z i
    have hmgf : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ lam : ℝ,
        Integrable (fun ω => Real.exp (lam *
          (trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω -
            trkX2_martHJRandFunc ν (trkX2_R c N) Z i s ω))) P ∧
        ∫ ω, Real.exp (lam *
          (trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω -
            trkX2_martHJRandFunc ν (trkX2_R c N) Z i s ω)) ∂P ≤
          Real.exp (1 * lam ^ 2 * (t - s)) :=
      fun s t hs0 hst htT lam =>
        trkX2_random_H_mgf_V1 hT hm hκ hν hν1 hData hN hRange c i s t
          hs0 hst htT Z hSol lam
    have hcont : ∀ᵐ ω ∂P, ContinuousOn
        (fun t => trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω) (Icc (0 : ℝ) T) := by
      have h := trkX2_solves_martHJ_continuousOn_ae hSol c
      filter_upwards [h] with ω hω
      exact hω i
    exact trkX2_supOn_aemeasurable_of_mgf hT hM0 hmgf hcont
  have hSmeas : AEMeasurable (trkX2_martHJMaxSup ν (trkX2_R c N) T Z) P := by
    unfold trkX2_martHJMaxSup
    exact AEMeasurable.iSup fun i => hsup_i_aemeas i
  set Xmax : Config N × Noise N → ℝ :=
    fun ω => (trkX2_martHJMaxSup ν (trkX2_R c N) T Z ω).toReal with hXmax
  have hXmeas : AEMeasurable Xmax P :=
    (ENNReal.measurable_toReal.comp_aemeasurable hSmeas).congr
      (Filter.Eventually.of_forall fun _ => rfl)
  have hXnn : ∀ ω, 0 ≤ Xmax ω := fun ω => ENNReal.toReal_nonneg
  have hcontAll := trkX2_solves_martHJ_continuousOn_ae hSol c
  have hfin : ∀ᵐ ω ∂P, trkX2_martHJMaxSup ν (trkX2_R c N) T Z ω ≠ ⊤ := by
    filter_upwards [hcontAll] with ω hω
    unfold trkX2_martHJMaxSup
    exact trkX2_iSup_fin_ne_top (by omega : 0 < N)
      (fun i => trkX2_supOn_ne_top_of_continuous _ ω hT (hω i))
  have htail : ∀ u : ℝ, UN ≤ u →
      P {ω | u ≤ Xmax ω} ≤
        ENNReal.ofReal (16 * Real.exp (-(A * (u ^ 2 - UN ^ 2)))) := by
    intro u hu
    have hcongr : {ω | u ≤ Xmax ω} =ᵐ[P]
        {ω | ENNReal.ofReal u ≤ trkX2_martHJMaxSup ν (trkX2_R c N) T Z ω} := by
      filter_upwards [hfin] with ω hω
      have hof : ENNReal.ofReal (Xmax ω) =
          trkX2_martHJMaxSup ν (trkX2_R c N) T Z ω := by
        simpa [hXmax] using ENNReal.ofReal_toReal hω
      constructor
      · intro huX
        rw [← hof]
        exact ENNReal.ofReal_le_ofReal huX
      · intro huS
        rw [← hof] at huS
        exact (ENNReal.ofReal_le_ofReal_iff (by simp [hXnn ω])).mp huS
    rw [measure_congr hcongr]
    have h := trkX2_random_H_max_tail hT hm hκ hν hν1 hData hN hRange
      c Z hSol hu
    simpa [P, A, UN, hA, hUN] using h
  have hXmom := trkX2_moment_le_of_tail hXmeas hXnn hr
    (a := A) (u0 := UN) (M := 16) hApos hUN1 (by norm_num) htail
  have hlin_eq : (∫⁻ ω, (trkX2_martHJMaxSup ν (trkX2_R c N) T Z ω) ^ r ∂P) =
      ∫⁻ ω, ENNReal.ofReal (Xmax ω ^ r) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfin] with ω hω
    have hof : ENNReal.ofReal (Xmax ω) =
        trkX2_martHJMaxSup ν (trkX2_R c N) T Z ω := by
      simpa [hXmax] using ENNReal.ofReal_toReal hω
    rw [← hof]
    exact ENNReal.ofReal_rpow_of_nonneg (hXnn ω) (by linarith)
  rw [hlin_eq]
  simpa [trkX2_unionMomentBound, UN, A, hUN, hA] using hXmom

end VPFPChaos.Tracking.X2
