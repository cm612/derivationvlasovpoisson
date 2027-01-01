module

public import VPFPChaos.Tracking.X2.AnalyticCondMGF
public import VPFPChaos.Tracking.X2.AnalyticComponent

/-!
# X2: marginal MGF for the random-component `sqrt(H_J)` martingale

The component `J_i` is a function of the initial configuration, hence of the
past filtration `filt 0`.  On the measurable partition of the sample space by
the value of `J_i`, the random-component martingale reduces to the fixed-`J`
martingale; summing the fixed-`J` conditional-MGF bounds over this partition
gives the unconditional marginal MGF bound for `trkX2_martHJRandFunc`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.S1
  VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- The initial position configuration of a sample is measurable. -/
lemma trkX2_measurable_initX' {N : ℕ} :
    Measurable fun ω : Config N × Noise N => trkX2_initX ω := by
  unfold trkX2_initX
  refine measurable_pi_iff.mpr fun i => ?_
  have h := (measurable_pi_apply i).comp (measurable_fst :
    Measurable fun ω : Config N × Noise N => ω.1)
  exact continuous_fst.measurable.comp h

/-- The initial-position component map is measurable in the sample. -/
lemma trkX2_measurable_component_init {N : ℕ} (R : ℝ) (i : Fin N) :
    Measurable fun ω : Config N × Noise N =>
      trkX2_component R (trkX2_initX ω) i := by
  have hinit : Measurable fun ω : Config N × Noise N =>
      (fun j : Fin N => (ω.1 j).1) := by
    refine measurable_pi_iff.mpr fun j => ?_
    exact continuous_fst.measurable.comp
      ((measurable_pi_apply j).comp (measurable_fst :
        Measurable fun ω : Config N × Noise N => ω.1))
  exact (trkX2_measurable_component R i).comp hinit

/-- The fibre event `{component of i equals J}` is measurable. -/
lemma trkX2_measurableSet_component_eq {N : ℕ} (R : ℝ) (i : Fin N)
    (J : Finset (Fin N)) :
    MeasurableSet {ω : Config N × Noise N |
      trkX2_component R (trkX2_initX ω) i = J} := by
  have hmeas := trkX2_measurable_component_init R i
  have hsing : MeasurableSet ({J} : Set (Finset (Fin N))) :=
    measurableSet_singleton J
  exact hmeas hsing

/-- The fibre event depends only on the initial configuration, so it is
measurable with respect to the past at time `0`. -/
lemma trkX2_measurableSet_component_eq_filt0 {N : ℕ} (R : ℝ) (i : Fin N)
    (J : Finset (Fin N)) :
    MeasurableSet[filt (U := Config N) (N := N) 0]
      {ω : Config N × Noise N | trkX2_component R (trkX2_initX ω) i = J} := by
  have hpos : Measurable fun z : Config N => (fun j : Fin N => (z j).1) := by
    refine measurable_pi_iff.mpr fun j => ?_
    exact continuous_fst.measurable.comp (measurable_pi_apply j)
  have hg : Measurable fun z : Config N =>
      trkX2_component R (fun j : Fin N => (z j).1) i :=
    (trkX2_measurable_component R i).comp hpos
  have hfst : Measurable[filt (U := Config N) (N := N) 0]
      (Prod.fst : Samp (Config N) N → Config N) :=
    Dynkin.measurable_filt_fst 0
  have hcomp : Measurable[filt (U := Config N) (N := N) 0]
      fun ω : Config N × Noise N => trkX2_component R (trkX2_initX ω) i := by
    have hfun : (fun ω : Config N × Noise N => trkX2_component R (trkX2_initX ω) i) =
        (fun z : Config N => trkX2_component R (fun j : Fin N => (z j).1) i) ∘
          (Prod.fst : Samp (Config N) N → Config N) := rfl
    rw [hfun]
    exact hg.comp hfst
  exact hcomp (measurableSet_singleton J)

/-- The fibre event is measurable with respect to the past filtration at any
time `s ≥ 0`. -/
lemma trkX2_measurableSet_component_eq_filt {N : ℕ} (R : ℝ) (i : Fin N)
    (J : Finset (Fin N)) (s : ℝ≥0) :
    MeasurableSet[filt (U := Config N) (N := N) s]
      {ω : Config N × Noise N | trkX2_component R (trkX2_initX ω) i = J} := by
  have hle : filt (U := Config N) (N := N) 0 ≤ filt (U := Config N) (N := N) s :=
    Dynkin.filt_mono (by positivity : (0 : ℝ≥0) ≤ s)
  exact hle _ (trkX2_measurableSet_component_eq_filt0 R i J)

/-- Finite sums of integrable functions are integrable. -/
lemma trkX2_integrable_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using integrable_zero (α := Ω) (E := ℝ) P
  | insert a s ha ih =>
      have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      have h2 : Integrable (fun ω => ∑ i ∈ s, f i ω) P :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hsum : Integrable (fun ω => f a ω + ∑ i ∈ s, f i ω) P := h1.add h2
      refine hsum.congr ?_
      filter_upwards with ω
      exact (Finset.sum_insert (f := fun i => f i ω) ha).symm

/-- Set-integral form of a conditional-expectation upper bound. -/
lemma trkX2_setIntegral_le_of_condExp_bound {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {F : Ω → ℝ} {K : ℝ} (hInt : Integrable F P)
    (hcond : (P[F | m]) ≤ᵐ[P] fun _ => K)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫ x in A, F x ∂P ≤ K * P.real A := by
  haveI : SigmaFinite (P.trim hm) := inferInstance
  have hIntCE : Integrable (P[F | m]) P := integrable_condExp
  have h1 : ∫ x in A, P[F | m] x ∂P ≤ ∫ x in A, (fun _ : Ω => K) x ∂P :=
    setIntegral_mono_ae hIntCE.integrableOn (integrable_const K).integrableOn hcond
  rw [setIntegral_condExp hm hInt hA] at h1
  rw [setIntegral_const, smul_eq_mul] at h1
  simpa [mul_comm] using h1

/-- Unconditional marginal MGF bound for the random-component `sqrt(H_J)`
martingale. -/
theorem trkX2_random_H_mgf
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
        ∂(sampleLaw N fIn W) ≤ Real.exp (ν * lam ^ 2 * (t - s)) := by
  let P : Measure (Config N × Noise N) := sampleLaw N fIn W
  haveI : IsProbabilityMeasure P := by
    dsimp [P, sampleLaw]
    haveI : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
    infer_instance
  let R : ℝ := trkX2_R c N
  let B : Finset (Fin N) → Set (Config N × Noise N) := fun J =>
    {ω | trkX2_component R (trkX2_initX ω) i = J}
  let FJ : Finset (Fin N) → Config N × Noise N → ℝ := fun J ω =>
    Real.exp (lam * (trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z t ω -
      trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z s ω))
  let Frand : Config N × Noise N → ℝ := fun ω =>
    Real.exp (lam * (trkX2_martHJRandFunc ν R Z i t ω -
      trkX2_martHJRandFunc ν R Z i s ω))
  have hBmeas : ∀ J : Finset (Fin N), MeasurableSet (B J) :=
    fun J => trkX2_measurableSet_component_eq R i J
  have hBfilt : ∀ J : Finset (Fin N),
      MeasurableSet[filt (U := Config N) (N := N) (Real.toNNReal s)] (B J) :=
    fun J => trkX2_measurableSet_component_eq_filt R i J (Real.toNNReal s)
  have hpoint : ∀ ω : Config N × Noise N,
      Frand ω = ∑ J : Finset (Fin N), (if ω ∈ B J then FJ J ω else 0) := by
    intro ω
    classical
    let J0 : Finset (Fin N) := trkX2_component R (trkX2_initX ω) i
    have hsum := Finset.sum_eq_single (s := (Finset.univ : Finset (Finset (Fin N)))) J0
      (f := fun J => if ω ∈ B J then FJ J ω else 0)
      (by
        intro J _ hJ
        have hnot : ω ∉ B J := by
          intro hmem
          apply hJ
          change J = J0
          exact hmem.symm
        simp [hnot])
      (by intro hnot; exact absurd (Finset.mem_univ J0) hnot)
    rw [hsum]
    have hmem0 : ω ∈ B J0 := by
      change trkX2_component R (trkX2_initX ω) i = J0
      rfl
    rw [if_pos hmem0]
    unfold FJ Frand trkX2_martHJRandFunc trkX2_martFunc R J0
    rfl
  have hFint : ∀ J : Finset (Fin N), Integrable (FJ J) P := by
    intro J
    exact (trkX2_fixed_H_condMGF hT hm hκ hν hν1 hData hN hRange
      J s t hs0 hst htT Z hSol lam).1
  have hIndInt : ∀ J : Finset (Fin N),
      Integrable (fun ω => if ω ∈ B J then FJ J ω else 0) P := by
    intro J
    have h := (hFint J).indicator (hBmeas J)
    refine h.congr ?_
    filter_upwards with ω
    by_cases hmem : ω ∈ B J <;> simp [hmem]
  have hIntSum : Integrable (fun ω => ∑ J ∈ (Finset.univ : Finset (Finset (Fin N))),
      if ω ∈ B J then FJ J ω else 0) P :=
    trkX2_integrable_finset_sum (Finset.univ : Finset (Finset (Fin N)))
      (fun J _ => hIndInt J)
  have hIntRand : Integrable Frand P := by
    refine hIntSum.congr ?_
    filter_upwards with ω
    exact (hpoint ω).symm
  refine ⟨hIntRand, ?_⟩
  have hsumInt : (∫ ω, Frand ω ∂P) =
      ∑ J : Finset (Fin N), ∫ x in B J, FJ J x ∂P := by
    calc ∫ ω, Frand ω ∂P
        = ∫ ω, (∑ J : Finset (Fin N), (if ω ∈ B J then FJ J ω else 0)) ∂P := by
          rw [show Frand = fun ω => ∑ J : Finset (Fin N),
            (if ω ∈ B J then FJ J ω else 0) from funext hpoint]
      _ = ∑ J : Finset (Fin N),
            ∫ ω, (if ω ∈ B J then FJ J ω else 0) ∂P :=
          integral_finsetSum Finset.univ (fun J _ => hIndInt J)
      _ = ∑ J : Finset (Fin N), ∫ x in B J, FJ J x ∂P := by
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [← integral_indicator (hBmeas J)]
          congr 1
          funext ω
          by_cases hmem : ω ∈ B J <;> simp [Set.indicator, hmem]
  rw [hsumInt]
  have hsetBound : ∀ J ∈ (Finset.univ : Finset (Finset (Fin N))),
      ∫ x in B J, FJ J x ∂P ≤
        Real.exp (ν * lam ^ 2 * (t - s)) * P.real (B J) := by
    intro J _
    have hcond := (trkX2_fixed_H_condMGF hT hm hκ hν hν1 hData hN hRange
      J s t hs0 hst htT Z hSol lam).2
    exact trkX2_setIntegral_le_of_condExp_bound
      (Dynkin.filt_le (U := Config N) (N := N) (Real.toNNReal s))
      (hFint J) hcond (hBfilt J)
  have hsumB : (∑ J : Finset (Fin N), P.real (B J)) = 1 := by
    have hfiber := sum_measureReal_preimage_singleton
      (μ := P) (s := (Finset.univ : Finset (Finset (Fin N))))
      (f := fun ω : Config N × Noise N => trkX2_component R (trkX2_initX ω) i)
      (hf := fun J _ => hBmeas J)
      (h := fun J _ => measure_ne_top P (B J))
    have hfun : (fun J : Finset (Fin N) => P.real (B J)) =
        fun J : Finset (Fin N) => P.real
          ((fun ω : Config N × Noise N => trkX2_component R (trkX2_initX ω) i) ⁻¹' {J}) := by
      funext J
      congr 1
    have huniv : (fun ω : Config N × Noise N => trkX2_component R (trkX2_initX ω) i) ⁻¹'
        (Finset.univ : Finset (Finset (Fin N))) = Set.univ := by
      ext ω; simp
    rw [hfun, hfiber]
    rw [huniv]
    simp [Measure.real, measure_univ]
  calc (∑ J : Finset (Fin N), ∫ x in B J, FJ J x ∂P)
      ≤ ∑ J : Finset (Fin N), Real.exp (ν * lam ^ 2 * (t - s)) * P.real (B J) :=
        Finset.sum_le_sum hsetBound
    _ = Real.exp (ν * lam ^ 2 * (t - s)) * ∑ J : Finset (Fin N), P.real (B J) := by
        rw [← Finset.mul_sum]
    _ = Real.exp (ν * lam ^ 2 * (t - s)) := by rw [hsumB, mul_one]

end VPFPChaos.Tracking.X2
