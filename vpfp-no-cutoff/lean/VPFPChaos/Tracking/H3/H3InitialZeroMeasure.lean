module

public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.H3.H3InitialZeroAux
public import VPFPChaos.Infra.ODE.OnePath

/-!
# Measure-theoretic part of the `α = 0` initial bound for H3

For `α = 0` the exponential weight of `h_k` at time `0` reduces to the stopping indicator
`χ_0`, which is bounded by `1` and vanishes when the initial inverse-distance restriction
fails.  Consequently the weighted marginal `h_k(0)` is dominated by the first `k` factors of
the initial product measure, is supported on the retained set, and its Radon–Nikodym density
with respect to Lebesgue measure is dominated by `∏ f_in(x_i)` on the retained set.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

variable {C₀' : ℝ}

/-- Almost every sample noise vanishes at time `0`. -/
lemma trkH3_init0_ae_noise_zero {N : ℕ} {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (fIn : Phase → ℝ) (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1) :
    ∀ᵐ ω ∂(sampleLaw N fIn W), ∀ i : Fin N, (ω.2 i) 0 = 0 := by
  haveI : IsProbabilityMeasure (initialMeasure fIn) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hmass
  haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have h1 : ∀ᵐ w ∂(Measure.pi fun _ : Fin N => W), ∀ i : Fin N, w i 0 = 0 := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => W) i).ae
      (wiener_ae_zero hW)
  have h2 := (Measure.quasiMeasurePreserving_snd
    (μ := Measure.pi fun _ : Fin N => initialMeasure fIn)
    (ν := Measure.pi fun _ : Fin N => W)).ae h1
  simpa [sampleLaw] using h2

/-- Pointwise expression of the `α = 0` H3 weight at time `0` as the stopping indicator. -/
lemma trkH3_init0_weight_zero (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : Config n × Noise n → ℝ → Config n) (t : ℝ) (ω : Config n × Noise n) :
    Interface.trkH3_weight φ m N b M0 T E k hk 0 u Gfun mfun Z t 0 ω =
      if (0 : ℝ) < Interface.trkH3_tau φ m N b M0 T E (Z ω) then (1 : ℝ) else 0 := by
  unfold Interface.trkH3_weight Interface.trkH3_chi
  simp

/-- The `α = 0` weight is pointwise in `[0, 1]`. -/
lemma trkH3_init0_weight_bounds (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : Config n × Noise n → ℝ → Config n) (t : ℝ) (ω : Config n × Noise n) :
    0 ≤ Interface.trkH3_weight φ m N b M0 T E k hk 0 u Gfun mfun Z t 0 ω ∧
      Interface.trkH3_weight φ m N b M0 T E k hk 0 u Gfun mfun Z t 0 ω ≤ 1 := by
  rw [trkH3_init0_weight_zero]
  split_ifs <;> norm_num

set_option maxHeartbeats 800000 in
/-- The retained-set density estimate for `h_k(0)` at `α = 0`. -/
theorem trkH3_init0_hk_density_le (T C0 m κ ν : ℝ) (hT : 0 < T)
    (φ : Pos → ℝ) (b M0 : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (hD : Interface.trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (n : ℕ) (hnlo : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hnhi : (n : ℝ) ≤ (N : ℝ))
    (Z : Config n × Noise n → ℝ → Config n)
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), Interface.trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    (k : ℕ) (hk : k ≤ n)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ) (t : ℝ) :
    IsFiniteMeasure (Interface.trkH3_hk φ m N b M0 T E k hk 0 u Gfun mfun fIn W Z t 0) ∧
    (Interface.trkH3_hk φ m N b M0 T E k hk 0 u Gfun mfun fIn W Z t 0).rnDeriv
        (volume : Measure (Fin k → Phase)) ≤ᵐ[volume]
      {z : Fin k → Phase | trkH3_init0_retainedOK N M0 (fun i => (z i).1)}.indicator
        (fun z => ∏ i : Fin k, ENNReal.ofReal (fIn (z i))) := by
  classical
  haveI hWprob : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI hInitProb : IsProbabilityMeasure (initialMeasure fIn) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hD.mass
  haveI hPiInitProb : IsProbabilityMeasure (Measure.pi fun _ : Fin n => initialMeasure fIn) :=
    inferInstance
  haveI hPiNoiseProb : IsProbabilityMeasure (Measure.pi fun _ : Fin n => W) := inferInstance
  haveI hSampleProb : IsProbabilityMeasure (sampleLaw n fIn W) := by
    unfold sampleLaw
    infer_instance
  let μs : Measure (Config n × Noise n) := sampleLaw n fIn W
  let wt : Config n × Noise n → ℝ := fun ω =>
    Interface.trkH3_weight φ m N b M0 T E k hk 0 u Gfun mfun Z t 0 ω
  let μw : Measure (Config n × Noise n) := μs.withDensity (fun ω => ENNReal.ofReal (wt ω))
  let fK : Config n × Noise n → Fin k → Phase :=
    fun ω i => Z ω 0 (Fin.castLE hk i)
  let gK : Config n × Noise n → Fin k → Phase :=
    fun ω i => ω.1 (Fin.castLE hk i)
  let νk : Measure (Fin k → Phase) :=
    Interface.trkH3_hk φ m N b M0 T E k hk 0 u Gfun mfun fIn W Z t 0
  let μk : Measure (Fin k → Phase) := Measure.pi fun _ : Fin k => initialMeasure fIn
  let S : Set (Fin k → Phase) :=
    {z | trkH3_init0_retainedOK N M0 (fun i => (z i).1)}
  have hwt_bounds : ∀ ω, 0 ≤ wt ω ∧ wt ω ≤ 1 := fun ω =>
    trkH3_init0_weight_bounds φ m N b M0 T E k hk u Gfun mfun Z t ω
  have hμw_le : μw ≤ μs := by
    have hle : (fun ω => ENNReal.ofReal (wt ω)) ≤ᵐ[μs] (fun _ => (1 : ℝ≥0∞)) := by
      refine Filter.Eventually.of_forall fun ω => ?_
      have h1 : ENNReal.ofReal (wt ω) ≤ ENNReal.ofReal (1 : ℝ) :=
        ENNReal.ofReal_le_ofReal (hwt_bounds ω).2
      simpa using h1
    have h := MeasureTheory.withDensity_mono (μ := μs)
      (f := fun ω => ENNReal.ofReal (wt ω)) (g := fun _ => (1 : ℝ≥0∞)) hle
    simpa [μw, MeasureTheory.withDensity_one] using h
  have hnoise := trkH3_init0_ae_noise_zero (N := n) hD.wiener fIn hD.mass
  have hZ0 : ∀ᵐ ω ∂μs, Z ω 0 = ω.1 := by
    filter_upwards [hZ, hnoise] with ω hsol hno
    funext i
    apply Prod.ext
    · have hp := hsol.position 0 ⟨le_rfl, hT.le⟩ i
      simpa using hp
    · have hv := hsol.velocity 0 ⟨le_rfl, hT.le⟩ i
      have hni : noiseAt (ω.2 i) 0 = 0 := by
        unfold noiseAt
        simp [hno i]
      simpa [hni] using hv
  have hfg_mu_s : fK =ᵐ[μs] gK := by
    filter_upwards [hZ0] with ω hω
    funext i
    exact congrFun hω (Fin.castLE hk i)
  have hfg : fK =ᵐ[μw] gK := by
    refine Filter.Eventually.filter_mono (ae_mono hμw_le) ?_
    exact hfg_mu_s
  have hg_meas : Measurable gK := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_pi_apply (Fin.castLE hk i)).comp measurable_fst
  have hν_def : νk = μw.map fK := by
    unfold νk μw μs wt fK
    rfl
  have hν_eq : νk = μw.map gK := by
    rw [hν_def, Measure.map_congr hfg]
  have hmap_fst : μs.map Prod.fst = Measure.pi fun _ : Fin n => initialMeasure fIn := by
    unfold μs sampleLaw
    rw [Measure.map_fst_prod]
    haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin n => W) := inferInstance
    simp [measure_univ, one_smul]
  have hg0_meas : Measurable (fun z : Fin n → Phase => fun i : Fin k => z (Fin.castLE hk i)) := by
    refine measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castLE hk i)
  have hμs_map : μs.map gK = μk := by
    have hcomp : gK = (fun z : Fin n → Phase => fun i : Fin k => z (Fin.castLE hk i)) ∘ Prod.fst := by
      funext ω i
      rfl
    rw [hcomp, ← Measure.map_map hg0_meas measurable_fst, hmap_fst]
    exact VPFPChaos.Hierarchy.pi_map_castLE (initialMeasure fIn) hk
  have hν_le : νk ≤ μk := by
    rw [hν_eq, ← hμs_map]
    exact Measure.map_mono hμw_le hg_meas
  have hS_meas : MeasurableSet S := by
    have hpos : Measurable (fun z : Fin k → Phase => fun i : Fin k => (z i).1) :=
      measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
    exact (trkH3_init0_retainedOK_measurable N M0 k).preimage hpos
  have hν_Scompl : νk Sᶜ = 0 := by
    rw [hν_eq, Measure.map_apply hg_meas hS_meas.compl]
    have hA_meas : MeasurableSet (gK ⁻¹' Sᶜ) := hg_meas hS_meas.compl
    have hAe : μw (gK ⁻¹' Sᶜ) =
        ∫⁻ ω in gK ⁻¹' Sᶜ, ENNReal.ofReal (wt ω) ∂μs := by
      change (μs.withDensity (fun ω => ENNReal.ofReal (wt ω))) (gK ⁻¹' Sᶜ) = _
      rw [withDensity_apply _ hA_meas]
    rw [hAe]
    let N0 : Set (Config n × Noise n) := {ω | ¬ Z ω 0 = ω.1}
    have hN0_null : μs N0 = 0 := (MeasureTheory.ae_iff).mp hZ0
    let Nm : Set (Config n × Noise n) := toMeasurable μs N0
    have hNm_meas : MeasurableSet Nm := measurableSet_toMeasurable μs N0
    have hNm_null : μs Nm = 0 := by
      rw [show Nm = toMeasurable μs N0 from rfl, measure_toMeasurable]
      exact hN0_null
    have hN0_sub : N0 ⊆ Nm := subset_toMeasurable μs N0
    have hpt : ∀ ω, (gK ⁻¹' Sᶜ).indicator (fun ω => ENNReal.ofReal (wt ω)) ω ≤
        Nm.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      intro ω
      by_cases hNm : ω ∈ Nm
      · rw [Set.indicator_of_mem hNm]
        by_cases hA : ω ∈ gK ⁻¹' Sᶜ
        · rw [Set.indicator_of_mem hA]
          exact (ENNReal.ofReal_le_ofReal (hwt_bounds ω).2).trans_eq (by simp)
        · rw [Set.indicator_of_notMem hA]
          simp
      · rw [Set.indicator_of_notMem hNm]
        by_cases hA : ω ∈ gK ⁻¹' Sᶜ
        · have hnotN0 : ω ∉ N0 := fun h => hNm (hN0_sub h)
          have hZ0eq : Z ω 0 = ω.1 := by simpa [N0] using hnotN0
          have hMem : gK ω ∈ Sᶜ := by simpa using hA
          have hfail_g : ¬ trkH3_init0_retainedOK N M0 (fun i => (gK ω i).1) := by
            simpa only [S, Set.mem_compl_iff, Set.mem_setOf_eq] using hMem
          have hfail : ¬ trkH3_init0_retainedOK N M0
              (fun i : Fin k => (ω.1 (Fin.castLE hk i)).1) := hfail_g
          have hnoinit : ¬ Interface.trkH3_initOK N M0 (fun i => (ω.1 i).1) := by
            intro hinit
            exact hfail (trkH3_init0_retainedOK_of_initOK (X := fun i => (ω.1 i).1) hk hinit)
          have hnoinitZ : ¬ Interface.trkH3_initOK N M0 (fun i => (Z ω 0 i).1) := by
            rw [hZ0eq]
            exact hnoinit
          have htau0 : Interface.trkH3_tau φ m N b M0 T E (Z ω) = 0 := by
            unfold Interface.trkH3_tau
            rw [if_pos hnoinitZ]
          have hwt0 : wt ω = 0 := by
            change Interface.trkH3_weight φ m N b M0 T E k hk 0 u Gfun mfun Z t 0 ω = 0
            rw [trkH3_init0_weight_zero]
            simp [htau0]
          rw [Set.indicator_of_mem hA, hwt0]
          simp
        · rw [Set.indicator_of_notMem hA]
    have hInt_le : (∫⁻ ω in gK ⁻¹' Sᶜ, ENNReal.ofReal (wt ω) ∂μs) ≤
        ∫⁻ ω : Config n × Noise n, Nm.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μs := by
      rw [← lintegral_indicator hA_meas]
      exact lintegral_mono hpt
    refine le_antisymm ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
    refine hInt_le.trans ?_
    have hzero : (∫⁻ ω : Config n × Noise n,
        Nm.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μs) = 0 := by
      change (∫⁻ ω : Config n × Noise n,
        Nm.indicator (1 : Config n × Noise n → ℝ≥0∞) ω ∂μs) = 0
      rw [lintegral_indicator_one (μ := μs) hNm_meas]
      exact hNm_null
    rw [hzero]
  haveI : IsFiniteMeasure νk := by
    refine ⟨?_⟩
    exact lt_of_le_of_lt (hν_le Set.univ) (measure_lt_top μk Set.univ)
  have hμk_eq : μk = (volume : Measure (Fin k → Phase)).withDensity
      (fun z => ∏ i : Fin k, ENNReal.ofReal (fIn (z i))) :=
    trkH3_init0_pi_initialMeasure_eq fIn hD.measurable hD.mass k
  have hμk_ac : μk ≪ (volume : Measure (Fin k → Phase)) := by
    rw [hμk_eq]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have hν_ac : νk ≪ (volume : Measure (Fin k → Phase)) :=
    (Measure.absolutelyContinuous_of_le hν_le).trans hμk_ac
  have hν_with : (volume : Measure (Fin k → Phase)).withDensity (νk.rnDeriv volume) = νk :=
    Measure.withDensity_rnDeriv_eq νk volume hν_ac
  have hdens : νk.rnDeriv (volume : Measure (Fin k → Phase)) ≤ᵐ[volume]
      S.indicator (fun z : Fin k → Phase => ∏ i : Fin k, ENNReal.ofReal (fIn (z i))) := by
    let F : (Fin k → Phase) → ℝ≥0∞ := fun z =>
      ∏ i : Fin k, ENNReal.ofReal (fIn (z i))
    let G : (Fin k → Phase) → ℝ≥0∞ := fun z => S.indicator F z
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (Measure.measurable_rnDeriv νk volume) ?_
    intro s hs hfinite
    have h1 : (∫⁻ z in s, νk.rnDeriv volume z ∂volume) = νk s := by
      rw [← withDensity_apply _ hs, hν_with]
    have hsplit : νk s = νk (s ∩ S) := by
      have hsub : s \ S ⊆ Sᶜ := by
        intro z hz; exact hz.2
      have hz : νk (s \ S) = 0 := measure_mono_null hsub hν_Scompl
      have hdisj : Disjoint (s ∩ S) (s \ S) := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        exact hz2.2 hz1.2
      have hunion : (s ∩ S) ∪ (s \ S) = s := by
        ext z
        by_cases h : z ∈ S <;> simp [h]
      calc νk s = νk ((s ∩ S) ∪ (s \ S)) := by rw [hunion]
        _ = νk (s ∩ S) + νk (s \ S) :=
            measure_union hdisj (hs.diff hS_meas)
        _ = νk (s ∩ S) := by simp [hz]
    have h2 : νk (s ∩ S) ≤ μk (s ∩ S) := hν_le (s ∩ S)
    have h3 : μk (s ∩ S) = ∫⁻ z in s ∩ S, F z ∂volume := by
      rw [hμk_eq, withDensity_apply _ (hs.inter hS_meas)]
    have h4 : (∫⁻ z in s, G z ∂volume) = ∫⁻ z in s ∩ S, F z ∂volume := by
      have hG : G = S.indicator F := rfl
      rw [hG]
      have hset := setLIntegral_indicator (μ := (volume : Measure (Fin k → Phase)))
        (s := S) (t := s) hS_meas F
      simpa [Set.inter_comm] using hset
    calc (∫⁻ z in s, νk.rnDeriv volume z ∂volume)
        = νk s := h1
      _ = νk (s ∩ S) := hsplit
      _ ≤ μk (s ∩ S) := h2
      _ = ∫⁻ z in s ∩ S, F z ∂volume := h3
      _ = ∫⁻ z in s, G z ∂volume := h4.symm
  exact ⟨inferInstance, hdens⟩
