module

public import VPFPChaos.Tracking.H3.H3InitialZeroMain
public import VPFPChaos.Tracking.H3.H3InitialZeroMeasure
public import VPFPChaos.Tracking.H3.H3InitialZeroAux
public import VPFPChaos.Tracking.H3InitialAlpha
public import VPFPChaos.Tracking.H3SplitN
public import VPFPChaos.Tracking.H3RetSet
/-!
# Block H3: weighted marginal bound from a single-particle exponential moment
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

variable {C₀' : ℝ}
set_option maxHeartbeats 800000 in
/-- Pushforward bound for the weighted marginal `h_k(0)` from a single-particle
exponential moment bound. -/
lemma trkH3_hk_alpha_le_of_mgf
    {T C0 m κ ν : ℝ} (hT : 0 < T)
    {φ : Pos → ℝ} {b M0 : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : Interface.trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (n : ℕ) (Z : Config n × Noise n → ℝ → Config n)
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), Interface.trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    (k : ℕ) (hk : k ≤ n) (α : ℝ)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ} {t : ℝ}
    (hB : Interface.trkH3_Backward ν t E u Gfun) (ht : 0 ≤ t)
    {R : ℝ} (hRpos : 0 < R)
    (hMGF : (∫⁻ z : Phase,
        ENNReal.ofReal (Real.exp (α * (u 0 z - mfun t))) *
          ENNReal.ofReal (fIn z) ∂volume) ≤ ENNReal.ofReal R) :
    Interface.trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0 ≤
      ENNReal.ofReal (R ^ (n - k)) •
        (volume : Measure (Fin k → Phase)).withDensity
          (fun z => ENNReal.ofReal ((trkH3_init0_retS N M0 k).indicator
            (fun z : Fin k → Phase => ∏ i : Fin k, fIn (z i)) z)) := by
  classical
  have hu0_cont : Continuous (fun z : Phase => u 0 z) := by
    exact continuousOn_univ.mp (hB.contDiffOn.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun z _ => ⟨⟨le_rfl, ht⟩, Set.mem_univ z⟩))
  let Eα : Phase → ℝ := fun z => Real.exp (α * (u 0 z - mfun t))
  have hE_cont : Continuous Eα :=
    Real.continuous_exp.comp (continuous_const.mul (hu0_cont.sub continuous_const))
  have hE_meas : Measurable Eα := hE_cont.measurable
  let S : Set (Fin k → Phase) := trkH3_init0_retS N M0 k
  have hS_meas : MeasurableSet S := by
    have hpos : Measurable (fun z : Fin k → Phase => fun i : Fin k => (z i).1) :=
      measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
    exact (trkH3_init0_retainedOK_measurable N M0 k).preimage hpos
  let G : (Fin k → Phase) → ℝ := S.indicator (fun z => ∏ i : Fin k, fIn (z i))
  have hG_nn : ∀ z, 0 ≤ G z := by
    intro z
    by_cases hz : z ∈ S
    · simp only [G, Set.indicator_of_mem hz]
      exact Finset.prod_nonneg fun i _ => hD.nonneg (z i)
    · simp [G, Set.indicator_of_notMem hz]
  have hG_meas : Measurable G := by
    have hprod : Measurable (fun z : Fin k → Phase => ∏ i : Fin k, fIn (z i)) :=
      Finset.measurable_prod _ fun i _ =>
        hD.measurable.comp (measurable_pi_apply i)
    exact hprod.indicator hS_meas
  -- the initial product measure and the split projection
  let μinitn : Measure (Config n) := Measure.pi fun _ : Fin n => initialMeasure fIn
  let Wn : Measure (Noise n) := Measure.pi fun _ : Fin n => W
  haveI hWprob : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI hWnProb : IsProbabilityMeasure Wn := by unfold Wn; infer_instance
  haveI hWnSFinite : SFinite Wn := inferInstance
  let μs : Measure (Config n × Noise n) := sampleLaw n fIn W
  let proj : Config n → Fin k → Phase := fun X i => X (Fin.castLE hk i)
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castLE hk i)
  let EprodExtE : Config n → ℝ≥0∞ := fun X =>
    ∏ j : Fin n, if k ≤ (j : ℕ) then ENNReal.ofReal (Eα (X j)) else 1
  have hEprodExtE_meas : Measurable EprodExtE := by
    refine Finset.measurable_prod Finset.univ fun j _ => ?_
    by_cases hj : k ≤ (j : ℕ)
    · simp only [hj, if_true]
      exact (ENNReal.measurable_ofReal.comp hE_meas).comp (measurable_pi_apply j)
    · simp only [hj, if_false]
      exact measurable_const
  let B : Config n → ℝ≥0∞ := (proj ⁻¹' S).indicator EprodExtE
  have hB_meas : Measurable B := hEprodExtE_meas.indicator (hS_meas.preimage hproj_meas)
  let wtα : Config n × Noise n → ℝ := fun ω =>
    Interface.trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t 0 ω
  -- pointwise comparison of the weight with the initial product density
  have hwt_le_B : ∀ᵐ ω ∂μs, ENNReal.ofReal (wtα ω) ≤ B ω.1 := by
    have hZ0 := trkH3_ae_Z_zero_eq_init hT N hD n Z hZ
    filter_upwards [hZ0] with ω hω
    let X : Config n := ω.1
    have hZ0eq : Z ω 0 = X := hω
    by_cases hSX : proj X ∈ S
    · rw [show B X = EprodExtE X from by simp [B, hSX, Set.indicator_of_mem]]
      have hchi_bounds : 0 ≤ Interface.trkH3_chi φ m N b M0 T E (Z ω) 0 ∧
          Interface.trkH3_chi φ m N b M0 T E (Z ω) 0 ≤ 1 := by
        unfold Interface.trkH3_chi
        split_ifs <;> norm_num
      have hwt_eq : wtα ω =
          Interface.trkH3_chi φ m N b M0 T E (Z ω) 0 *
            Real.exp (α * (∑ j : Fin n, if k ≤ (j : ℕ) then
              (u 0 (Z ω 0 j) - mfun t) else 0)) := by
        unfold wtα Interface.trkH3_weight
        simp
      have hZ0sum : (∑ j : Fin n, if k ≤ (j : ℕ) then
            (u 0 (Z ω 0 j) - mfun t) else 0) =
          ∑ j : Fin n, if k ≤ (j : ℕ) then (u 0 (X j) - mfun t) else 0 := by
        simp [hZ0eq]
      have hwt_le_exp : wtα ω ≤
          Real.exp (α * (∑ j : Fin n, if k ≤ (j : ℕ) then
            (u 0 (X j) - mfun t) else 0)) := by
        rw [hwt_eq, hZ0sum]
        calc Interface.trkH3_chi φ m N b M0 T E (Z ω) 0 *
              Real.exp (α * ∑ j : Fin n, if k ≤ (j : ℕ) then
                (u 0 (X j) - mfun t) else 0)
            ≤ 1 * Real.exp (α * ∑ j : Fin n, if k ≤ (j : ℕ) then
                (u 0 (X j) - mfun t) else 0) :=
              mul_le_mul_of_nonneg_right hchi_bounds.2 (Real.exp_pos _).le
          _ = Real.exp (α * ∑ j : Fin n, if k ≤ (j : ℕ) then
                (u 0 (X j) - mfun t) else 0) := one_mul _
      refine (ENNReal.ofReal_le_ofReal hwt_le_exp).trans_eq ?_
      let hterm : Fin n → Phase → ℝ := fun j z =>
        if k ≤ (j : ℕ) then Eα z else 1
      have hprod_real : (∏ j : Fin n, hterm j (X j)) =
          Real.exp (α * (∑ j : Fin n, if k ≤ (j : ℕ) then
            (u 0 (X j) - mfun t) else 0)) := by
        calc (∏ j : Fin n, hterm j (X j))
            = ∏ j : Fin n, Real.exp (if k ≤ (j : ℕ) then
                α * (u 0 (X j) - mfun t) else 0) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              by_cases hj : k ≤ (j : ℕ)
              · simp [hterm, hj, Eα]
              · simp [hterm, hj]
          _ = Real.exp (∑ j : Fin n, if k ≤ (j : ℕ) then
                α * (u 0 (X j) - mfun t) else 0) := by
              rw [← Real.exp_sum]
          _ = Real.exp (α * ∑ j : Fin n, if k ≤ (j : ℕ) then
                (u 0 (X j) - mfun t) else 0) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : k ≤ (j : ℕ) <;> simp [hj]
      have hof_prod : ENNReal.ofReal (∏ j : Fin n, hterm j (X j)) =
          ∏ j : Fin n, ENNReal.ofReal (hterm j (X j)) := by
        exact ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
          (f := fun j : Fin n => hterm j (X j)) (fun j _ => by
            by_cases hj : k ≤ (j : ℕ)
            · simp only [hterm, hj, if_true, Eα]
              exact (Real.exp_pos _).le
            · simp [hterm, hj])
      have hprodE : (∏ j : Fin n, ENNReal.ofReal (hterm j (X j))) = EprodExtE X := by
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : k ≤ (j : ℕ) <;> simp [hterm, hj, EprodExtE, Eα]
      rw [← hprod_real, hof_prod, hprodE]
    · have hinit_false : ¬ Interface.trkH3_initOK N M0 (fun i => (X i).1) := by
        intro hinit
        exact hSX (trkH3_init0_retainedOK_of_initOK (X := fun i => (X i).1) hk hinit)
      have htau0 : Interface.trkH3_tau φ m N b M0 T E (Z ω) = 0 := by
        unfold Interface.trkH3_tau
        have hnf : ¬ Interface.trkH3_initOK N M0 (fun i => (Z ω 0 i).1) := by
          simpa [hZ0eq] using hinit_false
        rw [if_pos hnf]
      have hchi0 : Interface.trkH3_chi φ m N b M0 T E (Z ω) 0 = 0 := by
        unfold Interface.trkH3_chi
        simp [htau0]
      have hwt0 : wtα ω = 0 := by
        unfold wtα Interface.trkH3_weight
        simp [hchi0]
      have hB0 : B X = 0 := by
        simp [B, hSX, Set.indicator_of_notMem]
      simp [hwt0, hB0]
  -- weighted measure domination and push-forward
  let μwα : Measure (Config n × Noise n) := μs.withDensity (fun ω => ENNReal.ofReal (wtα ω))
  let μB : Measure (Config n × Noise n) := μs.withDensity (fun ω => B ω.1)
  have hμw_le : μwα ≤ μB := MeasureTheory.withDensity_mono hwt_le_B
  let fK : Config n × Noise n → Fin k → Phase :=
    fun ω i => Z ω 0 (Fin.castLE hk i)
  let gK : Config n × Noise n → Fin k → Phase :=
    fun ω i => ω.1 (Fin.castLE hk i)
  have hgK_meas : Measurable gK :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply (Fin.castLE hk i)).comp measurable_fst
  have hfg_s : fK =ᵐ[μs] gK := by
    have hZ0 := trkH3_ae_Z_zero_eq_init hT N hD n Z hZ
    filter_upwards [hZ0] with ω hω
    funext i
    exact congrFun hω (Fin.castLE hk i)
  have hfg_α : fK =ᵐ[μwα] gK := by
    have hac : μwα ≪ μs := MeasureTheory.withDensity_absolutelyContinuous _ _
    exact hac.ae_le hfg_s
  have hνα_eq : Interface.trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0 =
      μwα.map gK := by
    unfold Interface.trkH3_hk
    rw [Measure.map_congr hfg_α]
  rw [hνα_eq]
  refine (Measure.map_mono hμw_le hgK_meas).trans ?_
  -- identify the pushed measure with a marginal of the initial product measure
  have hμB_eq : μB = (μinitn.withDensity B).prod Wn := by
    have h := MeasureTheory.prod_withDensity_left (μ := μinitn) (ν := Wn)
      (f := B) hB_meas
    exact h.symm
  have hmapB : μB.map gK = (μinitn.withDensity B).map proj := by
    rw [hμB_eq]
    have hgK_comp : gK = proj ∘ Prod.fst := rfl
    rw [hgK_comp, ← Measure.map_map hproj_meas measurable_fst]
    have hfst : ((μinitn.withDensity B).prod Wn).map Prod.fst =
        μinitn.withDensity B := by
      rw [Measure.map_fst_prod]
      haveI : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
      haveI : IsProbabilityMeasure Wn := by unfold Wn; infer_instance
      simp [measure_univ, one_smul]
    rw [hfst]
  rw [hmapB]
  -- compute the marginal bound against the product measure
  let νS : Measure (Fin k → Phase) :=
    (volume : Measure (Fin k → Phase)).withDensity (fun z => ENNReal.ofReal (G z))
  have hνS_eq : νS = (volume : Measure (Fin k → Phase)).withDensity
      (fun z => (S.indicator fun z : Fin k → Phase => ∏ i : Fin k, ENNReal.ofReal (fIn (z i))) z) := by
    unfold νS G
    congr 1
    funext z
    by_cases hz : z ∈ S
    · simp only [Set.indicator_of_mem hz]
      rw [show (∏ i : Fin k, ENNReal.ofReal (fIn (z i))) =
          ENNReal.ofReal (∏ i : Fin k, fIn (z i)) from
        (ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
          (f := fun i : Fin k => fIn (z i)) (fun i _ => hD.nonneg (z i))).symm]
    · simp [Set.indicator_of_notMem hz]
  have hνS_finite : IsFiniteMeasure νS := by
    refine ⟨?_⟩
    unfold νS
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hmass : (∫⁻ z : Fin k → Phase, ENNReal.ofReal (G z)
        ∂(volume : Measure (Fin k → Phase))) ≤ 1 := by
      have hmassk : (∫⁻ z : Fin k → Phase,
          ∏ i : Fin k, ENNReal.ofReal (fIn (z i))
          ∂(volume : Measure (Fin k → Phase))) = 1 := by
        rw [trkH3_init0_lintegral_pi_prod k (fun _ x => ENNReal.ofReal (fIn x))
          (fun _ => ENNReal.measurable_ofReal.comp hD.measurable)]
        have hm : (∫⁻ x : Phase, ENNReal.ofReal (fIn x) ∂volume) = 1 := hD.mass
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hm, one_pow]
      refine (lintegral_mono_ae ?_).trans hmassk.le
      refine Filter.Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ S
      · simp only [G, Set.indicator_of_mem hz]
        rw [ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
          (f := fun i : Fin k => fIn (z i)) (fun i _ => hD.nonneg (z i))]
      · simp [G, Set.indicator_of_notMem hz]
    refine lt_of_le_of_lt hmass ?_
    simp
  -- pushforward inequality via test sets
  have hpush_le : (μinitn.withDensity B).map proj ≤ ENNReal.ofReal (R ^ (n - k)) • νS := by
    refine Measure.le_iff.2 fun A hA => ?_
    have hprojA_meas : MeasurableSet (proj ⁻¹' A) := hA.preimage hproj_meas
    have hmap_apply : ((μinitn.withDensity B).map proj) A =
        (μinitn.withDensity B) (proj ⁻¹' A) :=
      Measure.map_apply hproj_meas hA
    rw [hmap_apply]
    -- express μinitn as volume with product density
    have hμinit_eq : μinitn = (volume : Measure (Fin n → Phase)).withDensity
        (fun X => ∏ i : Fin n, ENNReal.ofReal (fIn (X i))) :=
      trkH3_init0_pi_initialMeasure_eq fIn hD.measurable hD.mass n
    let prodF : (Fin n → Phase) → ℝ≥0∞ := fun X =>
      ∏ i : Fin n, ENNReal.ofReal (fIn (X i))
    have hprodF_meas : Measurable prodF :=
      Finset.measurable_prod _ fun i _ =>
        (ENNReal.measurable_ofReal.comp hD.measurable).comp (measurable_pi_apply i)
    have hν_meas : Measurable (fun X : Config n => B X) := hB_meas
    have hμN_apply : (μinitn.withDensity B) (proj ⁻¹' A) =
        ∫⁻ X in proj ⁻¹' A, prodF X * B X
          ∂(volume : Measure (Fin n → Phase)) := by
      rw [hμinit_eq]
      rw [← MeasureTheory.withDensity_mul volume hprodF_meas hB_meas]
      rw [withDensity_apply _ hprojA_meas]
      rfl
    rw [hμN_apply]
    -- split the integral across the first k and remaining n-k coordinates
    let fL : (Fin n → Phase) → ℝ≥0∞ := fun X =>
      (proj ⁻¹' A).indicator (fun X => prodF X * B X) X
    have hfL_meas : Measurable fL :=
      (hprodF_meas.mul hB_meas).indicator hprojA_meas
    have hInt_split : (∫⁻ X in proj ⁻¹' A, prodF X * B X
          ∂(volume : Measure (Fin n → Phase))) =
        ∫⁻ z : Fin k → Phase,
          ∫⁻ y : Fin (n - k) → Phase,
            fL (trkH3_appendN hk (z, y))
            ∂(volume : Measure (Fin (n - k) → Phase))
          ∂(volume : Measure (Fin k → Phase)) := by
      rw [← lintegral_indicator hprojA_meas (fun X => prodF X * B X)]
      exact trkH3_lintegral_appendN hk fL hfL_meas
    rw [hInt_split]
    -- pointwise in z: evaluate the y integral
    let hsingle : Phase → ℝ≥0∞ := fun x => ENNReal.ofReal (fIn x) * ENNReal.ofReal (Eα x)
    have hsingle_meas : Measurable hsingle :=
      (ENNReal.measurable_ofReal.comp hD.measurable).mul
        (ENNReal.measurable_ofReal.comp hE_meas)
    have hsingle_int : (∫⁻ x : Phase, hsingle x ∂volume) ≤ ENNReal.ofReal R := by
      have hcomm : (∫⁻ x : Phase, hsingle x ∂volume) =
          ∫⁻ x : Phase, ENNReal.ofReal (Real.exp (α * (u 0 x - mfun t))) *
            ENNReal.ofReal (fIn x) ∂volume := by
        refine lintegral_congr fun x => ?_
        simp only [hsingle, Eα]
        ac_rfl
      exact hcomm.trans_le hMGF
    have hrow_le : ∀ z : Fin k → Phase,
        (∫⁻ y : Fin (n - k) → Phase, fL (trkH3_appendN hk (z, y))
            ∂(volume : Measure (Fin (n - k) → Phase))) ≤
          (ENNReal.ofReal R) ^ (n - k) *
            ENNReal.ofReal ((A.indicator G) z) := by
      intro z
      by_cases hzA : z ∈ A
      · have hGA : (A.indicator G) z = G z := Set.indicator_of_mem hzA G
        rw [hGA]
        by_cases hzS : z ∈ S
        · -- factor the exterior integral
          let gz : (Fin (n - k) → Phase) → ℝ≥0∞ := fun y =>
            ∏ i : Fin (n - k), hsingle (y i)
          have hrow_eq : (∫⁻ y : Fin (n - k) → Phase, fL (trkH3_appendN hk (z, y))
                ∂(volume : Measure (Fin (n - k) → Phase))) =
              (∏ i : Fin k, ENNReal.ofReal (fIn (z i))) *
                (∫⁻ y : Fin (n - k) → Phase, gz y
                  ∂(volume : Measure (Fin (n - k) → Phase))) := by
            have hpoint : ∀ y : Fin (n - k) → Phase,
                fL (trkH3_appendN hk (z, y)) =
                  (∏ i : Fin k, ENNReal.ofReal (fIn (z i))) * gz y := by
              intro y
              have hprojz : proj (trkH3_appendN hk (z, y)) = z := by
                funext i
                exact trkH3_appendN_castLE hk z y i
              have hmem : trkH3_appendN hk (z, y) ∈ proj ⁻¹' A ↔ z ∈ A := by
                simp [proj, hprojz]
              have hmemS : trkH3_appendN hk (z, y) ∈ proj ⁻¹' S ↔ z ∈ S := by
                simp [proj, hprojz]
              have hL : fL (trkH3_appendN hk (z, y)) =
                  prodF (trkH3_appendN hk (z, y)) * B (trkH3_appendN hk (z, y)) := by
                simp only [fL, Set.indicator_of_mem (hmem.mpr hzA)]
              rw [hL]
              have hprod_split := trkH3_prod_appendN hk
                (fun x : Phase => ENNReal.ofReal (fIn x)) z y
              have hBval : B (trkH3_appendN hk (z, y)) =
                  ∏ j : Fin (n - k), ENNReal.ofReal (Eα (y j)) := by
                simp only [B, Set.indicator_of_mem (hmemS.mpr hzS), EprodExtE]
                have h := trkH3_prod_appendN_ite hk
                  (fun x : Phase => ENNReal.ofReal (Eα x)) z y
                exact h
              simp only [prodF]
              rw [hprod_split, hBval]
              simp only [gz, hsingle, Finset.prod_mul_distrib]
              ac_rfl
            rw [lintegral_congr hpoint]
            rw [lintegral_const_mul _ (by
              refine Finset.measurable_prod Finset.univ fun i _ => ?_
              exact hsingle_meas.comp (measurable_pi_apply i))]
          have hgz_int : (∫⁻ y : Fin (n - k) → Phase, gz y
              ∂(volume : Measure (Fin (n - k) → Phase))) =
              (∫⁻ x : Phase, hsingle x ∂volume) ^ (n - k) := by
            have := trkH3_init0_lintegral_pi_prod (n - k)
              (fun _ x => hsingle x) (fun _ => hsingle_meas)
            simpa [gz] using this
          rw [hrow_eq, hgz_int]
          have hpow_le : (∫⁻ x : Phase, hsingle x ∂volume) ^ (n - k) ≤
              (ENNReal.ofReal R) ^ (n - k) :=
            pow_le_pow_left' hsingle_int (n - k)
          have hGval : ENNReal.ofReal (G z) =
              ∏ i : Fin k, ENNReal.ofReal (fIn (z i)) := by
            simp only [G, Set.indicator_of_mem hzS]
            exact ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
              (f := fun i : Fin k => fIn (z i)) (fun i _ => hD.nonneg (z i))
          rw [hGval]
          calc (∏ i : Fin k, ENNReal.ofReal (fIn (z i))) *
                (∫⁻ x : Phase, hsingle x ∂volume) ^ (n - k)
              ≤ (∏ i : Fin k, ENNReal.ofReal (fIn (z i))) *
                  (ENNReal.ofReal R) ^ (n - k) :=
                mul_le_mul_of_nonneg_left hpow_le bot_le
            _ = (ENNReal.ofReal R) ^ (n - k) *
                  (∏ i : Fin k, ENNReal.ofReal (fIn (z i))) := mul_comm _ _
        · -- z outside S gives G z = 0 and B vanishes on the appendN fibre
          have hpoint_zero : ∀ y : Fin (n - k) → Phase,
              fL (trkH3_appendN hk (z, y)) = 0 := by
            intro y
            have hprojz : proj (trkH3_appendN hk (z, y)) = z := by
              funext i
              exact trkH3_appendN_castLE hk z y i
            have hmemS : trkH3_appendN hk (z, y) ∈ proj ⁻¹' S ↔ z ∈ S := by
              simp [proj, hprojz]
            have hnotS : trkH3_appendN hk (z, y) ∉ proj ⁻¹' S :=
              fun h => hzS (hmemS.mp h)
            have hBzero : B (trkH3_appendN hk (z, y)) = 0 := by
              simp [B, Set.indicator_of_notMem hnotS]
            have hmemA : trkH3_appendN hk (z, y) ∈ proj ⁻¹' A := by
              show proj (trkH3_appendN hk (z, y)) ∈ A
              rw [hprojz]
              exact hzA
            have hL : fL (trkH3_appendN hk (z, y)) =
                prodF (trkH3_appendN hk (z, y)) * B (trkH3_appendN hk (z, y)) := by
              simp only [fL, Set.indicator_of_mem hmemA]
            rw [hL, hBzero, mul_zero]
          rw [lintegral_congr hpoint_zero, lintegral_zero]
          rw [show G z = 0 from by simp [G, Set.indicator_of_notMem hzS]]
          simp
      · -- z outside A: fL vanishes
        have hpoint_zero : ∀ y : Fin (n - k) → Phase,
            fL (trkH3_appendN hk (z, y)) = 0 := by
          intro y
          have hprojz : proj (trkH3_appendN hk (z, y)) = z := by
            funext i
            exact trkH3_appendN_castLE hk z y i
          have hnot : trkH3_appendN hk (z, y) ∉ proj ⁻¹' A := by
            simp [proj, hprojz, hzA]
          simp only [fL, Set.indicator_of_notMem hnot]
        rw [lintegral_congr hpoint_zero, lintegral_zero]
        simp [Set.indicator_of_notMem hzA]
    -- integrate the z rows and identify with the scalar multiple of νS
    have hrow_bound_int : (∫⁻ z : Fin k → Phase,
          ∫⁻ y : Fin (n - k) → Phase, fL (trkH3_appendN hk (z, y))
            ∂(volume : Measure (Fin (n - k) → Phase))
          ∂(volume : Measure (Fin k → Phase))) ≤
        ∫⁻ z : Fin k → Phase,
          (ENNReal.ofReal R) ^ (n - k) * ENNReal.ofReal ((A.indicator G) z)
          ∂(volume : Measure (Fin k → Phase)) := by
      refine lintegral_mono fun z => hrow_le z
    have hRpow : (ENNReal.ofReal R) ^ (n - k) = ENNReal.ofReal (R ^ (n - k)) := by
      rw [ENNReal.ofReal_pow (le_of_lt hRpos)]
    have hGind_meas : Measurable (fun z : Fin k → Phase => ENNReal.ofReal ((A.indicator G) z)) :=
      ENNReal.measurable_ofReal.comp (hG_meas.indicator hA)
    have hrhs : (∫⁻ z : Fin k → Phase,
          (ENNReal.ofReal R) ^ (n - k) * ENNReal.ofReal ((A.indicator G) z)
          ∂(volume : Measure (Fin k → Phase))) =
        ENNReal.ofReal (R ^ (n - k)) * νS A := by
      unfold νS
      rw [withDensity_apply _ hA]
      rw [hRpow, lintegral_const_mul _ hGind_meas]
      congr 1
      have hind : (fun z : Fin k → Phase => ENNReal.ofReal ((A.indicator G) z)) =
          A.indicator (fun z => ENNReal.ofReal (G z)) := by
        funext z
        by_cases hz : z ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz]
      rw [hind, lintegral_indicator hA]
    have hscalar_apply : (ENNReal.ofReal (R ^ (n - k)) • νS) A =
        ENNReal.ofReal (R ^ (n - k)) * νS A := rfl
    rw [hscalar_apply, ← hrhs]
    exact hrow_bound_int
  exact hpush_le

end VPFPChaos.Tracking.H3
