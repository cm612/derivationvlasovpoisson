module

public import RieszChaos.ProofsB.S11.Fields.M3Base

/-!
# m3 S11 integrability: good-term measurability and domination
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Globally measurable extension of the cutoff and joint measurability -/

noncomputable def m3_transEtaExt (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (u : ℝ) : ℝ :=
  1 - smoothExtend χ (u / (20 * signm row N))

lemma m3_transEtaExt_eq {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    m3_transEtaExt χ row N u = transEta χ row N u := by
  unfold m3_transEtaExt transEta
  have hm : 0 < signm row N := signm_pos row hN
  have hden : 0 ≤ 20 * signm row N := by positivity
  rw [smoothExtend_eq_chi_of_nonneg hχ (div_nonneg hu hden)]

lemma m3_measurable_transEtaExt {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) :
    Measurable (fun u : ℝ => m3_transEtaExt χ row N u) := by
  unfold m3_transEtaExt
  have hχm : Measurable (smoothExtend χ) :=
    (contDiff_smoothExtend hχ).continuous.measurable
  have hdiv : Measurable (fun u : ℝ => u / (20 * signm row N)) :=
    measurable_id.div_const _
  exact measurable_const.sub (hχm.comp hdiv)

lemma m3_measurable_predictedPath_joint
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hχ : SmoothCutoff χ) (i j k : Fin N) :
    Measurable (fun p : Config N × ℝ =>
      predictedPath α χ row flow.Φ n s N i j k p.2 p.1) := by
  have h := measurable_predictedPath (α := α) (χ := χ) hχ row
    flow.measurable n s N i j k
  exact h.comp measurable_swap

lemma m3_measurable_predRelPos_joint
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hχ : SmoothCutoff χ) (i j : Fin N) :
    Measurable (fun p : Config N × ℝ =>
      predRelPos χ row flow n s N i j p.2 p.1) := by
  unfold predRelPos
  have hi : Measurable (fun p : Config N × ℝ =>
      position (predictedPath α χ row flow.Φ n s N i j i p.2 p.1)) :=
    (continuous_fst.measurable).comp (m3_measurable_predictedPath_joint (χ := χ) hχ i j i)
  have hj : Measurable (fun p : Config N × ℝ =>
      position (predictedPath α χ row flow.Φ n s N i j j p.2 p.1)) :=
    (continuous_fst.measurable).comp (m3_measurable_predictedPath_joint (χ := χ) hχ i j j)
  exact hi.sub hj

lemma m3_measurable_derivFactor_joint
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (i j : Fin N) :
    Measurable (fun p : Config N × ℝ =>
      derivFactor row N p.2 (predRelPos χ row flow n s N i j p.2 p.1)) := by
  have hY := m3_measurable_predRelPos_joint (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N) hχ i j
  have htk3 : Measurable (fun p : Config N × ℝ =>
      truncKernel row N 3 (predRelPos χ row flow n s N i j p.2 p.1)) :=
    (m2_measurable_truncKernel row N hN 3).comp hY
  have htk2 : Measurable (fun p : Config N × ℝ =>
      truncKernel row N 2 (predRelPos χ row flow n s N i j p.2 p.1)) :=
    (m2_measurable_truncKernel row N hN 2).comp hY
  have hfun : (fun p : Config N × ℝ =>
      derivFactor row N p.2 (predRelPos χ row flow n s N i j p.2 p.1)) =
      fun p : Config N × ℝ =>
        p.2 * truncKernel row N 3 (predRelPos χ row flow n s N i j p.2 p.1) +
          truncKernel row N 2 (predRelPos χ row flow n s N i j p.2 p.1) := by
    funext p
    rfl
  rw [hfun]
  exact (measurable_snd.mul htk3).add htk2

/-! ## Extended good term and its exact domination -/

noncomputable def m3_goodTermExt (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (A : Config N → ℝ) (Z : Config N) : ℝ :=
  goodInd α T f χ flow s N Z *
    ((1 - m3_transEtaExt χ row N u * switchCij χ row N i j Z) *
      (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z))

lemma m3_measurable_goodTermExt
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hN : 1 ≤ N) (i j : Fin N) {A : Config N → ℝ} (hA : Measurable A) :
    Measurable (fun p : Config N × ℝ =>
      m3_goodTermExt α T f χ row flow n s N i j p.2 A p.1) := by
  unfold m3_goodTermExt
  have hgood : MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z} :=
    measurableSet_predictionGood 1 hα hbase.toC2 hχ flow hs N
  have hg : Measurable (fun p : Config N × ℝ =>
      goodInd α T f χ flow s N p.1) :=
    (m3_goodInd_measurable hgood).comp measurable_fst
  have hcut : Measurable (fun p : Config N × ℝ =>
      1 - m3_transEtaExt χ row N p.2 * switchCij χ row N i j p.1) := by
    refine measurable_const.sub ?_
    exact ((m3_measurable_transEtaExt hχ row N).comp measurable_snd).mul
      ((m3_measurable_switchCij hχ row hN i j).comp measurable_fst)
  have hD := m3_measurable_derivFactor_joint (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N) hχ hN i j
  have hA' : Measurable (fun p : Config N × ℝ => A p.1) := hA.comp measurable_fst
  exact hg.mul (hcut.mul (hD.mul hA'))

lemma m3_goodTermExt_nonneg_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (i j : Fin N) {A : Config N → ℝ} (hA0 : ∀ Z, 0 ≤ A Z)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (Z : Config N) :
    0 ≤ m3_goodTermExt α T f χ row flow n s N i j u A Z ∧
      m3_goodTermExt α T f χ row flow n s N i j u A Z ≤
        (signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
            (signA row N) ^ (-2 + (row.d : ℝ))) * A Z := by
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  let M : ℝ := signH row N * c1 + c2
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hH0 hc10) hc20
  have hg := m3_goodInd_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
    (flow := flow) (s := s) (N := N) Z
  have hEt := m3_transEtaExt_eq hχ row hN hu.1
  have hcut := m3_oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
  rw [← hEt] at hcut
  have hD0 : 0 ≤ derivFactor row N u
      (predRelPos χ row flow n s N i j u Z) :=
    m3_derivFactor_nonneg row hN hu.1 _
  have hDle : derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤
      u * c1 + c2 := m2_derivFactor_le hrow hN hu.1 _
  have hDM : derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤ M := by
    calc derivFactor row N u (predRelPos χ row flow n s N i j u Z)
        ≤ u * c1 + c2 := hDle
      _ ≤ signH row N * c1 + c2 := by
          linarith [mul_le_mul_of_nonneg_right hu.2 hc10]
      _ = M := rfl
  have hAZ := hA0 Z
  unfold m3_goodTermExt
  constructor
  · exact mul_nonneg hg.1 (mul_nonneg hcut.1 (mul_nonneg hD0 hAZ))
  · have hprod0 : 0 ≤ derivFactor row N u
        (predRelPos χ row flow n s N i j u Z) * A Z :=
      mul_nonneg hD0 hAZ
    have hmul1 : (1 - m3_transEtaExt χ row N u * switchCij χ row N i j Z) *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z) ≤
        1 * (M * A Z) := by
      refine mul_le_mul hcut.2 ?_ hprod0 (by positivity)
      exact mul_le_mul_of_nonneg_right hDM hAZ
    have hmul2 : goodInd α T f χ flow s N Z *
        ((1 - m3_transEtaExt χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z)) ≤
        1 * (1 * (M * A Z)) := by
      refine mul_le_mul hg.2 hmul1 (mul_nonneg hcut.1 hprod0) (by positivity)
    simpa [M, c1, c2, one_mul] using hmul2

/-! ## Generic interval integrability of a dominated parameter integral -/

lemma m3_intervalIntegrable_inner_of_dom
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {F : X → ℝ → ℝ} {A : X → ℝ} {H M : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hF : Measurable (fun p : X × ℝ => F p.1 p.2))
    (hAint : Integrable A μ) (hAnn : ∀ x, 0 ≤ A x)
    (hbound : ∀ u ∈ Set.Ioc (0 : ℝ) H, ∀ x, 0 ≤ F x u ∧ F x u ≤ M * A x) :
    IntervalIntegrable (fun u : ℝ => ∫ x, F x u ∂μ) volume 0 H := by
  have hFx : ∀ u ∈ Set.Ioc (0 : ℝ) H,
      Integrable (fun x : X => F x u) μ := by
    intro u hu
    have hAu : Integrable (fun x : X => M * A x) μ := hAint.const_mul M
    have hFmeas : Measurable (fun x : X => F x u) :=
      hF.comp (measurable_id.prodMk measurable_const)
    refine hAu.mono' hFmeas.aestronglyMeasurable ?_
    filter_upwards with x
    have h0 := (hbound u hu x).1
    have hle := (hbound u hu x).2
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hle
  have hsm : StronglyMeasurable (fun u : ℝ => ∫ x, F x u ∂μ) := by
    have hFsm : StronglyMeasurable
        (Function.uncurry (fun (x : X) (u : ℝ) => F x u)) :=
      hF.stronglyMeasurable
    exact hFsm.integral_prod_left (μ := μ)
  have hsm_ae : AEStronglyMeasurable (fun u : ℝ => ∫ x, F x u ∂μ)
      (volume.restrict (Set.Ioc (0 : ℝ) H)) :=
    hsm.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hbound_ae : ∀ᵐ u ∂volume.restrict (Set.Ioc (0 : ℝ) H),
      ‖∫ x, F x u ∂μ‖ ≤ M * ∫ x, A x ∂μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h0 : 0 ≤ ∫ x, F x u ∂μ :=
      integral_nonneg fun x => (hbound u hu x).1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    calc ∫ x, F x u ∂μ ≤ ∫ x, M * A x ∂μ :=
          integral_mono (hFx u hu) (hAint.const_mul M) fun x =>
            (hbound u hu x).2
      _ = M * ∫ x, A x ∂μ := integral_const_mul M A
  have hC0 : 0 ≤ M * ∫ x, A x ∂μ := mul_nonneg hM (integral_nonneg hAnn)
  exact m3_intervalIntegrable_of_bound hH hsm_ae hC0 hbound_ae


lemma m3_intervalIntegrable_goodTerm
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hN : 1 ≤ N) (i j : Fin N) {A : Config N → ℝ}
    (hAmeas : Measurable A)
    (hAint : Integrable A (productLaw f s N)) (hA0 : ∀ Z, 0 ≤ A Z) :
    IntervalIntegrable (fun u : ℝ =>
      ∫ Z : Config N, goodTerm α T f χ row flow n s N i j u A Z
        ∂(productLaw f s N)) volume 0 (signH row N) := by
  classical
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hprob_v : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := hprob_v
  have hprob : IsProbabilityMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  haveI : IsProbabilityMeasure (productLaw f s N) := hprob
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  let M : ℝ := signH row N * c1 + c2
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hH0 hc10) hc20
  have hFmeas := m3_measurable_goodTermExt (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N)
    hbase hχ hrow hα hs hN i j hAmeas
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N), ∀ Z : Config N,
      0 ≤ m3_goodTermExt α T f χ row flow n s N i j u A Z ∧
        m3_goodTermExt α T f χ row flow n s N i j u A Z ≤ M * A Z := by
    intro u hu Z
    have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨le_of_lt hu.1, hu.2⟩
    have h := m3_goodTermExt_nonneg_le (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N)
      hχ hrow hN i j hA0 huIcc Z
    simpa [M, c1, c2] using h
  have hIntExt : IntervalIntegrable (fun u : ℝ =>
      ∫ Z : Config N, m3_goodTermExt α T f χ row flow n s N i j u A Z
        ∂(productLaw f s N)) volume 0 (signH row N) :=
    m3_intervalIntegrable_inner_of_dom (μ := productLaw f s N)
      (F := fun Z u => m3_goodTermExt α T f χ row flow n s N i j u A Z)
      (A := A) (H := signH row N) (M := M)
      hH0 hM0 hFmeas hAint hA0 hbound
  refine hIntExt.congr_uIoo ?_
  intro u hu
  have hmin : min (0 : ℝ) (signH row N) = 0 := min_eq_left hH0
  have hlt : 0 < u := by
    have := hu.1
    rw [hmin] at this
    exact this
  have hu0 : 0 ≤ u := le_of_lt hlt
  have hEt := m3_transEtaExt_eq hχ row hN hu0
  refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
  unfold m3_goodTermExt goodTerm
  rw [hEt]

end RieszChaos.ProofsB.S11
