module

public import RieszChaos.ProofsB.S3.GoodAux
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measure identities and the pair quantities of `eq:good`

The pair majorant `predictionHPair`, the pair force `predictionForcePair`,
its conditional mean and the pushforward/Fubini identities used in the
proof of `prediction_good_probability`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

/-! ## Product law and flow pushforward -/

lemma productLaw_eq_pi (f : ℝ → Phase → ℝ) (s : ℝ) (N : ℕ) :
    productLaw f s N = Measure.pi (fun _ : Fin N => vlasovMeasure f s) := rfl

lemma continuousOn_flow_left {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hchar : IsVlasovCharacteristicFamily α T f Φ) :
    ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
  hchar.contDiffOn.continuousOn

lemma continuousOn_flow_right {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hchar : IsVlasovCharacteristicFamily α T f Φ) :
    ContinuousOn (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
  hchar.contDiffOn_backward.continuousOn

lemma continuous_flow_fixed_left {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hchar : IsVlasovCharacteristicFamily α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun z : Phase => Φ t 0 z) := by
  have hmap : Continuous (fun z : Phase => (t, z)) := continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn (fun z : Phase => Φ t 0 z) (Set.univ : Set Phase) :=
    (continuousOn_flow_left hchar).comp hmap.continuousOn
      (fun z _ => ⟨ht, Set.mem_univ z⟩)
  simpa using hcomp

lemma continuous_flow_fixed_right {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hchar : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Continuous (fun z : Phase => Φ 0 s z) := by
  have hmap : Continuous (fun z : Phase => (s, z)) := continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn (fun z : Phase => Φ 0 s z) (Set.univ : Set Phase) :=
    (continuousOn_flow_right hchar).comp hmap.continuousOn
      (fun z _ => ⟨hs, Set.mem_univ z⟩)
  simpa using hcomp

lemma measurePreserving_flow_ts {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (hT : 0 < T) {s t : ℝ} (hs : s ∈ profileTimeInterval T)
    (ht : t ∈ profileTimeInterval T) :
    MeasurePreserving (fun z => Φ t s z) (vlasovMeasure f s) (vlasovMeasure f t) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hcomp : MeasurePreserving (fun z => Φ t 0 (Φ 0 s z))
      (vlasovMeasure f s) (vlasovMeasure f t) :=
    (hframe.pushes_measure t ht).comp (hframe.pushes_measure_backward s hs)
  have hcont : Continuous (fun z : Phase => Φ t s z) := by
    have h1 : Continuous (fun z => Φ 0 s z) :=
      continuous_flow_fixed_right hframe.characteristics hs
    have h2 : Continuous (fun z => Φ t 0 z) :=
      continuous_flow_fixed_left hframe.characteristics ht
    have heq : (fun z : Phase => Φ t 0 (Φ 0 s z)) = fun z => Φ t s z := by
      funext z
      exact hframe.characteristics.composition t ht 0 h0 s hs z
    rw [← heq]
    exact h2.comp h1
  refine hcomp.congr hcont.measurable ?_
  filter_upwards with z
  exact hframe.characteristics.composition t ht 0 h0 s hs z

lemma integral_comp_flow_ts {α T : ℝ} {f : ℝ → Phase → ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (hT : 0 < T) {s t : ℝ} (hs : s ∈ profileTimeInterval T)
    (ht : t ∈ profileTimeInterval T) {g : Phase → E}
    (hg : AEStronglyMeasurable g (vlasovMeasure f t)) :
    ∫ z, g (Φ t s z) ∂(vlasovMeasure f s) = ∫ y, g y ∂(vlasovMeasure f t) := by
  have hmp := measurePreserving_flow_ts hframe hT hs ht
  rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm

/-! ## Pair quantities -/

/-- The pair majorant `H^{\ell}_{zz'}` of `eq:good` (TeX 1329). -/
noncomputable def predictionHPair (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) : ℝ :=
  (signH row N / (N : ℝ)) *
    ∫ u in (0 : ℝ)..(signH row N),
      predictionM row N lval
        (position (independentRel Φ s u z z'))
        (velocity (independentRel Φ s u z z'))

/-- The integrated single-summand force `(1/N) ∫_0^u Q_l` along the
independent relative path. -/
noncomputable def predictionForcePair (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (N : ℕ) (lval : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (u : ℝ)
    (z z' : Phase) : Pos :=
  (1 / (N : ℝ)) •
    ∫ r in (0 : ℝ)..u,
      predictionQ α χ row N lval
        (position (independentRel Φ s r z z'))
        (velocity (independentRel Φ s r z z'))

/-- The field integral `∫_0^u E_{s+r}(X^0(r)) dr` along an independent path. -/
noncomputable def predictionFieldIntegral (α T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (u : ℝ) (z : Phase) : Pos :=
  ∫ r in (0 : ℝ)..u,
    profileRieszField α T f (s + r, position (independentPath Φ s r z))

lemma predictionH_eq_hpair (row : ScalesRow) (N : ℕ) (lval : ℝ)
    {α T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (i k : Fin N) (Z : Config N) :
    predictionH row N lval flow.Φ s i k Z =
      predictionHPair row N lval flow.Φ s (Z i) (Z k) := rfl

lemma predictionForcePair_eq (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    {T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (u : ℝ) (z z' : Phase) :
    predictionForcePair α χ row N lval flow.Φ s u z z' =
      (1 / (N : ℝ)) •
        ∫ r in (0 : ℝ)..u,
          predictionQ α χ row N lval
            (position (independentRel flow.Φ s r z z'))
            (velocity (independentRel flow.Φ s r z z')) := rfl

/-- The conditional mean of one summand of the integrated force under
`vlasovMeasure f s`. -/
noncomputable def predictionForcePairMean (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (N : ℕ) (lval : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (u : ℝ)
    (μ : Measure Phase) (z : Phase) : Pos :=
  ∫ z' : Phase, predictionForcePair α χ row N lval Φ s u z z' ∂μ

/-- Centring of one summand of the integrated force. -/
noncomputable def predictionCenteredForcePair (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (N : ℕ) (lval : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (u : ℝ)
    (μ : Measure Phase) (z z' : Phase) : Pos :=
  predictionForcePair α χ row N lval Φ s u z z' -
    predictionForcePairMean α χ row N lval Φ s u μ z

/-! ## Measurability of the pair quantities -/

lemma measurable_independentRel_phase {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (z z' : Phase) :
    Measurable (fun u : ℝ => independentRel flow.Φ s u z z') := by
  have h1 : Measurable (fun u : ℝ => independentPath flow.Φ s u z) := by
    have hmap : Measurable (fun u : ℝ => ((s + u, s), z)) :=
      ((measurable_const.add measurable_id).prodMk measurable_const).prodMk measurable_const
    exact flow.measurable.comp hmap
  have h2 : Measurable (fun u : ℝ => independentPath flow.Φ s u z') := by
    have hmap : Measurable (fun u : ℝ => ((s + u, s), z')) :=
      ((measurable_const.add measurable_id).prodMk measurable_const).prodMk measurable_const
    exact flow.measurable.comp hmap
  exact h1.sub h2

lemma measurable_independentRel_phasepair {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) :
    Measurable (fun p : ℝ × (Phase × Phase) =>
      independentRel flow.Φ s p.1 p.2.1 p.2.2) := by
  have harg : Measurable (fun p : ℝ × (Phase × Phase) =>
      (((s + p.1, s), p.2.1), p.2.2)) := by
    have hts : Measurable (fun p : ℝ × (Phase × Phase) => (s + p.1, s)) :=
      (measurable_const.add measurable_fst).prodMk measurable_const
    have hz1 : Measurable (fun p : ℝ × (Phase × Phase) => p.2.1) :=
      measurable_fst.comp measurable_snd
    have hz2 : Measurable (fun p : ℝ × (Phase × Phase) => p.2.2) :=
      measurable_snd.comp measurable_snd
    exact ((hts.prodMk hz1).prodMk hz2)
  -- build from two independentPath measurabilities instead
  have h1 : Measurable (fun p : ℝ × (Phase × Phase) =>
      independentPath flow.Φ s p.1 p.2.1) := by
    have hmap : Measurable (fun p : ℝ × (Phase × Phase) =>
        ((s + p.1, s), p.2.1)) := by
      have hts : Measurable (fun p : ℝ × (Phase × Phase) => (s + p.1, s)) :=
        (measurable_const.add measurable_fst).prodMk measurable_const
      exact hts.prodMk (measurable_fst.comp measurable_snd)
    exact flow.measurable.comp hmap
  have h2 : Measurable (fun p : ℝ × (Phase × Phase) =>
      independentPath flow.Φ s p.1 p.2.2) := by
    have hmap : Measurable (fun p : ℝ × (Phase × Phase) =>
        ((s + p.1, s), p.2.2)) := by
      have hts : Measurable (fun p : ℝ × (Phase × Phase) => (s + p.1, s)) :=
        (measurable_const.add measurable_fst).prodMk measurable_const
      exact hts.prodMk (measurable_snd.comp measurable_snd)
    exact flow.measurable.comp hmap
  exact h1.sub h2

lemma measurable_predictionHPair (row : ScalesRow) (N : ℕ) (lval : ℝ)
    {α T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f) (s : ℝ) :
    Measurable (fun p : Phase × Phase => predictionHPair row N lval flow.Φ s p.1 p.2) := by
  have hrel := measurable_independentRel_phasepair (flow := flow) (s := s)
  have hpair : Measurable (fun p : ℝ × (Phase × Phase) =>
      (position (independentRel flow.Φ s p.1 p.2.1 p.2.2),
       velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) :=
    (measurable_fst.comp hrel).prodMk (measurable_snd.comp hrel)
  have hM := (measurable_predictionM row N lval).comp hpair
  have hint := measurable_intervalIntegral_zero
    (f := fun (r : ℝ) (q : Phase × Phase) =>
      predictionM row N lval
        (position (independentRel flow.Φ s r q.1 q.2))
        (velocity (independentRel flow.Φ s r q.1 q.2))) hM
  have hmap : Measurable (fun q : Phase × Phase => (signH row N, q)) :=
    measurable_const.prodMk measurable_id
  have hmul := (hint.comp hmap).const_mul (signH row N / (N : ℝ))
  simpa [predictionHPair] using hmul

lemma measurable_predictionForcePair (α : ℝ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s u : ℝ) :
    Measurable (fun q : Phase × Phase =>
      predictionForcePair α χ row N lval flow.Φ s u q.1 q.2) := by
  have hrel := measurable_independentRel_phasepair (flow := flow) (s := s)
  have hpair : Measurable (fun p : ℝ × (Phase × Phase) =>
      (position (independentRel flow.Φ s p.1 p.2.1 p.2.2),
       velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) :=
    (measurable_fst.comp hrel).prodMk (measurable_snd.comp hrel)
  have hQ := (measurable_predictionQ (α := α) hχ row N lval).comp hpair
  have hint := measurable_intervalIntegral_zero
    (f := fun (r : ℝ) (q : Phase × Phase) =>
      predictionQ α χ row N lval
        (position (independentRel flow.Φ s r q.1 q.2))
        (velocity (independentRel flow.Φ s r q.1 q.2))) hQ
  have hmap : Measurable (fun q : Phase × Phase => (u, q)) :=
    measurable_const.prodMk measurable_id
  have hcomp := hint.comp hmap
  have hsm := hcomp.const_smul (1 / (N : ℝ))
  exact hsm

lemma measurable_predictionForcePairMean (α : ℝ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s u : ℝ) (μ : Measure Phase) [SFinite μ] :
    Measurable (fun z : Phase =>
      predictionForcePairMean α χ row N lval flow.Φ s u μ z) := by
  have hpair := measurable_predictionForcePair α hχ row N lval flow s u
  have h := (StronglyMeasurable.integral_prod_right'
    (f := fun q : Phase × Phase =>
      predictionForcePair α χ row N lval flow.Φ s u q.1 q.2) (ν := μ)
    hpair.stronglyMeasurable).measurable
  simpa [predictionForcePairMean] using h

lemma measurable_predictionCenteredForcePair (α : ℝ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s u : ℝ) (μ : Measure Phase) [SFinite μ] :
    Measurable (fun q : Phase × Phase =>
      predictionCenteredForcePair α χ row N lval flow.Φ s u μ q.1 q.2) := by
  have hpair := measurable_predictionForcePair α hχ row N lval flow s u
  have hmean := measurable_predictionForcePairMean α hχ row N lval flow s u μ
  have h : Measurable (fun q : Phase × Phase =>
      predictionForcePair α χ row N lval flow.Φ s u q.1 q.2 -
        predictionForcePairMean α χ row N lval flow.Φ s u μ q.1) :=
    hpair.sub (hmean.comp measurable_fst)
  simpa [predictionCenteredForcePair] using h

/-! ## Continuity in the offset and decomposition of the force process -/

lemma continuousOn_independentPath_u {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hchar : IsVlasovCharacteristicFamily α T f Φ)
    (hT : 0 < T) {s : ℝ} (hs : s ∈ profileTimeInterval T) (z : Phase) :
    ContinuousOn (fun u : ℝ => independentPath Φ s u z)
      ((fun u : ℝ => s + u) ⁻¹' profileTimeInterval T) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hmap : Continuous (fun u : ℝ => (s + u, Φ 0 s z)) :=
    (continuous_const.add continuous_id).prodMk continuous_const
  have hbase : ContinuousOn (fun u : ℝ => Φ (s + u) 0 (Φ 0 s z))
      ((fun u : ℝ => s + u) ⁻¹' profileTimeInterval T) :=
    (continuousOn_flow_left hchar).comp hmap.continuousOn
      (fun u hu => ⟨hu, Set.mem_univ _⟩)
  refine hbase.congr (fun u hu => ?_)
  exact (hchar.composition (s + u) hu 0 h0 s hs z).symm

lemma continuousOn_independentRel_u {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hchar : IsVlasovCharacteristicFamily α T f Φ)
    (hT : 0 < T) {s : ℝ} (hs : s ∈ profileTimeInterval T) (z z' : Phase) :
    ContinuousOn (fun u : ℝ => independentRel Φ s u z z')
      ((fun u : ℝ => s + u) ⁻¹' profileTimeInterval T) :=
  (continuousOn_independentPath_u hchar hT hs z).sub
    (continuousOn_independentPath_u hchar hT hs z')

lemma intervalIntegrable_forceSummand {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (flow : IndependentVlasovFlow α T f) (hT : 0 < T) {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (z z' : Phase) :
    IntervalIntegrable (fun r : ℝ =>
      predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))) volume (0 : ℝ) u := by
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hmono : Set.Icc (0 : ℝ) u ⊆ (fun r : ℝ => s + r) ⁻¹' profileTimeInterval T := by
    intro r hr
    have hu1 : r ≤ 1 := le_trans hr.2 (le_trans hu.2 hh1)
    exact s_add_mem_profileTimeInterval hs ⟨hr.1, hu1⟩
  have hrel : ContinuousOn (fun r : ℝ => independentRel flow.Φ s r z z')
      (Set.Icc (0 : ℝ) u) :=
    (continuousOn_independentRel_u flow.characteristic hT
      (profileTimeInterval_subset hs) z z').mono hmono
  have hpair : ContinuousOn (fun r : ℝ =>
      (position (independentRel flow.Φ s r z z'),
       velocity (independentRel flow.Φ s r z z'))) (Set.Icc (0 : ℝ) u) := by
    have h1 : ContinuousOn (fun r : ℝ =>
        position (independentRel flow.Φ s r z z')) (Set.Icc (0 : ℝ) u) :=
      (continuous_fst.comp_continuousOn hrel)
    have h2 : ContinuousOn (fun r : ℝ =>
        velocity (independentRel flow.Φ s r z z')) (Set.Icc (0 : ℝ) u) :=
      (continuous_snd.comp_continuousOn hrel)
    exact h1.prodMk h2
  have hcont := (continuous_predictionQ (α := α) hχ row N lval).comp_continuousOn hpair
  exact hcont.intervalIntegrable_of_Icc hu.1

lemma intervalIntegrable_forceSummand_vec {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (flow : IndependentVlasovFlow α T f) (hT : 0 < T) {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (z z' : Phase) :
    IntervalIntegrable (fun r : ℝ =>
      (1 / (N : ℝ)) • predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))) volume (0 : ℝ) u :=
  (intervalIntegrable_forceSummand hχ row N lval flow hT hs hu hrow hN z z').smul (1 / (N : ℝ))

lemma intervalIntegrable_fieldTerm {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (hα : IsRieszExponent α) (hbase : C2Profile α T f)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (hT : 0 < T) {s u : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (z : Phase) :
    IntervalIntegrable (fun r : ℝ =>
      profileRieszField α T f
        (s + r, position (independentPath flow.Φ s r z))) volume (0 : ℝ) u := by
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hsub : Set.Icc (0 : ℝ) u ⊆ (fun r : ℝ => s + r) ⁻¹' profileTimeInterval T := by
    intro r hr
    have hu1 : r ≤ 1 := le_trans hr.2 (le_trans hu.2 hh1)
    exact s_add_mem_profileTimeInterval hs ⟨hr.1, hu1⟩
  have hpath := (continuousOn_independentPath_u flow.characteristic hT
    (profileTimeInterval_subset hs) z).mono hsub
  have hpos : ContinuousOn (fun r : ℝ =>
      (s + r, position (independentPath flow.Φ s r z))) (Set.Icc (0 : ℝ) u) := by
    have h1 : ContinuousOn (fun r : ℝ => s + r) (Set.Icc (0 : ℝ) u) :=
      (continuous_const.add continuous_id).continuousOn
    have h2 : ContinuousOn (fun r : ℝ =>
        position (independentPath flow.Φ s r z)) (Set.Icc (0 : ℝ) u) :=
      continuous_fst.comp_continuousOn hpath
    exact h1.prodMk h2
  have hcont : ContinuousOn (fun r : ℝ =>
      rieszField α f (s + r) (position (independentPath flow.Φ s r z)))
      (Set.Icc (0 : ℝ) u) :=
    (RieszChaos.ProofsB.rieszField_continuousOn hα hbase).comp hpos
      (fun r hr => ⟨hsub hr, Set.mem_univ _⟩)
  have hcont' : ContinuousOn (fun r : ℝ =>
      profileRieszField α T f
        (s + r, position (independentPath flow.Φ s r z))) (Set.Icc (0 : ℝ) u) :=
    hcont.congr (fun r hr => by
      have hmem : s + r ∈ profileTimeInterval T := hsub hr
      simp [profileRieszField, hmem])
  exact hcont'.intervalIntegrable_of_Icc hu.1

lemma intervalIntegrable_forceIntegrand_components {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hbase : C2Profile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (flow : IndependentVlasovFlow α T f) (hT : 0 < T) {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (i j k : Fin N) (Z : Config N) :
    IntervalIntegrable (fun r : ℝ =>
      predictionForceSum α χ row N lval flow.Φ s i j k r Z) volume (0 : ℝ) u ∧
    IntervalIntegrable (fun r : ℝ =>
      profileRieszField α T f
        (s + r, position (independentPath flow.Φ s r (Z i)))) volume (0 : ℝ) u := by
  constructor
  · have hsum_int : ∀ l ∈ predictionOmitIndex (N := N) i j k,
        IntervalIntegrable (fun r : ℝ =>
          (1 / (N : ℝ)) • predictionQ α χ row N lval
            (position (independentRel flow.Φ s r (Z i) (Z l)))
            (velocity (independentRel flow.Φ s r (Z i) (Z l)))) volume (0 : ℝ) u := by
      intro l _
      exact intervalIntegrable_forceSummand_vec hχ row N lval flow hT hs hu hrow hN (Z i) (Z l)
    have hsum0 := IntervalIntegrable.sum (predictionOmitIndex (N := N) i j k) hsum_int
    have hsum : IntervalIntegrable (fun r : ℝ =>
        ∑ l ∈ predictionOmitIndex (N := N) i j k,
          (1 / (N : ℝ)) • predictionQ α χ row N lval
            (position (independentRel flow.Φ s r (Z i) (Z l)))
            (velocity (independentRel flow.Φ s r (Z i) (Z l)))) volume (0 : ℝ) u := by
      convert hsum0 using 1
      ext r
      simp [Finset.sum_apply]
    simpa [predictionForceSum, Finset.smul_sum] using hsum
  · exact intervalIntegrable_fieldTerm hα hbase row flow hT hs hu hrow hN (Z i)

/-- Decomposition of the integrated force process into the sum of the
single-summand pair forces and the field integral. -/
lemma predictionForceProcess_eq {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (hα : IsRieszExponent α) (hbase : C2Profile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (hT : 0 < T)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (lval : ℝ) (i j k : Fin N) (Z : Config N) :
    predictionForceProcess α T χ f row flow s N lval i j k u Z =
      (∑ l ∈ predictionOmitIndex (N := N) i j k,
        predictionForcePair α χ row N lval flow.Φ s u (Z i) (Z l))
      - predictionFieldIntegral α T f flow.Φ s u (Z i) := by
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hcomp := intervalIntegrable_forceIntegrand_components hα hbase hχ row N lval
    flow hT hs hu hrow hN i j k Z
  obtain ⟨hint_sum, hint_field⟩ := hcomp
  let Fsum : ℝ → Pos := fun r => predictionForceSum α χ row N lval flow.Φ s i j k r Z
  let Ffield : ℝ → Pos := fun r =>
    profileRieszField α T f (s + r, position (independentPath flow.Φ s r (Z i)))
  have hcongr : Set.EqOn
      (fun r : ℝ => predictionForceIntegrand α T χ f row flow s N lval i j k r Z)
      (fun r : ℝ => Fsum r - Ffield r) (Set.uIcc (0 : ℝ) u) := by
    intro r hr
    rw [Set.uIcc_of_le hu.1] at hr
    have hr1 : r ≤ 1 := le_trans hr.2 (le_trans hu.2 hh1)
    have hmem : s + r ∈ profileTimeInterval T :=
      s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
    simp [predictionForceIntegrand, hmem, Fsum, Ffield]
  rw [predictionForceProcess, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub hint_sum hint_field]
  congr 1
  -- integral of the empirical force sum
  have hpiece : ∀ l ∈ predictionOmitIndex (N := N) i j k,
      IntervalIntegrable (fun r : ℝ =>
        (1 / (N : ℝ)) • predictionQ α χ row N lval
          (position (independentRel flow.Φ s r (Z i) (Z l)))
          (velocity (independentRel flow.Φ s r (Z i) (Z l)))) volume (0 : ℝ) u :=
    fun l _ => intervalIntegrable_forceSummand_vec hχ row N lval flow hT hs hu hrow hN (Z i) (Z l)
  have h1 : (∫ r in (0 : ℝ)..u, Fsum r) =
      ∫ r in (0 : ℝ)..u, ∑ l ∈ predictionOmitIndex (N := N) i j k,
        (1 / (N : ℝ)) • predictionQ α χ row N lval
          (position (independentRel flow.Φ s r (Z i) (Z l)))
          (velocity (independentRel flow.Φ s r (Z i) (Z l))) := by
    apply intervalIntegral.integral_congr
    intro r _
    simp [Fsum, predictionForceSum, Finset.smul_sum]
  rw [h1, intervalIntegral.integral_finsetSum (fun l hl => hpiece l hl)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [predictionForcePair]

end RieszChaos
