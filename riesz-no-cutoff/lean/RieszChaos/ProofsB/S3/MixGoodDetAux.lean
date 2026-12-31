module

public import RieszChaos.ProofsB.S3.MixGoodBasic
public import RieszChaos.ProofsB.S3.GoodAux
public import RieszChaos.ProofsB.S3.GoodDeterministic
public import RieszChaos.ProofsB.S3.GoodMeasure

/-!
# Deterministic force-process facts for a flat profile

Flat-profile versions of the pointwise and interval-integrability facts for
the predicted force integrand, and the decomposition of the integrated force
process.  Only nonnegativity/Schwartz bounds and continuity of the field are
used, never strict positivity.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

lemma mix_measurable_profileRieszField {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) :
    Measurable (profileRieszField α T f) := by
  classical
  have hset : MeasurableSet (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
    rw [profileTimeInterval]
    exact measurableSet_Icc.prod MeasurableSet.univ
  have hpiece := ContinuousOn.measurable_piecewise
    (f := fun p : ℝ × Pos => rieszField α f p.1 p.2)
    (g := fun _ : ℝ × Pos => (0 : Pos))
    (FlatM4.rieszField_continuousOn hα hf)
    continuousOn_const hset
  have heq : profileRieszField α T f =
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)).piecewise
        (fun p : ℝ × Pos => rieszField α f p.1 p.2) (fun _ => 0) := by
    funext p
    by_cases hp : p.1 ∈ profileTimeInterval T
    · simp [profileRieszField, hp, Set.piecewise]
    · have hp' : p ∉ profileTimeInterval T ×ˢ (Set.univ : Set Pos) := by
        intro h; exact hp h.1
      simp [profileRieszField, hp, hp', Set.piecewise]
  rw [heq]
  exact hpiece


lemma mix_measurable_predictionForceIntegrand {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (N : ℕ) (lval : ℝ) (i j k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      predictionForceIntegrand α T χ f row flow s N lval i j k p.1 p.2) := by
  classical
  have hsum := measurable_predictionForceSum α hχ row N lval flow s i j k
  have hpath := measurable_independentPath_joint (flow := flow) (s := s) (i := i)
  have hpos : Measurable (fun p : ℝ × Config N =>
      (s + p.1, position (independentPath flow.Φ s p.1 (p.2 i)))) :=
    (measurable_const.add measurable_fst).prodMk
      (continuous_fst.measurable.comp hpath)
  have hfield : Measurable (fun p : ℝ × Config N =>
      profileRieszField α T f
        (s + p.1, position (independentPath flow.Φ s p.1 (p.2 i)))) :=
    (mix_measurable_profileRieszField hα hf).comp hpos
  have hbranch : Measurable (fun p : ℝ × Config N =>
      predictionForceSum α χ row N lval flow.Φ s i j k p.1 p.2 -
        profileRieszField α T f
          (s + p.1, position (independentPath flow.Φ s p.1 (p.2 i)))) :=
    hsum.sub hfield
  have hset : MeasurableSet {p : ℝ × Config N | s + p.1 ∈ profileTimeInterval T} := by
    have h1 : Measurable (fun p : ℝ × Config N => s + p.1) :=
      measurable_const.add measurable_fst
    exact (show MeasurableSet (profileTimeInterval T) by
      rw [profileTimeInterval]; exact measurableSet_Icc).preimage h1
  have hite : Measurable (fun p : ℝ × Config N =>
      if s + p.1 ∈ profileTimeInterval T then
        predictionForceSum α χ row N lval flow.Φ s i j k p.1 p.2 -
          profileRieszField α T f
            (s + p.1, position (independentPath flow.Φ s p.1 (p.2 i)))
      else 0) :=
    Measurable.ite hset hbranch measurable_const
  simpa [predictionForceIntegrand] using hite


/-- Pointwise bound on the full-row force integrand on `[0,h]`. -/
lemma mix_predictionForceIntegrand_norm_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s r : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hr : r ∈ Set.Icc (0 : ℝ) (signH row N))
    (i : Fin N) (Z : Config N) {lval CQ CE : ℝ} (hl : 0 < lval) (hCQ : 0 ≤ CQ)
    (hCE0 : 0 ≤ CE)
    (hQb : ∀ Y W : Pos,
      ‖predictionQ α χ row N lval Y W‖ ≤ CQ * lval ^ (-2 : ℝ))
    (hCE : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ CE) :
    ‖predictionForceIntegrand α T χ f row flow s N lval i i i r Z‖ ≤
      CQ * lval ^ (-2 : ℝ) + CE := by
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hr1 : r ≤ 1 := le_trans hr.2 hh1
  have hsr : s + r ∈ profileTimeInterval T :=
    s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hP : 0 ≤ CQ * lval ^ (-2 : ℝ) :=
    mul_nonneg hCQ (Real.rpow_nonneg hl.le _)
  have hsum_bound : ‖predictionForceSum α χ row N lval flow.Φ s i i i r Z‖ ≤
      CQ * lval ^ (-2 : ℝ) := by
    unfold predictionForceSum
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnormsum : ‖∑ l ∈ predictionOmitIndex (N := N) i i i,
        predictionQ α χ row N lval
          (position (independentRel flow.Φ s r (Z i) (Z l)))
          (velocity (independentRel flow.Φ s r (Z i) (Z l)))‖ ≤
        ∑ l ∈ predictionOmitIndex (N := N) i i i, CQ * lval ^ (-2 : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      exact Finset.sum_le_sum fun l hl => hQb _ _
    calc (1 / (N : ℝ)) * ‖∑ l ∈ predictionOmitIndex (N := N) i i i,
          predictionQ α χ row N lval
            (position (independentRel flow.Φ s r (Z i) (Z l)))
            (velocity (independentRel flow.Φ s r (Z i) (Z l)))‖
        ≤ (1 / (N : ℝ)) * ∑ l ∈ predictionOmitIndex (N := N) i i i,
            CQ * lval ^ (-2 : ℝ) := by
          exact mul_le_mul_of_nonneg_left hnormsum (by positivity)
      _ = (1 / (N : ℝ)) * (((N - 1 : ℕ) : ℝ) * (CQ * lval ^ (-2 : ℝ))) := by
          rw [Finset.sum_const, predictionOmitIndex_self,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ CQ * lval ^ (-2 : ℝ) := by
          have hratio : (1 / (N : ℝ)) * ((N - 1 : ℕ) : ℝ) ≤ 1 := by
            have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
              rw [Nat.cast_sub hN]; simp
            rw [hcast]
            calc (1 / (N : ℝ)) * ((N : ℝ) - 1) = ((N : ℝ) - 1) / (N : ℝ) := by ring
              _ ≤ 1 := (div_le_one hNpos).mpr (by linarith)
          calc (1 / (N : ℝ)) * (((N - 1 : ℕ) : ℝ) * (CQ * lval ^ (-2 : ℝ)))
              = ((1 / (N : ℝ)) * ((N - 1 : ℕ) : ℝ)) * (CQ * lval ^ (-2 : ℝ)) := by ring
            _ ≤ 1 * (CQ * lval ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_right hratio hP
            _ = CQ * lval ^ (-2 : ℝ) := one_mul _
  have hfield_bound : ‖profileRieszField α T f
      (s + r, position (independentPath flow.Φ s r (Z i)))‖ ≤ CE := by
    rw [profileRieszField_eq_of_mem (p := (s + r,
      position (independentPath flow.Φ s r (Z i)))) hsr]
    exact hCE (s + r) hsr _
  have hint : predictionForceIntegrand α T χ f row flow s N lval i i i r Z =
      predictionForceSum α χ row N lval flow.Φ s i i i r Z -
        profileRieszField α T f (s + r, position (independentPath flow.Φ s r (Z i))) := by
    simp [predictionForceIntegrand, hsr]
  rw [hint]
  calc ‖predictionForceSum α χ row N lval flow.Φ s i i i r Z -
          profileRieszField α T f (s + r, position (independentPath flow.Φ s r (Z i)))‖
      ≤ ‖predictionForceSum α χ row N lval flow.Φ s i i i r Z‖ +
          ‖profileRieszField α T f (s + r, position (independentPath flow.Φ s r (Z i)))‖ :=
        norm_sub_le _ _
    _ ≤ CQ * lval ^ (-2 : ℝ) + CE := add_le_add hsum_bound hfield_bound


/-- Interval integrability of the full-row force integrand on subintervals
of `[0,h]`. -/
lemma mix_predictionForceIntegrand_intervalIntegrable {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T f)
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (i : Fin N) (Z : Config N) {lval CQ CE : ℝ} (hl : 0 < lval) (hCQ : 0 ≤ CQ)
    (hCE0 : 0 ≤ CE)
    (hQb : ∀ Y W : Pos,
      ‖predictionQ α χ row N lval Y W‖ ≤ CQ * lval ^ (-2 : ℝ))
    (hCE : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ CE)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (signH row N))
    (hb : b ∈ Set.Icc (0 : ℝ) (signH row N)) :
    IntervalIntegrable
      (fun r : ℝ => predictionForceIntegrand α T χ f row flow s N lval i i i r Z)
      volume a b := by
  have hjmeas := mix_measurable_predictionForceIntegrand
    (α := α) (T := T) (f := f) (χ := χ) hα hflat hχ row flow s N lval i i i
  have hmeas : Measurable (fun r : ℝ =>
      predictionForceIntegrand α T χ f row flow s N lval i i i r Z) := by
    have hpairm : Measurable (fun r : ℝ => (r, Z)) :=
      measurable_id.prodMk measurable_const
    exact hjmeas.comp hpairm
  have hbound : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖predictionForceIntegrand α T χ f row flow s N lval i i i r Z‖ ≤
        CQ * lval ^ (-2 : ℝ) + CE :=
    fun r hr => mix_predictionForceIntegrand_norm_le row hrow hN hs hr i Z
      hl hCQ hCE0 hQb hCE
  have hCb : 0 ≤ CQ * lval ^ (-2 : ℝ) + CE := by
    have hp : 0 ≤ lval ^ (-2 : ℝ) := Real.rpow_nonneg hl.le _
    positivity
  rcases le_total a b with hab | hba
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    haveI hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
      Real.isFiniteMeasure_restrict_Ioc a b
    refine Integrable.of_bound ?_ (CQ * lval ^ (-2 : ℝ) + CE) ?_
    · exact hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hbound r ⟨le_trans ha.1 (le_of_lt hr.1), le_trans hr.2 hb.2⟩
  · have hInt : IntervalIntegrable
        (fun r : ℝ => predictionForceIntegrand α T χ f row flow s N lval i i i r Z)
        volume b a := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hba]
      haveI hfin : IsFiniteMeasure (volume.restrict (Set.Ioc b a)) :=
        Real.isFiniteMeasure_restrict_Ioc b a
      refine Integrable.of_bound ?_ (CQ * lval ^ (-2 : ℝ) + CE) ?_
      · exact hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact hbound r ⟨le_trans hb.1 (le_of_lt hr.1), le_trans hr.2 ha.2⟩
    exact hInt.symm


lemma mix_intervalIntegrable_fieldTerm {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T f)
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
    (FlatM4.rieszField_continuousOn hα hflat).comp hpos
      (fun r hr => ⟨hsub hr, Set.mem_univ _⟩)
  have hcont' : ContinuousOn (fun r : ℝ =>
      profileRieszField α T f
        (s + r, position (independentPath flow.Φ s r z))) (Set.Icc (0 : ℝ) u) :=
    hcont.congr (fun r hr => by
      have hmem : s + r ∈ profileTimeInterval T := hsub hr
      simp [profileRieszField, hmem])
  exact hcont'.intervalIntegrable_of_Icc hu.1


lemma mix_predictionForceProcess_eq {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T f)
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
  have hint_sum : IntervalIntegrable (fun r : ℝ =>
      predictionForceSum α χ row N lval flow.Φ s i j k r Z) volume (0 : ℝ) u := by
    have hsum_int : ∀ l ∈ predictionOmitIndex (N := N) i j k,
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
  have hint_field : IntervalIntegrable (fun r : ℝ =>
      profileRieszField α T f (s + r, position (independentPath flow.Φ s r (Z i))))
      volume (0 : ℝ) u :=
    mix_intervalIntegrable_fieldTerm hα hflat row flow hT hs hu hrow hN (Z i)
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



end RieszChaos.ProofsB
