module

public import VPFPChaos.Endgame.Setting
import VPFPChaos.Stops.Initial

/-! Initial close pairs for the original comparison sampling law. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Set
open VPFPChaos.Hierarchy VPFPChaos.Stops
open scoped NNReal ENNReal

/-- The original sampling law has a uniform cubic bound for initial pair
separation, by its product initial-position marginal. -/
theorem initial_pair_close (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts)
    (Cρ Cℓ : ℝ) :
    ∃ C : ℝ, ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, ∀ (i j : Fin S.N), i ≠ j →
      ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
        S.P {p | rd I.geom (p.1.1 i).1 (p.1.1 j).1 ≤ s} ≤ ENNReal.ofReal (C * s ^ 3) := by
  by_cases hα : 0 < α
  swap
  · exact ⟨0, fun S => (hα S.hα).elim⟩
  obtain ⟨C,hC⟩ := initial_phase_pair_probability I.geom α Mα Λ hα
  refine ⟨C,fun S i j hij s hs _ => ?_⟩
  haveI : IsProbabilityMeasure S.W := S.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have h := toSp_measurePreserving S.fIn S.N S.W
  let E : Set (Config S.N) := {z | rd I.geom (z i).1 (z j).1 ≤ s}
  have hrd : Measurable (fun z : Config S.N => rd I.geom (z i).1 (z j).1) :=
    (rd_continuous I.geom).measurable.comp (f := fun z : Config S.N => ((z i).1,(z j).1))
      ((measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_fst.comp (measurable_pi_apply j)))
  have hE : MeasurableSet E := measurableSet_le hrd measurable_const
  have hEp : MeasurableSet {p : Sp S.N | p.1.1 ∈ E} := (measurable_fst.comp measurable_fst) hE
  change S.P {p | p.1.1 ∈ E} ≤ _
  rw [CompSetting.P, ← h.map_eq, Measure.map_apply h.measurable hEp]
  have he : (toSp (N := S.N)) ⁻¹' {p | p.1.1 ∈ E} =
      ((E ×ˢ (univ : Set (Fin S.N → C(ℝ≥0, Pos)))) ×ˢ (univ : Set ℝ)) := by
    ext p; simp [toSp]
  rw [he]
  change (((Measure.pi fun _ : Fin S.N => initialMeasure S.fIn).prod
    (Measure.pi fun _ : Fin S.N => S.W)).prod (expMeasure 1))
      ((E ×ˢ univ) ×ˢ univ) ≤ _
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one]
  exact hC S.fIn S.hfIn S.N i j hij s hs


/-- Between an initial point outside the shell and a point reaching its
inner boundary there is a complete crossing on one closed subinterval.
Only continuity of the radial coordinate is needed. -/
theorem shell_crossing_interval {r : ℝ → ℝ} {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (hr : ContinuousOn r (Icc 0 t)) (hstart : 2*b < r 0) (hend : r t ≤ b) :
    ∃ a e : ℝ, 0 ≤ a ∧ a ≤ e ∧ e ≤ t ∧ r a = 2*b ∧ r e = b ∧
      ∀ s ∈ Icc a e, b ≤ r s ∧ r s ≤ 2*b := by
  let E := Icc 0 t ∩ r ⁻¹' {b}
  have hE : IsCompact E :=
    isCompact_Icc.of_isClosed_subset (hr.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hEn : E.Nonempty := by
    obtain ⟨u,hu,hur⟩ := intermediate_value_Icc' ht hr ⟨hend,by linarith⟩
    exact ⟨u,hu,mem_singleton_iff.mpr hur⟩
  obtain ⟨e,he,hmin⟩ := hE.exists_isMinOn hEn continuousOn_id
  have her : r e = b := he.2
  have he0 : 0 ≤ e := he.1.1
  have het : e ≤ t := he.1.2
  have hre : ContinuousOn r (Icc 0 e) := hr.mono (Icc_subset_Icc le_rfl het)
  let A := Icc 0 e ∩ r ⁻¹' {2*b}
  have hA : IsCompact A :=
    isCompact_Icc.of_isClosed_subset (hre.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hAn : A.Nonempty := by
    obtain ⟨u,hu,hur⟩ := intermediate_value_Icc' he0 hre ⟨by linarith, hstart.le⟩
    exact ⟨u,hu,mem_singleton_iff.mpr hur⟩
  obtain ⟨a,ha,hmax⟩ := hA.exists_isMaxOn hAn continuousOn_id
  have har : r a = 2*b := ha.2
  have ha0 : 0 ≤ a := ha.1.1
  have hae : a ≤ e := ha.1.2
  refine ⟨a,e,ha0,hae,het,har,her,fun s hs => ⟨?_,?_⟩⟩
  · by_contra! h
    have hs0 := ha0.trans hs.1
    have hst := hs.2.trans het
    obtain ⟨u,hu,hur⟩ := intermediate_value_Icc' hs0
      (hr.mono (Icc_subset_Icc le_rfl hst)) ⟨h.le,by linarith⟩
    have heu : e ≤ u := hmin ⟨⟨hu.1,hu.2.trans hst⟩,mem_singleton_iff.mpr hur⟩
    have hes : e = s := le_antisymm (heu.trans hu.2) hs.2
    linarith [congrArg r hes]
  · by_contra! h
    obtain ⟨u,hu,hur⟩ := intermediate_value_Icc' hs.2
      (hre.mono (Icc_subset_Icc (ha0.trans hs.1) le_rfl)) ⟨by linarith,h.le⟩
    have hua : u ≤ a := hmax ⟨⟨(ha0.trans hs.1).trans hu.1,hu.2⟩,mem_singleton_iff.mpr hur⟩
    have hsa : s = a := le_antisymm (hu.1.trans hua) hs.1
    linarith [congrArg r hsa]

end VPFPChaos.Endgame
