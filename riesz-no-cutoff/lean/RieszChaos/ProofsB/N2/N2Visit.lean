module

public import RieszChaos.ProofsB.N2.N2VisitCore

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal NNReal

namespace RieszChaos.N2

open RieszChaos RieszChaos.ProofsB
/-- Equal-radius two-time visit bound for the shifted flow and `f_s dz`. -/
lemma visit_two_time_shifted_real
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ s ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T,
        ∀ r' ∈ profileTimeInterval T, |r' - r| ≤ u₀ →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
          (vlasovMeasure f s).real {z : Phase |
              ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a ∧
              ‖position (Φ r' s z) - position (Φ r' s z')‖ ≤ a} ≤
            C * visitBound a |r' - r| := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := measure_initialBall_le (α := α) (T := T) hbase
  obtain ⟨C₃, hC₃0, u₀, hu₀pos, hu₀le1, hC₃⟩ := visit_ratio_two_radius_shifted hbase hframe
  set C : ℝ := max C₁ C₃ with hCdef
  have hC0 : 0 ≤ C := le_trans hC₁0 (le_max_left _ _)
  have hC₁le : C₁ ≤ C := by rw [hCdef]; exact le_max_left _ _
  have hC₃le : C₃ ≤ C := by rw [hCdef]; exact le_max_right _ _
  refine ⟨C, hC0, u₀, hu₀pos, hu₀le1, fun s hs r hr r' hr' hshort a ha ha1 z' => ?_⟩
  -- split according to the temporal ordering
  rcases le_total r r' with hle | hle
  · -- `r ≤ r'`: start frame `r`, end frame `r'`
    haveI : IsProbabilityMeasure (vlasovMeasure f r) :=
      hbase.isProbabilityMeasure_vlasovMeasure hframe hr
    have hmp : MeasurePreserving (Φ r s) (vlasovMeasure f s) (vlasovMeasure f r) :=
      measurePreserving_shifted hframe hr hs
    set z'' : Phase := Φ r s z' with hz''
    set E : Set Phase := {z : Phase |
        ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a ∧
        ‖position (Φ r' s z) - position (Φ r' s z')‖ ≤ a} with hE
    set F : Set Phase := {w : Phase |
        ‖position w - position z''‖ ≤ a ∧
        ‖position (Φ r' r w) - position (Φ r' r z'')‖ ≤ a} with hF
    have hEeq : E = (Φ r s) ⁻¹' F := by
      ext z
      simp only [hE, hF, Set.mem_ofPred_eq, Set.mem_preimage, z'']
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have hc : Φ r' r (Φ r s z) = Φ r' s z :=
          hframe.characteristics.composition r' hr' r hr s hs z
        have hc' : Φ r' r (Φ r s z') = Φ r' s z' :=
          hframe.characteristics.composition r' hr' r hr s hs z'
        rw [hc, hc']
        exact h2
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have hc : Φ r' r (Φ r s z) = Φ r' s z :=
          hframe.characteristics.composition r' hr' r hr s hs z
        have hc' : Φ r' r (Φ r s z') = Φ r' s z' :=
          hframe.characteristics.composition r' hr' r hr s hs z'
        rw [hc, hc'] at h2
        exact h2
    have hEmeas : MeasurableSet E := by
      have hc1 : Continuous (fun z : Phase => Φ r s z) := continuous_flow_shifted hframe hr hs
      have hc2 : Continuous (fun z : Phase => Φ r' s z) := continuous_flow_shifted hframe hr' hs
      have hm1 : Measurable (fun z : Phase => ‖position (Φ r s z) - position (Φ r s z')‖) :=
        (continuous_norm.comp ((continuous_fst.comp hc1).sub continuous_const)).measurable
      have hm2 : Measurable (fun z : Phase => ‖position (Φ r' s z) - position (Φ r' s z')‖) :=
        (continuous_norm.comp ((continuous_fst.comp hc2).sub continuous_const)).measurable
      exact (hm1 measurableSet_Iic).inter (hm2 measurableSet_Iic)
    have hFmeas : MeasurableSet F := by
      have hc : Continuous (fun w : Phase => Φ r' r w) := continuous_flow_shifted hframe hr' hr
      have hm1 : Measurable (fun w : Phase => ‖position w - position z''‖) :=
        (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
      have hm2 : Measurable (fun w : Phase => ‖position (Φ r' r w) - position (Φ r' r z'')‖) :=
        (continuous_norm.comp ((continuous_fst.comp hc).sub continuous_const)).measurable
      exact (hm1 measurableSet_Iic).inter (hm2 measurableSet_Iic)
    have hreal_eq : (vlasovMeasure f s).real E = (vlasovMeasure f r).real F := by
      rw [measureReal_def, measureReal_def, hEeq]
      congr 1
      exact hmp.measure_preimage hFmeas.nullMeasurableSet
    rw [hreal_eq]
    have hFsub : F ⊆ {w : Phase | ‖position w - position z''‖ ≤ a} := fun w hw => hw.1
    have hcube : (vlasovMeasure f r).real F ≤ C₁ * a ^ 3 :=
      le_trans (measureReal_mono hFsub) (hC₁ r hr a ha z'')
    have hratio_imp : |r' - r| ≠ 0 → (vlasovMeasure f r).real F ≤ C₃ * (a ^ 6 / |r' - r| ^ 3) := by
      intro hu
      have hrr : r' ≠ r := by
        intro h; subst h; simp at hu
      have h := hC₃ r hr r' hr' hrr hshort a a ha ha1 ha ha1 z''
      calc (vlasovMeasure f r).real F
          ≤ C₃ * (a ^ 3 * a ^ 3 / |r' - r| ^ 3) := h
        _ = C₃ * (a ^ 6 / |r' - r| ^ 3) := by congr 2; ring
    have hcomb := le_mul_visitBound_of_bounds (p := (vlasovMeasure f r).real F)
      (C₁ := C₁) (C₂ := C₃) (a := a) (u := |r' - r|) ha.le (abs_nonneg _) hC₁0 hC₃0
      hcube hratio_imp
    calc (vlasovMeasure f r).real F
        ≤ max C₁ C₃ * visitBound a |r' - r| := hcomb
      _ = C * visitBound a |r' - r| := by rw [hCdef]
  · -- `r' ≤ r`: start frame `r'`, end frame `r`
    haveI : IsProbabilityMeasure (vlasovMeasure f r') :=
      hbase.isProbabilityMeasure_vlasovMeasure hframe hr'
    have hmp : MeasurePreserving (Φ r' s) (vlasovMeasure f s) (vlasovMeasure f r') :=
      measurePreserving_shifted hframe hr' hs
    set z'' : Phase := Φ r' s z' with hz''
    set E : Set Phase := {z : Phase |
        ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a ∧
        ‖position (Φ r' s z) - position (Φ r' s z')‖ ≤ a} with hE
    set F : Set Phase := {w : Phase |
        ‖position w - position z''‖ ≤ a ∧
        ‖position (Φ r r' w) - position (Φ r r' z'')‖ ≤ a} with hF
    have hEeq : E = (Φ r' s) ⁻¹' F := by
      ext z
      simp only [hE, hF, Set.mem_ofPred_eq, Set.mem_preimage, z'']
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        have hc : Φ r r' (Φ r' s z) = Φ r s z :=
          hframe.characteristics.composition r hr r' hr' s hs z
        have hc' : Φ r r' (Φ r' s z') = Φ r s z' :=
          hframe.characteristics.composition r hr r' hr' s hs z'
        rw [hc, hc']
        exact h1
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        have hc : Φ r r' (Φ r' s z) = Φ r s z :=
          hframe.characteristics.composition r hr r' hr' s hs z
        have hc' : Φ r r' (Φ r' s z') = Φ r s z' :=
          hframe.characteristics.composition r hr r' hr' s hs z'
        rw [hc, hc'] at h2
        exact h2
    have hEmeas : MeasurableSet E := by
      have hc1 : Continuous (fun z : Phase => Φ r s z) := continuous_flow_shifted hframe hr hs
      have hc2 : Continuous (fun z : Phase => Φ r' s z) := continuous_flow_shifted hframe hr' hs
      have hm1 : Measurable (fun z : Phase => ‖position (Φ r s z) - position (Φ r s z')‖) :=
        (continuous_norm.comp ((continuous_fst.comp hc1).sub continuous_const)).measurable
      have hm2 : Measurable (fun z : Phase => ‖position (Φ r' s z) - position (Φ r' s z')‖) :=
        (continuous_norm.comp ((continuous_fst.comp hc2).sub continuous_const)).measurable
      exact (hm1 measurableSet_Iic).inter (hm2 measurableSet_Iic)
    have hFmeas : MeasurableSet F := by
      have hc : Continuous (fun w : Phase => Φ r r' w) := continuous_flow_shifted hframe hr hr'
      have hm1 : Measurable (fun w : Phase => ‖position w - position z''‖) :=
        (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
      have hm2 : Measurable (fun w : Phase => ‖position (Φ r r' w) - position (Φ r r' z'')‖) :=
        (continuous_norm.comp ((continuous_fst.comp hc).sub continuous_const)).measurable
      exact (hm1 measurableSet_Iic).inter (hm2 measurableSet_Iic)
    have hreal_eq : (vlasovMeasure f s).real E = (vlasovMeasure f r').real F := by
      rw [measureReal_def, measureReal_def, hEeq]
      congr 1
      exact hmp.measure_preimage hFmeas.nullMeasurableSet
    rw [hreal_eq]
    have hFsub : F ⊆ {w : Phase | ‖position w - position z''‖ ≤ a} := fun w hw => hw.1
    have hcube : (vlasovMeasure f r').real F ≤ C₁ * a ^ 3 :=
      le_trans (measureReal_mono hFsub) (hC₁ r' hr' a ha z'')
    have hratio_imp : |r' - r| ≠ 0 → (vlasovMeasure f r').real F ≤ C₃ * (a ^ 6 / |r' - r| ^ 3) := by
      intro hu
      have hrr : r ≠ r' := by
        intro h; subst h; simp at hu
      have hshort' : |r - r'| ≤ u₀ := by rwa [abs_sub_comm]
      have h := hC₃ r' hr' r hr hrr hshort' a a ha ha1 ha ha1 z''
      have hdiff : |r - r'| = |r' - r| := abs_sub_comm r r'
      rw [hdiff] at h
      calc (vlasovMeasure f r').real F
          ≤ C₃ * (a ^ 3 * a ^ 3 / |r' - r| ^ 3) := h
        _ = C₃ * (a ^ 6 / |r' - r| ^ 3) := by congr 2; ring
    have hcomb := le_mul_visitBound_of_bounds (p := (vlasovMeasure f r').real F)
      (C₁ := C₁) (C₂ := C₃) (a := a) (u := |r' - r|) ha.le (abs_nonneg _) hC₁0 hC₃0
      hcube hratio_imp
    calc (vlasovMeasure f r').real F
        ≤ max C₁ C₃ * visitBound a |r' - r| := hcomb
      _ = C * visitBound a |r' - r| := by rw [hCdef]


end RieszChaos.N2
