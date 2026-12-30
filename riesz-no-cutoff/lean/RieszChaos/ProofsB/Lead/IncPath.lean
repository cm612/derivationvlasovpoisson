module

public import RieszChaos.ProofsB.Lead.IncFourth
public import RieszChaos.ProofsB.Lead.IncMass
public import RieszChaos.Soft.Coefficient
public import RieszChaos.Soft.Trajectory
public import RieszChaos.ProofsB.ExactCoulombLeadingDefs

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace RieszChaos.ProofsB

open RieszChaos

lemma incBN_measurable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun Z : Config N => exactCoulombLeadingBN D N t Z) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, D.base.hT0.le⟩
  have hm : Measurable (Function.uncurry (fun z z' : Phase => -D.ops.Pkernel N 0 t z z')) :=
    ((D.ops.Pkernel_phase_contDiff N 0 h0 t ht).continuous.measurable).neg
  exact incPairAvg_measurable hm

lemma incScaled_measurable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun Z : Config N => exactCoulombLeadingScaledAt D N t Z) := by
  unfold exactCoulombLeadingScaledAt exactCoulombLeadingTerm
  exact (((incBN_measurable D N ht).add_const _).sub_const _).div_const _

lemma incScaled_continuousOn {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : T ≤ T0)
    (Z : Config N) :
    ContinuousOn (fun t => exactCoulombLeadingScaledAt D N t Z) (softTimeInterval T) := by
  have hS : softTimeInterval T ⊆ softTimeInterval T0 := Set.Icc_subset_Icc le_rfl hT
  have hB := continuousOn_exactCoulombLeadingBN D N hT Z
  have hM := (inc_mass_continuousOn D N hN).mono hS
  have hβ := (continuousOn_softBeta D.base.limiting).mono hS
  have hℓβ : ContinuousOn (fun t => softLogScale σ N * softBeta f t) (softTimeInterval T) :=
    continuousOn_const.mul hβ
  have h := ((hB.add hM).sub hℓβ).div_const (Real.sqrt (softLogScale σ N))
  unfold exactCoulombLeadingScaledAt exactCoulombLeadingTerm
  exact h

/-- **Continuity of the first leading path** on `[0,T]`, for each `N ≥ 1` and each
initial configuration `Z`. -/
theorem inc_first_continuous {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : T ≤ T0)
    (Z : Config N) :
    Continuous (fun t : softTimeInterval T => exactCoulombLeadingScaledAt D N t.1 Z) :=
  continuousOn_iff_continuous_restrict.mp (incScaled_continuousOn D hN hT Z)

lemma incInitial_continuousOn {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {M : ℝ}
    (hℓ : 0 < softLogScale σ N) (hMle : M / softLogScale σ N ≤ T0) (Z : Config N) :
    ContinuousOn (fun u => exactCoulombLeadingInitialLayerAt D N u Z) (softTimeInterval M) := by
  have hmaps : MapsTo (fun u : ℝ => u / softLogScale σ N)
      (softTimeInterval M) (softTimeInterval T0) := by
    intro u hu
    exact ⟨div_nonneg hu.1 hℓ.le, (div_le_div_of_nonneg_right hu.2 hℓ.le).trans hMle⟩
  have hdiv : ContinuousOn (fun u : ℝ => u / softLogScale σ N) (softTimeInterval M) :=
    continuousOn_id.div_const _
  have hB : ContinuousOn (fun t => exactCoulombLeadingBN D N t Z) (softTimeInterval T0) :=
    continuousOn_exactCoulombLeadingBN D N le_rfl Z
  have hM : ContinuousOn (fun t => exactCoulombLeadingMass D N t) (softTimeInterval T0) :=
    inc_mass_continuousOn D N hN
  have h := (hB.comp hdiv hmaps).add (hM.comp hdiv hmaps)
  unfold exactCoulombLeadingInitialLayerAt exactCoulombLeadingTerm
  exact h

/-- **Continuity of the second leading path** on `[0,M]`, under `ℓ_N > 0` and
`M / ℓ_N ≤ T0`. -/
theorem inc_second_continuous {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {M : ℝ}
    (hℓ : 0 < softLogScale σ N) (hMle : M / softLogScale σ N ≤ T0) (Z : Config N) :
    Continuous (fun u : softTimeInterval M => exactCoulombLeadingInitialLayerAt D N u.1 Z) :=
  continuousOn_iff_continuous_restrict.mp (incInitial_continuousOn D hN hℓ hMle Z)

/-- **Measurability of the first leading path** as a map into `C([0,T], ℝ)`, for every `N`. -/
theorem inc_first_measurable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0) (N : ℕ) :
    Measurable (fun Z : Config N => exactCoulombLeadingFirstPath D (T := T) (N := N) Z) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro x
  by_cases hP : ∀ Z : Config N,
      Continuous (fun t : softTimeInterval T => exactCoulombLeadingScaledAt D N t.1 Z)
  · have he : (fun Z : Config N => exactCoulombLeadingFirstPath D (T := T) (N := N) Z x)
        = fun Z => exactCoulombLeadingScaledAt D N x.1 Z := by
      funext Z
      rw [exactCoulombLeadingFirstPath_eq_of_continuous D (hP Z)]
      rfl
    rw [he]
    exact incScaled_measurable D N ⟨x.2.1, x.2.2.trans hT⟩
  · push_neg at hP
    obtain ⟨Z1, hZ1⟩ := hP
    have hzero : ∀ Z : Config N, exactCoulombLeadingFirstPath D (T := T) (N := N) Z = 0 := by
      intro Z
      apply exactCoulombLeadingFirstPath_eq_zero_of_not_continuous D
      intro hZ
      exact hZ1 ((exactCoulombLeadingScaled_continuous_iff D N hT Z Z1).mp hZ)
    have he : (fun Z : Config N => exactCoulombLeadingFirstPath D (T := T) (N := N) Z x)
        = fun _ => 0 := by
      funext Z
      rw [hzero Z]
      rfl
    rw [he]
    exact measurable_const

/-- **Measurability of the second leading path** as a map into `C([0,M], ℝ)`, for every `N`.
When `0 < ℓ_N` and `M / ℓ_N ≤ T0` fail the path is `0`. -/
theorem inc_second_measurable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {M : ℝ} :
    ∀ N : ℕ, Measurable (fun Z : Config N => exactCoulombLeadingSecondPath D (M := M) (N := N) Z) := by
  intro N
  by_cases hgood : 0 < softLogScale σ N ∧ M / softLogScale σ N ≤ T0
  · obtain ⟨hℓpos, hMle⟩ := hgood
    have hmem : ∀ x : softTimeInterval M, x.1 / softLogScale σ N ∈ softTimeInterval T0 := by
      intro x
      exact ⟨div_nonneg x.2.1 hℓpos.le, (div_le_div_of_nonneg_right x.2.2 hℓpos.le).trans hMle⟩
    by_cases hP : ∀ Z : Config N, Continuous
        (fun u : softTimeInterval M => exactCoulombLeadingInitialLayerAt D N u.1 Z)
    · refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
      have hx : (fun Z : Config N => exactCoulombLeadingSecondPath D (M := M) (N := N) Z x)
          = fun Z => exactCoulombLeadingInitialLayerAt D N x.1 Z := by
        funext Z
        rw [exactCoulombLeadingSecondPath_eq_of_continuous D ⟨hℓpos, hMle⟩ (hP Z)]
        rfl
      rw [hx]
      unfold exactCoulombLeadingInitialLayerAt exactCoulombLeadingTerm
      exact ((incBN_measurable D N (hmem x)).add_const _)
    · push_neg at hP
      obtain ⟨Z1, hZ1⟩ := hP
      have hzero : ∀ Z : Config N, exactCoulombLeadingSecondPath D (M := M) (N := N) Z = 0 := by
        intro Z
        apply exactCoulombLeadingSecondPath_eq_zero_of_not_continuous D
        intro hZ
        exact hZ1 ((exactCoulombLeadingInitialLayer_continuous_iff D N Z Z1 hℓpos hMle).mp hZ)
      have he : (fun Z : Config N => exactCoulombLeadingSecondPath D (M := M) (N := N) Z)
          = fun _ => 0 := by
        funext Z
        rw [hzero Z]
      rw [he]
      exact measurable_const
  · have he : (fun Z : Config N => exactCoulombLeadingSecondPath D (M := M) (N := N) Z)
        = fun _ => 0 := by
      funext Z
      rw [exactCoulombLeadingSecondPath_eq_zero_of_not_good D hgood Z]
    rw [he]
    exact measurable_const

end RieszChaos.ProofsB
