module

public import RieszChaos.Infra.TV
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RieszChaos.ProofsB

/-- Real value of the density measure `R • G` on a measurable set. -/
lemma rvs_withDensity_real {Ω : Type*} {mΩ : MeasurableSpace Ω} (G : Measure Ω)
    (R : Ω → ℝ) (hRi : Integrable R G) (hR0 : ∀ ω, 0 ≤ R ω) {s : Set Ω}
    (hs : MeasurableSet s) :
    (G.withDensity fun ω => ENNReal.ofReal (R ω)).real s = ∫ ω in s, R ω ∂G := by
  rw [measureReal_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hRi.integrableOn
      (Eventually.of_forall fun ω => hR0 ω),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun ω _ => hR0 ω)]

/-- G5 `rvs_tv`, abstract form.  For a probability measure `G` and a sub-σ-algebra `𝓕`,
with `F = R • G` (`R ≥ 0`, `∫ R dG = 1`), the paper's total variation distance between the
restrictions of `F` and `G` to `𝓕` equals `∫ (1 - E_G[R | 𝓕])₊ dG`. -/
theorem rvs_tv {Ω : Type*} (𝓕 : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (G : Measure Ω) [IsProbabilityMeasure G]
    (h𝓕 : 𝓕 ≤ mΩ) (R : Ω → ℝ) (hR : Measurable R)
    (hR0 : ∀ ω, 0 ≤ R ω) (hR1 : ∫ ω, R ω ∂G = 1) :
    @tvDistPaper Ω 𝓕 (G.trim h𝓕) ((G.withDensity fun ω => ENNReal.ofReal (R ω)).trim h𝓕)
      = ∫ ω, max (1 - condExp 𝓕 G R ω) 0 ∂G := by
  have hRi : Integrable R G := by
    by_contra h
    have := hR1
    rw [integral_undef h] at this
    norm_num at this
  have hF1 : (G.withDensity fun ω => ENNReal.ofReal (R ω)) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hRi (Eventually.of_forall fun ω => hR0 ω), hR1,
      ENNReal.ofReal_one]
  have hFp : IsProbabilityMeasure (G.withDensity fun ω => ENNReal.ofReal (R ω)) := ⟨hF1⟩
  set D : Ω → ℝ := condExp 𝓕 G R with hD
  have hDm : Measurable[𝓕] D := stronglyMeasurable_condExp.measurable
  have hDmeas : Measurable D := hDm.mono h𝓕 le_rfl
  have hDint : Integrable D G := integrable_condExp
  have hD1 : ∫ ω, D ω ∂G = 1 := by
    rw [hD, integral_condExp h𝓕, hR1]
  have hset : ∀ s, MeasurableSet[𝓕] s → ∫ ω in s, D ω ∂G = ∫ ω in s, R ω ∂G :=
    fun s hs => setIntegral_condExp h𝓕 hRi hs
  set g : Ω → ℝ := fun ω => 1 - D ω with hg
  have hgi : Integrable g G := (integrable_const 1).sub hDint
  have hgmeas : Measurable g := measurable_const.sub hDmeas
  have hg1 : ∫ ω, g ω ∂G = 0 := by
    rw [hg, integral_sub (integrable_const 1) hDint, hD1]
    simp
  have hmax : Integrable (fun ω => max (g ω) 0) G := hgi.pos_part
  have hmax' : Integrable (fun ω => max (-g ω) 0) G := hgi.neg.pos_part
  set p : ℝ := ∫ ω, max (g ω) 0 ∂G with hp
  have hp0 : 0 ≤ p := integral_nonneg fun ω => le_max_right _ _
  have hpneg : ∫ ω, max (-g ω) 0 ∂G = p := by
    have : (fun ω => max (-g ω) 0) = fun ω => max (g ω) 0 - g ω := by
      funext ω
      simp only [max_def]
      split_ifs <;> linarith
    rw [this, integral_sub hmax hgi, hg1, sub_zero]
  -- real values of the two measures on 𝓕-sets
  have hdiff : ∀ s, MeasurableSet[𝓕] s →
      (G.trim h𝓕).real s - ((G.withDensity fun ω => ENNReal.ofReal (R ω)).trim h𝓕).real s
        = ∫ ω in s, g ω ∂G := by
    intro s hs
    have hsm : MeasurableSet s := h𝓕 s hs
    have e1 : (G.trim h𝓕).real s = ∫ ω in s, (1:ℝ) ∂G := by
      rw [measureReal_def, trim_measurableSet_eq h𝓕 hs, ← measureReal_def, setIntegral_const]
      simp
    have e2 : ((G.withDensity fun ω => ENNReal.ofReal (R ω)).trim h𝓕).real s
        = ∫ ω in s, R ω ∂G := by
      rw [measureReal_def, trim_measurableSet_eq h𝓕 hs, ← measureReal_def,
        rvs_withDensity_real G R hRi hR0 hsm]
    have e3 : ∫ ω in s, g ω ∂G = ∫ ω in s, (1:ℝ) ∂G - ∫ ω in s, D ω ∂G :=
      integral_sub (integrable_const 1).integrableOn hDint.integrableOn
    rw [e1, e2, e3, hset s hs]
  have hbound : ∀ s, MeasurableSet[𝓕] s →
      |(G.trim h𝓕).real s - ((G.withDensity fun ω => ENNReal.ofReal (R ω)).trim h𝓕).real s|
        ≤ p := by
    intro s hs
    rw [hdiff s hs]
    have hsm : MeasurableSet s := h𝓕 s hs
    have A : ∫ ω in s, g ω ∂G ≤ p := by
      calc ∫ ω in s, g ω ∂G ≤ ∫ ω in s, max (g ω) 0 ∂G :=
            setIntegral_mono_on hgi.integrableOn hmax.integrableOn hsm
              fun ω _ => le_max_left _ _
        _ ≤ p := setIntegral_le_integral hmax (Eventually.of_forall fun ω => le_max_right _ _)
    have B : -∫ ω in s, g ω ∂G ≤ p := by
      rw [← integral_neg]
      calc ∫ ω in s, -g ω ∂G ≤ ∫ ω in s, max (-g ω) 0 ∂G :=
            setIntegral_mono_on hgi.neg.integrableOn hmax'.integrableOn hsm
              fun ω _ => le_max_left _ _
        _ ≤ ∫ ω, max (-g ω) 0 ∂G :=
            setIntegral_le_integral hmax' (Eventually.of_forall fun ω => le_max_right _ _)
        _ = p := hpneg
    exact abs_le.2 ⟨by linarith, A⟩
  -- the maximiser {D < 1} is 𝓕-measurable and attains p
  have hs0 : MeasurableSet[𝓕] {ω | D ω < 1} := measurableSet_lt hDm measurable_const
  have hattain : |(G.trim h𝓕).real {ω | D ω < 1}
      - ((G.withDensity fun ω => ENNReal.ofReal (R ω)).trim h𝓕).real {ω | D ω < 1}| = p := by
    rw [hdiff _ hs0]
    have h1 : ∫ ω in {ω | D ω < 1}, g ω ∂G = ∫ ω in {ω | D ω < 1}, max (g ω) 0 ∂G := by
      refine setIntegral_congr_fun (h𝓕 _ hs0) fun ω hω => ?_
      have : (0:ℝ) < g ω := by
        simp only [Set.mem_setOf_eq] at hω
        rw [hg]
        simp only
        linarith
      exact (max_eq_left this.le).symm
    have h2 : ∫ ω in {ω | D ω < 1}, max (g ω) 0 ∂G = p := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro ω hω
      simp only [Set.mem_setOf_eq, not_lt] at hω
      have : g ω ≤ 0 := by
        rw [hg]
        simp only
        linarith
      exact max_eq_right this
    rw [h1, h2, abs_of_nonneg hp0]
  -- identify the total variation with the supremum over 𝓕-sets
  have hGt : IsProbabilityMeasure (G.trim h𝓕) :=
    ⟨by rw [trim_measurableSet_eq h𝓕 (@MeasurableSet.univ Ω 𝓕)]; exact measure_univ⟩
  have hFt : IsProbabilityMeasure ((G.withDensity fun ω => ENNReal.ofReal (R ω)).trim h𝓕) :=
    ⟨by rw [trim_measurableSet_eq h𝓕 (@MeasurableSet.univ Ω 𝓕)]; exact measure_univ⟩
  rw [tvDistPaper_eq_iSup_measurableSet]
  apply le_antisymm
  · apply ciSup_le
    rintro ⟨s, hs⟩
    exact hbound s hs
  · have hbdd : BddAbove (Set.range fun s : {s : Set Ω // MeasurableSet[𝓕] s} =>
        |(G.trim h𝓕).real s.1
          - ((G.withDensity fun ω => ENNReal.ofReal (R ω)).trim h𝓕).real s.1|) := by
      refine ⟨p, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact hbound s.1 s.2
    rw [← hattain]
    exact le_ciSup hbdd ⟨{ω | D ω < 1}, hs0⟩

end RieszChaos.ProofsB
