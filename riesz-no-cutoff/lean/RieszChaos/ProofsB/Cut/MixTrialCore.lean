module

public import RieszChaos.ProofsB.Cut.MixEnvelope

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 620000 in
/-- Package a transported mixture and its generating flow into a trial.
Both the sampling measure and phase score use the mixture. -/
theorem cut_mix_trial_of_frame {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hT : 0 < T) (hm : CutMixture α T g Φ F)
    (hΦ : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    (hflow : IsVlasovFrame α T g Φ)
    (hc : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2))
    (hMP : ∀ t ∈ profileTimeInterval T, MeasurePreserving (Φ 0 t) (volume : Measure Phase) volume)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow}
    (hrow : IsSignScaleRow row) (hd : (row.d:ℝ) ≤ 2-α)
    {S : (N : ℕ) → ℝ → Config N → Config N} (hS : ∀ N, IsRieszParticleFlow α (S N)) :
    ∃ D : CutTrial, D.α = α ∧ D.T = T ∧ D.g = g ∧ D.flow.Φ = Φ ∧ D.F = F ∧
      D.χ = χ ∧ D.row = row ∧ D.S = S ∧
      CutMixture D.α D.T D.g D.flow.Φ D.F ∧ ∀ N, D.a N = velocityScore (D.F N) := by
  obtain ⟨G,hp,hSmooth,hI,hMass,_,_,_,hF⟩ := hm.mixture
  have h0 : 0 ∈ profileTimeInterval T := ⟨le_rfl,by linarith⟩
  have hg₀ : IsProbabilityMeasure (vlasovMeasure g 0) := by
    constructor
    rw [vlasovMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hm.classical.integrable 0 h0)
        (ae_of_all _ (hm.nonnegative 0 h0)),hm.mass,ENNReal.ofReal_one]
  have hEq (N : ℕ) (t : ℝ) (ht : t ∈ profileTimeInterval T) :
      F N t = fun z => (1-cut_mix_rate N)*g t z+cut_mix_rate N*G (Φ 0 t z) :=
    funext fun z => hF N t z ht
  have hmeas (N : ℕ) (t : ℝ) (ht : t ∈ profileTimeInterval T) : Measurable (F N t) := by
    rw [hEq N t ht]
    exact (measurable_const.mul (hm.schwartz.contDiff t ht).continuous.measurable).add
      (measurable_const.mul (hSmooth.continuous.measurable.comp (hMP t ht).measurable))
  have hprob (N : ℕ) (t : ℝ) (ht : t ∈ profileTimeInterval T) :
      IsProbabilityMeasure (vlasovMeasure (F N) t) := by
    let η := cut_mix_rate N
    have hη : 0 ≤ η := le_min (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h1η : 0 ≤ 1-η :=
      sub_nonneg.mpr ((min_le_left _ _ : η ≤ (1:ℝ)/2).trans (by norm_num))
    have hGI : Integrable (fun z => G (Φ 0 t z)) := (hMP t ht).integrable_comp_of_integrable hI
    have hG1 : (∫ z, G (Φ 0 t z)) = 1 := by
      have hmap := lintegral_map (μ := (volume : Measure Phase))
        (ENNReal.measurable_ofReal.comp hSmooth.continuous.measurable) (hMP t ht).measurable
      rw [(hMP t ht).map_eq] at hmap
      change (∫⁻ z, ENNReal.ofReal (G z)) = ∫⁻ z, ENNReal.ofReal (G (Φ 0 t z)) at hmap
      apply ENNReal.ofReal_eq_one.mp
      rw [ofReal_integral_eq_lintegral_ofReal hGI (ae_of_all _ fun z => (hp _).le), ← hmap,
        ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun z => (hp z).le),
        hMass,ENNReal.ofReal_one]
    have hgI := hm.classical.integrable t ht
    let _ := hflow.isProbabilityMeasure_vlasovMeasure hg₀ ht
    have hg1 : (∫ z : Phase, g t z) = 1 := by
      have h := measure_univ (μ := vlasovMeasure g t)
      rw [vlasovMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hgI (ae_of_all _ (hm.nonnegative t ht))] at h
      exact ENNReal.ofReal_eq_one.mp h
    have hI : Integrable (F N t) := by
      rw [hEq N t ht]
      exact (hgI.const_mul (1-η)).add (hGI.const_mul η)
    have hnn (z : Phase) : 0 ≤ F N t z := by
      rw [hEq N t ht]
      exact add_nonneg (mul_nonneg h1η (hm.nonnegative t ht z))
        (mul_nonneg hη (hp _).le)
    have ht1 : (∫ z : Phase, F N t z) = 1 := by
      rw [hEq N t ht]
      change (∫ z, (1-η)*g t z+η*G (Φ 0 t z)) = 1
      rw [integral_add (hgI.const_mul _) (hGI.const_mul _),integral_const_mul,
        integral_const_mul,hg1,hG1]
      ring
    constructor
    rw [vlasovMeasure,withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ,← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hnn),ht1,ENNReal.ofReal_one]
  let D : CutTrial := {
    α := α
    T := T
    g := g
    F := F
    a := fun N => velocityScore (F N)
    χ := χ
    row := row
    flow := ⟨Φ,hflow.characteristics,hc⟩
    S := S
    hα := hα
    hrow := hrow
    hd := hd
    hχ := hχ
    hS := hS
    hT := hT
    meas := fun N _ t ht => hmeas N t ht
    prob := fun N _ t ht => hprob N t ht
    frame := hflow
    clamped := hΦ
    regime := Or.inr ⟨hm,Or.inl fun _ => rfl⟩ }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hm,fun _ => rfl⟩

end RieszChaos.ProofsB
