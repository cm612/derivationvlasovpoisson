module

public import VPFPChaos.Tracking.H3MGFSupport
public import VPFPChaos.Tracking.MeasureRnDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Block H3: density comparison from a single-particle exponential moment

This translates the push-forward bound `trkH3_hk_alpha_le_of_mgf` into the
almost-everywhere density bound used by the H3 initial estimate.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

variable {C₀' : ℝ}

set_option maxHeartbeats 800000 in
/-- The `α`-weighted density at time `0` is bounded by `R ^ (n - k)` times the
retained-set initial density whenever the single-particle exponential moment
is at most `R`. -/
lemma trkH3_hdens_alpha_of_mgf_le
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
    ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0 z ≤
        R ^ (n - k) * ((trkH3_init0_retS N M0 k).indicator
          (fun z : Fin k → Phase => ∏ i : Fin k, fIn (z i)) z) := by
  classical
  let S : Set (Fin k → Phase) := trkH3_init0_retS N M0 k
  let G : (Fin k → Phase) → ℝ := S.indicator (fun z => ∏ i : Fin k, fIn (z i))
  have hS_meas : MeasurableSet S := by
    have hpos : Measurable (fun z : Fin k → Phase => fun i : Fin k => (z i).1) :=
      measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
    exact (trkH3_init0_retainedOK_measurable N M0 k).preimage hpos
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
  let νS : Measure (Fin k → Phase) :=
    (volume : Measure (Fin k → Phase)).withDensity (fun z => ENNReal.ofReal (G z))
  have hle := trkH3_hk_alpha_le_of_mgf (φ := φ) (b := b) (M0 := M0) (N := N)
    (T := T) (C0 := C0) (m := m) (κ := κ) (ν := ν) hT hD n Z hZ k hk α
    (u := u) (Gfun := Gfun) (mfun := mfun) (t := t) hB ht hRpos hMGF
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
  have hRpowpos : (0 : ℝ) < R ^ (n - k) := pow_pos hRpos _
  have hrE_ne0 : ENNReal.ofReal (R ^ (n - k)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hRpowpos
  have hrE_ne_top : ENNReal.ofReal (R ^ (n - k)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hkα_finite : IsFiniteMeasure
      (Interface.trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0) := by
    refine ⟨?_⟩
    have hle_univ := hle Set.univ
    have hlt : (ENNReal.ofReal (R ^ (n - k)) • νS) Set.univ < ⊤ := by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hrE_ne_top) (measure_lt_top νS Set.univ)
    exact lt_of_le_of_lt hle_univ hlt
  haveI : IsFiniteMeasure
      (Interface.trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0) := hkα_finite
  haveI : IsFiniteMeasure νS := hνS_finite
  have hrn_le := trkH3_rnDeriv_le_of_le_sigma
    (μ := Interface.trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0)
    (ν := νS) (κ := (volume : Measure (Fin k → Phase)))
    hrE_ne0 hrE_ne_top hle
  have hνS_rn : νS.rnDeriv (volume : Measure (Fin k → Phase)) =ᵐ[volume]
      fun z => ENNReal.ofReal (G z) :=
    Measure.rnDeriv_withDensity (volume : Measure (Fin k → Phase))
      (ENNReal.measurable_ofReal.comp hG_meas)
  have hα_rn : (Interface.trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0).rnDeriv
        (volume : Measure (Fin k → Phase)) ≤ᵐ[volume]
      fun z => ENNReal.ofReal (R ^ (n - k) * G z) := by
    filter_upwards [hrn_le, hνS_rn] with z hz1 hz2
    calc (Interface.trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0).rnDeriv volume z
        ≤ ENNReal.ofReal (R ^ (n - k)) * νS.rnDeriv volume z := hz1
      _ = ENNReal.ofReal (R ^ (n - k)) * ENNReal.ofReal (G z) := by rw [hz2]
      _ = ENNReal.ofReal (R ^ (n - k) * G z) := by
          rw [ENNReal.ofReal_mul hRpowpos.le]
  filter_upwards [hα_rn] with z hz
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
  rwa [ENNReal.toReal_ofReal (mul_nonneg hRpowpos.le (hG_nn z))] at hto

end VPFPChaos.Tracking.H3
