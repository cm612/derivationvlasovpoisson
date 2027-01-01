module

public import VPFPChaos.Tracking.X2.OmegaEstimates
public import VPFPChaos.Infra.Wiener.MaxBound
public import VPFPChaos.Infra.ODE.OnePath

/-!
# X2: the pathwise majorant of the maximal reference speed

For a canonical sample `ω`, the reference velocity `(γ (ω.1 i, ω.2 i) t).2` is bounded by
`|V_i(0)| + C0 T + sqrt (2 ν) oscSup w_i`, using `IsData.field_le`,
`IsRef.velocity`, `wiener_ae_zero` and `oscSup`.  This file defines the measurable majorants
`trkX2_maxInitVel`, `trkX2_maxOsc`, `trkX2_refReal`, `trkX2_refMajorant` and proves the
almost-everywhere pointwise domination of `trkX2_refSpeed` by `trkX2_refMajorant`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The maximal initial velocity `max_i |V_i(0)|` of a canonical sample. -/
noncomputable def trkX2_maxInitVel {N : ℕ} (ω : Config N × Noise N) : ℝ :=
  ⨆ i : Fin N, ‖(ω.1 i).2‖

/-- The maximal Wiener oscillation `max_i sup_{t≤T} |w_i(t)|` (with `w_i(0) = 0`). -/
noncomputable def trkX2_maxOsc (T : ℝ) {N : ℕ} (ω : Config N × Noise N) : ℝ :=
  ⨆ i : Fin N, oscSup 0 T.toNNReal (ω.2 i)

/-- Real-valued majorant of the maximal reference speed. -/
noncomputable def trkX2_refReal (C0 T ν : ℝ) {N : ℕ} (ω : Config N × Noise N) : ℝ :=
  trkX2_maxInitVel ω + C0 * T + Real.sqrt (2 * ν) * trkX2_maxOsc T ω

/-- Nonnegative measurable majorant of the maximal reference speed, as an `ℝ≥0∞`. -/
noncomputable def trkX2_refMajorant (C0 T ν : ℝ) {N : ℕ} (ω : Config N × Noise N) : ℝ≥0∞ :=
  ENNReal.ofReal (trkX2_refReal C0 T ν ω)

/-- The maximal initial velocity is measurable. -/
lemma trkX2_measurable_maxInitVel {N : ℕ} :
    Measurable (trkX2_maxInitVel (N := N)) := by
  classical
  unfold trkX2_maxInitVel
  refine Measurable.iSup (fun i => ?_)
  have h1 : Measurable (fun ω : Config N × Noise N => ω.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  exact (continuous_norm.measurable).comp
    ((measurable_snd (α := Pos) (β := Pos)).comp h1)

/-- The maximal Wiener oscillation is measurable. -/
lemma trkX2_measurable_maxOsc (T : ℝ) {N : ℕ} :
    Measurable (trkX2_maxOsc T (N := N)) := by
  classical
  unfold trkX2_maxOsc
  refine Measurable.iSup (fun i => ?_)
  have h2 : Measurable (fun ω : Config N × Noise N => ω.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (measurable_oscSup 0 T.toNNReal).comp h2

/-- The real majorant is measurable. -/
lemma trkX2_measurable_refReal (C0 T ν : ℝ) {N : ℕ} :
    Measurable (trkX2_refReal C0 T ν (N := N)) := by
  unfold trkX2_refReal
  exact (trkX2_measurable_maxInitVel.add measurable_const).add
    (measurable_const.mul (trkX2_measurable_maxOsc T))

/-- The `ℝ≥0∞` majorant is measurable. -/
lemma trkX2_measurable_refMajorant (C0 T ν : ℝ) {N : ℕ} :
    Measurable (trkX2_refMajorant C0 T ν (N := N)) :=
  ENNReal.measurable_ofReal.comp (trkX2_measurable_refReal C0 T ν)

/-- The real majorant is nonnegative under `C0 ≥ 0`, `T ≥ 0` and `N ≥ 1`. -/
lemma trkX2_refReal_nonneg {C0 T ν : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hC0 : 0 ≤ C0) (hT : 0 ≤ T) (ω : Config N × Noise N) :
    0 ≤ trkX2_refReal C0 T ν ω := by
  classical
  unfold trkX2_refReal
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hinit : 0 ≤ trkX2_maxInitVel ω := by
    have h1 : ‖(ω.1 ⟨0, by omega⟩).2‖ ≤ trkX2_maxInitVel ω := by
      unfold trkX2_maxInitVel
      exact le_ciSup (Set.finite_range (fun i : Fin N => ‖(ω.1 i).2‖)).bddAbove
        ⟨0, by omega⟩
    exact le_trans (norm_nonneg _) h1
  have hosc : 0 ≤ trkX2_maxOsc T ω := by
    have h1 : oscSup 0 T.toNNReal (ω.2 ⟨0, by omega⟩) ≤ trkX2_maxOsc T ω := by
      unfold trkX2_maxOsc
      exact le_ciSup (Set.finite_range
        (fun i : Fin N => oscSup 0 T.toNNReal (ω.2 i))).bddAbove ⟨0, by omega⟩
    exact le_trans (oscSup_nonneg _ _ _) h1
  have hsq : 0 ≤ Real.sqrt (2 * ν) := Real.sqrt_nonneg _
  have hprod : 0 ≤ Real.sqrt (2 * ν) * trkX2_maxOsc T ω := mul_nonneg hsq hosc
  have hB : 0 ≤ C0 * T := mul_nonneg hC0 hT
  linarith

/-- Each coordinate of the maximal initial velocity is bounded by `trkX2_maxInitVel`. -/
lemma trkX2_le_maxInitVel {N : ℕ} (ω : Config N × Noise N) (i : Fin N) :
    ‖(ω.1 i).2‖ ≤ trkX2_maxInitVel ω := by
  unfold trkX2_maxInitVel
  have : Nonempty (Fin N) := ⟨i⟩
  rw [← Finset.sup'_univ_eq_ciSup (fun j : Fin N => ‖(ω.1 j).2‖)]
  exact Finset.le_sup' (s := Finset.univ) (f := fun j : Fin N => ‖(ω.1 j).2‖)
    (Finset.mem_univ i)

/-- Each coordinate of the maximal Wiener oscillation is bounded by `trkX2_maxOsc`. -/
lemma trkX2_le_maxOsc (T : ℝ) {N : ℕ} (ω : Config N × Noise N) (i : Fin N) :
    oscSup 0 T.toNNReal (ω.2 i) ≤ trkX2_maxOsc T ω := by
  unfold trkX2_maxOsc
  have : Nonempty (Fin N) := ⟨i⟩
  rw [← Finset.sup'_univ_eq_ciSup
    (fun j : Fin N => oscSup 0 T.toNNReal (ω.2 j))]
  exact Finset.le_sup' (s := Finset.univ)
    (f := fun j : Fin N => oscSup 0 T.toNNReal (ω.2 j)) (Finset.mem_univ i)

/-- One-particle bound for the reference velocity from `IsRef` and `IsData.field_le`. -/
lemma trkX2_isRef_vel_bound {T C0 ν : ℝ} {E : ℝ → Pos → Pos}
    {z0 : Phase} {w : C(ℝ≥0, Pos)} {γ : ℝ → Phase}
    (hC0 : 0 ≤ C0)
    (hE : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ C0)
    (hzero : w 0 = 0)
    (href : IsRef ν E T z0 w γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖(γ t).2‖ ≤ ‖z0.2‖ + C0 * T + Real.sqrt (2 * ν) * oscSup 0 T.toNNReal w := by
  have hInt : ‖∫ s in (0 : ℝ)..t, E s (γ s).1‖ ≤ C0 * t := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (C := C0) (f := fun s => E s (γ s).1) ?_
    · simpa [abs_of_nonneg ht.1] using h
    · intro s hs
      have hsIoc : s ∈ Ioc (0 : ℝ) t := by
        simpa [Set.uIoc_of_le ht.1] using hs
      have hsIcc : s ∈ Icc (0 : ℝ) T :=
        ⟨le_of_lt hsIoc.1, hsIoc.2.trans ht.2⟩
      exact hE s hsIcc (γ s).1
  have hIntT : C0 * t ≤ C0 * T := mul_le_mul_of_nonneg_left ht.2 hC0
  have htNN : t.toNNReal ∈ Icc (0 : ℝ≥0) T.toNNReal :=
    ⟨zero_le, Real.toNNReal_mono ht.2⟩
  have hwle : ‖w t.toNNReal‖ ≤ oscSup 0 T.toNNReal w := by
    have h1 := le_oscSup (a := 0) (h := T.toNNReal) (w := w) (by simpa using htNN)
    simpa [hzero] using h1
  have hNoise : ‖Real.sqrt (2 * ν) • noiseAt w t‖ ≤
      Real.sqrt (2 * ν) * oscSup 0 T.toNNReal w := by
    rw [norm_smul]
    have hsnonneg : 0 ≤ Real.sqrt (2 * ν) := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hsnonneg]
    exact mul_le_mul_of_nonneg_left hwle hsnonneg
  have hv := href.velocity t ht
  have htri : ‖(γ t).2‖ ≤
      ‖z0.2‖ + ‖∫ s in (0 : ℝ)..t, E s (γ s).1‖ +
        ‖Real.sqrt (2 * ν) • noiseAt w t‖ := by
    rw [hv]
    calc ‖z0.2 + (∫ s in (0 : ℝ)..t, E s (γ s).1) +
          Real.sqrt (2 * ν) • noiseAt w t‖
        ≤ ‖z0.2 + (∫ s in (0 : ℝ)..t, E s (γ s).1)‖ +
            ‖Real.sqrt (2 * ν) • noiseAt w t‖ := norm_add_le _ _
      _ ≤ ‖z0.2‖ + ‖∫ s in (0 : ℝ)..t, E s (γ s).1‖ +
            ‖Real.sqrt (2 * ν) • noiseAt w t‖ :=
          add_le_add (norm_add_le _ _) le_rfl
  linarith

/-- The pair of the `i`-th initial point and the `i`-th noise has law `oneLaw fIn W`. -/
lemma trkX2_map_eval_sampleLaw {N : ℕ} {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C0 m κ ν fIn W E γ) (i : Fin N) :
    (sampleLaw N fIn W).map (fun ω : Config N × Noise N => (ω.1 i, ω.2 i))
      = oneLaw fIn W := by
  classical
  have hμ : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hdata.mass
  have hW : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  unfold sampleLaw oneLaw
  have h1 : (Measure.pi fun _ : Fin N => initialMeasure fIn).map (Function.eval i)
      = initialMeasure fIn := by
    simpa using (MeasureTheory.measurePreserving_eval
      (fun _ : Fin N => initialMeasure fIn) i).map_eq
  have h2 : (Measure.pi fun _ : Fin N => W).map (Function.eval i) = W := by
    simpa using (MeasureTheory.measurePreserving_eval (fun _ : Fin N => W) i).map_eq
  have hf : Measurable (Function.eval i : (Fin N → Phase) → Phase) := measurable_pi_apply i
  have hg : Measurable (Function.eval i : (Fin N → C(ℝ≥0, Pos)) → C(ℝ≥0, Pos)) :=
    measurable_pi_apply i
  have hmap := (MeasureTheory.Measure.map_prod_map
    (μa := Measure.pi fun _ : Fin N => initialMeasure fIn)
    (μc := Measure.pi fun _ : Fin N => W) hf hg).symm
  have hfun : (fun ω : Config N × Noise N => (ω.1 i, ω.2 i))
      = Prod.map (Function.eval i) (Function.eval i) := rfl
  rw [hfun, hmap, h1, h2]

/-- Almost every sample satisfies the reference equation for all particle indices. -/
lemma trkX2_ae_all_isRef {N : ℕ} {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C0 m κ ν fIn W E γ) :
    ∀ᵐ ω ∂(sampleLaw N fIn W), ∀ i : Fin N,
      IsRef ν E T (ω.1 i) (ω.2 i) (γ (ω.1 i, ω.2 i)) := by
  rw [ae_all_iff]
  intro i
  have hmap := trkX2_map_eval_sampleLaw (N := N) hdata i
  have hmeas : Measurable (fun ω : Config N × Noise N => (ω.1 i, ω.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact MeasureTheory.ae_of_ae_map (μ := sampleLaw N fIn W) hmeas.aemeasurable
    (by rw [hmap]; exact hdata.solves)

/-- Almost every sample has all noises vanishing at time zero. -/
lemma trkX2_ae_all_noise_zero {N : ℕ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)}
    (hμ : IsProbabilityMeasure (initialMeasure fIn)) (hW : IsWienerMeasure W) :
    ∀ᵐ ω ∂(sampleLaw N fIn W), ∀ i : Fin N, (ω.2 i) 0 = 0 := by
  classical
  rw [ae_all_iff]
  intro i
  have := hμ
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have hmeas : Measurable (fun ω : Config N × Noise N => ω.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hmap : (sampleLaw N fIn W).map (fun ω : Config N × Noise N => ω.2 i) = W := by
    have hmap_snd : Measure.map Prod.snd (sampleLaw N fIn W)
        = Measure.pi fun _ : Fin N => W := by
      unfold sampleLaw
      exact (measurePreserving_snd
        (μ := Measure.pi fun _ : Fin N => initialMeasure fIn)
        (ν := Measure.pi fun _ : Fin N => W)).map_eq
    calc (sampleLaw N fIn W).map (fun ω : Config N × Noise N => ω.2 i)
        = (Measure.map Prod.snd (sampleLaw N fIn W)).map (Function.eval i) := by
            rw [Measure.map_map (measurable_pi_apply i) measurable_snd]
            rfl
      _ = (Measure.pi fun _ : Fin N => W).map (Function.eval i) := by rw [hmap_snd]
      _ = W := by
            simpa using (MeasureTheory.measurePreserving_eval
              (fun _ : Fin N => W) i).map_eq
  exact MeasureTheory.ae_of_ae_map (μ := sampleLaw N fIn W) hmeas.aemeasurable
    (by rw [hmap]; exact wiener_ae_zero hW)

/-- Almost-everywhere domination of the maximal reference speed by `trkX2_refMajorant`. -/
lemma trkX2_refSpeed_le_majorant {N : ℕ} {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C0 m κ ν fIn W E γ) :
    trkX2_refSpeed T γ ≤ᵐ[sampleLaw N fIn W]
      trkX2_refMajorant C0 T ν (N := N) := by
  have hC0pos : 0 < C0 := trkX2_C0_pos hdata.nonneg hdata.mass hdata.bound
  have hC0 : 0 ≤ C0 := hC0pos.le
  have hμ : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hdata.mass
  filter_upwards [trkX2_ae_all_isRef (N := N) hdata,
    trkX2_ae_all_noise_zero (N := N) hμ hdata.wiener] with ω href hzero
  unfold trkX2_refSpeed trkX2_refMajorant trkX2_refReal
  refine iSup_le fun i => iSup_le fun t => iSup_le fun ht => ?_
  have hvel := trkX2_isRef_vel_bound (ν := ν) (E := E) hC0 hdata.field_le
    (hzero i) (href i) ht
  have hinit := trkX2_le_maxInitVel ω i
  have hosc := trkX2_le_maxOsc T ω i
  have hsqrt0 : 0 ≤ Real.sqrt (2 * ν) := Real.sqrt_nonneg _
  have hprod := mul_le_mul_of_nonneg_left hosc hsqrt0
  have hsum : ‖(γ (ω.1 i, ω.2 i) t).2‖ ≤
      trkX2_maxInitVel ω + C0 * T + Real.sqrt (2 * ν) * trkX2_maxOsc T ω := by
    linarith
  exact ENNReal.ofReal_le_ofReal hsum

end VPFPChaos.Tracking.X2
