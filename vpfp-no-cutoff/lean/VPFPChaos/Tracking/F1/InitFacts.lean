module

public import VPFPChaos.Tracking.F1.CutMoments
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Block F1: initial spatial marginal, uniform density bound and sample-law facts

This file collects the basic facts about the spatial marginal
`marginalX (initialMeasure fIn)` used in the initial-restriction estimate:
probability, the uniform density majorant from `IsData`, the law of the initial
positions under `sampleLaw`, and the real first/second/fourth moment bounds of the
truncated inverse-distance kernel `trkF1_cut`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The initial one-particle measure has total mass one. -/
theorem trkF1_initialMeasure_isProb {fIn : Phase → ℝ}
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1) :
    IsProbabilityMeasure (initialMeasure fIn) := by
  constructor
  unfold initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ]
  simpa using hmass

/-- The spatial marginal of the initial measure is a probability measure. -/
theorem trkF1_marginal_isProb {fIn : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fIn)] :
    IsProbabilityMeasure (marginalX (initialMeasure fIn)) := by
  unfold marginalX
  infer_instance

/-- The position component of a sample. -/
def trkF1_initPos {n : ℕ} (ω : Config n × Noise n) : Fin n → Pos :=
  fun i => (ω.1 i).1

/-- The initial positions under `sampleLaw` have the product law of the spatial marginals. -/
theorem trkF1_sampleLaw_init_event {n : ℕ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W]
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (S : Set (Fin n → Pos)) (hS : MeasurableSet S) :
    (sampleLaw n fIn W) {ω : Config n × Noise n | trkF1_initPos ω ∈ S}
      = (Measure.pi fun _ : Fin n => marginalX (initialMeasure fIn)) S := by
  classical
  haveI hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkF1_initialMeasure_isProb hmass
  haveI hνprob : IsProbabilityMeasure (marginalX (initialMeasure fIn)) :=
    trkF1_marginal_isProb
  have hbase : MeasurePreserving Prod.fst (initialMeasure fIn) (marginalX (initialMeasure fIn)) :=
    ⟨measurable_fst, rfl⟩
  have hpos : MeasurePreserving (fun X : Config n => fun i : Fin n => (X i).1)
      (Measure.pi fun _ : Fin n => initialMeasure fIn)
      (Measure.pi fun _ : Fin n => marginalX (initialMeasure fIn)) :=
    measurePreserving_pi (fun _ : Fin n => initialMeasure fIn)
      (fun _ : Fin n => marginalX (initialMeasure fIn)) (fun _ => hbase)
  have hmeas_f : Measurable fun X : Config n => fun i : Fin n => (X i).1 :=
    measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
  have hset : {ω : Config n × Noise n | trkF1_initPos ω ∈ S}
      = {X : Config n | (fun i : Fin n => (X i).1) ∈ S} ×ˢ (univ : Set (Noise n)) := by
    ext ω
    constructor
    · intro h; exact ⟨h, trivial⟩
    · intro h; exact h.1
  calc (sampleLaw n fIn W) {ω : Config n × Noise n | trkF1_initPos ω ∈ S}
      = (Measure.pi fun _ : Fin n => initialMeasure fIn)
          {X : Config n | (fun i : Fin n => (X i).1) ∈ S} := by
        unfold sampleLaw
        rw [hset, Measure.prod_prod, measure_univ, mul_one]
    _ = ((Measure.pi fun _ : Fin n => initialMeasure fIn).map
          (fun X : Config n => fun i : Fin n => (X i).1)) S := by
        rw [Measure.map_apply hmeas_f hS]
        rfl
    _ = (Measure.pi fun _ : Fin n => marginalX (initialMeasure fIn)) S := by
        rw [hpos.map_eq]

/-- Uniform-in-data density majorant for the spatial marginal, with the constant depending
only on `C0, κ` (and on `κ` for the Gaussian integral). -/
theorem trkF1_rho_uniform_bound (C0 : ℝ) {κ : ℝ} (hκ : 0 < κ) (m : ℝ) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧
      ∀ {T ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
        {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase},
        IsData T C0 m κ ν fIn W E γ →
        ∀ x : Pos, trkF1_rho fIn x ≤
          ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
  classical
  let C₀' : ℝ := max C0 0
  have hC₀' : 0 ≤ C₀' := le_max_right _ _
  let G : ℝ≥0∞ := ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2)))
  have hG : G < ⊤ := trkF1_gauss_lintegral_lt_top hκ
  let B : ℝ := G.toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  refine ⟨C₀' * B, mul_nonneg hC₀' hB, ?_⟩
  intro T ν fIn W E γ hD x
  have hA : 0 ≤ (1 + ‖x‖ ^ 2) ^ (-(m / 2)) := Real.rpow_nonneg (by positivity) _
  have hpt : ∀ v : Pos, ENNReal.ofReal (fIn (x, v)) ≤
      ENNReal.ofReal (C₀' * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖v‖ ^ 2))) := by
    intro v
    apply ENNReal.ofReal_le_ofReal
    have hb := hD.bound (x, v)
    have hexp : 0 ≤ Real.exp (-(κ * ‖v‖ ^ 2)) := (Real.exp_pos _).le
    have hle : C0 * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖v‖ ^ 2))
        ≤ C₀' * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖v‖ ^ 2)) := by
      gcongr
      exact le_max_left _ _
    exact hb.trans hle
  calc trkF1_rho fIn x
      = ∫⁻ v : Pos, ENNReal.ofReal (fIn (x, v)) := rfl
    _ ≤ ∫⁻ v : Pos,
          ENNReal.ofReal (C₀' * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖v‖ ^ 2))) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (C₀' * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) *
          ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2))) := by
        have hmul : ∀ v : Pos,
            ENNReal.ofReal (C₀' * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖v‖ ^ 2)))
              = ENNReal.ofReal (C₀' * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))
                * ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2))) := by
          intro v
          rw [ENNReal.ofReal_mul (mul_nonneg hC₀' hA)]
        simp_rw [hmul]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (C₀' * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) * ENNReal.ofReal B := by
        rw [show ENNReal.ofReal B = G from ENNReal.ofReal_toReal hG.ne]
    _ = ENNReal.ofReal (C₀' * B * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hC₀' hA)]
        congr 1
        ring


/-- Any power of the truncated kernel along a spatial marginal is integrable. -/
lemma trkF1_cut_pow_integrable {fIn : Phase → ℝ}
    [IsProbabilityMeasure (marginalX (initialMeasure fIn))]
    {N : ℕ} (hN : 0 < N) (k : ℕ) (x : Pos) :
    Integrable (fun y : Pos => (trkF1_cut N (x - y)) ^ k)
      (marginalX (initialMeasure fIn)) := by
  have hspec := trkF1_cut_spec N hN
  have hcutm : Measurable (trkF1_cut N) := hspec.2.2.2.2
  have hm : Measurable (fun y : Pos => (trkF1_cut N (x - y)) ^ k) :=
    (hcutm.comp (measurable_const.sub measurable_id)).pow_const k
  refine Integrable.of_bound hm.aestronglyMeasurable ((N : ℝ) ^ k)
    (Filter.Eventually.of_forall fun y => ?_)
  have h0 : 0 ≤ trkF1_cut N (x - y) := hspec.1 (x - y)
  have hle : trkF1_cut N (x - y) ≤ (N : ℝ) := hspec.2.1 (x - y)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 k)]
  exact pow_le_pow_left₀ h0 hle k

/-- Fixed-constant real first, second and fourth moment bounds for the truncated kernel
along the spatial marginal of the initial measure. -/
theorem trkF1_cut_real_moment_bounds_fixed {fIn : Phase → ℝ} (hfm : Measurable fIn)
    [IsProbabilityMeasure (marginalX (initialMeasure fIn))]
    {C m : ℝ} (hC : 0 ≤ C) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (C * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))) :
    0 ≤ trkF1_cutK1 C m ∧ 0 ≤ trkF1_cutK4 C m ∧
      ∀ (N : ℕ), 0 < N → ∀ x : Pos,
        (∫ y : Pos, trkF1_cut N (x - y)
          ∂(marginalX (initialMeasure fIn))) ≤ trkF1_cutK1 C m ∧
        (∫ y : Pos, (trkF1_cut N (x - y)) ^ 2
          ∂(marginalX (initialMeasure fIn))) ≤ trkF1_cutK1 C m ∧
        (∫ y : Pos, (trkF1_cut N (x - y)) ^ 4
          ∂(marginalX (initialMeasure fIn))) ≤ trkF1_cutK4 C m * (N : ℝ) := by
  obtain ⟨hK1, hK4, h1, h2, h4⟩ :=
    trkF1_cut_moment_bounds_fixed hfm hC hm hρ
  have hK2 : 0 ≤ trkF1_cutK1 C m := hK1
  refine ⟨hK1, hK4, fun N hN x => ?_⟩
  have hspec := trkF1_cut_spec N hN
  have hcut_nn : ∀ y : Pos, 0 ≤ trkF1_cut N (x - y) := fun y => hspec.1 (x - y)
  have hnn1 : 0 ≤ᵐ[marginalX (initialMeasure fIn)]
      fun y : Pos => (trkF1_cut N (x - y)) ^ 1 :=
    Filter.Eventually.of_forall fun y => pow_nonneg (hcut_nn y) 1
  have hnn2 : 0 ≤ᵐ[marginalX (initialMeasure fIn)]
      fun y : Pos => (trkF1_cut N (x - y)) ^ 2 :=
    Filter.Eventually.of_forall fun y => pow_nonneg (hcut_nn y) 2
  have hnn4 : 0 ≤ᵐ[marginalX (initialMeasure fIn)]
      fun y : Pos => (trkF1_cut N (x - y)) ^ 4 :=
    Filter.Eventually.of_forall fun y => pow_nonneg (hcut_nn y) 4
  refine ⟨?_, ?_, ?_⟩
  · have hof := ofReal_integral_eq_lintegral_ofReal
      (trkF1_cut_pow_integrable hN 1 x) hnn1
    have hle : ENNReal.ofReal (∫ y : Pos, (trkF1_cut N (x - y)) ^ 1
        ∂(marginalX (initialMeasure fIn))) ≤ ENNReal.ofReal (trkF1_cutK1 C m) := by
      rw [hof]
      simpa only [pow_one] using h1 N hN x
    have := (ENNReal.ofReal_le_ofReal_iff hK1).1 hle
    simpa only [pow_one] using this
  · have hof := ofReal_integral_eq_lintegral_ofReal
      (trkF1_cut_pow_integrable hN 2 x) hnn2
    have hle : ENNReal.ofReal (∫ y : Pos, (trkF1_cut N (x - y)) ^ 2
        ∂(marginalX (initialMeasure fIn))) ≤ ENNReal.ofReal (trkF1_cutK1 C m) := by
      rw [hof]
      exact h2 N hN x
    exact (ENNReal.ofReal_le_ofReal_iff hK2).1 hle
  · have hof := ofReal_integral_eq_lintegral_ofReal
      (trkF1_cut_pow_integrable hN 4 x) hnn4
    have hKN : 0 ≤ trkF1_cutK4 C m * (N : ℝ) := mul_nonneg hK4 (Nat.cast_nonneg N)
    have hle : ENNReal.ofReal (∫ y : Pos, (trkF1_cut N (x - y)) ^ 4
        ∂(marginalX (initialMeasure fIn))) ≤ ENNReal.ofReal (trkF1_cutK4 C m * (N : ℝ)) := by
      rw [hof]
      exact h4 N hN x
    exact (ENNReal.ofReal_le_ofReal_iff hKN).1 hle

/-- Existential form of the real truncated-kernel moment bounds. -/
theorem trkF1_cut_real_moment_bounds {fIn : Phase → ℝ} (hfm : Measurable fIn)
    [IsProbabilityMeasure (marginalX (initialMeasure fIn))]
    {C m : ℝ} (hC : 0 ≤ C) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (C * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))) :
    ∃ K1 K2 K4 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ K4 ∧
      ∀ (N : ℕ), 0 < N → ∀ x : Pos,
        (∫ y : Pos, trkF1_cut N (x - y)
          ∂(marginalX (initialMeasure fIn))) ≤ K1 ∧
        (∫ y : Pos, (trkF1_cut N (x - y)) ^ 2
          ∂(marginalX (initialMeasure fIn))) ≤ K2 ∧
        (∫ y : Pos, (trkF1_cut N (x - y)) ^ 4
          ∂(marginalX (initialMeasure fIn))) ≤ K4 * (N : ℝ) := by
  obtain ⟨hK1, hK4, hmom⟩ := trkF1_cut_real_moment_bounds_fixed hfm hC hm hρ
  exact ⟨trkF1_cutK1 C m, trkF1_cutK1 C m, trkF1_cutK4 C m, hK1, hK1, hK4, hmom⟩

end VPFPChaos.Tracking.F1
