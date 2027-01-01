module

public import VPFPChaos.Tracking.R3.RadiusMeasurable
public import VPFPChaos.Tracking.R3.RhoCont
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Block R3: time measurability of `ℬ_p(t)`

Along continuous particle and reference paths, the quantity `ℬ_p(t)` of
`eq:sample` is measurable in `t`.  The proof uses the joint continuity of
`(t,x) ↦ (K * φ_ℓ * ρ_t)(x)` and Tonelli's theorem for the `L²` norm term,
together with the measurability of the stopping radii and `U`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R3

open CoulombCutoff MeasureTheory Set Classical
open Filter Topology
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.R1

/-- Continuity of `trkR1ConvK φ a` for positive `a`. -/
lemma trkR3_convK_continuous {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {a : ℝ}
    (ha : 0 < a) : Continuous (trkR1ConvK φ a) := by
  obtain ⟨L, hL, hLip⟩ := trkR3_convK_lipschitz (φ := φ) hφ
  have hcoef : 0 ≤ L * a ^ (-(3 : ℝ)) :=
    mul_nonneg hL (Real.rpow_nonneg ha.le _)
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε / (L * a ^ (-(3 : ℝ)) + 1), by positivity, fun w hw => ?_⟩
  have h := hLip ha w z
  have hw' : ‖w - z‖ < ε / (L * a ^ (-(3 : ℝ)) + 1) := by
    simpa [dist_eq_norm] using hw
  have hden : 0 < L * a ^ (-(3 : ℝ)) + 1 := by linarith
  calc dist (trkR1ConvK φ a w) (trkR1ConvK φ a z)
      = ‖trkR1ConvK φ a w - trkR1ConvK φ a z‖ := rfl
    _ ≤ L * a ^ (-(3 : ℝ)) * ‖w - z‖ := h
    _ ≤ (L * a ^ (-(3 : ℝ)) + 1) * ‖w - z‖ := by
        nlinarith [norm_nonneg (w - z)]
    _ < ε := by
        calc (L * a ^ (-(3 : ℝ)) + 1) * ‖w - z‖
            < (L * a ^ (-(3 : ℝ)) + 1) *
                (ε / (L * a ^ (-(3 : ℝ)) + 1)) :=
              mul_lt_mul_of_pos_left hw' hden
          _ = ε := by field_simp [hden.ne']

/-- Measurability of `ℬ_p` along continuous configurations and reference paths. -/
lemma trkR3_R1B_aemeasurable {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ)
    {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {M p : ℝ} (hM : 0 < M) (hp : 0 < p)
    {N : ℕ} (hN : 2 ≤ N) {X Y : ℝ → Fin N → Pos}
    (hX : ContinuousOn X (Icc (0 : ℝ) T))
    (hY : ∀ i : Fin N, ContinuousOn (fun t => Y t i) (Icc (0 : ℝ) T)) :
    AEMeasurable (fun t : ℝ =>
        trkR1B φ M p N (X t) (Y t) (trkR2Rho fIn W γ t))
      (volume.restrict (Icc (0 : ℝ) T)) := by
  haveI hInit : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Tracking.S1.trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  haveI hW : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI hLaw : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hℓpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
  have hs : MeasurableSet (Icc (0 : ℝ) T) := measurableSet_Icc
  have hXμ : AEMeasurable X μ := hX.aemeasurable hs
  have hYμ : ∀ i : Fin N, AEMeasurable (fun t => Y t i) μ :=
    fun i => (hY i).aemeasurable hs
  -- The `U` terms.
  have hUX : AEMeasurable (fun t : ℝ => trkR1U M (trkR1Ell N) N (X t)) μ :=
    (trkR3_U_measurable (M := M) (ℓ := trkR1Ell N) hM hN1).comp_aemeasurable hXμ
  have hYmap : AEMeasurable Y μ := by
    rw [aemeasurable_pi_iff]
    intro i
    exact hYμ i
  have hUY : AEMeasurable (fun t : ℝ => trkR1U M (trkR1Ell N) N (Y t)) μ :=
    (trkR3_U_measurable (M := M) (ℓ := trkR1Ell N) hM hN1).comp_aemeasurable hYmap
  have hsumU : AEMeasurable (fun t : ℝ =>
      1 + trkR1U M (trkR1Ell N) N (X t) + trkR1U M (trkR1Ell N) N (Y t)) μ :=
    (aemeasurable_const.add hUX).add hUY
  have hpowU : AEMeasurable (fun t : ℝ =>
      (1 + trkR1U M (trkR1Ell N) N (X t) + trkR1U M (trkR1Ell N) N (Y t)) ^ (1 / p)) μ := by
    have hcont : Continuous fun r : ℝ => r ^ (1 / p) :=
      Real.continuous_rpow_const (by positivity)
    exact hcont.measurable.comp_aemeasurable hsumU
  have hlinU : AEMeasurable (fun t : ℝ =>
      trkR1Ell N * (1 + trkR1U M (trkR1Ell N) N (X t) +
        trkR1U M (trkR1Ell N) N (Y t)) ^ (1 / p)) μ := by
    have hcont : Continuous fun r : ℝ => trkR1Ell N * r :=
      continuous_const.mul continuous_id
    exact hcont.measurable.comp_aemeasurable hpowU
  have hmid : AEMeasurable (fun t : ℝ =>
      ENNReal.ofReal (trkR1Ell N * (1 + trkR1U M (trkR1Ell N) N (X t) +
        trkR1U M (trkR1Ell N) N (Y t)) ^ (1 / p))) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hlinU
  -- The `Λ` term.
  have hlam_i : ∀ i : Fin N, AEMeasurable (fun t : ℝ =>
      trkR1Lambda (trkR1Ell N) N (X t) i) μ := fun i =>
    (trkR3_lambda_measurable hℓpos N i).comp_aemeasurable hXμ
  have hlam_pow : AEMeasurable (fun t : ℝ =>
      ∑ i : Fin N, (trkR1Lambda (trkR1Ell N) N (X t) i) ^ p) μ := by
    have hsum := Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin N)))
      (f := fun (i : Fin N) (t : ℝ) => (trkR1Lambda (trkR1Ell N) N (X t) i) ^ p)
      (fun i _ => (hlam_i i).pow_const p)
    convert hsum using 1
    funext t
    rw [Finset.sum_apply]
  have havg : AEMeasurable (fun t : ℝ =>
      ((N : ℝ≥0∞)⁻¹ *
        ∑ i : Fin N, (trkR1Lambda (trkR1Ell N) N (X t) i) ^ p) ^ (1 / p)) μ := by
    have hsum : AEMeasurable (fun t : ℝ =>
        (N : ℝ≥0∞)⁻¹ *
          ∑ i : Fin N, (trkR1Lambda (trkR1Ell N) N (X t) i) ^ p) μ :=
      aemeasurable_const.mul hlam_pow
    exact (ENNReal.continuous_rpow_const (y := 1 / p)).measurable.comp_aemeasurable hsum
  -- The `L²` norm term.
  have hI_cont : ContinuousOn (fun q : ℝ × Pos =>
      trkR1I φ N (Y q.1) (trkR2Rho fIn W γ q.1) q.2)
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set Pos)) := by
    have hs' : MeasurableSet (Icc (0 : ℝ) T ×ˢ (Set.univ : Set Pos)) :=
      measurableSet_Icc.prod MeasurableSet.univ
    have hYj : ∀ j : Fin N, ContinuousOn (fun q : ℝ × Pos => Y q.1 j)
        (Icc (0 : ℝ) T ×ˢ (Set.univ : Set Pos)) := by
      intro j
      exact (hY j).comp continuousOn_fst (fun q hq => hq.1)
    have hkcont : Continuous (trkR1ConvK φ (trkR1Ell N)) :=
      trkR3_convK_continuous hφ hℓpos
    have hemp : ContinuousOn (fun q : ℝ × Pos =>
        trkR1EmpAvg (trkR1ConvK φ (trkR1Ell N)) N (Y q.1) q.2)
        (Icc (0 : ℝ) T ×ˢ (Set.univ : Set Pos)) := by
      have hterms : ∀ j : Fin N, ContinuousOn (fun q : ℝ × Pos =>
          trkR1ConvK φ (trkR1Ell N) (q.2 - Y q.1 j))
          (Icc (0 : ℝ) T ×ˢ (Set.univ : Set Pos)) := by
        intro j
        have hsub : ContinuousOn (fun q : ℝ × Pos => q.2 - Y q.1 j)
            (Icc (0 : ℝ) T ×ˢ (Set.univ : Set Pos)) :=
          (continuous_snd.continuousOn).sub (hYj j)
        exact hkcont.comp_continuousOn hsub
      have hsum : ContinuousOn (fun q : ℝ × Pos =>
          ∑ j : Fin N, trkR1ConvK φ (trkR1Ell N) (q.2 - Y q.1 j))
          (Icc (0 : ℝ) T ×ˢ (Set.univ : Set Pos)) := by
        have hall : ∀ t : Finset (Fin N), ContinuousOn (fun q : ℝ × Pos =>
            ∑ j ∈ t, trkR1ConvK φ (trkR1Ell N) (q.2 - Y q.1 j))
            (Icc (0 : ℝ) T ×ˢ (Set.univ : Set Pos)) := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
              simpa using (continuousOn_const (c := (0 : Pos)) :
                ContinuousOn (fun _ : ℝ × Pos => (0 : Pos))
                  (Icc (0 : ℝ) T ×ˢ (Set.univ : Set Pos)))
          | insert a t ha ih =>
              have hfun : (fun q : ℝ × Pos =>
                  ∑ j ∈ insert a t, trkR1ConvK φ (trkR1Ell N) (q.2 - Y q.1 j)) =
                  fun q : ℝ × Pos => trkR1ConvK φ (trkR1Ell N) (q.2 - Y q.1 a) +
                    ∑ j ∈ t, trkR1ConvK φ (trkR1Ell N) (q.2 - Y q.1 j) := by
                funext q
                rw [Finset.sum_insert ha]
              rw [hfun]
              exact (hterms a).add ih
        simpa using hall Finset.univ
      have hmul : ContinuousOn (fun q : ℝ × Pos =>
          (N : ℝ)⁻¹ • ∑ j : Fin N, trkR1ConvK φ (trkR1Ell N) (q.2 - Y q.1 j))
          (Icc (0 : ℝ) T ×ˢ (Set.univ : Set Pos)) :=
        hsum.const_smul (N : ℝ)⁻¹
      simpa [trkR1EmpAvg] using hmul
    have hconv : ContinuousOn (fun q : ℝ × Pos =>
        trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N))
          (trkR2Rho fIn W γ q.1) q.2)
        (Icc (0 : ℝ) T ×ˢ (Set.univ : Set Pos)) :=
      trkR3_convRho_joint_continuous (hD := hD) (hφ := hφ) (hN := hN)
    have hsub := hemp.sub hconv
    convert hsub using 1
    funext q
    rfl
  have hI_ae : AEMeasurable (fun q : ℝ × Pos =>
      trkR1I φ N (Y q.1) (trkR2Rho fIn W γ q.1) q.2)
      (((volume : Measure ℝ).restrict (Icc (0 : ℝ) T)).prod (volume : Measure Pos)) := by
    have h1 : AEMeasurable (fun q : ℝ × Pos =>
        trkR1I φ N (Y q.1) (trkR2Rho fIn W γ q.1) q.2)
        (((volume : Measure ℝ).prod (volume : Measure Pos)).restrict
          (Icc (0 : ℝ) T ×ˢ (Set.univ : Set Pos))) :=
      hI_cont.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    have h2 := Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure Pos)) (Icc (0 : ℝ) T) (Set.univ : Set Pos)
    rw [Measure.restrict_univ] at h2
    rwa [← h2] at h1
  have hL2_aemeas : AEMeasurable (fun t : ℝ =>
      trkR1L2Norm (trkR1I φ N (Y t) (trkR2Rho fIn W γ t))) μ := by
    let g : ℝ → Pos → ℝ≥0∞ := fun t x =>
      ENNReal.ofReal (‖trkR1I φ N (Y t) (trkR2Rho fIn W γ t) x‖ ^ 2)
    have hg_ae : AEMeasurable (Function.uncurry g)
        (((volume : Measure ℝ).restrict (Icc (0 : ℝ) T)).prod (volume : Measure Pos)) := by
      have hcont : Continuous fun r : Pos => ENNReal.ofReal (‖r‖ ^ 2) :=
        ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)
      exact hcont.measurable.comp_aemeasurable hI_ae
    have hlint : AEMeasurable (fun t : ℝ => ∫⁻ x : Pos, g t x ∂volume) μ :=
      hg_ae.lintegral_prod_right
    have hroot : Continuous fun r : ℝ≥0∞ => r ^ (1 / 2 : ℝ) :=
      ENNReal.continuous_rpow_const
    exact hroot.measurable.comp_aemeasurable hlint
  -- Assemble the three terms of `trkR1B`.
  have hB : AEMeasurable (fun t : ℝ =>
      trkR1L2Norm (trkR1I φ N (Y t) (trkR2Rho fIn W γ t)) +
        ENNReal.ofReal (trkR1Ell N * (1 + trkR1U M (trkR1Ell N) N (X t) +
          trkR1U M (trkR1Ell N) N (Y t)) ^ (1 / p)) +
        avgNorm p (fun i : Fin N => trkR1Lambda (trkR1Ell N) N (X t) i)) μ := by
    have h := hL2_aemeas.add hmid
    have h' := h.add havg
    convert h' using 1
    funext t
    simp only [Pi.add_apply]
    rfl
  simpa only [trkR1B] using hB


/-- Under `sampleLaw`, almost every sample has all coordinate references solving the
reference equation. -/
lemma trkR3_ae_isRef_all {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) (N : ℕ) :
    ∀ᵐ ω ∂(sampleLaw N fIn W), ∀ i : Fin N,
      IsRef ν E T (ω.1 i) (ω.2 i) (γ (ω.1 i, ω.2 i)) := by
  have hInit : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Tracking.S1.trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hW : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  rw [ae_all_iff]
  intro i
  have hmap_i : (sampleLaw N fIn W).map
      (fun ω : Config N × Noise N => (ω.1 i, ω.2 i)) = oneLaw fIn W := by
    have hinit : (Measure.pi fun _ : Fin N => initialMeasure fIn).map
        (Function.eval i) = initialMeasure fIn :=
      (MeasureTheory.measurePreserving_eval
        (μ := fun _ : Fin N => initialMeasure fIn) i).map_eq
    have hWpi : (Measure.pi fun _ : Fin N => W).map (Function.eval i) = W :=
      (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin N => W) i).map_eq
    have hprod := Measure.map_prod_map
      (μa := Measure.pi fun _ : Fin N => initialMeasure fIn)
      (μc := Measure.pi fun _ : Fin N => W)
      (measurable_pi_apply i) (measurable_pi_apply i)
    rw [hinit, hWpi] at hprod
    have hfun : (fun ω : Config N × Noise N => (ω.1 i, ω.2 i)) =
        Prod.map (Function.eval i) (Function.eval i) := by
      funext ω
      rfl
    rw [hfun]
    exact hprod.symm
  have hcoord_meas : AEMeasurable
      (fun ω : Config N × Noise N => (ω.1 i, ω.2 i)) (sampleLaw N fIn W) := by
    have h1 : Measurable fun ω : Config N × Noise N => ω.1 i :=
      (measurable_pi_apply i).comp measurable_fst
    have h2 : Measurable fun ω : Config N × Noise N => ω.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    exact (h1.prodMk h2).aemeasurable
  have hae := ae_of_ae_map hcoord_meas (p := fun p : Phase × C(ℝ≥0, Pos) =>
      IsRef ν E T p.1 p.2 (γ p)) ?_
  · simpa [Function.comp_def] using hae
  · simpa [hmap_i] using hD.solves

/-- `trkR2Bp` is measurable in time for a sample with continuous interacting and
reference paths. -/
lemma trkR3_Bp_aemeasurable {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ)
    {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {M p : ℝ} (hM : 0 < M) (hp : 0 < p)
    {N : ℕ} (hN : 2 ≤ N) {Z : Config N × Noise N → ℝ → Config N}
    (ω : Config N × Noise N)
    (hX : ContinuousOn (fun t => trkR2X Z ω t) (Icc (0 : ℝ) T))
    (hY : ∀ i : Fin N, ContinuousOn (fun t => trkR2Y γ ω t i) (Icc (0 : ℝ) T)) :
    AEMeasurable (fun t : ℝ => trkR2Bp φ M p fIn W γ Z t ω)
      (volume.restrict (Icc (0 : ℝ) T)) := by
  have h := trkR3_R1B_aemeasurable (hD := hD) (hφ := hφ) (hM := hM) (hp := hp)
    (hN := hN) (X := fun t => trkR2X Z ω t) (Y := fun t => trkR2Y γ ω t) hX hY
  simpa [trkR2Bp] using h

/-- Almost everywhere under `sampleLaw`, `trkR2Bp` is measurable in time. -/
lemma trkR3_ae_Bp_aemeasurable {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ)
    {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {M p : ℝ} (hM : 0 < M) (hp : 0 < p)
    {N : ℕ} (hN : 2 ≤ N) {Z : Config N × Noise N → ℝ → Config N}
    (hSol : Solves T ν fIn W Z) :
    ∀ᵐ ω ∂(sampleLaw N fIn W),
      AEMeasurable (fun t : ℝ => trkR2Bp φ M p fIn W γ Z t ω)
        (volume.restrict (Icc (0 : ℝ) T)) := by
  filter_upwards [hSol, trkR3_ae_isRef_all hD N] with ω hsol href
  have hX : ContinuousOn (fun t => trkR2X Z ω t) (Icc (0 : ℝ) T) := by
    let proj : Config N → (Fin N → Pos) := fun z i => (z i).1
    have hproj : Continuous proj :=
      continuous_pi fun i => continuous_fst.comp (continuous_apply i)
    exact hproj.comp_continuousOn hsol.continuousOn
  have hY : ∀ i : Fin N, ContinuousOn (fun t => trkR2Y γ ω t i) (Icc (0 : ℝ) T) := by
    intro i
    exact continuous_fst.comp_continuousOn (href i).continuousOn
  exact trkR3_Bp_aemeasurable (hD := hD) (hφ := hφ) (hM := hM) (hp := hp)
    (hN := hN) (Z := Z) (ω := ω) hX hY

end VPFPChaos.Tracking.R3
