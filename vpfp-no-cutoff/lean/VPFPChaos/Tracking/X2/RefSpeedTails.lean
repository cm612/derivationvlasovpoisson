module

public import VPFPChaos.Tracking.X2.RefSpeedPathwise

/-!
# X2: tails of the maximal reference speed

This file proves the Gaussian tails of the two summands of the reference-speed majorant:
the maximal initial velocity under `initialMeasure fIn` and the maximal Brownian oscillation
under `W`, both maximized over the `N` particles.  From these it derives the Gaussian tail
of `trkX2_refReal` needed by the layer-cake moment bound.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- Constant in the one-particle initial velocity tail bound. -/
noncomputable def trkX2_initVelConst (C0 m κ : ℝ) : ℝ :=
  C0 * trkX2_posInt m * trkX2_velInt (κ / 2)

/-- One-particle velocity tail under `initialMeasure fIn` from the `IsData` density bound. -/
theorem trkX2_initialVel_tail {fIn : Phase → ℝ} {C0 m κ : ℝ}
    (hm : 3 < m) (hκ : 0 < κ) (hC0 : 0 ≤ C0)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {u : ℝ} (hu : 0 ≤ u) :
    (initialMeasure fIn) {z : Phase | u ≤ ‖z.2‖} ≤
      ENNReal.ofReal (trkX2_initVelConst C0 m κ * Real.exp (-((κ / 2) * u ^ 2))) := by
  classical
  have hS : MeasurableSet {z : Phase | u ≤ ‖z.2‖} := by
    refine measurableSet_le measurable_const ?_
    exact (continuous_norm.measurable).comp (measurable_snd (α := Pos) (β := Pos))
  set K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((κ / 2) * u ^ 2))) with hK
  set A : Pos → ℝ≥0∞ := fun x => ENNReal.ofReal (C0 * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) with hA
  set E : Pos → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp (-((κ / 2) * ‖v‖ ^ 2))) with hE
  set V : ℝ≥0∞ := ENNReal.ofReal (trkX2_velInt (κ / 2)) with hV
  have hpt : ∀ z : Phase, z ∈ {z : Phase | u ≤ ‖z.2‖} →
      ENNReal.ofReal (fIn z) ≤ (A z.1 * K) * E z.2 := by
    intro z hz
    have hb := hbound z
    have hAcoef0 : 0 ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) := by
      exact mul_nonneg hC0 (Real.rpow_nonneg (by positivity) _)
    have hexp_le : Real.exp (-(κ * ‖z.2‖ ^ 2)) ≤
        Real.exp (-((κ / 2) * u ^ 2)) * Real.exp (-((κ / 2) * ‖z.2‖ ^ 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hzle : u ≤ ‖z.2‖ := hz
      have hu2 : u ^ 2 ≤ ‖z.2‖ ^ 2 := by nlinarith [norm_nonneg z.2]
      have hκ2 : 0 ≤ κ / 2 := by linarith
      nlinarith
    have hreal : fIn z ≤ (C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2))) *
        (Real.exp (-((κ / 2) * u ^ 2)) * Real.exp (-((κ / 2) * ‖z.2‖ ^ 2))) := by
      calc fIn z ≤ (C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2))) *
            Real.exp (-(κ * ‖z.2‖ ^ 2)) := hb
        _ ≤ (C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2))) *
            (Real.exp (-((κ / 2) * u ^ 2)) * Real.exp (-((κ / 2) * ‖z.2‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left hexp_le hAcoef0
        _ = _ := by ring
    have hfac : ENNReal.ofReal ((C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2))) *
          (Real.exp (-((κ / 2) * u ^ 2)) * Real.exp (-((κ / 2) * ‖z.2‖ ^ 2))))
        = (A z.1 * K) * E z.2 := by
      rw [ENNReal.ofReal_mul hAcoef0, ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp only [hA, hK, hE]
      rw [mul_assoc]
    rw [← hfac]
    exact ENNReal.ofReal_le_ofReal hreal
  have hAtop : ∀ x : Pos, A x ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have hKtop : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hVtop : V ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [initialMeasure, withDensity_apply _ hS]
  calc ∫⁻ z in {z : Phase | u ≤ ‖z.2‖}, ENNReal.ofReal (fIn z) ∂volume
      ≤ ∫⁻ z in {z : Phase | u ≤ ‖z.2‖}, (A z.1 * K) * E z.2 ∂volume :=
        setLIntegral_mono' hS hpt
    _ ≤ ∫⁻ z : Phase, (A z.1 * K) * E z.2 ∂volume := by
        simpa using lintegral_mono_set (μ := (volume : Measure Phase))
          (f := fun z : Phase => (A z.1 * K) * E z.2) (subset_univ {z : Phase | u ≤ ‖z.2‖})
    _ ≤ ∫⁻ x : Pos, ∫⁻ v : Pos, (A x * K) * E v
          ∂(volume : Measure Pos) ∂(volume : Measure Pos) :=
        lintegral_prod_le (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
          (fun z : Phase => (A z.1 * K) * E z.2)
    _ = ∫⁻ x : Pos, A x * (K * V) ∂(volume : Measure Pos) := by
        apply lintegral_congr
        intro x
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (hAtop x) hKtop)]
        have hVeval : ∫⁻ v : Pos, E v ∂(volume : Measure Pos) = V := by
          rw [hV, hE]
          exact trkX2_velInt_eq_lintegral (κ / 2) (by linarith)
        rw [hVeval, mul_assoc]
    _ = (∫⁻ x : Pos, A x ∂(volume : Measure Pos)) * (K * V) := by
        rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top hKtop hVtop)]
    _ = ENNReal.ofReal (trkX2_initVelConst C0 m κ * Real.exp (-((κ / 2) * u ^ 2))) := by
        have hAint : ∫⁻ x : Pos, A x ∂(volume : Measure Pos)
            = ENNReal.ofReal (C0 * trkX2_posInt m) := by
          have hAeq : A = fun x : Pos =>
              ENNReal.ofReal C0 * ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
            funext x
            rw [hA, ← ENNReal.ofReal_mul hC0]
          rw [hAeq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            trkX2_posInt_eq_lintegral m hm, ← ENNReal.ofReal_mul hC0]
        rw [hAint, hK, hV, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (mul_nonneg hC0 (trkX2_posInt_nonneg m))]
        congr 1
        rw [trkX2_initVelConst]
        ring

/-- For a nonempty finite index type, `s ≤ ⨆ i, f i` implies `s ≤ f i` for some `i`. -/
lemma trkX2_exists_le_iSup_fin {N : ℕ} (hN : 1 ≤ N) {f : Fin N → ℝ} {s : ℝ}
    (hs : s ≤ ⨆ i : Fin N, f i) : ∃ i : Fin N, s ≤ f i := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hsup : (⨆ i : Fin N, f i) =
      (Finset.univ : Finset (Fin N)).sup' Finset.univ_nonempty f :=
    (Finset.sup'_univ_eq_ciSup f).symm
  rw [hsup] at hs
  obtain ⟨i, -, hi⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).1 hs
  exact ⟨i, hi⟩

/-- Union-bound tail for the maximum of `N` iid copies of a nonnegative variable. -/
lemma trkX2_pi_iSup_tail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {f : α → ℝ} (hfm : Measurable f)
    {s M : ℝ}
    (htail : μ {x : α | s ≤ f x} ≤ ENNReal.ofReal M) :
    (Measure.pi fun _ : Fin N => μ) {X : Fin N → α | s ≤ ⨆ i : Fin N, f (X i)}
      ≤ ENNReal.ofReal ((N : ℝ) * M) := by
  classical
  have hS : MeasurableSet {x : α | s ≤ f x} := measurableSet_le measurable_const hfm
  have hsub : {X : Fin N → α | s ≤ ⨆ i : Fin N, f (X i)} ⊆
      ⋃ i : Fin N, {X : Fin N → α | s ≤ f (X i)} := by
    intro X hX
    obtain ⟨i, hi⟩ := trkX2_exists_le_iSup_fin hN hX
    exact mem_iUnion.2 ⟨i, hi⟩
  have hcoord : ∀ i : Fin N,
      (Measure.pi fun _ : Fin N => μ) {X : Fin N → α | s ≤ f (X i)}
        = μ {x : α | s ≤ f x} := by
    intro i
    have hset : {X : Fin N → α | s ≤ f (X i)} =
        (Function.eval i : (Fin N → α) → α) ⁻¹' {x : α | s ≤ f x} := rfl
    rw [hset, ← Measure.map_apply (measurable_pi_apply i) hS]
    rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin N => μ) i).map_eq]
  calc (Measure.pi fun _ : Fin N => μ) {X : Fin N → α | s ≤ ⨆ i : Fin N, f (X i)}
      ≤ (Measure.pi fun _ : Fin N => μ) (⋃ i : Fin N, {X : Fin N → α | s ≤ f (X i)}) :=
        measure_mono hsub
    _ ≤ ∑ i : Fin N, (Measure.pi fun _ : Fin N => μ) {X : Fin N → α | s ≤ f (X i)} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal M := by
        exact Finset.sum_le_sum fun i _ => by rw [hcoord i]; exact htail
    _ = ENNReal.ofReal ((N : ℝ) * M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]

/-- Tail of the maximal initial velocity over the `N` particles. -/
lemma trkX2_maxInitVel_tail {N : ℕ} {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hN : 1 ≤ N) (hdata : IsData T C0 m κ ν fIn W E γ)
    (hm : 3 < m) (hκ : 0 < κ) {s : ℝ} (hs : 0 ≤ s) :
    (sampleLaw N fIn W) {ω : Config N × Noise N | s ≤ trkX2_maxInitVel ω} ≤
      ENNReal.ofReal ((N : ℝ) *
        (trkX2_initVelConst C0 m κ * Real.exp (-((κ / 2) * s ^ 2)))) := by
  classical
  have hμ : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hdata.mass
  have hW : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  have hC0 : 0 ≤ C0 := (trkX2_C0_pos hdata.nonneg hdata.mass hdata.bound).le
  have hfm : Measurable (fun z : Phase => ‖z.2‖) :=
    (continuous_norm.measurable).comp (measurable_snd (α := Pos) (β := Pos))
  have htail1 : (initialMeasure fIn) {z : Phase | s ≤ ‖z.2‖} ≤
      ENNReal.ofReal (trkX2_initVelConst C0 m κ * Real.exp (-((κ / 2) * s ^ 2))) :=
    trkX2_initialVel_tail hm hκ hC0 hdata.bound hs
  have htailP := trkX2_pi_iSup_tail (initialMeasure fIn) hN hfm htail1
  set A : Set (Config N) := {X : Config N | s ≤ ⨆ i : Fin N, ‖(X i).2‖} with hAdef
  have hAmeas : MeasurableSet A :=
    measurableSet_le measurable_const (Measurable.iSup fun i =>
      hfm.comp (measurable_pi_apply i))
  have hset : {ω : Config N × Noise N | s ≤ trkX2_maxInitVel ω} =
      Prod.fst ⁻¹' A := rfl
  have hpre : (Measure.pi fun _ : Fin N => initialMeasure fIn).prod
      (Measure.pi fun _ : Fin N => W) (Prod.fst ⁻¹' A)
        = (Measure.pi fun _ : Fin N => initialMeasure fIn) A :=
    (measurePreserving_fst
      (μ := Measure.pi fun _ : Fin N => initialMeasure fIn)
      (ν := Measure.pi fun _ : Fin N => W)).measure_preimage hAmeas.nullMeasurableSet
  rw [hset]
  change (Measure.pi fun _ : Fin N => initialMeasure fIn).prod
    (Measure.pi fun _ : Fin N => W) (Prod.fst ⁻¹' A) ≤ _
  rw [hpre]
  simpa [hAdef] using htailP

/-- Tail of the maximal Wiener oscillation over the `N` particles. -/
lemma trkX2_maxOsc_tail {N : ℕ} {T : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)}
    (hN : 1 ≤ N) (hμ : IsProbabilityMeasure (initialMeasure fIn))
    (hW : IsWienerMeasure W) {Cw : ℝ}
    (htailW : ∀ r : ℝ, 0 < r →
      W {w : C(ℝ≥0, Pos) | r ≤ oscSup 0 T.toNNReal w} ≤
        ENNReal.ofReal (Cw * Real.exp (-(r ^ 2) / (Cw * T))))
    {r : ℝ} (hr : 0 < r) :
    (sampleLaw N fIn W) {ω : Config N × Noise N | r ≤ trkX2_maxOsc T ω} ≤
      ENNReal.ofReal ((N : ℝ) * (Cw * Real.exp (-(r ^ 2) / (Cw * T)))) := by
  classical
  have := hμ
  have hWp : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have hfm : Measurable (fun w : C(ℝ≥0, Pos) => oscSup 0 T.toNNReal w) :=
    measurable_oscSup 0 T.toNNReal
  have htail1 : W {w : C(ℝ≥0, Pos) | r ≤ oscSup 0 T.toNNReal w} ≤
      ENNReal.ofReal (Cw * Real.exp (-(r ^ 2) / (Cw * T))) := htailW r hr
  have htailP := trkX2_pi_iSup_tail W hN hfm htail1
  set A : Set (Noise N) := {X : Noise N | r ≤ ⨆ i : Fin N, oscSup 0 T.toNNReal (X i)}
    with hAdef
  have hAmeas : MeasurableSet A :=
    measurableSet_le measurable_const (Measurable.iSup fun i =>
      hfm.comp (measurable_pi_apply i))
  have hset : {ω : Config N × Noise N | r ≤ trkX2_maxOsc T ω} =
      Prod.snd ⁻¹' A := rfl
  have hpre : (Measure.pi fun _ : Fin N => initialMeasure fIn).prod
      (Measure.pi fun _ : Fin N => W) (Prod.snd ⁻¹' A)
        = (Measure.pi fun _ : Fin N => W) A :=
    (measurePreserving_snd
      (μ := Measure.pi fun _ : Fin N => initialMeasure fIn)
      (ν := Measure.pi fun _ : Fin N => W)).measure_preimage hAmeas.nullMeasurableSet
  rw [hset]
  change (Measure.pi fun _ : Fin N => initialMeasure fIn).prod
    (Measure.pi fun _ : Fin N => W) (Prod.snd ⁻¹' A) ≤ _
  rw [hpre]
  simpa [hAdef] using htailP

/-- Elementary squaring bound: `s ≥ u/4 ≥ 0` implies `u²/16 ≤ s²`. -/
lemma trkX2_sq_quarter_le {u s : ℝ} (hu : 0 ≤ u) (hs : u / 4 ≤ s) :
    u ^ 2 / 16 ≤ s ^ 2 := by
  have h1 : 0 ≤ u / 4 := by positivity
  have h2 := pow_le_pow_left₀ h1 hs 2
  have h3 : (u / 4) ^ 2 = u ^ 2 / 16 := by ring
  linarith

/-- Oscillation scale bound: for `0 < ν ≤ 1` and `s ≥ u/4 ≥ 0`,
`u²/64 ≤ (s / sqrt (2ν))²`. -/
lemma trkX2_osc_r_sq_ge {ν s u : ℝ} (hνpos : 0 < ν) (hν1 : ν ≤ 1)
    (hs_nonneg : 0 ≤ s) (hs_ge : u / 4 ≤ s) (hu : 0 ≤ u) :
    u ^ 2 / 64 ≤ (s / Real.sqrt (2 * ν)) ^ 2 := by
  have hCνpos : 0 < Real.sqrt (2 * ν) := Real.sqrt_pos.mpr (by linarith)
  have hCν_le_two : Real.sqrt (2 * ν) ≤ 2 := by
    have hle : 2 * ν ≤ 4 := by linarith
    have hsq := Real.sqrt_le_sqrt hle
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4] at hsq
  have hdiv : s / 2 ≤ s / Real.sqrt (2 * ν) :=
    div_le_div_of_nonneg_left hs_nonneg hCνpos hCν_le_two
  have h1 : u / 8 ≤ s / Real.sqrt (2 * ν) := by
    have hu8 : u / 8 ≤ s / 2 := by linarith
    exact hu8.trans hdiv
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ u / 8) h1 2
  have h3 : (u / 8) ^ 2 = u ^ 2 / 64 := by ring
  linarith

/-- Gaussian tail of `trkX2_refReal` from the two elementary tails. -/
theorem trkX2_refReal_tail {N : ℕ} {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {Cw : ℝ}
    (hN : 1 ≤ N) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hdata : IsData T C0 m κ ν fIn W E γ) (hCw1 : 1 ≤ Cw)
    (hWtail : ∀ r : ℝ, 0 < r →
      W {w : C(ℝ≥0, Pos) | r ≤ oscSup 0 T.toNNReal w} ≤
        ENNReal.ofReal (Cw * Real.exp (-(r ^ 2) / (Cw * T))))
    {u0 u : ℝ} (hu0_1 : 1 ≤ u0) (hu0_B : 2 * (C0 * T) ≤ u0)
    (hu0_small : (N : ℝ) * (trkX2_initVelConst C0 m κ + Cw) *
      Real.exp (-((min (κ / 32) (1 / (64 * Cw * T))) * u0 ^ 2)) ≤ 1)
    (hu : u0 ≤ u) :
    (sampleLaw N fIn W) {ω : Config N × Noise N | u ≤ trkX2_refReal C0 T ν ω} ≤
      ENNReal.ofReal (Real.exp
        (-((min (κ / 32) (1 / (64 * Cw * T))) * (u ^ 2 - u0 ^ 2)))) := by
  classical
  have hμ : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hdata.mass
  have hC0pos : 0 < C0 := trkX2_C0_pos hdata.nonneg hdata.mass hdata.bound
  have hC0 : 0 ≤ C0 := hC0pos.le
  have hCwpos : 0 < Cw := lt_of_lt_of_le zero_lt_one hCw1
  have hCvel0 : 0 ≤ trkX2_initVelConst C0 m κ := by
    rw [trkX2_initVelConst]
    exact mul_nonneg (mul_nonneg hC0 (trkX2_posInt_nonneg m)) (trkX2_velInt_nonneg _)
  set B : ℝ := C0 * T with hBdef
  set s : ℝ := (u - B) / 2 with hsdef
  set aVel : ℝ := κ / 32 with haVeldef
  set aOsc : ℝ := 1 / (64 * Cw * T) with haOscdef
  set a : ℝ := min aVel aOsc with hadef
  have hu0_nonneg : 0 ≤ u0 := by linarith
  have hu_pos : 0 < u := by linarith
  have hu_nonneg : 0 ≤ u := hu_pos.le
  have huB : 2 * B ≤ u := le_trans hu0_B hu
  have hs_ge_u4 : u / 4 ≤ s := by rw [hsdef, hBdef]; linarith
  have hs_nonneg : 0 ≤ s := by linarith
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity : (0 : ℝ) < u / 4) hs_ge_u4
  have hsub : {ω : Config N × Noise N | u ≤ trkX2_refReal C0 T ν ω} ⊆
      {ω : Config N × Noise N | s ≤ trkX2_maxInitVel ω} ∪
        {ω : Config N × Noise N | s ≤ Real.sqrt (2 * ν) * trkX2_maxOsc T ω} := by
    intro ω hω
    by_cases h1 : s ≤ trkX2_maxInitVel ω
    · exact Or.inl h1
    · right
      by_contra h2
      have h1lt : trkX2_maxInitVel ω < s := lt_of_not_ge h1
      have h2lt : Real.sqrt (2 * ν) * trkX2_maxOsc T ω < s := lt_of_not_ge h2
      have hω' : u ≤ trkX2_maxInitVel ω + C0 * T +
          Real.sqrt (2 * ν) * trkX2_maxOsc T ω := by
        simpa [trkX2_refReal] using hω
      have h2s : 2 * s = u - B := by rw [hsdef, hBdef]; ring
      have hlt : trkX2_maxInitVel ω + C0 * T +
          Real.sqrt (2 * ν) * trkX2_maxOsc T ω < u := by
        linarith
      linarith
  have hE1 : (sampleLaw N fIn W) {ω : Config N × Noise N | s ≤ trkX2_maxInitVel ω} ≤
      ENNReal.ofReal ((N : ℝ) * (trkX2_initVelConst C0 m κ *
        Real.exp (-(a * u ^ 2)))) := by
    have htmp := trkX2_maxInitVel_tail hN hdata hm hκ hs_nonneg
    have hsq := trkX2_sq_quarter_le hu_nonneg hs_ge_u4
    have hcoef : 0 ≤ κ / 2 := by linarith
    have hexp1 : Real.exp (-((κ / 2) * s ^ 2)) ≤ Real.exp (-(aVel * u ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hsq hcoef
      have heq : (κ / 2) * (u ^ 2 / 16) = aVel * u ^ 2 := by
        rw [haVeldef]; ring
      linarith
    have ha_le_vel : a ≤ aVel := min_le_left _ _
    have hexp2 : Real.exp (-(aVel * u ^ 2)) ≤ Real.exp (-(a * u ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right ha_le_vel (sq_nonneg u)
      linarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    refine htmp.trans ?_
    apply ENNReal.ofReal_le_ofReal
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexp1.trans hexp2)
      hCvel0) hN0
    simpa [mul_assoc] using h1
  have hE2 : (sampleLaw N fIn W) {ω : Config N × Noise N |
        s ≤ Real.sqrt (2 * ν) * trkX2_maxOsc T ω} ≤
      ENNReal.ofReal ((N : ℝ) * (Cw * Real.exp (-(a * u ^ 2)))) := by
    rcases eq_or_lt_of_le hν0 with hνeq | hνpos
    · have hCν0 : Real.sqrt (2 * ν) = 0 := by rw [← hνeq]; simp
      have hempty : {ω : Config N × Noise N |
          s ≤ Real.sqrt (2 * ν) * trkX2_maxOsc T ω} = ∅ := by
        ext ω
        simp [hCν0, hs_pos.not_ge]
      rw [hempty, measure_empty]
      exact bot_le
    · have hCνpos : 0 < Real.sqrt (2 * ν) := Real.sqrt_pos.mpr (by linarith)
      have hsub2 : {ω : Config N × Noise N |
            s ≤ Real.sqrt (2 * ν) * trkX2_maxOsc T ω} ⊆
          {ω : Config N × Noise N | s / Real.sqrt (2 * ν) ≤ trkX2_maxOsc T ω} := by
        intro ω hω
        exact (div_le_iff₀ hCνpos).2 (by simpa [mul_comm] using hω)
      have hrpos : 0 < s / Real.sqrt (2 * ν) := div_pos hs_pos hCνpos
      have hmax := trkX2_maxOsc_tail (N := N) (T := T) (fIn := fIn) (W := W)
        hN hμ hdata.wiener (Cw := Cw) hWtail hrpos
      refine (measure_mono hsub2).trans (hmax.trans ?_)
      apply ENNReal.ofReal_le_ofReal
      have hsq := trkX2_osc_r_sq_ge hνpos hν1 hs_nonneg hs_ge_u4 hu_nonneg
      have hCwTpos : 0 < Cw * T := mul_pos hCwpos hT
      have hexp : Real.exp (-((s / Real.sqrt (2 * ν)) ^ 2) / (Cw * T)) ≤
          Real.exp (-(aOsc * u ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hfrac : (u ^ 2 / 64) / (Cw * T) ≤
            (s / Real.sqrt (2 * ν)) ^ 2 / (Cw * T) :=
          div_le_div_of_nonneg_right hsq hCwTpos.le
        have heq : (u ^ 2 / 64) / (Cw * T) = aOsc * u ^ 2 := by
          rw [haOscdef]; field_simp [hCwTpos.ne']
        have hgoal : aOsc * u ^ 2 ≤ (s / Real.sqrt (2 * ν)) ^ 2 / (Cw * T) := by
          rw [← heq]; exact hfrac
        have hgoal_neg : -((s / Real.sqrt (2 * ν)) ^ 2 / (Cw * T)) ≤ -(aOsc * u ^ 2) :=
          neg_le_neg hgoal
        simpa [neg_div] using hgoal_neg
      have ha_le_osc : a ≤ aOsc := min_le_right _ _
      have hexp2 : Real.exp (-(aOsc * u ^ 2)) ≤ Real.exp (-(a * u ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right ha_le_osc (sq_nonneg u)
        linarith
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hCw0 : 0 ≤ Cw := hCwpos.le
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hexp.trans hexp2) hCw0) hN0
      simpa [mul_assoc] using h1
  have hcomb : (sampleLaw N fIn W) {ω : Config N × Noise N |
        u ≤ trkX2_refReal C0 T ν ω} ≤
      ENNReal.ofReal ((N : ℝ) * (trkX2_initVelConst C0 m κ + Cw) *
        Real.exp (-(a * u ^ 2))) := by
    have h1 := (measure_mono hsub).trans
      ((measure_union_le _ _).trans (add_le_add hE1 hE2))
    refine h1.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add]
    · congr 1; ring
    · positivity
    · positivity
  have hM0ge1 : 1 ≤ trkX2_initVelConst C0 m κ + Cw := by linarith
  have hM0pos : 0 < trkX2_initVelConst C0 m κ + Cw := by linarith
  have ha_pos : 0 < a := by
    rw [hadef]
    exact lt_min (by rw [haVeldef]; linarith) (by rw [haOscdef]; positivity)
  have hexp_split : Real.exp (-(a * u ^ 2)) =
      Real.exp (-(a * u0 ^ 2)) * Real.exp (-(a * (u ^ 2 - u0 ^ 2))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (sampleLaw N fIn W) {ω : Config N × Noise N | u ≤ trkX2_refReal C0 T ν ω}
      ≤ ENNReal.ofReal ((N : ℝ) * (trkX2_initVelConst C0 m κ + Cw) *
          Real.exp (-(a * u ^ 2))) := hcomb
    _ = ENNReal.ofReal (((N : ℝ) * (trkX2_initVelConst C0 m κ + Cw) *
          Real.exp (-(a * u0 ^ 2))) * Real.exp (-(a * (u ^ 2 - u0 ^ 2)))) := by
        congr 1
        rw [hexp_split]; ring
    _ ≤ ENNReal.ofReal (1 * Real.exp (-(a * (u ^ 2 - u0 ^ 2)))) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right hu0_small (Real.exp_pos _).le
    _ = ENNReal.ofReal (Real.exp (-(a * (u ^ 2 - u0 ^ 2)))) := by rw [one_mul]

end VPFPChaos.Tracking.X2
