module

public import VPFPChaos.Tracking.Statements
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Tracking kit: shared elementary estimates

Neutral, block-independent lemmas about the frozen norms `lpNorm` and `avgNorm`,
the tracking functional `trackSup`, and `lintegral` tail bounds.  They are stated
in terms of the frozen definitions of `VPFPChaos.Tracking.Statements` only and
carry the `trkKit_` prefix, so any block holder can reuse them without importing
block-specific files.

Main declarations: `trkKit_lpNorm_mono_exponent`, `trkKit_avgNorm_mono_exponent`,
`trkKit_trackSup_mono_exponent`, `trkKit_meas_ge_le_lintegral_rpow`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

/-! ## `lpNorm` calculus -/

/-- `lpNorm` is invariant under almost-everywhere equality. -/
lemma trkKit_lpNorm_congr_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {r : ℝ}
    {f g : Ω → ℝ≥0∞} (h : f =ᵐ[P] g) : lpNorm P r f = lpNorm P r g := by
  unfold lpNorm
  congr 1
  exact lintegral_congr_ae (h.mono fun x hx => by
    show f x ^ r = g x ^ r
    rw [hx])

/-- `lpNorm` of the zero function vanishes. -/
lemma trkKit_lpNorm_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℝ} (hp : 0 < p) : lpNorm P p (fun _ => (0 : ℝ≥0∞)) = 0 := by
  unfold lpNorm
  have h0 : (fun _ : Ω => (0 : ℝ≥0∞) ^ p) = fun _ => 0 := by
    funext ω
    exact ENNReal.zero_rpow_of_pos hp
  rw [h0, lintegral_zero]
  exact ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / p)

/-- `lpNorm` of a constant on a probability space is that constant. -/
lemma trkKit_lpNorm_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p : ℝ} (hp : 0 < p) (c : ℝ≥0∞) :
    lpNorm P p (fun _ => c) = c := by
  unfold lpNorm
  rw [lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.rpow_mul]
  have hmul : p * (1 / p) = 1 := by field_simp
  rw [hmul, ENNReal.rpow_one]

/-- Monotonicity of `lpNorm` in the function. -/
lemma trkKit_lpNorm_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℝ} (hp : 0 < p) {f g : Ω → ℝ≥0∞} (h : ∀ ω, f ω ≤ g ω) :
    lpNorm P p f ≤ lpNorm P p g := by
  unfold lpNorm
  exact ENNReal.rpow_le_rpow
    (lintegral_mono fun ω => ENNReal.rpow_le_rpow (h ω) hp.le) (by positivity)

/-- Monotonicity of `lpNorm` in the function, almost everywhere. -/
lemma trkKit_lpNorm_mono_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℝ} (hp : 0 < p) {f g : Ω → ℝ≥0∞} (h : ∀ᵐ ω ∂P, f ω ≤ g ω) :
    lpNorm P p f ≤ lpNorm P p g := by
  unfold lpNorm
  exact ENNReal.rpow_le_rpow
    (lintegral_mono_ae (h.mono fun ω hω => ENNReal.rpow_le_rpow hω hp.le)) (by positivity)

/-- An a.e. constant bound gives an `lpNorm` bound on a probability space. -/
lemma trkKit_lpNorm_le_of_ae_le_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p : ℝ} (hp : 0 < p) {f : Ω → ℝ≥0∞} {B : ℝ}
    (h : ∀ᵐ ω ∂P, f ω ≤ ENNReal.ofReal B) :
    lpNorm P p f ≤ ENNReal.ofReal B := by
  calc lpNorm P p f ≤ lpNorm P p (fun _ => ENNReal.ofReal B) :=
        trkKit_lpNorm_mono_ae P hp h
    _ = ENNReal.ofReal B := trkKit_lpNorm_const P hp _

/-- Homogeneity of `lpNorm` under a nonnegative real scalar. -/
lemma trkKit_lpNorm_smul_ofReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c) (f : Ω → ℝ≥0∞) :
    lpNorm P p (fun ω => ENNReal.ofReal c * f ω) =
      ENNReal.ofReal c * lpNorm P p f := by
  unfold lpNorm
  have hcongr : (fun ω => (ENNReal.ofReal c * f ω) ^ p) =
      fun ω => ENNReal.ofReal (c ^ p) * f ω ^ p := by
    funext ω
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_nonneg hc hp.le]
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hcp : ENNReal.ofReal (c ^ p) = (ENNReal.ofReal c) ^ p :=
    (ENNReal.ofReal_rpow_of_nonneg hc hp.le).symm
  rw [hcp, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p)]
  congr 1
  rw [← ENNReal.rpow_mul]
  have hmul : p * (1 / p) = 1 := by field_simp
  rw [hmul, ENNReal.rpow_one]

/-- `lpNorm` of an indicator function. -/
lemma trkKit_lpNorm_indicator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℝ} (hp : 0 < p) {s : Set Ω} (hs : MeasurableSet s) (f : Ω → ℝ≥0∞) :
    lpNorm P p (fun ω => s.indicator f ω) = (∫⁻ ω in s, f ω ^ p ∂P) ^ (1 / p) := by
  unfold lpNorm
  congr 1
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro ω
  by_cases h : ω ∈ s
  · simp [Set.indicator, h]
  · simp [Set.indicator, h, ENNReal.zero_rpow_of_pos hp]

/-- **Monotonicity of `lpNorm` in the exponent** on a probability space:
`‖f‖_p ≤ ‖f‖_q` for `0 < p ≤ q`. -/
lemma trkKit_lpNorm_mono_exponent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) :
    lpNorm P p f ≤ lpNorm P q f := by
  unfold lpNorm
  rcases lt_or_eq_of_le hpq with hlt | hEq
  · have hq : 0 < q := lt_trans hp hlt
    set r : ℝ := q / p
    set r' : ℝ := q / (q - p)
    have hconj : r.HolderConjugate r' := by
      refine ⟨?_, by positivity, by positivity⟩
      simp only [r, r']
      field_simp
      ring
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj (f := fun ω => f ω ^ p)
      (g := fun _ => (1 : ℝ≥0∞)) (hf.pow_const p) aemeasurable_const
    have hleft : ∫⁻ a : Ω, ((fun ω => f ω ^ p) * (fun _ : Ω => (1 : ℝ≥0∞))) a ∂P
        = ∫⁻ ω, f ω ^ p ∂P := by simp
    have hright1 : ∫⁻ a : Ω, (f a ^ p) ^ r ∂P = ∫⁻ ω, f ω ^ q ∂P := by
      apply lintegral_congr
      intro ω
      rw [← ENNReal.rpow_mul]
      congr 1
      simp only [r]
      field_simp
    have hright2 : ∫⁻ a : Ω, (1 : ℝ≥0∞) ^ r' ∂P = 1 := by
      have hone : (fun _ : Ω => (1 : ℝ≥0∞) ^ r') = fun _ => (1 : ℝ≥0∞) := by
        funext ω
        exact ENNReal.one_rpow r'
      rw [hone, lintegral_one, measure_univ]
    have hH' : ∫⁻ ω, f ω ^ p ∂P ≤ (∫⁻ ω, f ω ^ q ∂P) ^ (1 / r) := by
      have h := hH
      rw [hleft, hright1, hright2] at h
      rwa [ENNReal.one_rpow, mul_one] at h
    have hexp : (1 / r) * (1 / p) = 1 / q := by
      simp only [r]
      field_simp
    refine le_trans (ENNReal.rpow_le_rpow hH' (by positivity : (0 : ℝ) ≤ 1 / p)) ?_
    rw [← ENNReal.rpow_mul, hexp]
  · rw [hEq]

/-! ## `avgNorm` calculus on `Fin N` -/

/-- `avgNorm 1` is the plain average. -/
lemma trkKit_avgNorm_one {N : ℕ} (u : Fin N → ℝ≥0∞) :
    avgNorm 1 u = (N : ℝ≥0∞)⁻¹ * ∑ i, u i := by
  unfold avgNorm
  simp [ENNReal.rpow_one]

/-- Monotonicity of `avgNorm` in the vector. -/
lemma trkKit_avgNorm_mono {N : ℕ} {p : ℝ} (hp : 0 < p) {f g : Fin N → ℝ≥0∞}
    (h : ∀ i, f i ≤ g i) : avgNorm p f ≤ avgNorm p g := by
  unfold avgNorm
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (h i) hp.le) (by positivity)

/-- `avgNorm p` of a constant vector. -/
lemma trkKit_avgNorm_const {N : ℕ} (hN : 1 ≤ N) {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    avgNorm p (fun _ : Fin N => ENNReal.ofReal r) = ENNReal.ofReal r := by
  unfold avgNorm
  have hterm : ∀ _ : Fin N, ENNReal.ofReal r ^ p = ENNReal.ofReal (r ^ p) :=
    fun _ => ENNReal.ofReal_rpow_of_nonneg hr hp.le
  have hcongr : (fun i : Fin N => ENNReal.ofReal r ^ p) = fun _ => ENNReal.ofReal (r ^ p) := by
    funext i
    exact hterm i
  rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (by omega : N ≠ 0)
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hNinv : (N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) = 1 := ENNReal.inv_mul_cancel hN0 hNtop
  rw [← mul_assoc, hNinv, one_mul]
  have hof : ENNReal.ofReal (r ^ p) = (ENNReal.ofReal r) ^ p :=
    (ENNReal.ofReal_rpow_of_nonneg hr hp.le).symm
  rw [hof, ← ENNReal.rpow_mul]
  have hmul : p * (1 / p) = 1 := by field_simp
  rw [hmul, ENNReal.rpow_one]

/-- **Power-mean monotonicity of `avgNorm`**: for `0 < p ≤ q`,
`‖u‖_{ℓ^p_N} ≤ ‖u‖_{ℓ^q_N}`. -/
lemma trkKit_avgNorm_mono_exponent {N : ℕ} (hN : 1 ≤ N) {u : Fin N → ℝ≥0∞} {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) : avgNorm p u ≤ avgNorm q u := by
  rcases lt_or_eq_of_le hpq with hlt | hEq
  · have hq : 0 < q := lt_trans hp hlt
    set S : ℝ≥0∞ := ∑ i : Fin N, u i ^ q
    set r : ℝ := q / p
    set r' : ℝ := q / (q - p)
    have hconj : r.HolderConjugate r' := by
      refine ⟨?_, by positivity, by positivity⟩
      simp only [r, r']
      field_simp
      ring
    have hH := ENNReal.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin N))
      (fun i => u i ^ p) (fun _ => (1 : ℝ≥0∞)) hconj
    have hleft : ∑ i ∈ (Finset.univ : Finset (Fin N)), u i ^ p * (1 : ℝ≥0∞)
        = ∑ i : Fin N, u i ^ p := by simp
    have hright1 : ∑ i ∈ (Finset.univ : Finset (Fin N)), (u i ^ p) ^ r = S := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← ENNReal.rpow_mul]
      congr 1
      simp only [r]
      field_simp
    have hright2 : ∑ i ∈ (Finset.univ : Finset (Fin N)), (1 : ℝ≥0∞) ^ r'
        = (N : ℝ≥0∞) := by
      simp [ENNReal.one_rpow]
    have hH' : ∑ i : Fin N, u i ^ p ≤ S ^ (1 / r) * (N : ℝ≥0∞) ^ (1 / r') := by
      have h := hH
      rw [hleft, hright1, hright2] at h
      exact h
    have hexp1 : (1 : ℝ) / r = p / q := by
      simp only [r]; field_simp
    have hexp2 : (1 : ℝ) / r' = (q - p) / q := by
      simp only [r']; field_simp
    rw [hexp1, hexp2] at hH'
    have hNpos : (0 : ℝ≥0∞) < (N : ℝ≥0∞) := by
      exact_mod_cast (by omega : 0 < N)
    have hN0 : (N : ℝ≥0∞) ≠ 0 := ne_of_gt hNpos
    have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    have hmain : (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, u i ^ p ≤ ((N : ℝ≥0∞)⁻¹ * S) ^ (p / q) := by
      refine le_trans (mul_le_mul_of_nonneg_left hH' (by positivity)) ?_
      have hpow : (N : ℝ≥0∞) ^ ((q - p) / q) = (N : ℝ≥0∞) ^ (1 - p / q) := by
        congr 1
        field_simp
      rw [hpow]
      have hsub : (N : ℝ≥0∞) ^ (1 - p / q) = (N : ℝ≥0∞) / (N : ℝ≥0∞) ^ (p / q) := by
        rw [ENNReal.rpow_sub 1 (p / q) hN0 hNtop, ENNReal.rpow_one]
      rw [hsub]
      have hRHS : ((N : ℝ≥0∞)⁻¹ * S) ^ (p / q) =
          S ^ (p / q) / (N : ℝ≥0∞) ^ (p / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ p / q),
          ENNReal.inv_rpow, ENNReal.div_eq_inv_mul]
      rw [hRHS]
      have hcalc : (N : ℝ≥0∞)⁻¹ * (S ^ (p / q) * ((N : ℝ≥0∞) / (N : ℝ≥0∞) ^ (p / q)))
          = S ^ (p / q) / (N : ℝ≥0∞) ^ (p / q) := by
        calc (N : ℝ≥0∞)⁻¹ * (S ^ (p / q) * ((N : ℝ≥0∞) / (N : ℝ≥0∞) ^ (p / q)))
            = (N : ℝ≥0∞)⁻¹ * (((N : ℝ≥0∞) * S ^ (p / q)) *
                ((N : ℝ≥0∞) ^ (p / q))⁻¹) := by
                rw [ENNReal.div_eq_inv_mul]; ring
          _ = ((N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)) *
                (S ^ (p / q) * ((N : ℝ≥0∞) ^ (p / q))⁻¹) := by ring
          _ = S ^ (p / q) * ((N : ℝ≥0∞) ^ (p / q))⁻¹ := by
                rw [ENNReal.inv_mul_cancel hN0 hNtop, one_mul]
          _ = S ^ (p / q) / (N : ℝ≥0∞) ^ (p / q) := by
                rw [ENNReal.div_eq_inv_mul, mul_comm]
      rw [hcalc]
    unfold avgNorm
    have hmain' : (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, u i ^ p ≤
        ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, u i ^ q) ^ (p / q) := hmain
    have hexp : (p / q) * (1 / p) = 1 / q := by
      field_simp
    refine le_trans (ENNReal.rpow_le_rpow hmain' (by positivity : (0 : ℝ) ≤ 1 / p)) ?_
    rw [← ENNReal.rpow_mul, hexp]
  · rw [hEq]

/-! ## `trackSup` monotonicity -/

/-- `trackSup` is monotone in the exponent `r` on `Fin N` with `N ≥ 1`. -/
lemma trkKit_trackSup_mono_exponent {N : ℕ} (hN : 1 ≤ N) {T r s : ℝ} (hr : 0 < r)
    (hrs : r ≤ s) (Z : Config N × Noise N → ℝ → Config N)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (ω : Config N × Noise N) :
    trackSup r T Z γ ω ≤ trackSup s T Z γ ω := by
  unfold trackSup
  refine iSup₂_le fun t ht => ?_
  have h1 : avgNorm r (fun i => dev Z γ ω i t) / ENNReal.ofReal t
      ≤ avgNorm s (fun i => dev Z γ ω i t) / ENNReal.ofReal t :=
    ENNReal.div_le_div_right (trkKit_avgNorm_mono_exponent hN hr hrs) _
  exact le_trans h1 (le_iSup₂_of_le t ht le_rfl)

/-- `trackSup` is monotone in the time horizon. -/
lemma trkKit_trackSup_mono_T {N : ℕ} {r T T' : ℝ} (hTT : T ≤ T')
    (Z : Config N × Noise N → ℝ → Config N)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (ω : Config N × Noise N) :
    trackSup r T Z γ ω ≤ trackSup r T' Z γ ω := by
  unfold trackSup
  refine iSup₂_le fun t ht => ?_
  exact le_iSup₂_of_le t ⟨ht.1, le_trans ht.2 hTT⟩ le_rfl

/-! ## Power Chebyshev bound -/

/-- **Power Chebyshev / Markov bound**: for `a > 0`, `r > 0`,
`P{f ≥ a} ≤ a^{-r} ∫ f^r`. -/
lemma trkKit_meas_ge_le_lintegral_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    P {ω | ENNReal.ofReal a ≤ f ω} ≤
      (∫⁻ ω, f ω ^ r ∂P) / ENNReal.ofReal (a ^ r) := by
  have hset : {ω : Ω | ENNReal.ofReal a ≤ f ω}
      = {ω : Ω | ENNReal.ofReal (a ^ r) ≤ f ω ^ r} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hpow : ENNReal.ofReal (a ^ r) = (ENNReal.ofReal a) ^ r :=
      (ENNReal.ofReal_rpow_of_nonneg ha.le hr.le).symm
    rw [hpow]
    exact (ENNReal.rpow_le_rpow_iff hr).symm
  have hε0 : ENNReal.ofReal (a ^ r) ≠ 0 := by
    have hpos : 0 < a ^ r := Real.rpow_pos_of_pos ha r
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hpos)
  rw [hset]
  exact meas_ge_le_lintegral_div (hf.pow_const r) hε0 ENNReal.ofReal_ne_top

/-! ## Power tail bounds and measurability -/

/-- `lpNorm` to the `p`-th power is the `p`-th `lintegral`. -/
lemma trkKit_lpNorm_rpow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℝ} (hp : p ≠ 0)
    (f : Ω → ℝ≥0∞) : lpNorm P p f ^ p = ∫⁻ ω, f ω ^ p ∂P := by
  unfold lpNorm
  rw [one_div]
  exact ENNReal.rpow_inv_rpow hp _

/-- Tail bound from an `r`-th moment bound in `lintegral` form. -/
lemma trkKit_meas_ge_le_of_lintegral_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {a p C : ℝ} (ha : 0 < a) (hp : 0 < p)
    (h : ∫⁻ ω, f ω ^ p ∂P ≤ ENNReal.ofReal C) :
    P {ω | ENNReal.ofReal a ≤ f ω} ≤ ENNReal.ofReal (C / a ^ p) := by
  refine le_trans (trkKit_meas_ge_le_lintegral_rpow hf ha hp) ?_
  refine le_trans (ENNReal.div_le_div h le_rfl) ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos ha p)]

/-- Tail bound from an `lpNorm` bound. -/
lemma trkKit_meas_ge_le_of_lpNorm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {p : ℝ} (hp : 0 < p)
    {B a : ℝ} (hB : 0 ≤ B) (ha : 0 < a) (h : lpNorm P p f ≤ ENNReal.ofReal B) :
    P {ω | ENNReal.ofReal a ≤ f ω} ≤ ENNReal.ofReal ((B / a) ^ p) := by
  have hpow := ENNReal.rpow_le_rpow h hp.le
  have hleft : lpNorm P p f ^ p = ∫⁻ ω, f ω ^ p ∂P := trkKit_lpNorm_rpow P hp.ne' f
  have hright : (ENNReal.ofReal B) ^ p = ENNReal.ofReal (B ^ p) :=
    ENNReal.ofReal_rpow_of_nonneg hB hp.le
  have hint : ∫⁻ ω, f ω ^ p ∂P ≤ ENNReal.ofReal (B ^ p) := by
    rw [← hleft, ← hright]
    exact hpow
  refine le_trans (trkKit_meas_ge_le_of_lintegral_rpow_le hf ha hp hint) ?_
  rw [Real.div_rpow hB ha.le p]

/-- Measurability of `avgNorm` in the parameter. -/
lemma trkKit_measurable_avgNorm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {r : ℝ}
    {u : Ω → Fin N → ℝ≥0∞} (h : ∀ i, Measurable fun ω => u ω i) :
    Measurable fun ω => avgNorm r (u ω) := by
  unfold avgNorm
  have hsum : Measurable fun ω => ∑ i : Fin N, u ω i ^ r :=
    Finset.measurable_sum Finset.univ (fun i _ => (h i).pow_const r)
  exact (hsum.const_mul (N : ℝ≥0∞)⁻¹).pow_const (1 / r)

/-! ## `H`-norm comparison `N ^ (c / q) ≤ exp c` -/

/-- The `H`-norm comparison `N ^ (c / q) ≤ exp c` when `log(e + N) ≤ q` and `c ≥ 0`. -/
lemma trkKit_rpow_le_exp_of_log_le {N : ℕ} (hN : 1 ≤ N) {c q : ℝ} (hc : 0 ≤ c)
    (hq : 0 < q) (hLq : Real.log (Real.exp 1 + (N : ℝ)) ≤ q) :
    (N : ℝ) ^ (c / q) ≤ Real.exp c := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [Real.rpow_def_of_pos hNpos]
  apply Real.exp_le_exp.mpr
  have hlog_le : Real.log (N : ℝ) ≤ Real.log (Real.exp 1 + (N : ℝ)) := by
    apply Real.log_le_log hNpos
    linarith [Real.exp_pos 1]
  have hlog_le_q : Real.log (N : ℝ) ≤ q := le_trans hlog_le hLq
  have hdiv : 0 ≤ c / q := div_nonneg hc hq.le
  calc Real.log (N : ℝ) * (c / q) ≤ q * (c / q) := by
        apply mul_le_mul_of_nonneg_right hlog_le_q hdiv
    _ = c := by rw [mul_comm]; exact div_mul_cancel₀ c hq.ne'

/-- The `H`-norm comparison with `q = ⌈log(e+N)⌉`: `N ^ (c / q) ≤ exp c` for `c ≥ 0`. -/
lemma trkKit_rpow_div_ceil_le_exp {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    (N : ℝ) ^ (c / (Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) : ℝ)) ≤ Real.exp c := by
  have hLge : (1 : ℝ) ≤ Real.log (Real.exp 1 + (N : ℝ)) := by
    have h1 : Real.exp 1 ≤ Real.exp 1 + (N : ℝ) := by
      have : (0 : ℝ) ≤ N := by exact_mod_cast Nat.zero_le N
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    simpa [Real.log_exp] using this
  have hqpos : (0 : ℝ) < (Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) : ℝ) := by
    have hpos_nat : 0 < Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) := by
      rw [Nat.ceil_pos]
      linarith
    exact_mod_cast hpos_nat
  exact trkKit_rpow_le_exp_of_log_le hN hc hqpos (Nat.le_ceil _)

/-- The `H`-norm comparison in terms of a natural `q ≥ log(e+N)`. -/
lemma trkKit_rpow_div_nat_le_exp {N q : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 ≤ c)
    (hLq : Real.log (Real.exp 1 + (N : ℝ)) ≤ (q : ℝ)) :
    (N : ℝ) ^ (c / (q : ℝ)) ≤ Real.exp c := by
  have hLge : (1 : ℝ) ≤ Real.log (Real.exp 1 + (N : ℝ)) := by
    have h1 : Real.exp 1 ≤ Real.exp 1 + (N : ℝ) := by
      have : (0 : ℝ) ≤ N := by exact_mod_cast Nat.zero_le N
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    simpa [Real.log_exp] using this
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by norm_num) (le_trans hLge hLq)
  exact trkKit_rpow_le_exp_of_log_le hN hc hqpos hLq


end VPFPChaos.Tracking
