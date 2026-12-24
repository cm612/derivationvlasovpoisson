module

public import RepulsiveChaos.Step.Exterior.Mean
public import RepulsiveChaos.Step.Exterior.Bernstein

/-!
E3 support: centred row summands and their mean bound.
-/

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory ProbabilityTheory Set

variable {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- Mean of the cut kernel at centre `x` over the one-particle phase law. -/
noncomputable def meanCut (χ : ℝ → ℝ) (ε σ r : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ w : Phase, nearCut χ ε σ r (x - w.1) ∂(phaseLaw f t)

/-- The one-particle phase law is a probability measure on a padded time window. -/
lemma phaseLaw_isProb (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    IsProbabilityMeasure (phaseLaw f t) := by
  constructor
  have h := ofReal_integral_eq_lintegral_ofReal (hf.probability t ht).1
    (Filter.Eventually.of_forall fun z => (hf.positive t ht z).le)
  rw [(hf.probability t ht).2] at h
  unfold phaseLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← h]
  simp

lemma inv_sq_le_one_of_one_lt {z : Pos} (h : 1 < ‖z‖) : (‖z‖ ^ 2)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by nlinarith)

/-- Uniform bound on the mean of the cut kernel: `‖meanCut x‖ ≤ ρ̄·3|B₁| + 1`. -/
lemma meanCut_norm_le (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r) (x : Pos) :
    ‖meanCut χ ε σ r f t x‖ ≤ rhoBound Cd cd * (3 * ballVol) + 1 := by
  unfold meanCut
  rw [phaseLaw_mean hf ht x (measurable_nearCut hχ ε σ r) (B := (r ^ 2)⁻¹)
    (fun z => nearCut_le_const hχ hr hr0 z)]
  have hφ : ∀ u : Pos, ‖nearCut χ ε σ r (x - u)‖ ≤
      (if ‖x - u‖ ≤ 1 then (‖x - u‖ ^ 2)⁻¹ else 0) + 1 := by
    intro u
    have hn := nearCut_norm_le (σ := σ) hχ hr hr0 (x - u)
    have h0 : 0 ≤ (‖x - u‖ ^ 2)⁻¹ := by positivity
    by_cases h1 : ‖x - u‖ ≤ 1
    · rw [if_pos h1]
      by_cases h2 : r < ‖x - u‖
      · rw [if_pos h2] at hn; linarith
      · rw [if_neg h2] at hn; linarith
    · rw [if_neg h1, zero_add]
      have h1' : 1 < ‖x - u‖ := not_le.mp h1
      by_cases h2 : r < ‖x - u‖
      · rw [if_pos h2] at hn
        linarith [inv_sq_le_one_of_one_lt h1']
      · rw [if_neg h2] at hn; linarith
  have hbound : ∀ u : Pos, ‖CoulombCutoff.spatialDensity f t u • nearCut χ ε σ r (x - u)‖ ≤
      rhoBound Cd cd * (if ‖x - u‖ ≤ 1 then (‖x - u‖ ^ 2)⁻¹ else 0) +
        CoulombCutoff.spatialDensity f t u := by
    intro u
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (spatial_nonneg hf ht u)]
    have hρ := spatial_le hf ht u
    have hρ0 := spatial_nonneg hf ht u
    have hF := hφ u
    have hI : 0 ≤ (if ‖x - u‖ ≤ 1 then (‖x - u‖ ^ 2)⁻¹ else 0) := by
      split_ifs <;> positivity
    nlinarith [mul_le_mul_of_nonneg_left hF hρ0, mul_le_mul_of_nonneg_right hρ hI]
  have hI1 : Integrable (fun u : Pos => rhoBound Cd cd *
      (if ‖x - u‖ ≤ 1 then (‖x - u‖ ^ 2)⁻¹ else 0)) :=
    Integrable.const_mul ((integrable_inv_sq_ball 1).comp_sub_left x) _
  have hI2 : Integrable (fun u : Pos => CoulombCutoff.spatialDensity f t u) :=
    spatial_integrable hf ht
  calc ‖∫ u : Pos, CoulombCutoff.spatialDensity f t u • nearCut χ ε σ r (x - u)‖
      ≤ ∫ u : Pos, ‖CoulombCutoff.spatialDensity f t u • nearCut χ ε σ r (x - u)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : Pos, (rhoBound Cd cd * (if ‖x - u‖ ≤ 1 then (‖x - u‖ ^ 2)⁻¹ else 0) +
          CoulombCutoff.spatialDensity f t u) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => norm_nonneg _)
          (hI1.add hI2) (Filter.Eventually.of_forall hbound)
    _ = rhoBound Cd cd * (3 * ballVol) + 1 := by
        rw [integral_add hI1 hI2, integral_const_mul, spatial_integral hf ht]
        have e := integral_sub_left_eq_self (μ := (volume : Measure Pos))
          (fun z : Pos => if ‖z‖ ≤ 1 then (‖z‖ ^ 2)⁻¹ else 0) x
        rw [e, integral_inv_sq_ball zero_le_one]
        ring

/-- The mean of the cut kernel is measurable in the centre. -/
lemma measurable_meanCut (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (ε σ r : ℝ) :
    Measurable (meanCut χ ε σ r f t) := by
  haveI := phaseLaw_isProb hf ht
  have hF : Measurable (Function.uncurry fun (x : Pos) (w : Phase) => nearCut χ ε σ r (x - w.1)) :=
    (measurable_nearCut hχ ε σ r).comp (measurable_fst.sub (measurable_fst.comp measurable_snd))
  exact (StronglyMeasurable.integral_prod_right' (f := Function.uncurry
    fun (x : Pos) (w : Phase) => nearCut χ ε σ r (x - w.1)) (ν := phaseLaw f t)
    hF.stronglyMeasurable).measurable

/-- Centred row summand at centre `x`: `c • (nearCut(x - w.1) - meanCut x)`. -/
noncomputable def cenVec (χ : ℝ → ℝ) (ε σ r : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (c : ℝ)
    (x : Pos) (w : Phase) : Pos :=
  c • (nearCut χ ε σ r (x - w.1) - meanCut χ ε σ r f t x)

lemma integrable_of_bdd {μ : Measure Phase} [IsFiniteMeasure μ] {g : Phase → Pos}
    (hg : Measurable g) {B : ℝ} (hB : ∀ w, ‖g w‖ ≤ B) : Integrable g μ :=
  (integrable_const B).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hB)

lemma real_univ_one (μ : Measure Phase) [IsProbabilityMeasure μ] : μ.real univ = 1 := by
  simp [Measure.real]

lemma integrable_of_bdd_real {μ : Measure Phase} [IsFiniteMeasure μ] {g : Phase → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ w, |g w| ≤ B) : Integrable g μ :=
  (integrable_const B).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hB w)

lemma nearCut_comp_measurable (hχ : RadialCutoff χ) (ε σ r : ℝ) (x : Pos) :
    Measurable (fun w : Phase => nearCut χ ε σ r (x - w.1)) :=
  (measurable_nearCut hχ ε σ r).comp (measurable_const.sub measurable_fst)

lemma cenVec_measurable (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (ε σ r c : ℝ) (x : Pos) :
    Measurable (cenVec χ ε σ r f t c x) :=
  ((nearCut_comp_measurable hχ ε σ r x).sub measurable_const).const_smul c

lemma cenVec_bound (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r) (c : ℝ) (x : Pos)
    (w : Phase) :
    ‖cenVec χ ε σ r f t c x w‖ ≤ |c| * ((r ^ 2)⁻¹ + (rhoBound Cd cd * (3 * ballVol) + 1)) := by
  unfold cenVec
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  calc ‖nearCut χ ε σ r (x - w.1) - meanCut χ ε σ r f t x‖
      ≤ ‖nearCut χ ε σ r (x - w.1)‖ + ‖meanCut χ ε σ r f t x‖ := norm_sub_le _ _
    _ ≤ (r ^ 2)⁻¹ + (rhoBound Cd cd * (3 * ballVol) + 1) :=
        add_le_add (nearCut_le_const (σ := σ) hχ hr hr0 _) (meanCut_norm_le hχ hf ht hr hr0 x)

lemma cenVec_integrable (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r) (c : ℝ) (x : Pos) :
    Integrable (cenVec χ ε σ r f t c x) (phaseLaw f t) := by
  haveI := phaseLaw_isProb hf ht
  exact integrable_of_bdd (cenVec_measurable hχ hf ht ε σ r c x)
    (fun w => cenVec_bound hχ hf ht hr hr0 c x w)

/-- The centred summand has zero mean in every coordinate. -/
lemma cenVec_centred (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r) (c : ℝ) (x : Pos)
    (j : Fin 3) :
    ∫ w, (cenVec χ ε σ r f t c x w).ofLp j ∂(phaseLaw f t) = 0 := by
  haveI := phaseLaw_isProb hf ht
  have hG := cenVec_integrable (σ := σ) hχ hf ht hr hr0 c x
  have hcoord := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j) hG
  have hint : Integrable (fun w : Phase => nearCut χ ε σ r (x - w.1)) (phaseLaw f t) :=
    integrable_of_bdd (nearCut_comp_measurable hχ ε σ r x)
      (fun w => nearCut_le_const (σ := σ) hχ hr hr0 _)
  have hzero : ∫ w, cenVec χ ε σ r f t c x w ∂(phaseLaw f t) = 0 := by
    unfold cenVec
    rw [integral_smul, integral_sub hint (integrable_const _), integral_const]
    have hm : ∫ w : Phase, nearCut χ ε σ r (x - w.1) ∂(phaseLaw f t) =
        meanCut χ ε σ r f t x := rfl
    rw [hm, real_univ_one, one_smul, sub_self, smul_zero]
  rw [hzero, map_zero] at hcoord
  exact hcoord

/-- Second-moment bound for the centred summand. -/
lemma cenVec_var (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r) (c : ℝ) (x : Pos) :
    ∫ w, ‖cenVec χ ε σ r f t c x w‖ ^ 2 ∂(phaseLaw f t) ≤
      c ^ 2 * (2 * (rhoBound Cd cd * (3 * ballVol * r⁻¹)) +
        2 * (rhoBound Cd cd * (3 * ballVol) + 1) ^ 2) := by
  haveI := phaseLaw_isProb hf ht
  set C0 := rhoBound Cd cd * (3 * ballVol) + 1 with hC0
  have hC0nn : 0 ≤ C0 := by
    have : 0 ≤ rhoBound Cd cd := rhoBound_nonneg hf.C_pos.le
    have : 0 ≤ ballVol := by
      unfold ballVol; exact measureReal_nonneg
    nlinarith
  have hpt : ∀ w : Phase, ‖cenVec χ ε σ r f t c x w‖ ^ 2 ≤
      c ^ 2 * (2 * ‖nearCut χ ε σ r (x - w.1)‖ ^ 2 + 2 * C0 ^ 2) := by
    intro w
    unfold cenVec
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h1 : ‖nearCut χ ε σ r (x - w.1) - meanCut χ ε σ r f t x‖ ≤
        ‖nearCut χ ε σ r (x - w.1)‖ + ‖meanCut χ ε σ r f t x‖ := norm_sub_le _ _
    have h2 : ‖meanCut χ ε σ r f t x‖ ≤ C0 := meanCut_norm_le hχ hf ht hr hr0 x
    have h3 : ‖nearCut χ ε σ r (x - w.1) - meanCut χ ε σ r f t x‖ ^ 2 ≤
        (‖nearCut χ ε σ r (x - w.1)‖ + ‖meanCut χ ε σ r f t x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : ‖meanCut χ ε σ r f t x‖ ^ 2 ≤ C0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    nlinarith [sq_nonneg (‖nearCut χ ε σ r (x - w.1)‖ - ‖meanCut χ ε σ r f t x‖)]
  have hsqInt : Integrable (fun w : Phase => ‖nearCut χ ε σ r (x - w.1)‖ ^ 2)
      (phaseLaw f t) := by
    refine integrable_of_bdd_real ((nearCut_comp_measurable hχ ε σ r x).norm.pow_const 2)
      (B := ((r ^ 2)⁻¹) ^ 2) fun w => ?_
    have hn := nearCut_le_const (σ := σ) hχ hr hr0 (x - w.1)
    have hn0 : 0 ≤ ‖nearCut χ ε σ r (x - w.1)‖ := norm_nonneg _
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ hn0 hn 2
  have hR : Integrable (fun w : Phase => c ^ 2 * (2 * ‖nearCut χ ε σ r (x - w.1)‖ ^ 2 +
      2 * C0 ^ 2)) (phaseLaw f t) :=
    (((hsqInt.const_mul 2).add (integrable_const _))).const_mul _
  have hsec := second_moment (σ := σ) hχ hf ht hr hr0 x
  calc ∫ w, ‖cenVec χ ε σ r f t c x w‖ ^ 2 ∂(phaseLaw f t)
      ≤ ∫ w, c ^ 2 * (2 * ‖nearCut χ ε σ r (x - w.1)‖ ^ 2 + 2 * C0 ^ 2) ∂(phaseLaw f t) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => by positivity) hR
          (Filter.Eventually.of_forall hpt)
    _ = c ^ 2 * (2 * ∫ w, ‖nearCut χ ε σ r (x - w.1)‖ ^ 2 ∂(phaseLaw f t) + 2 * C0 ^ 2) := by
        rw [integral_const_mul, integral_add (hsqInt.const_mul 2) (integrable_const _),
          integral_const_mul, integral_const, real_univ_one, one_smul]
    _ ≤ c ^ 2 * (2 * (rhoBound Cd cd * (3 * ballVol * r⁻¹)) + 2 * C0 ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
        linarith

lemma ballVol_nonneg : 0 ≤ ballVol := by
  unfold ballVol
  exact measureReal_nonneg

/-- Variance constant of one centred summand. -/
noncomputable def cVar (Cd cd r c : ℝ) : ℝ :=
  c ^ 2 * (2 * (rhoBound Cd cd * (3 * ballVol * r⁻¹)) +
    2 * (rhoBound Cd cd * (3 * ballVol) + 1) ^ 2)

/-- Uniform bound constant of one centred summand. -/
noncomputable def cBound (Cd cd r c : ℝ) : ℝ :=
  |c| * ((r ^ 2)⁻¹ + (rhoBound Cd cd * (3 * ballVol) + 1))

lemma cVar_nonneg {Cd cd r c : ℝ} (hC : 0 ≤ Cd) (hr0 : 0 < r) : 0 ≤ cVar Cd cd r c := by
  unfold cVar
  have h1 := rhoBound_nonneg (cd := cd) hC
  have h2 := ballVol_nonneg
  have h3 : 0 ≤ rhoBound Cd cd * (3 * ballVol) + 1 := by nlinarith
  have h4 : 0 ≤ rhoBound Cd cd * (3 * ballVol * r⁻¹) := by
    apply mul_nonneg h1; apply mul_nonneg (by linarith) (inv_nonneg.2 hr0.le)
  positivity

lemma cBound_pos {Cd cd r c : ℝ} (hC : 0 ≤ Cd) (hr0 : 0 < r) (hc : c ≠ 0) :
    0 < cBound Cd cd r c := by
  unfold cBound
  have h1 := rhoBound_nonneg (cd := cd) hC
  have h2 := ballVol_nonneg
  have : 0 < |c| := abs_pos.2 hc
  have : 0 < (r ^ 2)⁻¹ := by positivity
  have : 0 ≤ rhoBound Cd cd * (3 * ballVol) := by nlinarith
  positivity

/-- Joint measurability of the centred summand in centre and mark. -/
lemma cenVec_joint_measurable (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (ε σ r c : ℝ) :
    Measurable (fun p : Pos × Phase => cenVec χ ε σ r f t c p.1 p.2) := by
  unfold cenVec
  exact (((measurable_nearCut hχ ε σ r).comp
    (measurable_fst.sub (measurable_fst.comp measurable_snd))).sub
    ((measurable_meanCut hχ hf ht ε σ r).comp measurable_fst)).const_smul c

/-- Bernstein threshold for a centred row sum over `n` i.i.d. summands. -/
noncomputable def rowThr (n : ℕ) (Cd cd r c t' : ℝ) : ℝ :=
  Real.sqrt 3 * (Real.sqrt (2 * ((n : ℝ) * cVar Cd cd r c) * t') +
    2 / 3 * cBound Cd cd r c * t')

/-- Bernstein bound for the centred row sum at a fixed centre `x`. -/
lemma row_fibre_bound (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r) {c : ℝ} (hc : 0 < c)
    {n : ℕ} (S : Finset (Fin n)) {t' : ℝ} (ht' : 0 ≤ t') (x : Phase) :
    Measure.pi (fun _ : Fin n => phaseLaw f t)
        {ω | rowThr n Cd cd r c t' ≤ ‖∑ k ∈ S, cenVec χ ε σ r f t c x.1 (ω k)‖}
      ≤ ENNReal.ofReal (6 * Real.exp (-t')) := by
  haveI := phaseLaw_isProb hf ht
  have hbd : ∀ (z : Phase) (j : Fin 3), |(cenVec χ ε σ r f t c x.1 z).ofLp j| ≤ cBound Cd cd r c := by
    intro z j
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (cenVec_bound (σ := σ) hχ hf ht hr hr0 c x.1 z)
  unfold rowThr
  exact fibre_signed_vector (phaseLaw f t) (cenVec χ ε σ r f t c x.1)
    (cenVec_measurable hχ hf ht ε σ r c x.1) S (cBound_pos hf.C_pos.le hr0 hc.ne')
    (cVar_nonneg hf.C_pos.le hr0)
    (fun j => cenVec_centred hχ hf ht hr hr0 c x.1 j) hbd
    (cenVec_var (σ := σ) hχ hf ht hr hr0 c x.1) t' ht'

/-- The event on `Phase × (Fin n → Phase)` with centre `p.1` and the other labels `p.2`. -/
noncomputable def rowSet (n : ℕ) (χ : ℝ → ℝ) (ε σ r : ℝ) (f : ℝ → Phase → ℝ) (t c Cd cd t' : ℝ)
    (i₀ : Fin (n + 1)) (J : Finset (Fin (n + 1))) : Set (Phase × (Fin n → Phase)) :=
  {p | rowThr n Cd cd r c t' ≤
    ‖∑ k ∈ Finset.univ.filter (fun k => i₀.succAbove k ∈ J), cenVec χ ε σ r f t c p.1.1 (p.2 k)‖}

lemma rowSet_measurable (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (ε σ r c Cd' cd' t' : ℝ) {n : ℕ} (i₀ : Fin (n + 1))
    (J : Finset (Fin (n + 1))) :
    MeasurableSet (rowSet n χ ε σ r f t c Cd' cd' t' i₀ J) := by
  show MeasurableSet {p : Phase × (Fin n → Phase) | rowThr n Cd' cd' r c t' ≤
    ‖∑ k ∈ Finset.univ.filter (fun k => i₀.succAbove k ∈ J), cenVec χ ε σ r f t c p.1.1 (p.2 k)‖}
  apply measurableSet_le
  · exact measurable_const
  · apply Measurable.norm
    apply Finset.measurable_sum
    intro k _
    have h1 : Measurable fun p : Phase × (Fin n → Phase) => p.1.1 :=
      measurable_fst.comp measurable_fst
    have h2 : Measurable fun p : Phase × (Fin n → Phase) => p.2 k :=
      (measurable_pi_apply k).comp measurable_snd
    have h3 : Measurable fun p : Phase × (Fin n → Phase) => (p.2 k).1 :=
      measurable_fst.comp h2
    unfold cenVec
    exact (((measurable_nearCut hχ ε σ r).comp (h1.sub h3)).sub
      ((measurable_meanCut hχ hf ht ε σ r).comp h1)).const_smul c

/-- Conditional row bound: for a fixed centre label `i₀`, the centred row sum over `J \ {i₀}`
exceeds the Bernstein threshold with probability at most `6 exp(-t')`. -/
lemma row_prob (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r) {c : ℝ} (hc : 0 < c)
    {n : ℕ} (J : Finset (Fin (n + 1))) (i₀ : Fin (n + 1)) {t' : ℝ} (ht' : 0 ≤ t') :
    Measure.pi (fun _ : Fin (n + 1) => phaseLaw f t)
        {Z | rowThr n Cd cd r c t' ≤
          ‖∑ j ∈ J.filter (fun j => j ≠ i₀), cenVec χ ε σ r f t c (Z i₀).1 (Z j)‖}
      ≤ ENNReal.ofReal (6 * Real.exp (-t')) := by
  haveI := phaseLaw_isProb hf ht
  have hfib : ∀ x : Phase, Measure.pi (fun _ : Fin n => phaseLaw f t)
      (Prod.mk x ⁻¹' rowSet n χ ε σ r f t c Cd cd t' i₀ J) ≤
        ENNReal.ofReal (6 * Real.exp (-t')) := by
    intro x
    have e : Prod.mk x ⁻¹' rowSet n χ ε σ r f t c Cd cd t' i₀ J =
        {ω : Fin n → Phase | rowThr n Cd cd r c t' ≤
          ‖∑ k ∈ Finset.univ.filter (fun k => i₀.succAbove k ∈ J), cenVec χ ε σ r f t c x.1 (ω k)‖} :=
      Set.ext fun ω => Iff.rfl
    rw [e]
    exact row_fibre_bound (σ := σ) hχ hf ht hr hr0 hc _ ht' x
  have key := pi_fibre_le (phaseLaw f t) i₀ (rowSet n χ ε σ r f t c Cd cd t' i₀ J)
    (rowSet_measurable hχ hf ht ε σ r c Cd cd t' i₀ J) _ hfib
  have hset : {Z : Fin (n + 1) → Phase | rowThr n Cd cd r c t' ≤
      ‖∑ j ∈ J.filter (fun j => j ≠ i₀), cenVec χ ε σ r f t c (Z i₀).1 (Z j)‖} =
      {Z | (Z i₀, fun k => Z (i₀.succAbove k)) ∈ rowSet n χ ε σ r f t c Cd cd t' i₀ J} := by
    ext Z
    simp only [Set.mem_ofPred_eq, rowSet]
    rw [sum_filter_ne_eq, Finset.sum_filter]
  rw [hset]
  exact key

end RepulsiveChaos
