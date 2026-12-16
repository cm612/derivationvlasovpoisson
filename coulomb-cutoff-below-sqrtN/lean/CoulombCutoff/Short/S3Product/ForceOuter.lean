module

public import CoulombCutoff.Short.S3Product.Exponents
public import CoulombCutoff.Infra.Probability.Bernstein
public import CoulombCutoff.Short.S3Product.ForceRows

/-!
# The force error, outer part: `eq:force` (3.3b), `|x_i - x_k| > b`

Realises the outer part of the second estimate of `eq:force` (rev4 L476-485, R4.3.6, node A.S3.4):
split `∑_{k∈I} C_ik` at `b = N^{-1/4}`; "retain the field subtraction in the outer part"; Bernstein
bounds each partial row in absolute value by `C_A (b + √(p/(Nb)) + p/(N b²)) ≲_A b`, since the
omitted field is `O(b)` and the outer force has second moment `O(1/b)`.
Lean form: `outerRow` is the vector `∑_{k ∈ I, k ≠ i} [N⁻¹ K_ε(x_i - x_k) 1_{|x_i-x_k|>b} - (N-1)⁻¹ E_t(x_i)]`;
the exceptional set (over a fixed `I`) has probability `≤ e^{-Ap}` for all rows at once.
Proof route: the summands are centred, bounded signed vector variables, so the variance form
`bernstein_signed_vector` (Infra/Probability/Bernstein.lean, `bernstein_signed` coordinatewise;
REVIEW_FINDINGS F9) applies, not `bernstein_sum_le` (non-negative variables).

Route (Lean): conditioning on the centre `z_i` (`pi_centre_le`, `row_bernstein_signed_vector` of
ForceRows) with the centred summand `outerCentred` (the outer kernel minus its `μ_t`-mean); the
mean of the outer part differs from `(N-1)⁻¹ E_t` by `O(b)` since `E_t = ∫ K dμ_t`
(`selfField_eq_integral`) and `∫_{|w|≤b} |K| ≲ b` (`norm_field_sub_outerMean_le`).

Main declarations: `outerRow`, `force_outer_part_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Set Metric


lemma measurable_coulombKernel (ω : ℝ) : Measurable (coulombKernel ω) := by
  unfold coulombKernel
  exact (measurable_const.mul ((measurable_norm.pow_const 3).inv)).smul measurable_id

/-- Generic total mass: any function dominated by `‖w‖⁻²`. -/
lemma lintegral_total_le_of_inv_sq {ω : ℝ} {f : ℝ → Phase → ℝ} {t c' C : ℝ}
    (h : SlicedBounds ω f t c' C) (G : Pos → ℝ) (hG : ∀ w, G w ≤ (‖w‖ ^ 2)⁻¹) (x : Pos) :
    ∫⁻ z, ENNReal.ofReal (G (x - z.1)) ∂sliceMeasure f t ≤
      decayMass c' C * ENNReal.ofReal polarConst + 1 := by
  have := h.isProbabilityMeasure
  calc _ ≤ ∫⁻ z, (ENNReal.ofReal (if ‖x - z.1‖ ≤ 1 then (‖x - z.1‖ ^ 2)⁻¹ else 0)
        + 1) ∂sliceMeasure f t := by
        refine lintegral_mono (fun z => ?_)
        by_cases hz : ‖x - z.1‖ ≤ 1
        · simp only [hz, ↓reduceIte]
          exact le_self_add.trans' (ENNReal.ofReal_le_ofReal (hG _))
        · have h1 : (‖x - z.1‖ ^ 2)⁻¹ ≤ 1 := by
            have : 1 < ‖x - z.1‖ := not_le.1 hz
            exact inv_le_one_of_one_le₀ (one_le_pow₀ this.le)
          simp only [hz, ↓reduceIte, ENNReal.ofReal_zero, zero_add]
          calc _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal ((hG _).trans h1)
            _ = 1 := ENNReal.ofReal_one
    _ = ∫⁻ z, ENNReal.ofReal (if ‖x - z.1‖ ≤ 1 then (‖x - z.1‖ ^ 2)⁻¹ else 0)
          ∂sliceMeasure f t + 1 := by
        rw [lintegral_add_right _ measurable_const]; simp
    _ ≤ _ := by
        gcongr
        calc _ ≤ decayMass c' C * ∫⁻ w : Pos, ENNReal.ofReal (if ‖w‖ ≤ 1 then (‖w‖ ^ 2)⁻¹ else 0) :=
              lintegral_slice_sub_le h _ (measurable_ga 1) x
          _ ≤ decayMass c' C * ENNReal.ofReal (polarConst * 1) := by
              gcongr; exact lintegral_inv_sq_ball one_pos
          _ = _ := by rw [mul_one]

/-- Generic ball mass. -/
lemma lintegral_ball_le_of_inv_sq {ω : ℝ} {f : ℝ → Phase → ℝ} {t c' C : ℝ}
    (h : SlicedBounds ω f t c' C) {b : ℝ} (hb : 0 < b) (G : Pos → ℝ)
    (hG : ∀ w, G w ≤ (‖w‖ ^ 2)⁻¹) (x : Pos) :
    ∫⁻ z, ENNReal.ofReal (if ‖x - z.1‖ ≤ b then G (x - z.1) else 0) ∂sliceMeasure f t ≤
      decayMass c' C * ENNReal.ofReal (polarConst * b) := by
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (if ‖x - z.1‖ ≤ b then (‖x - z.1‖ ^ 2)⁻¹ else 0)
        ∂sliceMeasure f t := by
        refine lintegral_mono (fun z => ENNReal.ofReal_le_ofReal ?_)
        split_ifs
        · exact hG _
        · exact le_rfl
    _ ≤ decayMass c' C * ∫⁻ w : Pos, ENNReal.ofReal (if ‖w‖ ≤ b then (‖w‖ ^ 2)⁻¹ else 0) :=
        lintegral_slice_sub_le h _ (measurable_ga b) x
    _ ≤ _ := by gcongr; exact lintegral_inv_sq_ball hb

/-- The Coulomb kernel is integrable against `μ_t`. -/
lemma integrable_coulomb_slice {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (hc' : 0 < c') (h : SlicedBounds ω f t c' C) (x : Pos) :
    Integrable (fun z : Phase => coulombKernel ω (x - z.1)) (sliceMeasure f t) := by
  refine ⟨((measurable_coulombKernel ω).comp (measurable_const.sub measurable_fst)).aestronglyMeasurable, ?_⟩
  have := lintegral_total_le_of_inv_sq h (fun w => ‖coulombKernel ω w‖)
    (fun w => norm_coulombKernel_le_inv_sq hω w) x
  have hne : decayMass c' C * ENNReal.ofReal polarConst + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (decayMass_lt_top hc' C).ne ENNReal.ofReal_ne_top,
      ENNReal.one_ne_top⟩
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 hne)
  simpa [ofReal_norm] using this

/-- The field is the `μ_t`-average of the Coulomb kernel. -/
lemma selfField_eq_integral {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (hc' : 0 < c') (h : SlicedBounds ω f t c' C) (x : Pos) :
    selfField ω f t x = ∫ z, coulombKernel ω (x - z.1) ∂sliceMeasure f t := by
  have hint := integrable_coulomb_slice hω hc' h x
  unfold sliceMeasure at hint ⊢
  have hm := measurable_slice_density h
  have hlt : ∀ᵐ z ∂(volume : Measure Phase), ENNReal.ofReal (f t z) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul hm hlt]
  have hint' := (integrable_withDensity_iff_integrable_smul' hm hlt).1 hint
  have e : ∀ z : Phase, (ENNReal.ofReal (f t z)).toReal = f t z := fun z =>
    ENNReal.toReal_ofReal (h.pos z).le
  simp only [e] at hint' ⊢
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [Measure.volume_eq_prod] at hint')]
  unfold selfField spatialDensity
  refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  simp only
  rw [integral_smul_const]


/-! ### The outer kernel -/

/-- `κ_b(w) = K_ε(w) 1_{|w| > b}`. -/
noncomputable def outerKernel (ω ε b : ℝ) (w : Pos) : Pos :=
  if b < ‖w‖ then maxCutoffKernel ω ε w else 0

lemma measurable_outerKernel (ω : ℝ) {ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    Measurable (outerKernel ω ε b) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    (continuous_maxCutoffKernel ω hε).measurable measurable_const

lemma norm_outerKernel_le_kernel {ω : ℝ} {ε : ℝ} (b : ℝ) (w : Pos) :
    ‖outerKernel ω ε b w‖ ≤ ‖maxCutoffKernel ω ε w‖ := by
  unfold outerKernel; split_ifs <;> simp

lemma norm_outerKernel_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {ε b : ℝ} (hε : 0 < ε)
    (hb : 0 < b) (w : Pos) : ‖outerKernel ω ε b w‖ ≤ (b ^ 2)⁻¹ := by
  unfold outerKernel
  split_ifs with h
  · exact (norm_maxCutoffKernel_le_inv_sq hω hε w).trans
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ hb.le h.le 2))
  · simp; positivity

lemma norm_outerKernel_sq {ω ε b : ℝ} (w : Pos) :
    ‖outerKernel ω ε b w‖ ^ 2 = if b < ‖w‖ then ‖maxCutoffKernel ω ε w‖ ^ 2 else 0 := by
  unfold outerKernel; split_ifs <;> simp

/-- Mean of the outer kernel against `μ_t`. -/
noncomputable def outerMean (ω ε b : ℝ) (μ : Measure Phase) (x : Pos) : Pos :=
  ∫ z, outerKernel ω ε b (x - z.1) ∂μ

lemma measurable_outerMean {ω : ℝ} {ε : ℝ} (hε : 0 < ε) (b : ℝ) (μ : Measure Phase)
    [IsProbabilityMeasure μ] : Measurable (outerMean ω ε b μ) := by
  have hm : Measurable (fun q : Pos × Phase => outerKernel ω ε b (q.1 - q.2.1)) :=
    (measurable_outerKernel ω hε b).comp (measurable_fst.sub (measurable_fst.comp measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

lemma integrable_outerKernel {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {ε b : ℝ} (hε : 0 < ε)
    (hb : 0 < b) (μ : Measure Phase) [IsProbabilityMeasure μ] (x : Pos) :
    Integrable (fun z : Phase => outerKernel ω ε b (x - z.1)) μ :=
  Integrable.of_bound ((measurable_outerKernel ω hε b).comp
    (measurable_const.sub measurable_fst)).aestronglyMeasurable (b ^ 2)⁻¹
    (Filter.Eventually.of_forall (fun _ => norm_outerKernel_le hω hε hb _))


lemma integrable_norm_kernel {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (x : Pos) :
    Integrable (fun z : Phase => ‖maxCutoffKernel ω ε (x - z.1)‖) μ :=
  Integrable.of_bound (((continuous_maxCutoffKernel ω hε).comp
    (continuous_const.sub continuous_fst)).norm.aestronglyMeasurable) (ε ^ 2)⁻¹
    (Filter.Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact norm_maxCutoffKernel_le_eps hω hε _))

lemma norm_outerMean_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (hc' : 0 < c') (h : SlicedBounds ω f t c' C) {ε b : ℝ} (hε : 0 < ε)
    (x : Pos) : ‖outerMean ω ε b (sliceMeasure f t) x‖ ≤ kernelMassConst c' C := by
  have := h.isProbabilityMeasure
  unfold outerMean
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (integrable_norm_kernel hω hε _ x) (Filter.Eventually.of_forall (fun z => ?_)))
    (integral_kernel_norm_le hω hc' h hε x)
  exact norm_outerKernel_le_kernel b _

lemma norm_field_sub_outerMean_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (hc' : 0 < c') (h : SlicedBounds ω f t c' C) {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b)
    (hεb : ε ≤ b) (x : Pos) :
    ‖selfField ω f t x - outerMean ω ε b (sliceMeasure f t) x‖ ≤
      (decayMass c' C).toReal * polarConst * b := by
  have := h.isProbabilityMeasure
  rw [selfField_eq_integral hω hc' h x]
  unfold outerMean
  rw [← integral_sub (integrable_coulomb_slice hω hc' h x) (integrable_outerKernel hω hε hb _ x)]
  have hpt : ∀ z : Phase, ‖coulombKernel ω (x - z.1) - outerKernel ω ε b (x - z.1)‖ ≤
      if ‖x - z.1‖ ≤ b then ‖coulombKernel ω (x - z.1)‖ else 0 := by
    intro z
    unfold outerKernel
    by_cases hz : b < ‖x - z.1‖
    · have : ε ≤ ‖x - z.1‖ := hεb.trans hz.le
      simp only [hz, ↓reduceIte, maxCutoffKernel_eq_coulomb ω this, sub_self, norm_zero,
        not_le.2 hz]
      exact le_rfl
    · simp only [hz, ↓reduceIte, sub_zero, not_lt.1 hz]
      exact le_rfl
  refine (norm_integral_le_integral_norm _).trans ?_
  have hne : decayMass c' C * ENNReal.ofReal (polarConst * b) ≠ ⊤ :=
    ENNReal.mul_ne_top (decayMass_lt_top hc' C).ne ENNReal.ofReal_ne_top
  have hmeas : Measurable (fun z : Phase =>
      if ‖x - z.1‖ ≤ b then ‖coulombKernel ω (x - z.1)‖ else 0) :=
    Measurable.ite (measurableSet_le (measurable_norm.comp (measurable_const.sub measurable_fst))
      measurable_const) (((measurable_coulombKernel ω).comp
        (measurable_const.sub measurable_fst)).norm) measurable_const
  have h1 : ∫ z, ‖coulombKernel ω (x - z.1) - outerKernel ω ε b (x - z.1)‖ ∂sliceMeasure f t ≤
      ∫ z, (if ‖x - z.1‖ ≤ b then ‖coulombKernel ω (x - z.1)‖ else 0) ∂sliceMeasure f t := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      (Filter.Eventually.of_forall hpt)
    exact Integrable.mono' (integrable_coulomb_slice hω hc' h x).norm hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> simp)]
        split_ifs <;> simp))
  refine h1.trans ?_
  have h2 := integral_le_of_lintegral_le (P := sliceMeasure f t)
    (g := fun z : Phase => if ‖x - z.1‖ ≤ b then ‖coulombKernel ω (x - z.1)‖ else 0)
    (fun z => by split_ifs <;> simp) hmeas.aestronglyMeasurable hne
    (lintegral_ball_le_of_inv_sq h hb (fun w => ‖coulombKernel ω w‖)
      (fun w => norm_coulombKernel_le_inv_sq hω w) x)
  refine h2.trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by have := polarConst_nonneg; positivity)]
  ring


/-! ### Scales -/

lemma outerScale_pos {N : ℕ} (hN : 1 ≤ N) : 0 < outerScale N := by
  unfold outerScale
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

lemma outerScale_le_one {N : ℕ} (hN : 1 ≤ N) : outerScale N ≤ 1 := by
  unfold outerScale
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)

lemma inv_le_outerScale {N : ℕ} (hN : 1 ≤ N) : (N : ℝ)⁻¹ ≤ outerScale N := by
  unfold outerScale
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

lemma shortCutoff_le_outerScale {N : ℕ} (hN : 1 ≤ N) : shortCutoff N ≤ outerScale N := by
  unfold shortCutoff outerScale
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

/-- The mean term of an outer row is `O(b)`. -/
lemma mean_term_le {n : ℕ} (hn : 2 ≤ n) (card : ℕ) (hcard : card ≤ n - 1) (Mo Ef : Pos)
    (B C b : ℝ) (hB : ‖Ef - Mo‖ ≤ B) (hC : ‖Ef‖ ≤ C) (hb : (n : ℝ)⁻¹ ≤ b) (hB0 : 0 ≤ B) :
    ‖(card : ℝ) • ((n : ℝ)⁻¹ • Mo - ((n : ℝ) - 1)⁻¹ • Ef)‖ ≤ B + C * b := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hcard' : (card : ℝ) ≤ (n : ℝ) - 1 := by
    have : card + 1 ≤ n := by omega
    have : ((card + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at this; linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have heq : (n : ℝ)⁻¹ • Mo - ((n : ℝ) - 1)⁻¹ • Ef =
      (n : ℝ)⁻¹ • (Mo - Ef) + ((n : ℝ)⁻¹ - ((n : ℝ) - 1)⁻¹) • Ef := by
    simp only [smul_sub, sub_smul]; abel
  have h1 : ‖(n : ℝ)⁻¹ • (Mo - Ef)‖ ≤ (n : ℝ)⁻¹ * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn0), norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hB (inv_nonneg.2 hn0.le)
  have h2 : ‖((n : ℝ)⁻¹ - ((n : ℝ) - 1)⁻¹) • Ef‖ ≤ ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * C := by
    rw [norm_smul, Real.norm_eq_abs]
    have : (n : ℝ)⁻¹ - ((n : ℝ) - 1)⁻¹ = -((n : ℝ) * ((n : ℝ) - 1))⁻¹ := by
      field_simp; ring
    rw [this, abs_neg, abs_of_pos (inv_pos.2 (mul_pos hn0 hn1))]
    exact mul_le_mul_of_nonneg_left hC (inv_nonneg.2 (mul_pos hn0 hn1).le)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), heq]
  have h3 := (norm_add_le _ _).trans (add_le_add h1 h2)
  calc (card : ℝ) * ‖(n : ℝ)⁻¹ • (Mo - Ef) + ((n : ℝ)⁻¹ - ((n : ℝ) - 1)⁻¹) • Ef‖
      ≤ ((n : ℝ) - 1) * ((n : ℝ)⁻¹ * B + ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * C) :=
        mul_le_mul hcard' h3 (norm_nonneg _) hn1.le
    _ = ((n : ℝ) - 1) / n * B + (n : ℝ)⁻¹ * C := by field_simp
    _ ≤ B + C * b := by
        have e1 : ((n : ℝ) - 1) / n * B ≤ B := by
          have : ((n : ℝ) - 1) / n ≤ 1 := by
            rw [div_le_one hn0]; linarith
          exact mul_le_of_le_one_left hB0 this
        have e2 : (n : ℝ)⁻¹ * C ≤ C * b := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hb hC0
        linarith


/-! ### Bernstein for one outer row -/

/-- The outer part of the row sum over `I` at distance threshold `b`, keeping the field
subtraction (rev4 L478; A.S3.4). -/
noncomputable def outerRow (ω : ℝ) (f : ℝ → Phase → ℝ) (t b : ℝ) {N : ℕ} (I : Finset (Fin N))
    (Z : Config N) (i : Fin N) : Pos :=
  ∑ k ∈ I.erase i,
    ((if b < ‖(Z i).1 - (Z k).1‖ then
        (N : ℝ)⁻¹ • maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1) else 0)
      - ((N : ℝ) - 1)⁻¹ • selfField ω f t (Z i).1)

/-- The centred summand of an outer row. -/
noncomputable def outerCentred (ω : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (N : ℕ) (z z' : Phase) : Pos :=
  (N : ℝ)⁻¹ • (outerKernel ω (shortCutoff N) (outerScale N) (z.1 - z'.1) -
    outerMean ω (shortCutoff N) (outerScale N) (sliceMeasure f t) z.1)

/-- The second-moment constant `R κ` of the radial integrals. -/
noncomputable def radialConst (c' C : ℝ) : ℝ := (decayMass c' C).toReal * polarConst

lemma radialConst_nonneg (c' C : ℝ) : 0 ≤ radialConst c' C :=
  mul_nonneg ENNReal.toReal_nonneg polarConst_nonneg

/-- Decomposition of an outer row into a centred sum and a mean term. -/
lemma outerRow_eq {ω : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} {N : ℕ} (I : Finset (Fin N))
    (Z : Config N) (i : Fin N) :
    outerRow ω f t (outerScale N) I Z i =
      ∑ k ∈ I.erase i, outerCentred ω f t N (Z i) (Z k) +
      ((I.erase i).card : ℝ) • ((N : ℝ)⁻¹ • outerMean ω (shortCutoff N) (outerScale N)
          (sliceMeasure f t) (Z i).1 - ((N : ℝ) - 1)⁻¹ • selfField ω f t (Z i).1) := by
  unfold outerRow
  rw [Nat.cast_smul_eq_nsmul ℝ, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold outerCentred outerKernel
  split_ifs <;> simp [smul_sub]; abel


lemma sq_norm_sub_le {E : Type*} [NormedAddCommGroup E] (a m : E) :
    ‖a - m‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖m‖ ^ 2 := by
  have h1 := norm_sub_le a m
  have h2 : ‖a - m‖ ^ 2 ≤ (‖a‖ + ‖m‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖m‖)]

/-- Bernstein for a single outer row (vector form), with the centred summands. -/
lemma outer_row_event_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ} {t c' C : ℝ}
    (hc' : 0 < c') (h : SlicedBounds ω f t c' C) {N : ℕ} (hN : 2 ≤ N) (I : Finset (Fin N))
    (i : Fin N) (t' : ℝ) (ht' : 0 ≤ t') :
    Measure.pi (fun _ : Fin N => sliceMeasure f t)
      {Z | Real.sqrt 3 * (Real.sqrt (2 * (((I.erase i).card : ℝ) *
          (2 * ((N : ℝ)⁻¹) ^ 2 * (radialConst c' C + kernelMassConst c' C ^ 2) / outerScale N)) * t')
        + 2 / 3 * ((N : ℝ)⁻¹ * (outerScale N ^ 2)⁻¹ * (1 + kernelMassConst c' C)) * t') +
        (radialConst c' C + C) * outerScale N < ‖outerRow ω f t (outerScale N) I Z i‖} ≤
      ENNReal.ofReal (6 * Real.exp (-t')) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε := shortCutoff_pos hN1
  have hb := outerScale_pos hN1
  have hb1 := outerScale_le_one hN1
  have hεb := shortCutoff_le_outerScale hN1
  have := h.isProbabilityMeasure
  set μ := sliceMeasure f t with hμ
  set b := outerScale N with hbdef
  set ε := shortCutoff N with hεdef
  set K₁ := kernelMassConst c' C with hK₁
  set V := radialConst c' C with hV
  have hK₁0 : 0 ≤ K₁ := kernelMassConst_nonneg c' C
  have hV0 : 0 ≤ V := radialConst_nonneg c' C
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.field 0)
  set S := I.erase i with hS
  have hi : i ∉ S := Finset.notMem_erase i I
  set Y : Phase → Phase → Pos := fun z z' => outerCentred ω f t N z z' with hY
  have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.2 hN0.le
  -- measurability
  have hYm : Measurable (Function.uncurry Y) := by
    have h1 : Measurable (fun q : Phase × Phase => outerKernel ω ε b (q.1.1 - q.2.1)) :=
      (measurable_outerKernel ω hε b).comp
        ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
    have h2 : Measurable (fun q : Phase × Phase => outerMean ω ε b μ q.1.1) :=
      (measurable_outerMean hε b μ).comp (measurable_fst.comp measurable_fst)
    exact (h1.sub h2).const_smul ((N : ℝ)⁻¹)
  -- bound on the kernel and mean
  have hκ : ∀ w, ‖outerKernel ω ε b w‖ ≤ (b ^ 2)⁻¹ := norm_outerKernel_le hω hε hb
  have hb2 : 1 ≤ (b ^ 2)⁻¹ := by
    rw [one_le_inv₀ (by positivity)]; nlinarith
  have hMo : ∀ x, ‖outerMean ω ε b μ x‖ ≤ K₁ := norm_outerMean_le hω hc' h hε
  have hYnorm : ∀ z z', ‖Y z z'‖ ≤ (N : ℝ)⁻¹ * (b ^ 2)⁻¹ * (1 + K₁) := by
    intro z z'
    simp only [hY, outerCentred]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNinv0]
    have : ‖outerKernel ω ε b (z.1 - z'.1) - outerMean ω ε b μ z.1‖ ≤ (b ^ 2)⁻¹ * (1 + K₁) := by
      refine (norm_sub_le _ _).trans ?_
      nlinarith [hκ (z.1 - z'.1), hMo z.1]
    calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * ((b ^ 2)⁻¹ * (1 + K₁)) :=
          mul_le_mul_of_nonneg_left this hNinv0
      _ = _ := by ring
  have hcent : ∀ z (j : Fin 3), ∫ z', (Y z z') j ∂μ = 0 := by
    intro z j
    have hint : Integrable (fun z' : Phase => outerKernel ω ε b (z.1 - z'.1)) μ :=
      integrable_outerKernel hω hε hb μ z.1
    have hint2 : Integrable (fun z' : Phase => Y z z') μ :=
      (hint.sub (integrable_const _)).smul (N : ℝ)⁻¹
    have this : ∫ z', (Y z z') j ∂μ = (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ z', Y z z' ∂μ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hint2
    rw [this]
    have hM : outerMean ω ε b μ z.1 = ∫ z', outerKernel ω ε b (z.1 - z'.1) ∂μ := rfl
    have h0 : ∫ z', Y z z' ∂μ = 0 := by
      show ∫ z', (N : ℝ)⁻¹ • (outerKernel ω ε b (z.1 - z'.1) - outerMean ω ε b μ z.1) ∂μ = 0
      rw [integral_smul, integral_sub hint (integrable_const _), integral_const, ← hM]
      simp
    rw [h0]; simp
  have hbd : ∀ z z' (j : Fin 3), |(Y z z') j| ≤ (N : ℝ)⁻¹ * (b ^ 2)⁻¹ * (1 + K₁) := by
    intro z z' j
    have := PiLp.norm_apply_le (Y z z') j
    rw [Real.norm_eq_abs] at this
    exact this.trans (hYnorm z z')
  have hv0 : 0 ≤ 2 * ((N : ℝ)⁻¹) ^ 2 * (V + K₁ ^ 2) / b := by positivity
  have hvar : ∀ z, ∫ z', ‖Y z z'‖ ^ 2 ∂μ ≤ 2 * ((N : ℝ)⁻¹) ^ 2 * (V + K₁ ^ 2) / b := by
    intro z
    have hk2 : ∫ z', ‖outerKernel ω ε b (z.1 - z'.1)‖ ^ 2 ∂μ ≤ V / b := by
      have hne : decayMass c' C * ENNReal.ofReal (polarConst / b) ≠ ⊤ :=
        ENNReal.mul_ne_top (decayMass_lt_top hc' C).ne ENNReal.ofReal_ne_top
      have := integral_le_of_lintegral_le (P := μ)
        (g := fun z' : Phase => ‖outerKernel ω ε b (z.1 - z'.1)‖ ^ 2) (fun _ => by positivity)
        (((measurable_outerKernel ω hε b).comp (measurable_const.sub measurable_fst)).norm.pow_const 2).aestronglyMeasurable
        hne (by
          simp only [norm_outerKernel_sq]
          exact lintegral_kernel_outer_sq_le hω h hε hb z.1)
      refine this.trans (le_of_eq ?_)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by have := polarConst_nonneg; positivity)]
      simp only [hV, radialConst]; ring
    have hintk : Integrable (fun z' : Phase => ‖outerKernel ω ε b (z.1 - z'.1)‖ ^ 2) μ :=
      Integrable.of_bound (((measurable_outerKernel ω hε b).comp
        (measurable_const.sub measurable_fst)).norm.pow_const 2).aestronglyMeasurable ((b ^ 2)⁻¹ ^ 2)
        (Filter.Eventually.of_forall (fun z' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hκ _) 2))
    have hpt : ∀ z', ‖Y z z'‖ ^ 2 ≤ 2 * ((N : ℝ)⁻¹) ^ 2 *
        (‖outerKernel ω ε b (z.1 - z'.1)‖ ^ 2 + K₁ ^ 2) := by
      intro z'
      simp only [hY, outerCentred]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNinv0, mul_pow]
      have h1 := sq_norm_sub_le (outerKernel ω ε b (z.1 - z'.1)) (outerMean ω ε b μ z.1)
      have h2 : ‖outerMean ω ε b μ z.1‖ ^ 2 ≤ K₁ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hMo _) 2
      have : 0 ≤ ((N : ℝ)⁻¹) ^ 2 := by positivity
      nlinarith
    have hint3 : Integrable (fun z' : Phase => 2 * ((N : ℝ)⁻¹) ^ 2 *
        (‖outerKernel ω ε b (z.1 - z'.1)‖ ^ 2 + K₁ ^ 2)) μ := by
      refine Integrable.of_bound (Measurable.aestronglyMeasurable
        (measurable_const.mul ((((measurable_outerKernel ω hε b).comp
          (measurable_const.sub measurable_fst)).norm.pow_const 2).add measurable_const)))
        (2 * ((N : ℝ)⁻¹) ^ 2 * (((b ^ 2)⁻¹) ^ 2 + K₁ ^ 2))
        (Filter.Eventually.of_forall (fun z' => ?_))
      have h1 : ‖outerKernel ω ε b (z.1 - z'.1)‖ ^ 2 ≤ ((b ^ 2)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hκ _) 2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
    calc ∫ z', ‖Y z z'‖ ^ 2 ∂μ ≤ ∫ z', 2 * ((N : ℝ)⁻¹) ^ 2 *
          (‖outerKernel ω ε b (z.1 - z'.1)‖ ^ 2 + K₁ ^ 2) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun z' => sq_nonneg ‖Y z z'‖))
          hint3 (Filter.Eventually.of_forall hpt)
      _ = 2 * ((N : ℝ)⁻¹) ^ 2 * (∫ z', ‖outerKernel ω ε b (z.1 - z'.1)‖ ^ 2 ∂μ + K₁ ^ 2) := by
        rw [integral_const_mul]
        congr 1
        rw [integral_add hintk (integrable_const (K₁ ^ 2))]
        simp
      _ ≤ 2 * ((N : ℝ)⁻¹) ^ 2 * (V / b + K₁ ^ 2) := by gcongr
      _ ≤ 2 * ((N : ℝ)⁻¹) ^ 2 * ((V + K₁ ^ 2) / b) := by
        gcongr
        rw [add_div]
        gcongr
        rw [le_div_iff₀ hb]
        nlinarith [sq_nonneg K₁]
      _ = _ := by ring
  have hbern := row_bernstein_signed_vector μ i S hi Y hYm
    ((N : ℝ)⁻¹ * (b ^ 2)⁻¹ * (1 + K₁)) (2 * ((N : ℝ)⁻¹) ^ 2 * (V + K₁ ^ 2) / b)
    (by positivity) hv0 hcent hbd hvar t' ht'
  refine le_trans (measure_mono ?_) hbern
  intro Z hZ
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  have hdec := outerRow_eq (ω := ω) (f := f) (t := t) I Z i
  have hmean := mean_term_le (n := N) hN (S.card) (by
      have : S.card ≤ (Finset.univ.erase i).card :=
        Finset.card_le_card (Finset.erase_subset_erase i (Finset.subset_univ I))
      rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this)
    (outerMean ω ε b μ (Z i).1) (selfField ω f t (Z i).1) (V * b) C b
    (by
      have := norm_field_sub_outerMean_le hω hc' h hε hb hεb (Z i).1
      simpa [hV, radialConst, mul_assoc] using this)
    (h.field _) (inv_le_outerScale hN1) (by positivity)
  have hnorm : ‖outerRow ω f t b I Z i‖ ≤ ‖∑ k ∈ S, Y (Z i) (Z k)‖ + (V * b + C * b) := by
    rw [hdec]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hmean)
  nlinarith


/-- The numerology of the outer Bernstein bound: the threshold is `≲_A b`. -/
lemma outer_threshold_le (A V K₁ : ℝ) (hA : 0 ≤ A) (hV : 0 ≤ V) (hK : 0 ≤ K₁) {N : ℕ}
    (hN : 2 ≤ N) (card : ℕ) (hcard : card ≤ N) :
    Real.sqrt 3 * (Real.sqrt (2 * ((card : ℝ) * (2 * ((N : ℝ)⁻¹) ^ 2 * (V + K₁ ^ 2) /
        outerScale N)) * (A * pScale N + Real.log (6 * N))) +
      2 / 3 * ((N : ℝ)⁻¹ * (outerScale N ^ 2)⁻¹ * (1 + K₁)) *
        (A * pScale N + Real.log (6 * N))) ≤
    Real.sqrt 3 * (2 * Real.sqrt ((V + K₁ ^ 2) * (A + 13)) +
      2 / 3 * (1 + K₁) * (A + 13)) * outerScale N := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hb := outerScale_pos hN1
  set b := outerScale N with hbdef
  set p := pScale N with hpdef
  have hp1 : 1 ≤ p := one_le_pScale hN1
  have hp3 : p ≤ N * b ^ 3 := (force_exponent_inequalities.2.2.1 N hN1)
  have hlog := log_le_eight_mul_pScale hN1
  have hlog6 : Real.log (6 * N) ≤ 13 * p := by
    rw [Real.log_mul (by norm_num) hN0.ne']
    have : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
      linarith
    linarith
  have hlog0 : 0 ≤ Real.log (6 * N) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  set t' := A * p + Real.log (6 * N) with ht'
  have ht'0 : 0 ≤ t' := by positivity
  have ht'le : t' ≤ (A + 13) * p := by rw [ht']; linarith
  have hNi : 0 < (N : ℝ)⁻¹ := inv_pos.2 hN0
  have key2 : (N : ℝ)⁻¹ * b⁻¹ * p ≤ b ^ 2 := by
    have : (N : ℝ)⁻¹ * b⁻¹ * p ≤ (N : ℝ)⁻¹ * b⁻¹ * (N * b ^ 3) :=
      mul_le_mul_of_nonneg_left hp3 (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
  have key1 : (N : ℝ)⁻¹ * (b ^ 2)⁻¹ * p ≤ b := by
    have : (N : ℝ)⁻¹ * (b ^ 2)⁻¹ * p ≤ (N : ℝ)⁻¹ * (b ^ 2)⁻¹ * (N * b ^ 3) :=
      mul_le_mul_of_nonneg_left hp3 (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
  set D := (V + K₁ ^ 2) * (A + 13) with hD
  have hD0 : 0 ≤ D := by positivity
  have h1 : 2 * ((card : ℝ) * (2 * ((N : ℝ)⁻¹) ^ 2 * (V + K₁ ^ 2) / b)) * t' ≤
      (2 * Real.sqrt D * b) ^ 2 := by
    have hc : (card : ℝ) ≤ N := by exact_mod_cast hcard
    calc 2 * ((card : ℝ) * (2 * ((N : ℝ)⁻¹) ^ 2 * (V + K₁ ^ 2) / b)) * t'
        ≤ 2 * ((N : ℝ) * (2 * ((N : ℝ)⁻¹) ^ 2 * (V + K₁ ^ 2) / b)) * ((A + 13) * p) := by
          gcongr
      _ = 4 * (V + K₁ ^ 2) * (A + 13) * ((N : ℝ)⁻¹ * b⁻¹ * p) := by
          field_simp
          ring
      _ ≤ 4 * (V + K₁ ^ 2) * (A + 13) * b ^ 2 := by gcongr
      _ = (2 * Real.sqrt D * b) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hD0]; rw [hD]; ring
  have h2 : Real.sqrt (2 * ((card : ℝ) * (2 * ((N : ℝ)⁻¹) ^ 2 * (V + K₁ ^ 2) / b)) * t') ≤
      2 * Real.sqrt D * b := by
    rw [Real.sqrt_le_left (by positivity)]
    exact h1
  have h3 : 2 / 3 * ((N : ℝ)⁻¹ * (b ^ 2)⁻¹ * (1 + K₁)) * t' ≤
      2 / 3 * (1 + K₁) * (A + 13) * b := by
    calc 2 / 3 * ((N : ℝ)⁻¹ * (b ^ 2)⁻¹ * (1 + K₁)) * t'
        ≤ 2 / 3 * ((N : ℝ)⁻¹ * (b ^ 2)⁻¹ * (1 + K₁)) * ((A + 13) * p) := by gcongr
      _ = 2 / 3 * (1 + K₁) * (A + 13) * ((N : ℝ)⁻¹ * (b ^ 2)⁻¹ * p) := by ring
      _ ≤ 2 / 3 * (1 + K₁) * (A + 13) * b := by gcongr
  have : Real.sqrt 3 * (Real.sqrt (2 * ((card : ℝ) * (2 * ((N : ℝ)⁻¹) ^ 2 * (V + K₁ ^ 2) / b)) * t') +
      2 / 3 * ((N : ℝ)⁻¹ * (b ^ 2)⁻¹ * (1 + K₁)) * t') ≤
      Real.sqrt 3 * (2 * Real.sqrt D * b + 2 / 3 * (1 + K₁) * (A + 13) * b) := by
    gcongr
  refine this.trans (le_of_eq ?_)
  rw [hD]; ring


/-- **`eq:force` (3.3b), outer part (R4.3.6; A.S3.4).** For a prescribed `I`, with parameter `A`,
all outer rows (`b = N^{-1/4}`) are `≤ C_A b`. -/
theorem force_outer_part_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), SlicedBounds ω f t c' C → ∀ I : Finset (Fin N),
        ParamExceptional A N (sliceMeasure f t)
          {Z | ∃ i : Fin N, C_A * outerScale N <
            ‖outerRow ω f t (outerScale N) I Z i‖} := by
  intro ω hω A hA
  set K₁ := kernelMassConst c' C with hK₁
  set V := radialConst c' C with hV
  have hK₁0 : 0 ≤ K₁ := kernelMassConst_nonneg c' C
  have hV0 : 0 ≤ V := radialConst_nonneg c' C
  refine ⟨2, Real.sqrt 3 * (2 * Real.sqrt ((V + K₁ ^ 2) * (A + 13)) +
    2 / 3 * (1 + K₁) * (A + 13)) + V + C, ?_⟩
  intro N hN f t hb I
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb.field 0)
  have hp1 := one_le_pScale hN1
  have hlog0 : 0 ≤ Real.log (6 * N) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  set t' := A * pScale N + Real.log (6 * N) with ht'
  have ht'0 : 0 ≤ t' := by positivity
  have hrow : ∀ i : Fin N, Measure.pi (fun _ : Fin N => sliceMeasure f t)
      {Z | (Real.sqrt 3 * (2 * Real.sqrt ((V + K₁ ^ 2) * (A + 13)) +
        2 / 3 * (1 + K₁) * (A + 13)) + V + C) * outerScale N <
        ‖outerRow ω f t (outerScale N) I Z i‖} ≤ ENNReal.ofReal (6 * Real.exp (-t')) := by
    intro i
    refine le_trans (measure_mono ?_) (outer_row_event_le hω hc' hb hN I i t' ht'0)
    intro Z hZ
    have hcard : (I.erase i).card ≤ N :=
      (Finset.card_le_univ _).trans (by simp)
    have := outer_threshold_le A V K₁ (by linarith) hV0 hK₁0 hN (I.erase i).card hcard
    have hb0 := outerScale_pos hN1
    simp only [Set.mem_ofPred_eq] at hZ ⊢
    nlinarith
  have hunion : Measure.pi (fun _ : Fin N => sliceMeasure f t)
      {Z | ∃ i : Fin N, (Real.sqrt 3 * (2 * Real.sqrt ((V + K₁ ^ 2) * (A + 13)) +
        2 / 3 * (1 + K₁) * (A + 13)) + V + C) * outerScale N <
        ‖outerRow ω f t (outerScale N) I Z i‖} ≤
      ENNReal.ofReal (Real.exp (-(A * pScale N))) := by
    have hset : {Z : Config N | ∃ i : Fin N, (Real.sqrt 3 * (2 * Real.sqrt ((V + K₁ ^ 2) * (A + 13)) +
        2 / 3 * (1 + K₁) * (A + 13)) + V + C) * outerScale N <
        ‖outerRow ω f t (outerScale N) I Z i‖} =
        ⋃ i : Fin N, {Z | (Real.sqrt 3 * (2 * Real.sqrt ((V + K₁ ^ 2) * (A + 13)) +
        2 / 3 * (1 + K₁) * (A + 13)) + V + C) * outerScale N <
        ‖outerRow ω f t (outerScale N) I Z i‖} := by
      ext Z; simp
    rw [hset]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => hrow i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h6N : (0 : ℝ) < 6 * N := by positivity
    have : 6 * Real.exp (-t') = Real.exp (-(A * pScale N)) / N := by
      have e : Real.exp (-Real.log (6 * N)) = (6 * N : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log h6N]
      rw [ht', neg_add, Real.exp_add, e]
      field_simp
    rw [this, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN0.le]
    apply le_of_eq
    congr 1
    field_simp
  exact le_trans (measure_mono (fun Z hZ => hZ)) hunion


end CoulombCutoff
