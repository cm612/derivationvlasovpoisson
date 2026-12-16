module

public import CoulombCutoff.Short.S3Product.Defs
public import CoulombCutoff.Infra.Probability.Bernstein
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Independence.Basic

/-!
# The force error, row sums: `eq:force` (3.3a)

Realises the first estimate of `eq:force` (rev4 L473-476, R4.3.5, node A.S3.3):
`max_i ∑_k (|C_ik| + |C_ki|) ≲_A p M` with parameter `A`.
The paper's reason: Bernstein, "since the row means are bounded after summation" (each term of
the row is `≤ M` since `|K_ε| ≤ ε⁻²`; the means sum to `O(1)` by `‖ρ_t‖_∞, ‖E_t‖_∞ ≲ 1`).
Lean form: `∀ A ≥ 1, ∃ N₀ C_A`, for all `N ≥ N₀`, all `f, t` satisfying `SlicedBounds` with the
fixed constants `c', C` (so `N₀, C_A` are uniform in `f, t`); the exceptional set is
`{Z | ∃ i, C_A p M < ∑_k (|C_ik| + |C_ki|)}` under `(f_t dz)^{⊗N}`; `≲_A` is a plain constant.
The paper's "max over `i`" costs a union bound over `N` labels, absorbed by taking `A` larger
(Q16: stated for `A` as in the paper, so `N₀` is chosen after enlarging `A` internally).

Route: the paper's Bernstein is proved here as `row_bernstein_nonneg` (conditioning on the centre by
`pi_centre_le`), so `bernstein_row_conditional` (Infra/Probability/BernsteinRow.lean, still `sorry`)
is not used. This file also holds the shared analytic infrastructure of A.S3.3-A.S3.6: radial
integrals of `|K_ε|`, integrals against `f_t dz` (`lintegral_slice_le`), conditioning on the
centre (`pi_centre_le`, `lintegral_pi_centre`), and the conditional Bernstein bounds
(`row_bernstein_nonneg`, `row_bernstein_signed_vector`).

Main declarations: `force_row_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Set Metric


/-- The polar-coordinates constant `3 vol(B₁)` of `ℝ³`: `∫ g(|x|) dx = polarConst ∫₀^∞ r² g(r) dr`. -/
noncomputable def polarConst : ℝ := 3 * volume.real (ball (0 : Pos) 1)

lemma polarConst_nonneg : 0 ≤ polarConst := by
  unfold polarConst; positivity

lemma integral_norm_polar (g : ℝ → ℝ) :
    ∫ x : Pos, g ‖x‖ = polarConst * ∫ y in Ioi (0:ℝ), y ^ 2 * g y := by
  rw [integral_fun_norm_addHaar volume g]
  simp [polarConst, smul_eq_mul, finrank_euclideanSpace]
  ring

lemma integrable_norm_polar_iff (g : ℝ → ℝ) :
    Integrable (fun x : Pos => g ‖x‖) ↔ IntegrableOn (fun y : ℝ => y ^ 2 * g y) (Ioi 0) := by
  rw [integrable_fun_norm_addHaar volume]
  simp [finrank_euclideanSpace, smul_eq_mul]

/-- Radial integral of `‖w‖⁻² 1_{‖w‖ ≤ b}`. -/
lemma lintegral_inv_sq_ball {b : ℝ} (hb : 0 < b) :
    ∫⁻ w : Pos, ENNReal.ofReal (if ‖w‖ ≤ b then (‖w‖ ^ 2)⁻¹ else 0) ≤
      ENNReal.ofReal (polarConst * b) := by
  set g : ℝ → ℝ := fun r => if r ≤ b then (r ^ 2)⁻¹ else 0 with hg
  have hcongr : EqOn (fun y : ℝ => y ^ 2 * g y) ((Ioc 0 b).indicator (fun _ => (1:ℝ))) (Ioi 0) := by
    intro y hy
    have hy0 : 0 < y := hy
    by_cases h : y ≤ b
    · simp [hg, h, hy0, indicator, hy0.ne']
    · simp [hg, h, indicator]
  have hint : IntegrableOn (fun y : ℝ => y ^ 2 * g y) (Ioi 0) := by
    refine (integrableOn_congr_fun hcongr measurableSet_Ioi).2 ?_
    exact (integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const (by simp) (by simp)) |>.integrableOn
  have hI := (integrable_norm_polar_iff g).2 hint
  have hnn : 0 ≤ᵐ[volume] fun x : Pos => g ‖x‖ :=
    Filter.Eventually.of_forall (fun x => by simp only [hg]; split_ifs <;> positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnn, integral_norm_polar,
    setIntegral_congr_fun measurableSet_Ioi hcongr]
  apply le_of_eq
  congr 1
  rw [integral_indicator measurableSet_Ioc]
  simp [hb.le]


/-- Radial integral of `‖w‖⁻⁴ 1_{‖w‖ > b}`. -/
lemma lintegral_inv_fourth_outer {b : ℝ} (hb : 0 < b) :
    ∫⁻ w : Pos, ENNReal.ofReal (if b < ‖w‖ then (‖w‖ ^ 4)⁻¹ else 0) ≤
      ENNReal.ofReal (polarConst / b) := by
  set g : ℝ → ℝ := fun r => if b < r then (r ^ 4)⁻¹ else 0 with hg
  have hcongr : EqOn (fun y : ℝ => y ^ 2 * g y) ((Ioi b).indicator (fun y : ℝ => y ^ (-2 : ℝ)))
      (Ioi 0) := by
    intro y hy
    have hy0 : 0 < y := hy
    by_cases h : b < y
    · simp only [hg, h, indicator, mem_Ioi, ite_true]
      rw [Real.rpow_neg hy0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    · simp [hg, h, indicator]
  have hint0 : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Ioi b) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hb
  have hint : IntegrableOn (fun y : ℝ => y ^ 2 * g y) (Ioi 0) := by
    refine (integrableOn_congr_fun hcongr measurableSet_Ioi).2 ?_
    exact (integrable_indicator_iff measurableSet_Ioi).2 hint0 |>.integrableOn
  have hI := (integrable_norm_polar_iff g).2 hint
  have hnn : 0 ≤ᵐ[volume] fun x : Pos => g ‖x‖ :=
    Filter.Eventually.of_forall (fun x => by simp only [hg]; split_ifs <;> positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnn, integral_norm_polar,
    setIntegral_congr_fun measurableSet_Ioi hcongr]
  apply le_of_eq
  congr 1
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    show Ioi b ∩ Ioi 0 = Ioi b from inter_eq_left.2 (Ioi_subset_Ioi hb.le),
    integral_Ioi_rpow_of_lt (by norm_num) hb]
  norm_num
  rw [Real.rpow_neg_one, div_eq_mul_inv]


/-! ### Kernel bounds -/

lemma abs_eq_one_of_mem {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) : |ω| = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
  rcases hω with rfl | rfl <;> simp

lemma norm_maxCutoffKernel {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (ε : ℝ) (x : Pos) :
    ‖maxCutoffKernel ω ε x‖ = (max ‖x‖ ε ^ 3)⁻¹ * ‖x‖ := by
  unfold maxCutoffKernel
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_eq_one_of_mem hω, one_mul]
  rcases le_total 0 ε with h | h
  · rw [abs_of_nonneg (by positivity)]
  · rw [abs_of_nonneg (inv_nonneg.2 (pow_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) 3))]

lemma norm_maxCutoffKernel_le_eps {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {ε : ℝ} (hε : 0 < ε)
    (x : Pos) : ‖maxCutoffKernel ω ε x‖ ≤ (ε ^ 2)⁻¹ := by
  rw [norm_maxCutoffKernel hω]
  have hm : ε ≤ max ‖x‖ ε := le_max_right _ _
  have hx : ‖x‖ ≤ max ‖x‖ ε := le_max_left _ _
  have hm0 : 0 < max ‖x‖ ε := lt_of_lt_of_le hε hm
  calc (max ‖x‖ ε ^ 3)⁻¹ * ‖x‖ ≤ (max ‖x‖ ε ^ 3)⁻¹ * max ‖x‖ ε :=
        mul_le_mul_of_nonneg_left hx (by positivity)
    _ = (max ‖x‖ ε ^ 2)⁻¹ := by field_simp
    _ ≤ (ε ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le hm 2)

lemma norm_maxCutoffKernel_le_inv_sq {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {ε : ℝ} (hε : 0 < ε)
    (x : Pos) : ‖maxCutoffKernel ω ε x‖ ≤ (‖x‖ ^ 2)⁻¹ := by
  rw [norm_maxCutoffKernel hω]
  have hm : ε ≤ max ‖x‖ ε := le_max_right _ _
  have hx : ‖x‖ ≤ max ‖x‖ ε := le_max_left _ _
  have hm0 : 0 < max ‖x‖ ε := lt_of_lt_of_le hε hm
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · calc (max ‖x‖ ε ^ 3)⁻¹ * ‖x‖ ≤ (max ‖x‖ ε ^ 3)⁻¹ * max ‖x‖ ε :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (max ‖x‖ ε ^ 2)⁻¹ := by field_simp
      _ ≤ (‖x‖ ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le hx 2)

lemma norm_maxCutoffKernel_neg {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (ε : ℝ) (x : Pos) :
    ‖maxCutoffKernel ω ε (-x)‖ = ‖maxCutoffKernel ω ε x‖ := by
  rw [norm_maxCutoffKernel hω, norm_maxCutoffKernel hω, norm_neg]

lemma norm_coulombKernel_le_inv_sq {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (x : Pos) :
    ‖coulombKernel ω x‖ ≤ (‖x‖ ^ 2)⁻¹ := by
  unfold coulombKernel
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_eq_one_of_mem hω, one_mul]
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [abs_of_nonneg (by positivity)]
    apply le_of_eq; field_simp

lemma continuous_maxCutoffKernel (ω : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (maxCutoffKernel ω ε) := by
  unfold maxCutoffKernel
  have h : Continuous fun x : Pos => (max ‖x‖ ε ^ 3)⁻¹ := by
    refine Continuous.inv₀ (f := fun x : Pos => max ‖x‖ ε ^ 3) (by fun_prop) (fun x => ?_)
    exact (pow_pos (lt_of_lt_of_le hε (le_max_right _ _)) 3).ne'
  exact (continuous_const.mul h).smul continuous_id

lemma maxCutoffKernel_eq_coulomb (ω : ℝ) {ε : ℝ} {x : Pos} (hx : ε ≤ ‖x‖) :
    maxCutoffKernel ω ε x = coulombKernel ω x := by
  simp [maxCutoffKernel, coulombKernel, max_eq_left hx]


/-! ### The slice measure -/

/-- The velocity-decay bound integrated over velocities: `∫ C e^{-c'|v|} dv`. -/
noncomputable def decayMass (c' C : ℝ) : ENNReal :=
  ∫⁻ v : Pos, ENNReal.ofReal (C * Real.exp (-(c' * ‖v‖)))

lemma decayMass_lt_top {c' : ℝ} (hc' : 0 < c') (C : ℝ) : decayMass c' C < ⊤ := by
  have h1 : IntegrableOn (fun y : ℝ => y ^ 2 * (C * Real.exp (-(c' * y)))) (Ioi 0) := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (b := c') (by norm_num)
      (by norm_num) hc'
    have : IntegrableOn (fun x : ℝ => C * (x ^ (2:ℝ) * Real.exp (-c' * x ^ (1:ℝ)))) (Ioi 0) :=
      Integrable.const_mul h0 C
    refine this.congr_fun (fun y hy => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, neg_mul]
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    ring
  have h2 := (integrable_norm_polar_iff (fun r => C * Real.exp (-(c' * r)))).2 h1
  exact h2.lintegral_lt_top

lemma measurable_slice_density {ω : ℝ} {f : ℝ → Phase → ℝ} {t c' C : ℝ}
    (h : SlicedBounds ω f t c' C) : Measurable (fun z => ENNReal.ofReal (f t z)) :=
  h.continuous.measurable.ennreal_ofReal

/-- Integration against the slice measure of a function of the position only. -/
lemma lintegral_slice_le {ω : ℝ} {f : ℝ → Phase → ℝ} {t c' C : ℝ}
    (h : SlicedBounds ω f t c' C) (G : Pos → ENNReal) (hG : Measurable G) :
    ∫⁻ z, G z.1 ∂sliceMeasure f t ≤ decayMass c' C * ∫⁻ x, G x := by
  unfold sliceMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_slice_density h)
    (g := fun z : Phase => G z.1) (hG.comp measurable_fst), Measure.volume_eq_prod, lintegral_prod _ (by
      exact ((measurable_slice_density h).mul (hG.comp measurable_fst)).aemeasurable),
    ← lintegral_const_mul _ hG]
  refine lintegral_mono (fun x => ?_)
  have : ∫⁻ v : Pos, ENNReal.ofReal (f t (x, v)) ≤ decayMass c' C := by
    refine lintegral_mono (fun v => ?_)
    exact ENNReal.ofReal_le_ofReal (h.decay (x, v))
  calc ∫⁻ v : Pos, (fun z : Phase => ENNReal.ofReal (f t z)) (x, v) * G x
      = (∫⁻ v : Pos, ENNReal.ofReal (f t (x, v))) * G x := by
        rw [lintegral_mul_const _ (by
          exact (measurable_slice_density h).comp (measurable_prodMk_left))]
    _ ≤ decayMass c' C * G x := by gcongr
    

lemma lintegral_slice_sub_le {ω : ℝ} {f : ℝ → Phase → ℝ} {t c' C : ℝ}
    (h : SlicedBounds ω f t c' C) (G : Pos → ENNReal) (hG : Measurable G) (x : Pos) :
    ∫⁻ z, G (x - z.1) ∂sliceMeasure f t ≤ decayMass c' C * ∫⁻ w, G w := by
  have h1 := lintegral_slice_le h (fun y => G (x - y)) (hG.comp (measurable_const.sub measurable_id))
  rwa [lintegral_sub_left_eq_self (μ := (volume : Measure Pos)) G x] at h1

/-- Bound on the kernel in a ball. -/
lemma lintegral_kernel_ball_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (h : SlicedBounds ω f t c' C) {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) (x : Pos) :
    ∫⁻ z, ENNReal.ofReal (if ‖x - z.1‖ ≤ b then ‖maxCutoffKernel ω ε (x - z.1)‖ else 0)
      ∂sliceMeasure f t ≤ decayMass c' C * ENNReal.ofReal (polarConst * b) := by
  have hm : Measurable (fun w : Pos => ENNReal.ofReal
      (if ‖w‖ ≤ b then (‖w‖ ^ 2)⁻¹ else 0)) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_le (by fun_prop)
      measurable_const) (by fun_prop) measurable_const)
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (if ‖x - z.1‖ ≤ b then (‖x - z.1‖ ^ 2)⁻¹ else 0)
        ∂sliceMeasure f t := by
        refine lintegral_mono (fun z => ENNReal.ofReal_le_ofReal ?_)
        split_ifs
        · exact norm_maxCutoffKernel_le_inv_sq hω hε _
        · exact le_rfl
    _ ≤ decayMass c' C * ∫⁻ w : Pos, ENNReal.ofReal (if ‖w‖ ≤ b then (‖w‖ ^ 2)⁻¹ else 0) :=
        lintegral_slice_sub_le h _ hm x
    _ ≤ _ := by gcongr; exact lintegral_inv_sq_ball hb


lemma measurable_ga (b : ℝ) : Measurable (fun w : Pos => ENNReal.ofReal
      (if ‖w‖ ≤ b then (‖w‖ ^ 2)⁻¹ else 0)) :=
  ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_le (by fun_prop)
      measurable_const) (by fun_prop) measurable_const)

lemma measurable_gb (b : ℝ) : Measurable (fun w : Pos => ENNReal.ofReal
      (if b < ‖w‖ then (‖w‖ ^ 4)⁻¹ else 0)) :=
  ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (by fun_prop) measurable_const)

/-- Square of the kernel in the inner region: integrated against the slice measure. -/
lemma lintegral_kernel_sq_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (h : SlicedBounds ω f t c' C) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ∫⁻ z, ENNReal.ofReal (‖maxCutoffKernel ω ε (x - z.1)‖ ^ 2) ∂sliceMeasure f t ≤
      decayMass c' C * ENNReal.ofReal (2 * polarConst / ε) := by
  set Gd : Pos → ENNReal := fun w => ENNReal.ofReal ((ε ^ 2)⁻¹ * (if ‖w‖ ≤ ε then (‖w‖ ^ 2)⁻¹ else 0))
      + ENNReal.ofReal (if ε < ‖w‖ then (‖w‖ ^ 4)⁻¹ else 0) with hGd
  have hGm : Measurable Gd := by
    refine Measurable.add (ENNReal.measurable_ofReal.comp ?_) (measurable_gb ε)
    exact measurable_const.mul (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop) measurable_const)
  have hpt : ∀ w : Pos, ENNReal.ofReal (‖maxCutoffKernel ω ε w‖ ^ 2) ≤ Gd w := by
    intro w
    simp only [hGd]
    rw [← ENNReal.ofReal_add (by split_ifs <;> positivity) (by split_ifs <;> positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := norm_maxCutoffKernel_le_eps hω hε w
    have h2 := norm_maxCutoffKernel_le_inv_sq hω hε w
    have h0 := norm_nonneg (maxCutoffKernel ω ε w)
    by_cases hw : ‖w‖ ≤ ε
    · have hne : ¬ ε < ‖w‖ := not_lt.2 hw
      simp only [hw, hne, ↓reduceIte, add_zero]
      calc ‖maxCutoffKernel ω ε w‖ ^ 2 = ‖maxCutoffKernel ω ε w‖ * ‖maxCutoffKernel ω ε w‖ := sq _
        _ ≤ (ε ^ 2)⁻¹ * (‖w‖ ^ 2)⁻¹ := mul_le_mul h1 h2 h0 (by positivity)
    · have hlt : ε < ‖w‖ := not_le.1 hw
      simp only [hw, hlt, ↓reduceIte, mul_zero, zero_add]
      calc ‖maxCutoffKernel ω ε w‖ ^ 2 ≤ ((‖w‖ ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ h0 h2 2
        _ = (‖w‖ ^ 4)⁻¹ := by rw [← inv_pow, ← pow_mul, inv_pow]
  have hA : Measurable (fun w : Pos => ENNReal.ofReal
      ((ε ^ 2)⁻¹ * (if ‖w‖ ≤ ε then (‖w‖ ^ 2)⁻¹ else 0))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Measurable.ite
      (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const))
  have hint : ∫⁻ w : Pos, Gd w ≤ ENNReal.ofReal (2 * polarConst / ε) := by
    simp only [hGd]
    rw [lintegral_add_left hA]
    have e1 : ∫⁻ w : Pos, ENNReal.ofReal ((ε ^ 2)⁻¹ * (if ‖w‖ ≤ ε then (‖w‖ ^ 2)⁻¹ else 0))
        ≤ ENNReal.ofReal (polarConst / ε) := by
      have : ∀ w : Pos, ENNReal.ofReal ((ε ^ 2)⁻¹ * (if ‖w‖ ≤ ε then (‖w‖ ^ 2)⁻¹ else 0)) =
          ENNReal.ofReal ((ε ^ 2)⁻¹) * ENNReal.ofReal (if ‖w‖ ≤ ε then (‖w‖ ^ 2)⁻¹ else 0) :=
        fun w => ENNReal.ofReal_mul (by positivity)
      simp_rw [this]
      rw [lintegral_const_mul _ (measurable_ga ε)]
      calc _ ≤ ENNReal.ofReal ((ε ^ 2)⁻¹) * ENNReal.ofReal (polarConst * ε) := by
            gcongr; exact lintegral_inv_sq_ball hε
        _ = ENNReal.ofReal (polarConst / ε) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp
    calc _ ≤ ENNReal.ofReal (polarConst / ε) + ENNReal.ofReal (polarConst / ε) :=
          add_le_add e1 (lintegral_inv_fourth_outer hε)
      _ = _ := by
          rw [← ENNReal.ofReal_add (div_nonneg polarConst_nonneg hε.le)
            (div_nonneg polarConst_nonneg hε.le)]
          congr 1; ring
  calc _ ≤ ∫⁻ z, Gd (x - z.1) ∂sliceMeasure f t := lintegral_mono (fun z => hpt _)
    _ ≤ decayMass c' C * ∫⁻ w, Gd w := lintegral_slice_sub_le h Gd hGm x
    _ ≤ _ := by gcongr


/-- Total mass of `|K_ε|` against the slice measure. -/
lemma lintegral_kernel_total_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (h : SlicedBounds ω f t c' C) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ∫⁻ z, ENNReal.ofReal ‖maxCutoffKernel ω ε (x - z.1)‖ ∂sliceMeasure f t ≤
      decayMass c' C * ENNReal.ofReal polarConst + 1 := by
  have := h.isProbabilityMeasure
  calc _ ≤ ∫⁻ z, (ENNReal.ofReal (if ‖x - z.1‖ ≤ 1 then ‖maxCutoffKernel ω ε (x - z.1)‖ else 0)
        + 1) ∂sliceMeasure f t := by
        refine lintegral_mono (fun z => ?_)
        by_cases hz : ‖x - z.1‖ ≤ 1
        · simp only [hz, ↓reduceIte]; exact le_self_add
        · have := norm_maxCutoffKernel_le_inv_sq hω hε (x - z.1)
          have h1 : (‖x - z.1‖ ^ 2)⁻¹ ≤ 1 := by
            have : 1 < ‖x - z.1‖ := not_le.1 hz
            exact inv_le_one_of_one_le₀ (one_le_pow₀ this.le)
          simp only [hz, ↓reduceIte, ENNReal.ofReal_zero, zero_add]
          calc _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (this.trans h1)
            _ = 1 := ENNReal.ofReal_one
    _ = ∫⁻ z, ENNReal.ofReal (if ‖x - z.1‖ ≤ 1 then ‖maxCutoffKernel ω ε (x - z.1)‖ else 0)
          ∂sliceMeasure f t + 1 := by
        rw [lintegral_add_right _ measurable_const]; simp
    _ ≤ _ := by
        gcongr
        have := lintegral_kernel_ball_le hω h hε one_pos x
        simpa using this

/-- Second moment of `|K_ε|` outside the radius `b`. -/
lemma lintegral_kernel_outer_sq_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (h : SlicedBounds ω f t c' C) {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) (x : Pos) :
    ∫⁻ z, ENNReal.ofReal (if b < ‖x - z.1‖ then ‖maxCutoffKernel ω ε (x - z.1)‖ ^ 2 else 0)
      ∂sliceMeasure f t ≤ decayMass c' C * ENNReal.ofReal (polarConst / b) := by
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (if b < ‖x - z.1‖ then (‖x - z.1‖ ^ 4)⁻¹ else 0)
        ∂sliceMeasure f t := by
        refine lintegral_mono (fun z => ENNReal.ofReal_le_ofReal ?_)
        split_ifs
        · have h0 := norm_nonneg (maxCutoffKernel ω ε (x - z.1))
          have h2 := norm_maxCutoffKernel_le_inv_sq hω hε (x - z.1)
          calc _ ≤ ((‖x - z.1‖ ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ h0 h2 2
            _ = _ := by rw [← inv_pow, ← pow_mul, inv_pow]
        · exact le_rfl
    _ ≤ decayMass c' C * ∫⁻ w : Pos, ENNReal.ofReal (if b < ‖w‖ then (‖w‖ ^ 4)⁻¹ else 0) :=
        lintegral_slice_sub_le h _ (measurable_gb b) x
    _ ≤ _ := by gcongr; exact lintegral_inv_fourth_outer hb



lemma measurable_update_pair {α : Type*} [MeasurableSpace α] {N : ℕ} (i : Fin N) :
    Measurable (fun q : α × (Fin N → α) => Function.update q.2 i q.1) := by
  refine measurable_pi_iff.2 (fun j => ?_)
  by_cases h : j = i
  · subst h; simpa using measurable_fst
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_snd

/-- The product measure is the image of `μ ⊗ μ^{⊗N}` under "replace coordinate `i`". -/
lemma pi_eq_map_update {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i : Fin N) :
    Measure.pi (fun _ : Fin N => μ) =
      (μ.prod (Measure.pi (fun _ : Fin N => μ))).map
        (fun q : α × (Fin N → α) => Function.update q.2 i q.1) := by
  refine Measure.pi_eq (μ := fun _ : Fin N => μ) (fun s hs => ?_)
  rw [Measure.map_apply (measurable_update_pair i) (MeasurableSet.univ_pi hs)]
  have : (fun q : α × (Fin N → α) => Function.update q.2 i q.1) ⁻¹' (Set.pi Set.univ s) =
      s i ×ˢ Set.pi Set.univ (Function.update s i Set.univ) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h1
      · simpa [Function.update_of_ne hj] using h2 j
  rw [this, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase _ (fun j => μ (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Condition on the centre `i`. -/
theorem pi_centre_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i : Fin N) (B : Set (Fin N → α)) (hB : MeasurableSet B) (q : ENNReal)
    (hq : ∀ z : α, Measure.pi (fun _ : Fin N => μ) {Z | Function.update Z i z ∈ B} ≤ q) :
    Measure.pi (fun _ : Fin N => μ) B ≤ q := by
  rw [pi_eq_map_update μ i, Measure.map_apply (measurable_update_pair i) hB,
    Measure.prod_apply ((measurable_update_pair i) hB)]
  calc ∫⁻ z, Measure.pi (fun _ : Fin N => μ) (Prod.mk z ⁻¹'
        ((fun q : α × (Fin N → α) => Function.update q.2 i q.1) ⁻¹' B)) ∂μ
      ≤ ∫⁻ _z, q ∂μ := lintegral_mono (fun z => hq z)
    _ = q := by simp

/-- Condition on the centre `i`, integral form. -/
theorem lintegral_pi_centre {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i : Fin N) (g : α → (Fin N → α) → ENNReal) (hg : Measurable (Function.uncurry g)) :
    ∫⁻ Z, g (Z i) Z ∂Measure.pi (fun _ : Fin N => μ) =
      ∫⁻ z, ∫⁻ Z, g z (Function.update Z i z) ∂Measure.pi (fun _ : Fin N => μ) ∂μ := by
  have hm := measurable_update_pair (α := α) (N := N) i
  have hgm : Measurable (fun Z : Fin N → α => g (Z i) Z) :=
    (hg.comp ((measurable_pi_apply i).prodMk measurable_id) :
      Measurable ((Function.uncurry g) ∘ fun Z : Fin N → α => (Z i, Z)))
  conv_lhs => rw [pi_eq_map_update μ i]
  rw [lintegral_map hgm hm]
  simp only [Function.update_self]
  rw [lintegral_prod _ (by
    have := (hgm.comp hm)
    simpa [Function.comp_def, Function.update_self] using this.aemeasurable)]


/-- Marginal of a coordinate (integral form). -/
lemma integral_pi_eval {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (k : Fin N) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : α → E)
    (hG : AEStronglyMeasurable G μ) :
    ∫ Z, G (Z k) ∂Measure.pi (fun _ : Fin N => μ) = ∫ w, G w ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin N => μ) k
  have := integral_map (μ := Measure.pi (fun _ : Fin N => μ)) (φ := Function.eval k)
    hmp.measurable.aemeasurable (f := G) (by rw [hmp.map_eq]; exact hG)
  rw [hmp.map_eq] at this
  exact this.symm

/-- Marginal of a coordinate (lintegral form). -/
lemma lintegral_pi_eval {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (k : Fin N) (G : α → ENNReal) (hG : Measurable G) :
    ∫⁻ Z, G (Z k) ∂Measure.pi (fun _ : Fin N => μ) = ∫⁻ w, G w ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin N => μ) k
  have := lintegral_map (μ := Measure.pi (fun _ : Fin N => μ)) (f := G) hG hmp.measurable
  rw [hmp.map_eq] at this
  exact this.symm

/-- The coordinates in `S`, as independent variables indexed by `Fin S.card`. -/
lemma indep_coords {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (S : Finset (Fin N)) {β : Type*} [MeasurableSpace β] (G : α → β) (hG : Measurable G) :
    iIndepFun (fun (a : Fin S.card) (Z : Fin N → α) => G (Z ((S.equivFin.symm a : S) : Fin N)))
      (Measure.pi (fun _ : Fin N => μ)) := by
  have h := iIndepFun_pi (μ := fun _ : Fin N => μ) (X := fun _ => G) (fun _ => hG.aemeasurable)
  exact h.precomp (g := fun a : Fin S.card => ((S.equivFin.symm a : S) : Fin N))
    (fun a b hab => S.equivFin.symm.injective (Subtype.ext hab))


lemma sum_equivFin_symm {N : ℕ} (S : Finset (Fin N)) {M : Type*} [AddCommMonoid M]
    (F : Fin N → M) :
    ∑ a : Fin S.card, F ((S.equivFin.symm a : S) : Fin N) = ∑ k ∈ S, F k := by
  rw [Equiv.sum_comp S.equivFin.symm (fun s : S => F s)]
  exact Finset.sum_coe_sort S F

lemma update_apply_of_mem {α : Type*} {N : ℕ} {i : Fin N} {S : Finset (Fin N)} (hi : i ∉ S)
    (Z : Fin N → α) (z : α) {k : Fin N} (hk : k ∈ S) : Function.update Z i z k = Z k :=
  Function.update_of_ne (by rintro rfl; exact hi hk) _ _

/-- Conditional Bernstein for non-negative row sums (rows of a symmetric-type kernel). -/
theorem row_bernstein_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (i : Fin N) (S : Finset (Fin N)) (hi : i ∉ S)
    (h : α → α → ℝ) (hh : Measurable (Function.uncurry h)) (b : ℝ) (hb : 0 < b)
    (h0 : ∀ z z', h z z' ∈ Set.Icc (0 : ℝ) b) (Cm : ℝ)
    (hCm : ∀ z, (S.card : ℝ) * ∫ z', h z z' ∂μ ≤ Cm) (t : ℝ) (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | 2 * (Cm + t * b) ≤ ∑ k ∈ S, h (Z i) (Z k)} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  have hmeas : MeasurableSet {Z : Fin N → α | 2 * (Cm + t * b) ≤ ∑ k ∈ S, h (Z i) (Z k)} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ (fun k _ =>
      (hh.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) :
        Measurable ((Function.uncurry h) ∘ fun Z : Fin N → α => (Z i, Z k)))))
  refine pi_centre_le μ i _ hmeas _ (fun z => ?_)
  set P := Measure.pi (fun _ : Fin N => μ) with hP
  set X : Fin S.card → (Fin N → α) → ℝ :=
    fun a Z => h z (Z ((S.equivFin.symm a : S) : Fin N)) with hX
  have hXm : ∀ a, Measurable (X a) := fun a =>
    (hh.comp (measurable_const.prodMk (measurable_pi_apply _)) :
      Measurable ((Function.uncurry h) ∘ fun Z : Fin N → α => (z, Z ((S.equivFin.symm a : S) : Fin N))))
  have hind : iIndepFun X P := indep_coords μ S (fun w => h z w)
    (hh.comp (measurable_const.prodMk measurable_id))
  have hbd : ∀ a, ∀ᵐ Z ∂P, X a Z ∈ Set.Icc (0 : ℝ) b := fun a =>
    Filter.Eventually.of_forall (fun Z => h0 _ _)
  have hint : ∀ a, ∫ Z, X a Z ∂P = ∫ z', h z z' ∂μ := fun a =>
    integral_pi_eval μ _ (fun w => h z w)
      ((hh.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  have hB := bernstein_sum_le P X b hb hXm hind hbd t ht
  refine le_trans (measure_mono ?_) hB
  intro Z hZ
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  have e1 : ∑ k ∈ S, h (Function.update Z i z i) (Function.update Z i z k) =
      ∑ a, X a Z := by
    rw [hX]
    simp only
    rw [sum_equivFin_symm S (fun k => h z (Z k))]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [update_apply_of_mem hi Z z hk]; simp
  have e2 : ∑ a, ∫ Z, X a Z ∂P ≤ Cm := by
    simp only [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hCm z
  rw [e1] at hZ
  linarith


/-- Conditional Bernstein, vector form. -/
theorem row_bernstein_signed_vector {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (i : Fin N) (S : Finset (Fin N)) (hi : i ∉ S)
    (Y : α → α → Pos) (hY : Measurable (Function.uncurry Y)) (b v : ℝ) (hb : 0 < b) (hv : 0 ≤ v)
    (hcent : ∀ z (j : Fin 3), ∫ z', (Y z z') j ∂μ = 0)
    (hbd : ∀ z z' (j : Fin 3), |(Y z z') j| ≤ b)
    (hvar : ∀ z, ∫ z', ‖Y z z'‖ ^ 2 ∂μ ≤ v) (t : ℝ) (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | Real.sqrt 3 * (Real.sqrt (2 * (S.card * v) * t) + 2 / 3 * b * t) ≤
        ‖∑ k ∈ S, Y (Z i) (Z k)‖} ≤ ENNReal.ofReal (6 * Real.exp (-t)) := by
  have hmeas : MeasurableSet {Z : Fin N → α | Real.sqrt 3 *
      (Real.sqrt (2 * (S.card * v) * t) + 2 / 3 * b * t) ≤ ‖∑ k ∈ S, Y (Z i) (Z k)‖} :=
    measurableSet_le measurable_const (Measurable.norm (Finset.measurable_sum _ (fun k _ =>
      (hY.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) :
        Measurable ((Function.uncurry Y) ∘ fun Z : Fin N → α => (Z i, Z k))))))
  refine pi_centre_le μ i _ hmeas _ (fun z => ?_)
  set P := Measure.pi (fun _ : Fin N => μ) with hP
  have hYz : Measurable (fun w => Y z w) := hY.comp (measurable_const.prodMk measurable_id)
  set X : Fin S.card → (Fin N → α) → Pos :=
    fun a Z => Y z (Z ((S.equivFin.symm a : S) : Fin N)) with hX
  have hXm : ∀ a, Measurable (X a) := fun a => hYz.comp (measurable_pi_apply _)
  have hind : iIndepFun X P := indep_coords μ S (fun w => Y z w) hYz
  have hcoord : ∀ j : Fin 3, Measurable (fun x : Pos => x j) := fun j =>
    (EuclideanSpace.proj j).continuous.measurable
  have hB := bernstein_signed_vector P X b (S.card * v) hb (by positivity) hXm hind
    (fun a j => by
      rw [hX]
      exact (integral_pi_eval μ _ (fun w => (Y z w) j)
        ((hcoord j).comp hYz).aestronglyMeasurable).trans (hcent z j))
    (fun a j => Filter.Eventually.of_forall (fun Z => hbd _ _ j))
    (by
      have : ∀ a, ∫ Z, ‖X a Z‖ ^ 2 ∂P = ∫ w, ‖Y z w‖ ^ 2 ∂μ := fun a =>
        integral_pi_eval μ _ (fun w => ‖Y z w‖ ^ 2) (hYz.norm.pow_const 2).aestronglyMeasurable
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hvar z) (by positivity)) t ht
  refine le_trans (measure_mono ?_) hB
  intro Z hZ
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  have e1 : ∑ k ∈ S, Y (Function.update Z i z i) (Function.update Z i z k) =
      ∑ a, X a Z := by
    rw [hX]
    simp only
    rw [sum_equivFin_symm S (fun k => Y z (Z k))]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [update_apply_of_mem hi Z z hk]; simp
  rwa [e1] at hZ


/-- `1 ≤ p`. -/
lemma one_le_pScale {N : ℕ} (hN : 1 ≤ N) : 1 ≤ pScale N :=
  Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

/-- `1 ≤ M`. -/
lemma one_le_Mscale {N : ℕ} (hN : 1 ≤ N) : 1 ≤ Mscale N := by
  rw [Mscale_eq_MScale N hN]
  exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

/-- `log N ≤ 8 p`. -/
lemma log_le_eight_mul_pScale {N : ℕ} (hN : 1 ≤ N) : Real.log N ≤ 8 * pScale N := by
  have h := Real.log_le_rpow_div (x := (N : ℝ)) (ε := 7 / 50) (by positivity) (by norm_num)
  have hp : 0 ≤ pScale N := by unfold pScale; positivity
  have : (N : ℝ) ^ (7 / 50 : ℝ) / (7 / 50) = 50 / 7 * pScale N := by
    unfold pScale; ring
  rw [this] at h
  linarith

/-- `ε > 0`. -/
lemma shortCutoff_pos {N : ℕ} (hN : 1 ≤ N) : 0 < shortCutoff N := by
  unfold shortCutoff
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

/-- A real integral of a non-negative measurable function is bounded by the real part of a bound
on the lower integral. -/
lemma integral_le_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → ℝ}
    (hg0 : ∀ ω, 0 ≤ g ω) (hgm : AEStronglyMeasurable g P) {c : ENNReal} (hc : c ≠ ⊤)
    (h : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤ c) : ∫ ω, g ω ∂P ≤ c.toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0) hgm]
  exact ENNReal.toReal_mono hc h

/-- The constant `K₁ := R κ + 1` bounding `∫ |K_ε(x - y)| dμ(y)` uniformly in `x`. -/
noncomputable def kernelMassConst (c' C : ℝ) : ℝ :=
  (decayMass c' C * ENNReal.ofReal polarConst + 1).toReal

/-- `0 ≤ K₁`. -/
lemma kernelMassConst_nonneg (c' C : ℝ) : 0 ≤ kernelMassConst c' C := ENNReal.toReal_nonneg

/-- The kernel mass bound in real form (R4.3.5: "the row means are bounded"). -/
lemma integral_kernel_norm_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (hc' : 0 < c') (h : SlicedBounds ω f t c' C) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ∫ z, ‖maxCutoffKernel ω ε (x - z.1)‖ ∂sliceMeasure f t ≤ kernelMassConst c' C := by
  have hne : decayMass c' C * ENNReal.ofReal polarConst + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (decayMass_lt_top hc' C).ne ENNReal.ofReal_ne_top,
      ENNReal.one_ne_top⟩
  have hcont : Continuous (fun z : Phase => ‖maxCutoffKernel ω ε (x - z.1)‖) :=
    ((continuous_maxCutoffKernel ω hε).comp (continuous_const.sub continuous_fst)).norm
  exact integral_le_of_lintegral_le (fun _ => norm_nonneg _) hcont.aestronglyMeasurable hne
    (lintegral_kernel_total_le hω h hε x)

/-- Pointwise bound on `‖C_ik‖` (`i ≠ k`). -/
lemma norm_Cik_le {ω : ℝ} {f : ℝ → Phase → ℝ} {t C : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (Z : Config N) {i k : Fin N} (hik : i ≠ k)
    (hfield : ‖selfField ω f t (Z i).1‖ ≤ C) :
    ‖Cik ω f t Z i k‖ ≤ (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖ +
      ((N : ℝ) - 1)⁻¹ * C := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  unfold Cik
  simp only [hik, ↓reduceIte]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN0)]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN1)]
    exact mul_le_mul_of_nonneg_left hfield (inv_nonneg.2 hN1.le)

/-- Converse: the bare kernel term is bounded by `‖C_ik‖` plus the field part. -/
lemma kernel_le_norm_Cik {ω : ℝ} {f : ℝ → Phase → ℝ} {t C : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (Z : Config N) {i k : Fin N} (hik : i ≠ k)
    (hfield : ‖selfField ω f t (Z i).1‖ ≤ C) :
    (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖ ≤
      ‖Cik ω f t Z i k‖ + ((N : ℝ) - 1)⁻¹ * C := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 : (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖ =
      ‖(N : ℝ)⁻¹ • maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN0)]
  have h2 : ‖((N : ℝ) - 1)⁻¹ • selfField ω f t (Z i).1‖ ≤ ((N : ℝ) - 1)⁻¹ * C := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN1)]
    exact mul_le_mul_of_nonneg_left hfield (inv_nonneg.2 hN1.le)
  have h3 : ‖Cik ω f t Z i k‖ = ‖(N : ℝ)⁻¹ • maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)
      - ((N : ℝ) - 1)⁻¹ • selfField ω f t (Z i).1‖ := by
    unfold Cik; simp only [hik, ↓reduceIte]
  rw [h1]
  have := norm_sub_norm_le ((N : ℝ)⁻¹ • maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1))
    (((N : ℝ) - 1)⁻¹ • selfField ω f t (Z i).1)
  rw [← h3] at this
  linarith

/-- Deterministic row-and-column bound: `∑_k (‖C_ik‖ + ‖C_ki‖) ≤ 2 ∑_{k ≠ i} N⁻¹ ‖K_ε(x_i - x_k)‖ + 2C`
when `‖E_t‖ ≤ C`. -/
lemma sum_norm_Cik_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ} {t C : ℝ}
    {N : ℕ} (hN : 2 ≤ N) (Z : Config N) (i : Fin N)
    (hfield : ∀ x, ‖selfField ω f t x‖ ≤ C) :
    ∑ k, (‖Cik ω f t Z i k‖ + ‖Cik ω f t Z k i‖) ≤
      2 * ∑ k ∈ Finset.univ.erase i,
        (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖ + 2 * C := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hC : 0 ≤ C := (norm_nonneg _).trans (hfield 0)
  rw [← Finset.sum_erase _ (a := i) (by simp [Cik])]
  have hterm : ∀ k ∈ Finset.univ.erase i, ‖Cik ω f t Z i k‖ + ‖Cik ω f t Z k i‖ ≤
      2 * ((N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖) +
        2 * (((N : ℝ) - 1)⁻¹ * C) := by
    intro k hk
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have h1 := norm_Cik_le hN Z hki.symm (hfield _)
    have h2 := norm_Cik_le (f := f) (t := t) hN Z hki (hfield _)
    have h3 : ‖maxCutoffKernel ω (shortCutoff N) ((Z k).1 - (Z i).1)‖ =
        ‖maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖ := by
      rw [← neg_sub, norm_maxCutoffKernel_neg hω]
    rw [h3] at h2
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : ((N - 1 : ℕ) : ℝ) * (((N : ℝ) - 1)⁻¹ * C) = C := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, ← mul_assoc, mul_inv_cancel₀ hN1.ne', one_mul]
  have h2 : ((N - 1 : ℕ) : ℝ) * (2 * (((N : ℝ) - 1)⁻¹ * C)) = 2 * C := by
    rw [mul_left_comm, this]
  rw [h2]

/-- **`eq:force` (3.3a) (R4.3.5; A.S3.3; Q16).** -/
theorem force_row_bound (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), SlicedBounds ω f t c' C →
        ParamExceptional A N (sliceMeasure f t)
          {Z | ∃ i : Fin N, C_A * pScale N * Mscale N <
            ∑ k, (‖Cik ω f t Z i k‖ + ‖Cik ω f t Z k i‖)} := by
  intro ω hω A hA
  refine ⟨2, 4 * (kernelMassConst c' C + A + 8) + 2 * C, ?_⟩
  intro N hN f t hb
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε := shortCutoff_pos hN1
  have := hb.isProbabilityMeasure
  set μ := sliceMeasure f t with hμ
  set K₁ := kernelMassConst c' C with hK₁
  have hK₁0 : 0 ≤ K₁ := kernelMassConst_nonneg c' C
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb.field 0)
  have hp1 := one_le_pScale hN1
  have hM1 := one_le_Mscale hN1
  have hlog := log_le_eight_mul_pScale hN1
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  set s : ℝ := A * pScale N + Real.log N with hs
  have hs0 : 0 ≤ s := by positivity
  set M := Mscale N with hM
  have hM0 : 0 < M := by linarith
  -- the row event for one `i`
  have hrow : ∀ i : Fin N, Measure.pi (fun _ : Fin N => μ)
      {Z | 2 * (K₁ + s * M) ≤ ∑ k ∈ Finset.univ.erase i,
        (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖} ≤
      ENNReal.ofReal (Real.exp (-s)) := by
    intro i
    have hhm : Continuous (fun q : Phase × Phase =>
        (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) (q.1.1 - q.2.1)‖) :=
      continuous_const.mul ((continuous_maxCutoffKernel ω hε).comp
        ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd))).norm
    refine row_bernstein_nonneg μ i (Finset.univ.erase i) (Finset.notMem_erase i _)
      (fun z z' => (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) (z.1 - z'.1)‖)
      hhm.measurable M hM0 (fun z z' => ⟨by positivity, ?_⟩) K₁ (fun z => ?_) s hs0
    · have := norm_maxCutoffKernel_le_eps hω hε (z.1 - z'.1)
      calc (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) (z.1 - z'.1)‖
          ≤ (N : ℝ)⁻¹ * (shortCutoff N ^ 2)⁻¹ := mul_le_mul_of_nonneg_left this (by positivity)
        _ = M := by rw [hM, Mscale, mul_inv]
    · have h1 : ∫ z', (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) (z.1 - z'.1)‖ ∂μ ≤
          (N : ℝ)⁻¹ * K₁ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_kernel_norm_le hω hc' hb hε z.1) (by positivity)
      have h2 : 0 ≤ ∫ z', (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) (z.1 - z'.1)‖ ∂μ :=
        integral_nonneg (fun _ => by positivity)
      have h3 : ((Finset.univ.erase i).card : ℝ) ≤ N := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        exact_mod_cast Nat.sub_le _ _
      calc ((Finset.univ.erase i).card : ℝ) * _ ≤ N * ((N : ℝ)⁻¹ * K₁) :=
            mul_le_mul h3 h1 h2 hN0.le
        _ = K₁ := by field_simp
  -- union bound
  have hunion : Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ i : Fin N, 2 * (K₁ + s * M) ≤ ∑ k ∈ Finset.univ.erase i,
        (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖} ≤
      ENNReal.ofReal (Real.exp (-(A * pScale N))) := by
    have hset : {Z : Config N | ∃ i : Fin N, 2 * (K₁ + s * M) ≤ ∑ k ∈ Finset.univ.erase i,
        (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖} =
        ⋃ i : Fin N, {Z | 2 * (K₁ + s * M) ≤ ∑ k ∈ Finset.univ.erase i,
        (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖} := by
      ext Z; simp
    rw [hset]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => hrow i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : Real.exp (-s) = Real.exp (-(A * pScale N)) / N := by
      have e : Real.exp (-Real.log N) = (N : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hN0]
      rw [hs, neg_add, Real.exp_add, e, div_eq_mul_inv]
    rw [this, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN0.le]
    apply le_of_eq
    congr 1
    field_simp
  refine le_trans (measure_mono ?_) hunion
  intro Z hZ
  obtain ⟨i, hi⟩ := hZ
  refine ⟨i, ?_⟩
  have hdet := sum_norm_Cik_le hω hN Z i hb.field
  have hsM : s * M ≤ (A + 8) * (pScale N * M) := by
    have : s ≤ (A + 8) * pScale N := by rw [hs]; linarith
    calc s * M ≤ ((A + 8) * pScale N) * M := mul_le_mul_of_nonneg_right this hM0.le
      _ = _ := by ring
  have hpM : 1 ≤ pScale N * M := by nlinarith
  by_contra hcon
  push Not at hcon
  have : 2 * ∑ k ∈ Finset.univ.erase i,
      (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖ + 2 * C <
      2 * (2 * (K₁ + s * M)) + 2 * C := by linarith
  have h4 : 2 * (2 * (K₁ + s * M)) + 2 * C ≤
      (4 * (K₁ + A + 8) + 2 * C) * pScale N * Mscale N := by
    have e1 : K₁ ≤ K₁ * (pScale N * M) := le_mul_of_one_le_right hK₁0 hpM
    have e2 : C ≤ C * (pScale N * M) := le_mul_of_one_le_right hC hpM
    nlinarith
  linarith

end CoulombCutoff
