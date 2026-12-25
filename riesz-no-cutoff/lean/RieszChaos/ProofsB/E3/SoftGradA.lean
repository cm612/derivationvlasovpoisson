module

public import RieszChaos.ProofsB.SoftCrossBound
public import RieszChaos.ProofsB.SoftShortInterval
public import RieszChaos.ProofsB.M2L2Minkowski
public import RieszChaos.ProofsB.ECM1Pbound
public import RieszChaos.ProofsB.ECM1GradAll
public import RieszChaos.ProofsB.ShellTime
public import RieszChaos.Proofs.BeKernel
public import RieszChaos.Proofs.BeApplyKer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.SoftGrad

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Row `L²` norm of a kernel with respect to a measure on `Phase`. -/
noncomputable def rowL2 (μ : Measure Phase) (Q : Phase → Phase → ℝ) (z : Phase) : ℝ :=
  Real.sqrt (∫ z' : Phase, (Q z z') ^ 2 ∂μ)

/-- First-variable phase-gradient kernel (as a scalar kernel of operator norms). -/
noncomputable def gradNormKernel (Q : Phase → Phase → ℝ) (z z' : Phase) : ℝ :=
  ‖fderiv ℝ (fun w : Phase => Q w z') z‖

/-- Hilbert--Schmidt `L²` norm of the first-variable gradient of a kernel. -/
noncomputable def gradL2 (μ : Measure Phase) (Q : Phase → Phase → ℝ) : ℝ :=
  Real.sqrt (∫ z : Phase, ∫ z' : Phase, (gradNormKernel Q z z') ^ 2 ∂μ ∂μ)

lemma rowL2_sq (μ : Measure Phase) (Q : Phase → Phase → ℝ) (z : Phase) :
    (rowL2 μ Q z) ^ 2 = ∫ z' : Phase, (Q z z') ^ 2 ∂μ := by
  unfold rowL2
  rw [Real.sq_sqrt (integral_nonneg fun z' => sq_nonneg _)]


lemma real_abs_integral_mul_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {f g : Phase → ℝ}
    (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    |∫ x : Phase, f x * g x ∂μ| ≤
      Real.sqrt (∫ x : Phase, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x : Phase, (g x) ^ 2 ∂μ) := by
  have hCS := RieszChaos.ProofsB.lintegral_mul_le_sqrt (μ := μ)
    (f := fun x => |f x|) (g := fun x => |g x|)
    (fun x => abs_nonneg _) (fun x => abs_nonneg _)
    hfm.abs hgm.abs
  -- convert lintegral of |f|^2 to ofReal of integral f^2
  have hf_abs_sq : (fun x : Phase => |f x| ^ 2) = fun x => (f x) ^ 2 := by
    funext x; rw [sq_abs]
  have hg_abs_sq : (fun x : Phase => |g x| ^ 2) = fun x => (g x) ^ 2 := by
    funext x; rw [sq_abs]
  have hf_lint : ∫⁻ x : Phase, ENNReal.ofReal (|f x| ^ 2) ∂μ =
      ENNReal.ofReal (∫ x : Phase, (f x) ^ 2 ∂μ) := by
    have hEq : (fun x : Phase => ENNReal.ofReal (|f x| ^ 2)) =
        fun x : Phase => ENNReal.ofReal ((f x) ^ 2) := by
      funext x; rw [sq_abs]
    rw [hEq]
    exact (ofReal_integral_eq_lintegral_ofReal hf2
      (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
  have hg_lint : ∫⁻ x : Phase, ENNReal.ofReal (|g x| ^ 2) ∂μ =
      ENNReal.ofReal (∫ x : Phase, (g x) ^ 2 ∂μ) := by
    have hEq : (fun x : Phase => ENNReal.ofReal (|g x| ^ 2)) =
        fun x : Phase => ENNReal.ofReal ((g x) ^ 2) := by
      funext x; rw [sq_abs]
    rw [hEq]
    exact (ofReal_integral_eq_lintegral_ofReal hg2
      (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
  rw [hf_lint, hg_lint] at hCS
  -- integrability of |f*g|
  have hfg_int : Integrable (fun x : Phase => |f x * g x|) μ := by
    have hmaj : Integrable (fun x : Phase => (f x) ^ 2 + (g x) ^ 2) μ := hf2.add hg2
    have hmeas : AEStronglyMeasurable (fun x : Phase => |f x * g x|) μ :=
      (hfm.mul hgm).abs.aestronglyMeasurable
    refine Integrable.mono' (hmaj.const_mul (1 / 2)) hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_abs]
    have e : |f x * g x| = |f x| * |g x| := abs_mul _ _
    rw [e]
    have hsqf : |f x| ^ 2 = f x ^ 2 := sq_abs _
    have hsqg : |g x| ^ 2 = g x ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|f x| - |g x|), abs_nonneg (f x), abs_nonneg (g x)]
  have habs_eq : ∫⁻ x : Phase, ENNReal.ofReal (|f x| * |g x|) ∂μ =
      ENNReal.ofReal (∫ x : Phase, |f x * g x| ∂μ) := by
    have hfun : (fun x : Phase => ENNReal.ofReal (|f x| * |g x|)) =
        fun x : Phase => ENNReal.ofReal |f x * g x| := by
      funext x; rw [abs_mul]
    rw [hfun]
    exact (ofReal_integral_eq_lintegral_ofReal hfg_int
      (Filter.Eventually.of_forall fun x => abs_nonneg _)).symm
  -- from ENNReal inequality get real inequality
  have hreal : ∫ x : Phase, |f x * g x| ∂μ ≤
      Real.sqrt (∫ x : Phase, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x : Phase, (g x) ^ 2 ∂μ) := by
    have h := hCS
    rw [habs_eq] at h
    set A : ℝ := ∫ x : Phase, (f x) ^ 2 ∂μ with hAdef
    set B : ℝ := ∫ x : Phase, (g x) ^ 2 ∂μ with hBdef
    have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
    have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
    have hsqrA : (ENNReal.ofReal A) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt A) := by
      rw [Real.sqrt_eq_rpow]
      exact ENNReal.ofReal_rpow_of_nonneg hA0 (by norm_num)
    have hsqrB : (ENNReal.ofReal B) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt B) := by
      rw [Real.sqrt_eq_rpow]
      exact ENNReal.ofReal_rpow_of_nonneg hB0 (by norm_num)
    have hmul_ofReal : ENNReal.ofReal (Real.sqrt A * Real.sqrt B) =
        ENNReal.ofReal (Real.sqrt A) * ENNReal.ofReal (Real.sqrt B) :=
      ENNReal.ofReal_mul (Real.sqrt_nonneg A)
    rw [hsqrA, hsqrB, ← hmul_ofReal] at h
    have hA0' : 0 ≤ ∫ x : Phase, |f x * g x| ∂μ := integral_nonneg fun x => abs_nonneg _
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal hA0',
      ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))] at hto
    exact hto
  -- finish
  calc |∫ x : Phase, f x * g x ∂μ|
      = ‖∫ x : Phase, f x * g x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x : Phase, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x : Phase, |f x * g x| ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [Real.norm_eq_abs]
    _ ≤ _ := hreal


lemma rowL2_add_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q1 Q2 : Phase → Phase → ℝ} {z : Phase}
    (hm1 : AEMeasurable (fun z' => Q1 z z') μ)
    (hm2 : AEMeasurable (fun z' => Q2 z z') μ)
    (hint1 : Integrable (fun z' => (Q1 z z') ^ 2) μ)
    (hint2 : Integrable (fun z' => (Q2 z z') ^ 2) μ) :
    rowL2 μ (fun z z' => Q1 z z' + Q2 z z') z ≤
      rowL2 μ Q1 z + rowL2 μ Q2 z := by
  set A : ℝ := ∫ z' : Phase, (Q1 z z') ^ 2 ∂μ with hAdef
  set B : ℝ := ∫ z' : Phase, (Q2 z z') ^ 2 ∂μ with hBdef
  have hA0 : 0 ≤ A := integral_nonneg fun z' => sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun z' => sq_nonneg _
  -- integrability of cross product
  have hint_cross : Integrable (fun z' : Phase => Q1 z z' * Q2 z z') μ := by
    have hmaj : Integrable (fun z' : Phase => (Q1 z z') ^ 2 + (Q2 z z') ^ 2) μ :=
      hint1.add hint2
    have hmeas : AEStronglyMeasurable (fun z' : Phase => Q1 z z' * Q2 z z') μ :=
      (hm1.mul hm2).aestronglyMeasurable
    refine Integrable.mono' (hmaj.const_mul (1 / 2)) hmeas ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_mul]
    have hsqf : |Q1 z z'| ^ 2 = (Q1 z z') ^ 2 := sq_abs _
    have hsqg : |Q2 z z'| ^ 2 = (Q2 z z') ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|Q1 z z'| - |Q2 z z'|), abs_nonneg (Q1 z z'), abs_nonneg (Q2 z z')]
  -- integrability of sum square
  have hint_sum : Integrable (fun z' : Phase => (Q1 z z' + Q2 z z') ^ 2) μ := by
    have hmaj : Integrable (fun z' : Phase => 2 * (Q1 z z') ^ 2 + 2 * (Q2 z z') ^ 2) μ :=
      (hint1.const_mul 2).add (hint2.const_mul 2)
    have hmeas : AEStronglyMeasurable (fun z' : Phase => (Q1 z z' + Q2 z z') ^ 2) μ :=
      ((hm1.add hm2).pow_const 2).aestronglyMeasurable
    refine hmaj.mono' hmeas ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (Q1 z z' - Q2 z z')]
  -- expansion
  have hexp : ∫ z' : Phase, (Q1 z z' + Q2 z z') ^ 2 ∂μ =
      A + 2 * (∫ z' : Phase, Q1 z z' * Q2 z z' ∂μ) + B := by
    have hcongr : (fun z' : Phase => (Q1 z z' + Q2 z z') ^ 2) =
        fun z' : Phase => (Q1 z z') ^ 2 + 2 * (Q1 z z' * Q2 z z') + (Q2 z z') ^ 2 := by
      funext z'; ring
    rw [hcongr]
    have h12 : Integrable (fun z' : Phase => (Q1 z z') ^ 2 + 2 * (Q1 z z' * Q2 z z')) μ :=
      hint1.add (hint_cross.const_mul 2)
    rw [integral_add h12 hint2, integral_add hint1 (hint_cross.const_mul 2),
      integral_const_mul]
  have hCS := real_abs_integral_mul_le (μ := μ) hm1 hm2 hint1 hint2
  have hCS_le : ∫ z' : Phase, Q1 z z' * Q2 z z' ∂μ ≤ Real.sqrt A * Real.sqrt B :=
    le_trans (le_abs_self _) hCS
  have hsq_le : ∫ z' : Phase, (Q1 z z' + Q2 z z') ^ 2 ∂μ ≤
      (Real.sqrt A + Real.sqrt B) ^ 2 := by
    rw [hexp]
    have h1 : 2 * (∫ z' : Phase, Q1 z z' * Q2 z z' ∂μ) ≤ 2 * (Real.sqrt A * Real.sqrt B) :=
      mul_le_mul_of_nonneg_left hCS_le (by norm_num)
    have h2 : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA0
    have h3 : (Real.sqrt B) ^ 2 = B := Real.sq_sqrt hB0
    nlinarith [h1, h2, h3]
  have hsqrt_le : Real.sqrt (∫ z' : Phase, (Q1 z z' + Q2 z z') ^ 2 ∂μ) ≤
      Real.sqrt A + Real.sqrt B := by
    calc Real.sqrt (∫ z' : Phase, (Q1 z z' + Q2 z z') ^ 2 ∂μ)
        ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt A + Real.sqrt B :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))
  simpa [rowL2, hAdef, hBdef] using hsqrt_le


lemma integrable_sq_sum_of_integrable_sq {ι : Type*} {μ : Measure Phase}
    [IsProbabilityMeasure μ] (s : Finset ι) {Q : ι → Phase → ℝ}
    (hm : ∀ i ∈ s, AEMeasurable (Q i) μ)
    (hi : ∀ i ∈ s, Integrable (fun x : Phase => (Q i x) ^ 2) μ) :
    Integrable (fun x : Phase => (∑ i ∈ s, Q i x) ^ 2) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      have hma : AEMeasurable (Q a) μ := hm a (Finset.mem_insert_self a s)
      have hms : ∀ i ∈ s, AEMeasurable (Q i) μ :=
        fun i hi' => hm i (Finset.mem_insert_of_mem hi')
      have hia : Integrable (fun x : Phase => (Q a x) ^ 2) μ :=
        hi a (Finset.mem_insert_self a s)
      have his : ∀ i ∈ s, Integrable (fun x : Phase => (Q i x) ^ 2) μ :=
        fun i hi' => hi i (Finset.mem_insert_of_mem hi')
      have ih' := ih hms his
      have hsum_meas : AEMeasurable (fun x : Phase => ∑ i ∈ s, Q i x) μ :=
        Finset.aemeasurable_fun_sum s hms
      have hsum_eq : (fun x : Phase => (∑ i ∈ insert a s, Q i x) ^ 2) =
          fun x : Phase => (Q a x + ∑ i ∈ s, Q i x) ^ 2 := by
        funext x
        rw [Finset.sum_insert ha]
      rw [hsum_eq]
      have hmeas : AEStronglyMeasurable (fun x : Phase => (Q a x + ∑ i ∈ s, Q i x) ^ 2) μ :=
        ((hma.add hsum_meas).pow_const 2).aestronglyMeasurable
      have hmaj : Integrable (fun x : Phase => 2 * (Q a x) ^ 2 + 2 * (∑ i ∈ s, Q i x) ^ 2) μ :=
        (hia.const_mul 2).add (ih'.const_mul 2)
      refine hmaj.mono' hmeas ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (Q a x - ∑ i ∈ s, Q i x)]

lemma rowL2_finset_sum_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {ι : Type*} (s : Finset ι) (Q : ι → Phase → Phase → ℝ) (z : Phase)
    (hm : ∀ i ∈ s, AEMeasurable (fun z' => Q i z z') μ)
    (hi : ∀ i ∈ s, Integrable (fun z' => (Q i z z') ^ 2) μ) :
    rowL2 μ (fun z z' => ∑ i ∈ s, Q i z z') z ≤ ∑ i ∈ s, rowL2 μ (Q i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [rowL2]
  | insert a s ha ih =>
      have hma : AEMeasurable (fun z' => Q a z z') μ :=
        hm a (Finset.mem_insert_self a s)
      have hms : ∀ i ∈ s, AEMeasurable (fun z' => Q i z z') μ :=
        fun i hi' => hm i (Finset.mem_insert_of_mem hi')
      have hia : Integrable (fun z' => (Q a z z') ^ 2) μ :=
        hi a (Finset.mem_insert_self a s)
      have his : ∀ i ∈ s, Integrable (fun z' => (Q i z z') ^ 2) μ :=
        fun i hi' => hi i (Finset.mem_insert_of_mem hi')
      have ih' := ih hms his
      have hsum_meas : AEMeasurable (fun z' => ∑ i ∈ s, Q i z z') μ :=
        Finset.aemeasurable_fun_sum s hms
      have hsum_int : Integrable (fun z' => (∑ i ∈ s, Q i z z') ^ 2) μ :=
        integrable_sq_sum_of_integrable_sq s hms his
      have hfun : (fun z z' => ∑ i ∈ insert a s, Q i z z') =
          fun z z' => Q a z z' + ∑ i ∈ s, Q i z z' := by
        funext z z'; rw [Finset.sum_insert ha]
      rw [hfun]
      have hstep := rowL2_add_le (μ := μ) (Q1 := Q a) (Q2 := fun z z' => ∑ i ∈ s, Q i z z') (z := z)
        hma hsum_meas hia hsum_int
      rw [Finset.sum_insert ha]
      exact hstep.trans (add_le_add_right ih' _)

lemma sq_intervalIntegral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) :
    (∫ v in a..b, f v) ^ 2 ≤ (b - a) * ∫ v in a..b, f v ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hΔpos : 0 < b - a := sub_pos.mpr hlt
    have hcont' : ContinuousOn f (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
    have hcont2 : ContinuousOn (fun v => f v ^ 2) (Set.Icc a b) := hcont.pow 2
    have hcont2' : ContinuousOn (fun v => f v ^ 2) (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
    have hcont_sub : ContinuousOn (fun v => (f v - (∫ v in a..b, f v) / (b - a)) ^ 2)
        (Set.Icc a b) :=
      (hcont.sub continuousOn_const).pow 2
    have hcont_sub' : ContinuousOn (fun v => (f v - (∫ v in a..b, f v) / (b - a)) ^ 2)
        (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
    have hint_f : IntervalIntegrable f volume a b := hcont'.intervalIntegrable
    have hint_f2 : IntervalIntegrable (fun v => f v ^ 2) volume a b :=
      hcont2'.intervalIntegrable
    have hint_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b := intervalIntegrable_const
    let c : ℝ := (∫ v in a..b, f v) / (b - a)
    have hint_sub : IntervalIntegrable (fun v => (f v - c) ^ 2) volume a b :=
      hcont_sub'.intervalIntegrable
    have hnn : 0 ≤ ∫ v in a..b, (f v - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun v _ => sq_nonneg _)
    have hexp : ∫ v in a..b, (f v - c) ^ 2 =
        (∫ v in a..b, f v ^ 2) + (-2 * c) * (∫ v in a..b, f v) + c ^ 2 * (b - a) := by
      have e1 : (fun v => (f v - c) ^ 2) = fun v => f v ^ 2 + (-2 * c) * f v + c ^ 2 := by
        funext v; ring
      rw [e1, intervalIntegral.integral_add (hint_f2.add (hint_f.const_mul (-2*c)))
        intervalIntegrable_const, intervalIntegral.integral_add hint_f2
        (hint_f.const_mul (-2*c)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp
      ring
    have hmul : 0 ≤ (b - a) *
        ((∫ v in a..b, f v ^ 2) + (-2 * c) * (∫ v in a..b, f v) + c ^ 2 * (b - a)) := by
      rw [← hexp]
      exact mul_nonneg hΔpos.le hnn
    have hsub : (b - a) * ((∫ v in a..b, f v ^ 2) + (-2 * c) * (∫ v in a..b, f v) + c ^ 2 * (b - a)) =
        (b - a) * (∫ v in a..b, f v ^ 2) - (∫ v in a..b, f v) ^ 2 := by
      dsimp [c]
      field_simp [hΔpos.ne']
      ring
    rw [hsub] at hmul
    linarith

lemma rowL2_timeIntegral_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} {a b M : ℝ} (hab : a ≤ b) (hM0 : 0 ≤ M)
    (z : Phase)
    (hjoint : ContinuousOn (fun q : ℝ × Phase => K q.1 z q.2)
      (Set.Icc a b ×ˢ (Set.univ : Set Phase)))
    (hmeas : AEStronglyMeasurable (fun q : ℝ × Phase => K q.1 z q.2)
      ((volume.restrict (Set.uIoc a b)).prod μ))
    (hbound : ∃ CK, ∀ v ∈ Set.Icc a b, ∀ z z', |K v z z'| ≤ CK)
    (hM : ∀ v ∈ Set.Icc a b, ∀ z, rowL2 μ (K v) z ≤ M) :
    rowL2 μ (fun z z' => ∫ v in a..b, K v z z') z ≤ (b - a) * M := by
  set Δ := b - a with hΔdef
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr hab
  obtain ⟨CK, hCK⟩ := hbound
  have hcont : ∀ z' : Phase, ContinuousOn (fun v => K v z z') (Set.Icc a b) := by
    intro z'
    have hmaps : Set.MapsTo (fun v : ℝ => ((v, z') : ℝ × Phase)) (Set.Icc a b)
        (Set.Icc a b ×ˢ (Set.univ : Set Phase)) := fun v hv => ⟨hv, mem_univ z'⟩
    have hcomp := hjoint.comp (continuous_id.prodMk (continuous_const (y := z'))).continuousOn hmaps
    simpa [Function.comp_def] using hcomp
  have hstep1 : ∀ z' : Phase, (∫ v in a..b, K v z z') ^ 2 ≤
      Δ * ∫ v in a..b, (K v z z') ^ 2 := fun z' => sq_intervalIntegral_le hab (hcont z')
  have hmeas2 : AEStronglyMeasurable (fun q : ℝ × Phase => (K q.1 z q.2) ^ 2)
      ((volume.restrict (Set.uIoc a b)).prod μ) := hmeas.pow 2
  have hvolfin : volume (Set.uIoc a b) ≠ ⊤ := by
    rw [Set.uIoc_of_le hab, Real.volume_Ioc]
    simp
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    isFiniteMeasure_restrict.2 hvolfin
  haveI := hfin
  set ν : Measure ℝ := volume.restrict (Set.uIoc a b) with hνdef
  have hae_mem : ∀ᵐ q ∂(ν.prod μ), q.1 ∈ Set.uIoc a b := by
    have hs : MeasurableSet {q : ℝ × Phase | q.1 ∈ Set.uIoc a b} :=
      measurableSet_uIoc.preimage measurable_fst
    exact (Measure.ae_prod_mem_iff_ae_ae_mem hs).2
      ((ae_restrict_mem measurableSet_uIoc).mono fun x hx => ae_of_all _ fun y => hx)
  have hInt : Integrable (fun q : ℝ × Phase => (K q.1 z q.2) ^ 2)
      (ν.prod μ) := by
    refine Integrable.of_bound hmeas2 (CK ^ 2) ?_
    filter_upwards [hae_mem] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hqIcc : q.1 ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab] at hq
      exact ⟨le_of_lt hq.1, hq.2⟩
    exact pow_le_pow_left₀ (abs_nonneg _) (hCK q.1 hqIcc z q.2) 2
  have hinner_eq : ∀ z' : Phase, ∫ v in a..b, (K v z z') ^ 2 =
      ∫ v : ℝ, (K v z z') ^ 2 ∂ν := by
    intro z'
    rw [hνdef, Set.uIoc_of_le hab, ← intervalIntegral.integral_of_le hab]
  have hswap : ∫ z' : Phase, (∫ v in a..b, (K v z z') ^ 2) ∂μ =
      ∫ v in a..b, ∫ z' : Phase, (K v z z') ^ 2 ∂μ := by
    have hprod := integral_prod (fun q : ℝ × Phase => (K q.1 z q.2) ^ 2) hInt
    have hsym := integral_prod_symm (fun q : ℝ × Phase => (K q.1 z q.2) ^ 2) hInt
    calc ∫ z' : Phase, (∫ v in a..b, (K v z z') ^ 2) ∂μ
        = ∫ z' : Phase, (∫ v : ℝ, (K v z z') ^ 2 ∂ν) ∂μ := by simp_rw [hinner_eq]
      _ = ∫ q : ℝ × Phase, (K q.1 z q.2) ^ 2 ∂(ν.prod μ) := by
          simpa only [Prod.fst, Prod.snd] using hsym.symm
      _ = ∫ v : ℝ, ∫ z' : Phase, (K v z z') ^ 2 ∂μ ∂ν := by
          simpa only [Prod.fst, Prod.snd] using hprod
      _ = ∫ v in a..b, ∫ z' : Phase, (K v z z') ^ 2 ∂μ := by
          rw [hνdef, Set.uIoc_of_le hab, ← intervalIntegral.integral_of_le hab]
  -- measurability of z' ↦ ∫ v K v z z'
  have hinnerK_eq : ∀ z' : Phase, ∫ v in a..b, K v z z' =
      ∫ v : ℝ, K v z z' ∂ν := by
    intro z'
    rw [hνdef, Set.uIoc_of_le hab, ← intervalIntegral.integral_of_le hab]
  have hLHSmeas_integral : AEStronglyMeasurable (fun z' : Phase =>
      ∫ v in a..b, K v z z') μ := by
    have hmeas_sw : AEStronglyMeasurable (fun q : Phase × ℝ => K q.2 z q.1)
        (μ.prod ν) := by
      have hmp := Measure.measurePreserving_swap (μ := μ) (ν := ν)
      have hcomp := hmeas.comp_measurePreserving hmp
      simpa [Function.comp_def, Prod.swap] using hcomp
    have hint_meas := hmeas_sw.integral_prod_right'
    refine hint_meas.congr (Filter.Eventually.of_forall fun z' => ?_)
    simpa only [Prod.fst, Prod.snd] using (hinnerK_eq z' : _ = _).symm
  have hLHSmeas : AEStronglyMeasurable (fun z' : Phase =>
      (∫ v in a..b, K v z z') ^ 2) μ := hLHSmeas_integral.pow 2
  -- integrability of RHS
  have hRHSint_ν : Integrable (fun z' : Phase => ∫ v : ℝ, (K v z z') ^ 2 ∂ν) μ :=
    hInt.integral_prod_right
  have hRHSint : Integrable (fun z' : Phase => ∫ v in a..b, (K v z z') ^ 2) μ := by
    refine hRHSint_ν.congr (Filter.Eventually.of_forall fun z' => ?_)
    exact (hinner_eq z').symm
  have hRHSint2 : Integrable (fun z' : Phase => Δ * ∫ v in a..b, (K v z z') ^ 2) μ :=
    hRHSint.const_mul Δ
  have hLHSint : Integrable (fun z' : Phase => (∫ v in a..b, K v z z') ^ 2) μ := by
    refine Integrable.mono' hRHSint2 hLHSmeas ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hstep1 z'
  have hstep2 : ∫ z' : Phase, (∫ v in a..b, K v z z') ^ 2 ∂μ ≤
      Δ * ∫ v in a..b, ∫ z' : Phase, (K v z z') ^ 2 ∂μ := by
    calc ∫ z' : Phase, (∫ v in a..b, K v z z') ^ 2 ∂μ
        ≤ ∫ z' : Phase, (Δ * ∫ v in a..b, (K v z z') ^ 2) ∂μ :=
          integral_mono_ae hLHSint hRHSint2 (Filter.Eventually.of_forall hstep1)
      _ = Δ * ∫ z' : Phase, (∫ v in a..b, (K v z z') ^ 2) ∂μ := by
          rw [integral_const_mul]
      _ = Δ * ∫ v in a..b, ∫ z' : Phase, (K v z z') ^ 2 ∂μ := by rw [hswap]
  have hinner_le : ∀ v ∈ Set.Icc a b,
      (∫ z' : Phase, (K v z z') ^ 2 ∂μ) ≤ M ^ 2 := by
    intro v hv
    have hsq := rowL2_sq μ (K v) z
    have hle := hM v hv z
    have hsqle : (rowL2 μ (K v) z) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [hsq] at hsqle
  have hinner_meas : ∀ v ∈ Set.Icc a b,
      AEStronglyMeasurable (fun z' : Phase => (K v z z') ^ 2) μ := by
    intro v hv
    have hslice : ContinuousOn (fun z' : Phase => K v z z') Set.univ := by
      have hmap : Set.MapsTo (fun z' : Phase => ((v, z') : ℝ × Phase)) Set.univ
          (Set.Icc a b ×ˢ (Set.univ : Set Phase)) := fun z' _ => ⟨hv, mem_univ z'⟩
      have hc := hjoint.comp
        ((continuous_const (y := v)).prodMk continuous_id).continuousOn hmap
      simpa [Function.comp_def] using hc
    have hc : Continuous (fun z' : Phase => K v z z') := continuousOn_univ.mp hslice
    exact (hc.pow 2).aestronglyMeasurable
  have hcont_i : ContinuousOn (fun v => ∫ z' : Phase, (K v z z') ^ 2 ∂μ) (Set.Icc a b) := by
    refine continuousOn_of_dominated (μ := μ) (bound := fun _ => CK ^ 2) ?_ ?_ ?_ ?_
    · exact hinner_meas
    · intro v hv
      filter_upwards with z'
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hCK v hv z z') 2
    · exact integrable_const (CK ^ 2)
    · filter_upwards with z'
      exact (hcont z').pow 2
  have hint_le : IntervalIntegrable (fun v => ∫ z' : Phase, (K v z z') ^ 2 ∂μ) volume a b :=
    (by rwa [Set.uIcc_of_le hab] : ContinuousOn _ (Set.uIcc a b)).intervalIntegrable
  have hinner_int : ∫ v in a..b, ∫ z' : Phase, (K v z z') ^ 2 ∂μ ≤
      ∫ v in a..b, M ^ 2 :=
    intervalIntegral.integral_mono_on hab hint_le intervalIntegrable_const hinner_le
  have hconst : ∫ v in a..b, (M ^ 2 : ℝ) = Δ * M ^ 2 := by
    rw [intervalIntegral.integral_const]
    simp [hΔdef, smul_eq_mul]
  have hstep3 : ∫ z' : Phase, (∫ v in a..b, K v z z') ^ 2 ∂μ ≤ Δ * (Δ * M ^ 2) := by
    refine hstep2.trans ?_
    have h1 : Δ * ∫ v in a..b, ∫ z' : Phase, (K v z z') ^ 2 ∂μ ≤
        Δ * (∫ v in a..b, M ^ 2) := mul_le_mul_of_nonneg_left hinner_int hΔ0
    rwa [hconst] at h1
  have hsq_target : Δ * (Δ * M ^ 2) = (Δ * M) ^ 2 := by ring
  rw [hsq_target] at hstep3
  unfold rowL2
  calc Real.sqrt (∫ z' : Phase, (∫ v in a..b, K v z z') ^ 2 ∂μ)
      ≤ Real.sqrt ((Δ * M) ^ 2) := Real.sqrt_le_sqrt hstep3
    _ = Δ * M := Real.sqrt_sq (mul_nonneg hΔ0 hM0)


lemma dyad_sum_inv_le {d : ℝ} (hd : 0 < d) (J : ℕ)
    (hJle : dyadRadius J ≤ d) (hJge : d < 2 * dyadRadius J) :
    ∑ j ∈ Finset.range J, (dyadRadius j)⁻¹ ≤ 2 / d := by
  have hterm : ∀ j : ℕ, (dyadRadius j)⁻¹ = (2 : ℝ) ^ j := by
    intro j
    unfold dyadRadius
    rw [← inv_pow]
    norm_num
  calc ∑ j ∈ Finset.range J, (dyadRadius j)⁻¹
      = ∑ j ∈ Finset.range J, (2 : ℝ) ^ j := by
        refine Finset.sum_congr rfl fun j _ => hterm j
    _ = (2 : ℝ) ^ J - 1 := svb_geom_sum_two_range J
    _ ≤ 2 / d := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
        have hdy : (2 : ℝ) ^ J * dyadRadius J = 1 := by
          unfold dyadRadius
          rw [← mul_pow]
          norm_num
        have hcalc : d * (2 : ℝ) ^ J < 2 := by
          calc d * (2 : ℝ) ^ J < (2 * dyadRadius J) * (2 : ℝ) ^ J :=
                mul_lt_mul_of_pos_right hJge hpos
            _ = 2 * ((2 : ℝ) ^ J * dyadRadius J) := by ring
            _ = 2 := by rw [hdy, mul_one]
        have h2J : (2 : ℝ) ^ J < 2 / d := by
          rw [lt_div_iff₀ hd]
          linarith
        linarith

/-- Pointwise squared bound of the regularised attraction kernel on the far
region and dyadic shells of radius at least `d`. -/
lemma regRaw_sq_pointwise_le
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    {B : ℝ} (hB0 : 0 ≤ B) (hBscore : ∀ r ∈ softTimeInterval T0, ∀ z : Phase,
      ‖velocityScore f r z‖ ≤ B)
    {r : ℝ} (hr : r ∈ softTimeInterval T0) {J : ℕ}
    (hJle : dyadRadius J ≤ d) (hJge : d < 2 * dyadRadius J) :
    ∀ z z' : Phase,
      (regRawPulledBackKernel χ d f Φ r z z') ^ 2 ≤
        B ^ 2 * (Set.indicator {p : Phase × Phase | 1 < relDistance Φ r p}
            (fun _ => (1 : ℝ)) (z, z') +
          ∑ j ∈ Finset.range J,
            (4 : ℝ) ^ (2 * (j + 1)) *
              Set.indicator (shellSet Φ (dyadRadius j) r) (fun _ => (1 : ℝ)) (z, z')) := by
  intro z z'
  have hfar_nn : 0 ≤ Set.indicator {p : Phase × Phase | 1 < relDistance Φ r p}
      (fun _ => (1 : ℝ)) (z, z') := indicator_nonneg_real _
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range J,
      (4 : ℝ) ^ (2 * (j + 1)) *
        Set.indicator (shellSet Φ (dyadRadius j) r) (fun _ => (1 : ℝ)) (z, z') :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (indicator_nonneg_real _)
  set t : ℝ := relDistance Φ r (z, z') with htdef
  have hscore : ∀ z : Phase, ‖velocityScore f r (Φ r 0 z)‖ ≤ B :=
    fun z => hBscore r hr (Φ r 0 z)
  by_cases hsmall : t ≤ dyadRadius J
  · have htle : t ≤ d := le_trans hsmall hJle
    have hnormle : ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ d := by
      simpa [t, relDistance, relPosition] using htle
    have hzero : regularisedKernel 2 χ d
        (position (Φ r 0 z) - position (Φ r 0 z')) = 0 :=
      regularisedKernel_eq_zero_of_norm_le (α := 2) hχ hd hnormle
    have hraw0 : regRawPulledBackKernel χ d f Φ r z z' = 0 := by
      unfold regRawPulledBackKernel
      rw [hzero, inner_zero_right]
    rw [hraw0, zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg B) (add_nonneg hfar_nn hsum_nn)
  · push Not at hsmall
    by_cases hfar : 1 < t
    · have hfarind : Set.indicator {p : Phase × Phase | 1 < relDistance Φ r p}
          (fun _ => (1 : ℝ)) (z, z') = 1 := by
        rw [Set.indicator_of_mem]; exact hfar
      have hraw_le : |regRawPulledBackKernel χ d f Φ r z z'| ≤ B := by
        have hbase_abs : |regRawPulledBackKernel χ d f Φ r z z'| ≤
            B * (t ^ 2)⁻¹ := by
          have h := abs_regRaw_le (χ := χ) hχ hd hB0 hscore z z'
          have hrel : ‖relPosition Φ r (z, z')‖ = t := by simp [t, relDistance]
          rw [hrel] at h
          simpa [Real.rpow_neg (by positivity : (0 : ℝ) ≤ t), Real.rpow_natCast] using h
        have htk : (t ^ 2)⁻¹ ≤ 1 := by
          have ht1 : (1 : ℝ) ≤ t := le_of_lt hfar
          have hsq : (1 : ℝ) ≤ t ^ 2 := by nlinarith
          exact inv_le_one_of_one_le₀ hsq
        calc |regRawPulledBackKernel χ d f Φ r z z'|
            ≤ B * (t ^ 2)⁻¹ := hbase_abs
          _ ≤ B * 1 := mul_le_mul_of_nonneg_left htk hB0
          _ = B := mul_one B
      have hsq : (regRawPulledBackKernel χ d f Φ r z z') ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hraw_le 2
      refine hsq.trans ?_
      rw [hfarind, mul_add, mul_one]
      have hB2nn : 0 ≤ B ^ 2 := sq_nonneg B
      have hprod : 0 ≤ B ^ 2 * ∑ j ∈ Finset.range J,
          (4 : ℝ) ^ (2 * (j + 1)) *
            Set.indicator (shellSet Φ (dyadRadius j) r) (fun _ => (1 : ℝ)) (z, z') :=
        mul_nonneg hB2nn hsum_nn
      linarith
    · push Not at hfar
      obtain ⟨j, hjJ, hlow, hhigh⟩ := exists_dyadic_shell hsmall hfar
      have hshellmem : (z, z') ∈ shellSet Φ (dyadRadius j) r := by
        refine ⟨?_, hhigh⟩
        rw [← dyadRadius_succ j]
        exact hlow
      have hshellind : Set.indicator (shellSet Φ (dyadRadius j) r) (fun _ => (1 : ℝ)) (z, z') = 1 := by
        rw [Set.indicator_of_mem hshellmem]
      have hKbound : ‖regularisedKernel 2 χ d
          (position (Φ r 0 z) - position (Φ r 0 z'))‖ ≤ 4 * (dyadRadius j) ^ (-2 : ℝ) := by
        by_cases htd : t ≤ d
        · have hnormle : ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ d := by
            simpa [t, relDistance, relPosition] using htd
          have hzero := regularisedKernel_eq_zero_of_norm_le (α := 2) hχ hd hnormle
          rw [hzero, norm_zero]
          exact mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt (dyadRadius_pos j)) _)
        · push Not at htd
          have hKle : ‖regularisedKernel 2 χ d
              (position (Φ r 0 z) - position (Φ r 0 z'))‖ ≤ t ^ (-2 : ℝ) := by
            have := norm_regularisedKernel_two_le (χ := χ) hχ hd
              (position (Φ r 0 z) - position (Φ r 0 z'))
            simpa [t, relDistance, relPosition] using this
          have hhalf : (dyadRadius j) / 2 < t := by
            rw [← dyadRadius_succ j]; exact hlow
          have hhalfpos : 0 < (dyadRadius j) / 2 := by
            have hp := dyadRadius_pos j; linarith
          have hrpow : t ^ (-2 : ℝ) ≤ ((dyadRadius j) / 2) ^ (-2 : ℝ) := by
            refine Real.rpow_le_rpow_of_nonpos hhalfpos hhalf.le ?_
            norm_num
          have hrhs : ((dyadRadius j) / 2) ^ (-2 : ℝ) = 4 * (dyadRadius j) ^ (-2 : ℝ) := by
            rw [div_eq_mul_inv]
            rw [Real.mul_rpow (le_of_lt (dyadRadius_pos j)) (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹)]
            have h2 : ((2 : ℝ)⁻¹) ^ (-2 : ℝ) = 4 := by
              rw [Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
              norm_num
            rw [h2]
            ring
          exact hKle.trans (hrpow.trans_eq hrhs)
      have hraw_le : |regRawPulledBackKernel χ d f Φ r z z'| ≤
          B * (4 * (dyadRadius j) ^ (-2 : ℝ)) := by
        unfold regRawPulledBackKernel
        refine (abs_real_inner_le_norm _ _).trans ?_
        exact mul_le_mul (hscore z) hKbound (norm_nonneg _) hB0
      have hsq : (regRawPulledBackKernel χ d f Φ r z z') ^ 2 ≤
          B ^ 2 * (4 * (dyadRadius j) ^ (-2 : ℝ)) ^ 2 := by
        rw [← sq_abs]
        calc |regRawPulledBackKernel χ d f Φ r z z'| ^ 2
            ≤ (B * (4 * (dyadRadius j) ^ (-2 : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hraw_le 2
          _ = B ^ 2 * (4 * (dyadRadius j) ^ (-2 : ℝ)) ^ 2 := by ring
      have hcoef : (4 * (dyadRadius j) ^ (-2 : ℝ)) ^ 2 = (4 : ℝ) ^ (2 * (j + 1)) := by
        have hdy : (dyadRadius j) ^ (-2 : ℝ) = (4 : ℝ) ^ j := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (le_of_lt (dyadRadius_pos j)), Real.rpow_natCast]
          rw [← inv_pow]
          exact dyadRadius_inv_sq j
        rw [hdy]
        have hmul : (4 * (4 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ (2 * (j + 1)) := by
          rw [mul_pow]
          have hpow : (4 : ℝ) ^ (2 * (j + 1)) = (4 : ℝ) ^ 2 * ((4 : ℝ) ^ j) ^ 2 := by
            rw [show 2 * (j + 1) = 2 + j * 2 by ring, pow_add, pow_mul]
          rw [hpow]
        exact hmul
      have hterm : (4 : ℝ) ^ (2 * (j + 1)) *
          Set.indicator (shellSet Φ (dyadRadius j) r) (fun _ => (1 : ℝ)) (z, z') =
          (4 : ℝ) ^ (2 * (j + 1)) := by rw [hshellind, mul_one]
      have hmemJ : j ∈ Finset.range J := Finset.mem_range.mpr hjJ
      have hsum_ge : (4 : ℝ) ^ (2 * (j + 1)) ≤
          ∑ k ∈ Finset.range J,
            (4 : ℝ) ^ (2 * (k + 1)) *
              Set.indicator (shellSet Φ (dyadRadius k) r) (fun _ => (1 : ℝ)) (z, z') := by
        have h := Finset.single_le_sum
          (f := fun k : ℕ => (4 : ℝ) ^ (2 * (k + 1)) *
            Set.indicator (shellSet Φ (dyadRadius k) r) (fun _ => (1 : ℝ)) (z, z'))
          (fun k _ => mul_nonneg (by positivity) (indicator_nonneg_real _)) hmemJ
        rwa [hterm] at h
      have hfinal : B ^ 2 * (4 : ℝ) ^ (2 * (j + 1)) ≤
          B ^ 2 * (Set.indicator {p : Phase × Phase | 1 < relDistance Φ r p}
              (fun _ => (1 : ℝ)) (z, z') +
            ∑ k ∈ Finset.range J,
              (4 : ℝ) ^ (2 * (k + 1)) *
                Set.indicator (shellSet Φ (dyadRadius k) r) (fun _ => (1 : ℝ)) (z, z')) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
        linarith
      calc (regRawPulledBackKernel χ d f Φ r z z') ^ 2
          ≤ B ^ 2 * (4 : ℝ) ^ (2 * (j + 1)) := by
            calc _ ≤ B ^ 2 * (4 * (dyadRadius j) ^ (-2 : ℝ)) ^ 2 := hsq
              _ = B ^ 2 * (4 : ℝ) ^ (2 * (j + 1)) := by rw [hcoef]
        _ ≤ _ := hfinal


lemma dyad_coef_cube (j : ℕ) :
    (4 : ℝ) ^ (2 * (j + 1)) * (dyadRadius j) ^ 3 = 16 * (dyadRadius j)⁻¹ := by
  have hpow1 : (4 : ℝ) ^ (j + 1) * dyadRadius j = 4 * (dyadRadius j)⁻¹ := by
    have h4 := dyadRadius_inv_sq j
    have hpos := dyadRadius_pos j
    rw [pow_succ]
    have h4j : (4 : ℝ) ^ j = ((dyadRadius j)⁻¹) ^ 2 := h4.symm
    rw [h4j]
    field_simp [hpos.ne']
  have ha2 : (4 : ℝ) ^ (2 * (j + 1)) = ((4 : ℝ) ^ (j + 1)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    ring
  have hrew : ((4 : ℝ) ^ (j + 1)) ^ 2 * (dyadRadius j) ^ 3 =
      (4 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (j + 1) * (dyadRadius j) ^ 3) := by ring
  rw [ha2, hrew, svb_pow4_mul_dyad_cube j]
  calc (4 : ℝ) ^ (j + 1) * (4 * dyadRadius j)
      = 4 * ((4 : ℝ) ^ (j + 1) * dyadRadius j) := by ring
    _ = 4 * (4 * (dyadRadius j)⁻¹) := by rw [hpow1]
    _ = 16 * (dyadRadius j)⁻¹ := by ring


end RieszChaos.ProofsB.SoftGrad
