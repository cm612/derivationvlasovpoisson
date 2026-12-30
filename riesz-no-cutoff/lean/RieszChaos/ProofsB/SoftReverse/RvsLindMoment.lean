module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace RieszChaos.ProofsB

/-- A mixed monomial of total degree at most `4` is dominated by `1 + u⁴ + v⁴`. -/
lemma rvs_pow_le (u v : ℝ) (a b : ℕ) (hab : a + b ≤ 4) :
    |u| ^ a * |v| ^ b ≤ 1 + u ^ 4 + v ^ 4 := by
  have hu4 : u ^ 4 = |u| ^ 4 := (Even.pow_abs (⟨2, rfl⟩ : Even (4:ℕ)) u).symm
  have hv4 : v ^ 4 = |v| ^ 4 := (Even.pow_abs (⟨2, rfl⟩ : Even (4:ℕ)) v).symm
  rw [hu4, hv4]
  have hp : 0 ≤ |u| := abs_nonneg u
  have hq : 0 ≤ |v| := abs_nonneg v
  have h1 : 0 ≤ |u| ^ 4 := by positivity
  have h2 : 0 ≤ |v| ^ 4 := by positivity
  rcases le_total |u| |v| with h | h
  · by_cases hv1 : |v| ≤ 1
    · have ha : |u| ^ a ≤ 1 := pow_le_one₀ hp (h.trans hv1)
      have hb : |v| ^ b ≤ 1 := pow_le_one₀ hq hv1
      have := mul_le_one₀ ha (by positivity) hb
      linarith
    · push_neg at hv1
      calc |u| ^ a * |v| ^ b ≤ |v| ^ a * |v| ^ b := by gcongr
        _ = |v| ^ (a + b) := by rw [← pow_add]
        _ ≤ |v| ^ 4 := pow_le_pow_right₀ hv1.le hab
        _ ≤ 1 + |u| ^ 4 + |v| ^ 4 := by linarith
  · by_cases hu1 : |u| ≤ 1
    · have ha : |u| ^ a ≤ 1 := pow_le_one₀ hp hu1
      have hb : |v| ^ b ≤ 1 := pow_le_one₀ hq (h.trans hu1)
      have := mul_le_one₀ ha (by positivity) hb
      linarith
    · push_neg at hu1
      calc |u| ^ a * |v| ^ b ≤ |u| ^ a * |u| ^ b := by gcongr
        _ = |u| ^ (a + b) := by rw [← pow_add]
        _ ≤ |u| ^ 4 := pow_le_pow_right₀ hu1.le hab
        _ ≤ 1 + |u| ^ 4 + |v| ^ 4 := by linarith

/-- `|x| ≤ 1 + x⁴` for real `x`. -/
lemma rvs_abs_le_one_add_pow4 (x : ℝ) : |x| ≤ 1 + x ^ 4 := by
  have h4 : x ^ 4 = |x| ^ 4 := (Even.pow_abs (⟨2, rfl⟩ : Even (4:ℕ)) x).symm
  rw [h4]
  rcases le_total |x| 1 with h | h
  · linarith [pow_nonneg (abs_nonneg x) 4]
  · have := le_self_pow₀ h (by norm_num : (4:ℕ) ≠ 0)
    linarith

section Probabilistic

variable {Ω ι : Type*} [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma rvs_integrable_of_pow4 {u : Ω → ℝ} (hu : Measurable u)
    (hu4 : Integrable (fun ω => u ω ^ 4) μ) : Integrable u μ := by
  refine Integrable.mono' (g := fun ω => 1 + u ω ^ 4) ((integrable_const 1).add hu4)
    hu.aestronglyMeasurable (ae_of_all μ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact rvs_abs_le_one_add_pow4 _

lemma rvs_integrable_pow {u : Ω → ℝ} (hu : Measurable u)
    (hu4 : Integrable (fun ω => u ω ^ 4) μ) {a : ℕ} (ha : a ≤ 4) :
    Integrable (fun ω => u ω ^ a) μ := by
  refine Integrable.mono' (g := fun ω => 1 + u ω ^ 4) ((integrable_const 1).add hu4)
    (hu.pow_const a).aestronglyMeasurable (ae_of_all μ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have := rvs_pow_le (u ω) 0 a 0 (by omega)
  simpa using this

lemma rvs_integrable_mul {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu4 : Integrable (fun ω => u ω ^ 4) μ) (hv4 : Integrable (fun ω => v ω ^ 4) μ)
    {a b : ℕ} (hab : a + b ≤ 4) : Integrable (fun ω => u ω ^ a * v ω ^ b) μ := by
  refine Integrable.mono' (g := fun ω => 1 + u ω ^ 4 + v ω ^ 4)
    (((integrable_const 1).add hu4).add hv4)
    ((hu.pow_const a).mul (hv.pow_const b)).aestronglyMeasurable (ae_of_all μ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  exact rvs_pow_le _ _ a b hab

lemma rvs_integral_mul_indep {f g : Ω → ℝ} (h : IndepFun f g μ) (hf : Measurable f)
    (hg : Measurable g) (p q : ℕ) :
    ∫ ω, f ω ^ p * g ω ^ q ∂μ = (∫ ω, f ω ^ p ∂μ) * ∫ ω, g ω ^ q ∂μ := by
  have h' : IndepFun (fun ω => f ω ^ p) (fun ω => g ω ^ q) μ :=
    h.comp (φ := fun x : ℝ => x ^ p) (ψ := fun x : ℝ => x ^ q) (by fun_prop) (by fun_prop)
  exact h'.integral_mul_eq_mul_integral (hf.pow_const p).aestronglyMeasurable
    (hg.pow_const q).aestronglyMeasurable

/-- The sum over a finite set of the family `X` is a measurable function. -/
lemma rvs_sum_measurable {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (F : Finset ι) :
    Measurable (fun ω => ∑ i ∈ F, X i ω) :=
  Finset.measurable_sum F (fun i _ => hXm i)

lemma rvs_sum_pow4_integrable {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (h4 : ∀ i, Integrable (fun ω => X i ω ^ 4) μ) (F : Finset ι) :
    Integrable (fun ω => (∑ i ∈ F, X i ω) ^ 4) μ := by
  have hsum4 : Integrable (fun ω => ∑ i ∈ F, X i ω ^ 4) μ := integrable_finsetSum F (fun i _ => h4 i)
  refine Integrable.mono' (hsum4.const_mul (((F.card : ℝ) + 1) ^ 3))
    ((rvs_sum_measurable hXm F).pow_const 4).aestronglyMeasurable (ae_of_all μ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have hS : |∑ i ∈ F, X i ω| ≤ ∑ i ∈ F, |X i ω| := Finset.abs_sum_le_sum_abs _ _
  have hpow := pow_sum_div_card_le_sum_pow (s := F) (f := fun i => |X i ω|)
    (fun i _ => abs_nonneg _) 3
  have h4eq : ∀ i, |X i ω| ^ 4 = X i ω ^ 4 := fun i => Even.pow_abs (⟨2, rfl⟩ : Even (4:ℕ)) _
  have hsum4' : 0 ≤ ∑ i ∈ F, X i ω ^ 4 := Finset.sum_nonneg fun i _ => by positivity
  have hcard : (∑ i ∈ F, |X i ω|) ^ 4 ≤ (F.card : ℝ) ^ 3 * ∑ i ∈ F, X i ω ^ 4 := by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hc0 : (0 : ℝ) < (F.card : ℝ) ^ 3 := by
        have : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
        positivity
      have hpow' : (∑ i ∈ F, |X i ω|) ^ 4 / (F.card : ℝ) ^ 3 ≤ ∑ i ∈ F, X i ω ^ 4 := by
        simpa [h4eq] using hpow
      rw [div_le_iff₀ hc0, mul_comm] at hpow'
      exact hpow'
  have hc : (F.card : ℝ) ^ 3 ≤ ((F.card : ℝ) + 1) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  calc |∑ i ∈ F, X i ω| ^ 4 ≤ (∑ i ∈ F, |X i ω|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hS 4
    _ ≤ (F.card : ℝ) ^ 3 * ∑ i ∈ F, X i ω ^ 4 := hcard
    _ ≤ (((F.card : ℝ) + 1) ^ 3) * ∑ i ∈ F, X i ω ^ 4 :=
        mul_le_mul_of_nonneg_right hc hsum4'

/-- Independence of a finite partial sum from a further member of the family. -/
lemma rvs_indep_sum {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    {F : Finset ι} {k : ι} (hk : k ∉ F) :
    IndepFun (fun ω => ∑ i ∈ F, X i ω) (X k) μ := by
  have := hind.indepFun_finsetSum_of_notMem hXm hk
  simpa only [Finset.sum_fn] using this

lemma rvs_sum_mean {X : ι → Ω → ℝ} (hint : ∀ i, Integrable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (F : Finset ι) :
    ∫ ω, ∑ i ∈ F, X i ω ∂μ = 0 := by
  rw [integral_finsetSum F (fun i _ => hint i)]
  exact Finset.sum_eq_zero fun i _ => hmean i

/-- Variance of a sum of independent centred variables. -/
lemma rvs_sum_sq {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (h4 : ∀ i, Integrable (fun ω => X i ω ^ 4) μ)
    (F : Finset ι) :
    ∫ ω, (∑ i ∈ F, X i ω) ^ 2 ∂μ = ∑ i ∈ F, ∫ ω, X i ω ^ 2 ∂μ := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert k F hk ih =>
    have hSm := rvs_sum_measurable hXm F
    have hS4 := rvs_sum_pow4_integrable hXm h4 F
    have hS2 : Integrable (fun ω => (∑ i ∈ F, X i ω) ^ 2) μ :=
      rvs_integrable_pow hSm hS4 (by norm_num)
    have hk2 : Integrable (fun ω => X k ω ^ 2) μ :=
      rvs_integrable_pow (hXm k) (h4 k) (by norm_num)
    have hXS : Integrable (fun ω => X k ω ^ 1 * (∑ i ∈ F, X i ω) ^ 1) μ :=
      rvs_integrable_mul (hXm k) hSm (h4 k) hS4 (by norm_num)
    have hXS2 : Integrable (fun ω => 2 * (X k ω ^ 1 * (∑ i ∈ F, X i ω) ^ 1)) μ :=
      hXS.const_mul 2
    have e1 : Integrable (fun ω => X k ω ^ 2 + 2 * (X k ω ^ 1 * (∑ i ∈ F, X i ω) ^ 1)) μ :=
      hk2.add hXS2
    have hcross : ∫ ω, X k ω ^ 1 * (∑ i ∈ F, X i ω) ^ 1 ∂μ = 0 := by
      have := rvs_integral_mul_indep (rvs_indep_sum hXm hind hk).symm (hXm k) hSm 1 1
      rw [this]
      simp [hmean k, rvs_sum_mean (fun i => rvs_integrable_of_pow4 (hXm i) (h4 i)) hmean F]
    have hexp : ∀ ω, (∑ i ∈ insert k F, X i ω) ^ 2
        = X k ω ^ 2 + 2 * (X k ω ^ 1 * (∑ i ∈ F, X i ω) ^ 1) + (∑ i ∈ F, X i ω) ^ 2 := by
      intro ω
      rw [Finset.sum_insert hk]
      ring
    simp only [hexp]
    rw [integral_add e1 hS2, integral_add hk2 hXS2, integral_const_mul, hcross, ih,
      Finset.sum_insert hk]
    ring

/-- Fourth moment of a sum of independent centred variables:
`E S⁴ ≤ 3 (Σ E X²)² + Σ E X⁴`. -/
lemma rvs_sum_four {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (h4 : ∀ i, Integrable (fun ω => X i ω ^ 4) μ)
    (F : Finset ι) :
    ∫ ω, (∑ i ∈ F, X i ω) ^ 4 ∂μ
      ≤ 3 * (∑ i ∈ F, ∫ ω, X i ω ^ 2 ∂μ) ^ 2 + ∑ i ∈ F, ∫ ω, X i ω ^ 4 ∂μ := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert k F hk ih =>
    have hSm := rvs_sum_measurable hXm F
    have hS4 := rvs_sum_pow4_integrable hXm h4 F
    have hsq := rvs_sum_sq hXm hind hmean h4 F
    have hS0 := rvs_sum_mean (fun i => rvs_integrable_of_pow4 (hXm i) (h4 i)) hmean F
    have hS1zero : ∫ ω, (∑ i ∈ F, X i ω) ^ 1 ∂μ = 0 := by simpa only [pow_one] using hS0
    have hXzero : ∫ ω, X k ω ^ 1 ∂μ = 0 := by simpa only [pow_one] using hmean k
    have hexp : ∀ ω, (∑ i ∈ insert k F, X i ω) ^ 4
        = X k ω ^ 4 + 4 * (X k ω ^ 3 * (∑ i ∈ F, X i ω) ^ 1)
          + 6 * (X k ω ^ 2 * (∑ i ∈ F, X i ω) ^ 2)
          + 4 * (X k ω ^ 1 * (∑ i ∈ F, X i ω) ^ 3) + (∑ i ∈ F, X i ω) ^ 4 := by
      intro ω
      rw [Finset.sum_insert hk]
      ring
    have j1 : Integrable (fun ω => X k ω ^ 3 * (∑ i ∈ F, X i ω) ^ 1) μ :=
      rvs_integrable_mul (hXm k) hSm (h4 k) hS4 (by norm_num)
    have j2 : Integrable (fun ω => X k ω ^ 2 * (∑ i ∈ F, X i ω) ^ 2) μ :=
      rvs_integrable_mul (hXm k) hSm (h4 k) hS4 (by norm_num)
    have j3 : Integrable (fun ω => X k ω ^ 1 * (∑ i ∈ F, X i ω) ^ 3) μ :=
      rvs_integrable_mul (hXm k) hSm (h4 k) hS4 (by norm_num)
    have k1 : Integrable (fun ω => 4 * (X k ω ^ 3 * (∑ i ∈ F, X i ω) ^ 1)) μ := j1.const_mul 4
    have k2 : Integrable (fun ω => 6 * (X k ω ^ 2 * (∑ i ∈ F, X i ω) ^ 2)) μ := j2.const_mul 6
    have k3 : Integrable (fun ω => 4 * (X k ω ^ 1 * (∑ i ∈ F, X i ω) ^ 3)) μ := j3.const_mul 4
    have e1 : Integrable (fun ω => X k ω ^ 4 + 4 * (X k ω ^ 3 * (∑ i ∈ F, X i ω) ^ 1)) μ :=
      (h4 k).add k1
    have e2 : Integrable (fun ω => X k ω ^ 4 + 4 * (X k ω ^ 3 * (∑ i ∈ F, X i ω) ^ 1)
        + 6 * (X k ω ^ 2 * (∑ i ∈ F, X i ω) ^ 2)) μ := e1.add k2
    have e3 : Integrable (fun ω => X k ω ^ 4 + 4 * (X k ω ^ 3 * (∑ i ∈ F, X i ω) ^ 1)
        + 6 * (X k ω ^ 2 * (∑ i ∈ F, X i ω) ^ 2)
        + 4 * (X k ω ^ 1 * (∑ i ∈ F, X i ω) ^ 3)) μ := e2.add k3
    have hI := rvs_indep_sum hXm hind hk
    simp only [hexp]
    rw [integral_add e3 hS4, integral_add e2 k3, integral_add e1 k2, integral_add (h4 k) k1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      rvs_integral_mul_indep hI.symm (hXm k) hSm 3 1, hS1zero,
      rvs_integral_mul_indep hI.symm (hXm k) hSm 2 2, hsq,
      rvs_integral_mul_indep hI.symm (hXm k) hSm 1 3, hXzero]
    simp only [Finset.sum_insert hk]
    nlinarith [ih, sq_nonneg (∫ ω, X k ω ^ 2 ∂μ)]

end Probabilistic

end RieszChaos.ProofsB
