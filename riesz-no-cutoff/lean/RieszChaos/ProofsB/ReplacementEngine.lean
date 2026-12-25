module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Integral

/-!
# Product-measure moments and replacement estimates for empirical sums

Finite-dimensional Hilbert-space tools used in the path-loss proof:
integrability and moment bounds for sums of independent centred vectors in
`EuclideanSpace ℝ (Fin l)`, and a one-coordinate replacement bound built from
a pointwise quadratic Taylor remainder estimate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal

namespace RieszChaos.PathLossMixture

noncomputable section

variable {l : ℕ}

/-- The Euclidean space on `Fin l`. -/
abbrev Euc (l : ℕ) := EuclideanSpace ℝ (Fin l)

/-! ## Factorization of coordinate products under product measures -/

lemma indepFun_pi_coord {N : ℕ} (μ : Fin N → Measure (Euc l))
    [∀ i, IsProbabilityMeasure (μ i)] :
    iIndepFun (fun (i : Fin N) (ω : Fin N → Euc l) => ω i) (Measure.pi μ) :=
  iIndepFun_pi (μ := μ) (X := fun _ : Fin N => id) (fun _ => aemeasurable_id)

/-- Integral of a product of one-coordinate functions over a product measure. -/
lemma integral_coord_prod_finset {N : ℕ} (μ : Fin N → Measure (Euc l))
    [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset (Fin N)) (f : Fin N → Euc l → ℝ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) (μ i)) :
    ∫ ω : Fin N → Euc l, (∏ i ∈ s, f i (ω i)) ∂(Measure.pi μ) =
      ∏ i ∈ s, ∫ x : Euc l, f i x ∂(μ i) := by
  classical
  let F : Fin N → Euc l → ℝ := fun i x => if i ∈ s then f i x else 1
  have hFmeas : ∀ i, AEStronglyMeasurable (F i) (Measure.pi μ |>.map (fun ω : Fin N → Euc l => ω i)) := by
    intro i
    have hmap : Measure.map (fun ω : Fin N → Euc l => ω i) (Measure.pi μ) = μ i :=
      (measurePreserving_eval μ i).map_eq
    rw [hmap]
    by_cases hi : i ∈ s
    · simpa [F, hi] using (hf i hi)
    · simpa [F, hi] using aestronglyMeasurable_const
  have hfun : (fun ω : Fin N → Euc l => ∏ i ∈ s, f i (ω i)) =
      fun ω : Fin N → Euc l => ∏ i : Fin N, F i (ω i) := by
    funext ω
    symm
    rw [← Finset.prod_subset (Finset.subset_univ s)]
    · apply Finset.prod_congr rfl
      intro i hi
      simp [F, hi]
    · intro i _ hi
      simp [F, hi]
  rw [hfun]
  rw [(indepFun_pi_coord μ).integral_fun_prod_comp
    (fun i => (measurable_pi_apply i).aemeasurable) hFmeas]
  have hfactor : ∀ i : Fin N, (∫ ω : Fin N → Euc l, F i (ω i) ∂(Measure.pi μ)) =
      if i ∈ s then ∫ x : Euc l, f i x ∂(μ i) else 1 := by
    intro i
    have hmap : Measure.map (fun ω : Fin N → Euc l => ω i) (Measure.pi μ) = μ i :=
      (measurePreserving_eval μ i).map_eq
    have hFmeas_i : AEStronglyMeasurable (F i) (μ i) := by
      by_cases hi : i ∈ s
      · simpa [F, hi] using (hf i hi)
      · simpa [F, hi] using aestronglyMeasurable_const
    rw [integral_comp_eval (μ := μ) (i := i) (f := F i) hFmeas_i]
    by_cases hi : i ∈ s
    · simp [F, hi]
    · simp [F, hi]
  simp_rw [hfactor]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- Specialized formula for a single coordinate function. -/
lemma integral_coord {N : ℕ} (μ : Fin N → Measure (Euc l))
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin N) (f : Euc l → ℝ)
    (hf : AEStronglyMeasurable f (μ i)) :
    ∫ ω : Fin N → Euc l, f (ω i) ∂(Measure.pi μ) = ∫ x : Euc l, f x ∂(μ i) :=
  integral_comp_eval (μ := μ) hf

/-- Specialized formula for a product of two distinct coordinate functions. -/
lemma integral_coord_mul_coord {N : ℕ} (μ : Fin N → Measure (Euc l))
    [∀ i, IsProbabilityMeasure (μ i)] {i j : Fin N} (hij : i ≠ j)
    (f g : Euc l → ℝ)
    (hf : AEStronglyMeasurable f (μ i)) (hg : AEStronglyMeasurable g (μ j)) :
    ∫ ω : Fin N → Euc l, f (ω i) * g (ω j) ∂(Measure.pi μ) =
      (∫ x : Euc l, f x ∂(μ i)) * (∫ y : Euc l, g y ∂(μ j)) := by
  have hpair : (fun ω : Fin N → Euc l => ω i) ⟂ᵢ[Measure.pi μ]
      (fun ω : Fin N → Euc l => ω j) := (indepFun_pi_coord μ).indepFun hij
  have hX : AEStronglyMeasurable f ((Measure.pi μ).map (fun ω : Fin N → Euc l => ω i)) := by
    have hmap : Measure.map (fun ω : Fin N → Euc l => ω i) (Measure.pi μ) = μ i :=
      (measurePreserving_eval μ i).map_eq
    rw [hmap]; exact hf
  have hY : AEStronglyMeasurable g ((Measure.pi μ).map (fun ω : Fin N → Euc l => ω j)) := by
    have hmap : Measure.map (fun ω : Fin N → Euc l => ω j) (Measure.pi μ) = μ j :=
      (measurePreserving_eval μ j).map_eq
    rw [hmap]; exact hg
  have h := hpair.integral_fun_comp_mul_comp (f := f) (g := g)
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable hX hY
  rw [h, integral_comp_eval (μ := μ) hf, integral_comp_eval (μ := μ) hg]

/-- Integrability of a product of one-coordinate functions under a product
measure when each factor is integrable. -/
lemma integrable_coord_prod_finset {N : ℕ} (μ : Fin N → Measure (Euc l))
    [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset (Fin N)) (f : Fin N → Euc l → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) (μ i)) :
    Integrable (fun ω : Fin N → Euc l => ∏ i ∈ s, f i (ω i)) (Measure.pi μ) := by
  classical
  let F : Fin N → Euc l → ℝ := fun i x => if i ∈ s then f i x else 1
  have hFint : ∀ i : Fin N, Integrable (F i) (μ i) := by
    intro i
    by_cases hi : i ∈ s
    · simpa [F, hi] using hf i hi
    · simpa [F, hi] using integrable_const (1 : ℝ)
  have hprod : Integrable (fun ω : Fin N → Euc l => ∏ i : Fin N, F i (ω i)) (Measure.pi μ) := by
    have h := Integrable.fintype_prod (μ := μ) (f := F) hFint
    -- h is integrable of product over univ
    simpa using h
  have hfun : (fun ω : Fin N → Euc l => ∏ i ∈ s, f i (ω i)) =
      fun ω : Fin N → Euc l => ∏ i : Fin N, F i (ω i) := by
    funext ω
    symm
    rw [← Finset.prod_subset (Finset.subset_univ s)]
    · apply Finset.prod_congr rfl
      intro i hi
      simp [F, hi]
    · intro i _ hi
      simp [F, hi]
  rw [hfun]
  exact hprod

lemma innerSL_real_apply (x y : Euc l) :
    (innerSL ℝ : Euc l →L[ℝ] Euc l →L[ℝ] ℝ) x y = ⟪x, y⟫ := rfl


/-- Lower powers of the norm are integrable on a probability space if a higher
power is. -/
lemma integrable_norm_pow_le (k K : ℕ) (hk : k ≤ K) {m : Measure (Euc l)}
    [IsFiniteMeasure m] (hK : Integrable (fun x : Euc l => ‖x‖ ^ K) m) :
    Integrable (fun x : Euc l => ‖x‖ ^ k) m := by
  have hms : AEStronglyMeasurable (fun x : Euc l => ‖x‖ ^ k) m :=
    (continuous_norm.pow k).aestronglyMeasurable
  have hbd : Integrable (fun x : Euc l => 1 + ‖x‖ ^ K) m :=
    (integrable_const (1 : ℝ)).add hK
  refine Integrable.mono' hbd hms ?_
  filter_upwards with x
  have hnn := norm_nonneg x
  have h1 : ‖x‖ ^ k ≤ 1 + ‖x‖ ^ K := by
    by_cases hx : ‖x‖ ≤ 1
    · have hk1 : ‖x‖ ^ k ≤ 1 := pow_le_one₀ hnn hx
      nlinarith [pow_nonneg hnn K]
    · push_neg at hx
      have hkK : ‖x‖ ^ k ≤ ‖x‖ ^ K := pow_le_pow_right₀ hx.le hk
      nlinarith [pow_nonneg hnn K]
  rw [Real.norm_of_nonneg (pow_nonneg hnn k)]
  exact h1


/-- Lyapunov interpolation for nonnegative random variables on a probability
space: `(E g^p)^{1/p} ≤ (E g^q)^{1/q}` for `0 < p ≤ q`. -/
lemma lyapunov_integral {α : Type*} [MeasurableSpace α] {m : Measure α}
    [IsProbabilityMeasure m] {g : α → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_meas : AEStronglyMeasurable g m)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hgp : Integrable (fun x => g x ^ p) m)
    (hgq : Integrable (fun x => g x ^ q) m) :
    (∫ x, g x ^ p ∂m) ^ (1 / p) ≤ (∫ x, g x ^ q ∂m) ^ (1 / q) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  let r : ℝ := q / p
  have hr : 1 ≤ r := by
    dsimp [r]
    rw [le_div_iff₀ hp]
    linarith
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ r) :=
    convexOn_rpow hr
  have hcont : ContinuousOn (fun t : ℝ => t ^ r) (Set.Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const (le_trans zero_le_one hr)).continuousOn
  have hfs : ∀ᵐ x ∂m, (fun y : α => g y ^ p) x ∈ Set.Ici (0 : ℝ) := by
    filter_upwards with x
    exact Real.rpow_nonneg (hg_nonneg x) p
  -- composition is g^q
  have hcomp : (fun x : α => ((fun y => g y ^ p) x) ^ r) = fun x => g x ^ q := by
    funext x
    dsimp [r]
    rw [← Real.rpow_mul (hg_nonneg x) p (q / p)]
    have hpq' : p * (q / p) = q := by field_simp [hp.ne']
    rw [hpq']
  have hgi : Integrable (fun x => ((fun y : α => g y ^ p) x) ^ r) m := by
    rwa [hcomp]
  have hj := hconv.map_integral_le hcont isClosed_Ici hfs hgp hgi
  -- hj : (∫ g^p)^{q/p} ≤ ∫ g^q
  have hA0 : 0 ≤ ∫ x, g x ^ p ∂m := integral_nonneg (fun x => Real.rpow_nonneg (hg_nonneg x) p)
  have hB0 : 0 ≤ ∫ x, g x ^ q ∂m := integral_nonneg (fun x => Real.rpow_nonneg (hg_nonneg x) q)
  -- raise both sides to 1/q
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA0 r) hj (by positivity : (0 : ℝ) ≤ 1 / q)
  have hlhs : ((∫ x, g x ^ p ∂m) ^ r) ^ (1 / q) =
      (∫ x, g x ^ p ∂m) ^ (1 / p) := by
    rw [← Real.rpow_mul hA0]
    congr 1
    dsimp [r]
    field_simp [hp.ne', hq.ne']
  rw [hcomp] at hpow
  rwa [hlhs] at hpow

/-! ## Integrability and moment bounds for finite sums -/

section SumMoments

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (X : ι → Ω → Euc l)

lemma integrable_norm2_sum [Fintype ι] [DecidableEq ι]
    (hmeas : ∀ i, Measurable (X i))
    (hint2 : ∀ i, Integrable (fun ω => ‖X i ω‖^ 2) P)
    (s : Finset ι) :
    Integrable (fun ω => ‖∑ i ∈ s, X i ω‖^ 2) P := by
  have hsumInt : Integrable (fun ω => ∑ i ∈ s, ‖X i ω‖^ 2) P :=
    integrable_finsetSum s (fun i _ => hint2 i)
  have hsumMeas : AEStronglyMeasurable (fun ω => ‖∑ i ∈ s, X i ω‖^ 2) P := by
    have hm : Measurable (fun ω => ∑ i ∈ s, X i ω) :=
      Finset.measurable_sum s (fun i _ => hmeas i)
    exact (hm.norm.pow_const 2).aestronglyMeasurable
  refine Integrable.mono' (hsumInt.const_mul (s.card : ℝ)) hsumMeas ?_
  filter_upwards with ω
  have htri : ‖∑ i ∈ s, X i ω‖ ≤ ∑ i ∈ s, ‖X i ω‖ :=
    norm_sum_le _ _
  have hnn : ∀ i ∈ s, 0 ≤ ‖X i ω‖ := fun i _ => norm_nonneg _
  have hcheb := pow_sum_le_card_mul_sum_pow (s := s) (f := fun i => ‖X i ω‖) hnn 1
  have hsq : ‖∑ i ∈ s, X i ω‖ ^ 2 ≤ (∑ i ∈ s, ‖X i ω‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcheb' : (∑ i ∈ s, ‖X i ω‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖X i ω‖ ^ 2 := by
    simpa [pow_one] using hcheb
  -- rewrite the norm of the real squared norm
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hsq.trans hcheb'

lemma integrable_norm4_sum [Fintype ι] [DecidableEq ι]
    (hmeas : ∀ i, Measurable (X i))
    (hint4 : ∀ i, Integrable (fun ω => ‖X i ω‖^ 4) P)
    (s : Finset ι) :
    Integrable (fun ω => ‖∑ i ∈ s, X i ω‖^ 4) P := by
  have hsumInt : Integrable (fun ω => ∑ i ∈ s, ‖X i ω‖^ 4) P :=
    integrable_finsetSum s (fun i _ => hint4 i)
  have hsumMeas : AEStronglyMeasurable (fun ω => ‖∑ i ∈ s, X i ω‖^ 4) P := by
    have hm : Measurable (fun ω => ∑ i ∈ s, X i ω) :=
      Finset.measurable_sum s (fun i _ => hmeas i)
    exact (hm.norm.pow_const 4).aestronglyMeasurable
  refine Integrable.mono' (hsumInt.const_mul ((s.card : ℝ) ^ 3)) hsumMeas ?_
  filter_upwards with ω
  have htri : ‖∑ i ∈ s, X i ω‖ ≤ ∑ i ∈ s, ‖X i ω‖ :=
    norm_sum_le _ _
  have hnn : ∀ i ∈ s, 0 ≤ ‖X i ω‖ := fun i _ => norm_nonneg _
  have hcheb := pow_sum_le_card_mul_sum_pow (s := s) (f := fun i => ‖X i ω‖) hnn 3
  have hpow : ‖∑ i ∈ s, X i ω‖ ^ 4 ≤ (∑ i ∈ s, ‖X i ω‖) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 4
  rw [Real.norm_of_nonneg (by positivity)]
  exact hpow.trans hcheb

/-- Scalar Young inequality used for degree-four domination. -/
lemma young_three_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 3 * b ≤ (3 / 4) * a ^ 4 + (1 / 4) * b ^ 4 := by
  have hnonneg : 0 ≤ (a - b) ^ 2 * (3 * a ^ 2 + 2 * a * b + b ^ 2) := by positivity
  nlinarith [hnonneg]

lemma young_one_three {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ^ 3 ≤ (1 / 4) * a ^ 4 + (3 / 4) * b ^ 4 := by
  have hnonneg : 0 ≤ (a - b) ^ 2 * (a ^ 2 + 2 * a * b + 3 * b ^ 2) := by positivity
  nlinarith [hnonneg]

lemma integrable_inner_of_norm2 {A B : Ω → Euc l}
    (hA : Integrable (fun ω => ‖A ω‖^ 2) P) (hB : Integrable (fun ω => ‖B ω‖^ 2) P)
    (hA' : AEStronglyMeasurable A P) (hB' : AEStronglyMeasurable B P) :
    Integrable (fun ω => ⟪A ω, B ω⟫) P := by
  have hmeas : AEStronglyMeasurable (fun ω => ⟪A ω, B ω⟫) P :=
    AEStronglyMeasurable.inner hA' hB'
  have hsum : Integrable (fun ω => (‖A ω‖^ 2 + ‖B ω‖^ 2) / 2) P :=
    (hA.add hB).div_const 2
  refine Integrable.mono' hsum hmeas ?_
  filter_upwards with ω
  calc ‖⟪A ω, B ω⟫‖ = |⟪A ω, B ω⟫| := Real.norm_eq_abs _
    _ ≤ ‖A ω‖ * ‖B ω‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖A ω‖^ 2 + ‖B ω‖^ 2) / 2 := by
        nlinarith [sq_nonneg (‖A ω‖ - ‖B ω‖), norm_nonneg (A ω), norm_nonneg (B ω)]

lemma integrable_of_norm2 {A : Ω → Euc l}
    (hA2 : Integrable (fun ω => ‖A ω‖^ 2) P) (hAm : AEStronglyMeasurable A P) :
    Integrable A P := by
  have hbound : Integrable (fun ω => 1 + ‖A ω‖^ 2) P :=
    (integrable_const (1 : ℝ)).add hA2
  refine Integrable.mono' hbound hAm ?_
  filter_upwards with ω
  have h1 : ‖A ω‖ ≤ 1 + ‖A ω‖^ 2 := by
    nlinarith [norm_nonneg (A ω), sq_nonneg (‖A ω‖ - 1)]
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h1

lemma integrable_of_norm4 {A : Ω → Euc l}
    (hA4 : Integrable (fun ω => ‖A ω‖^ 4) P) (hAm : AEStronglyMeasurable A P) :
    Integrable A P := by
  have hA2 : Integrable (fun ω => ‖A ω‖^ 2) P := by
    have hbound : Integrable (fun ω => 1 + ‖A ω‖^ 4) P :=
      (integrable_const (1 : ℝ)).add hA4
    refine Integrable.mono' hbound ?_ ?_
    · have hnorm := hAm.norm.pow 2
      exact hnorm
    · filter_upwards with ω
      have h1 : ‖A ω‖^ 2 ≤ 1 + ‖A ω‖^ 4 := by
        nlinarith [norm_nonneg (A ω), sq_nonneg (‖A ω‖^ 2 - 1)]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h1
  exact integrable_of_norm2 hA2 hAm

lemma integrable_norm2_mul_self {A : Ω → Euc l}
    (hA4 : Integrable (fun ω => ‖A ω‖ ^ 4) P) (hAm : AEStronglyMeasurable A P) :
    Integrable (fun ω => ‖A ω‖ ^ 2 • A ω) P := by
  have hbound : Integrable (fun ω => 1 + ‖A ω‖ ^ 4) P :=
    (integrable_const (1 : ℝ)).add hA4
  have hmeas : AEStronglyMeasurable (fun ω => ‖A ω‖ ^ 2 • A ω) P :=
    ((continuous_norm.pow 2).comp_aestronglyMeasurable hAm).smul hAm
  refine Integrable.mono' hbound hmeas ?_
  filter_upwards with ω
  have hnn := norm_nonneg (A ω)
  have hnorm : ‖‖A ω‖ ^ 2 • A ω‖ = ‖A ω‖ ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), ← pow_succ,
      show 2 + 1 = 3 by norm_num]
  rw [hnorm]
  have h3 : ‖A ω‖ ^ 3 ≤ 1 + ‖A ω‖ ^ 4 := by
    by_cases hle : ‖A ω‖ ≤ 1
    · have h3le : ‖A ω‖ ^ 3 ≤ 1 := pow_le_one₀ hnn hle
      nlinarith [pow_nonneg hnn 4]
    · push_neg at hle
      have h34 : ‖A ω‖ ^ 3 ≤ ‖A ω‖ ^ 4 := pow_le_pow_right₀ hle.le (by norm_num)
      nlinarith [pow_nonneg hnn 4]
  exact h3

lemma integrable_inner_sq {A B : Ω → Euc l}
    (hA4 : Integrable (fun ω => ‖A ω‖^ 4) P) (hB4 : Integrable (fun ω => ‖B ω‖^ 4) P)
    (hAm : AEStronglyMeasurable A P) (hBm : AEStronglyMeasurable B P) :
    Integrable (fun ω => ⟪A ω, B ω⟫ ^ 2) P := by
  have hbound : Integrable (fun ω => (‖A ω‖^ 4 + ‖B ω‖^ 4) / 2) P :=
    (hA4.add hB4).div_const 2
  have hmeas : AEStronglyMeasurable (fun ω => ⟪A ω, B ω⟫ ^ 2) P :=
    (continuous_pow 2).comp_aestronglyMeasurable (AEStronglyMeasurable.inner hAm hBm)
  refine Integrable.mono' hbound hmeas ?_
  filter_upwards with ω
  have hsq : ⟪A ω, B ω⟫ ^ 2 ≤ (‖A ω‖ * ‖B ω‖) ^ 2 := by
    have h := abs_real_inner_le_norm (A ω) (B ω)
    have hnn : 0 ≤ |⟪A ω, B ω⟫| := abs_nonneg _
    have h2 := pow_le_pow_left₀ hnn h 2
    rw [sq_abs] at h2
    simpa [mul_pow] using h2
  have hmid : (‖A ω‖ * ‖B ω‖) ^ 2 = ‖A ω‖ ^ 2 * ‖B ω‖ ^ 2 := by ring
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rw [hmid] at hsq
  have hyoung : ‖A ω‖ ^ 2 * ‖B ω‖ ^ 2 ≤
      (‖A ω‖ ^ 4 + ‖B ω‖ ^ 4) / 2 := by
    nlinarith [sq_nonneg (‖A ω‖ ^ 2 - ‖B ω‖ ^ 2)]
  exact hsq.trans hyoung

lemma integrable_inner_mul_norm2 {A B : Ω → Euc l}
    (hA4 : Integrable (fun ω => ‖A ω‖^ 4) P) (hB4 : Integrable (fun ω => ‖B ω‖^ 4) P)
    (hAm : AEStronglyMeasurable A P) (hBm : AEStronglyMeasurable B P) :
    Integrable (fun ω => ⟪A ω, B ω⟫ * ‖B ω‖^ 2) P := by
  have hbound : Integrable (fun ω => (‖A ω‖^ 4 + 3 * ‖B ω‖^ 4) / 4) P :=
    (hA4.add (hB4.const_mul 3)).div_const 4
  have hmeas : AEStronglyMeasurable (fun ω => ⟪A ω, B ω⟫ * ‖B ω‖^ 2) P :=
    (AEStronglyMeasurable.inner hAm hBm).mul ((continuous_norm.pow 2).comp_aestronglyMeasurable hBm)
  refine Integrable.mono' hbound hmeas ?_
  filter_upwards with ω
  have h1 : |⟪A ω, B ω⟫ * ‖B ω‖^ 2| ≤ ‖A ω‖ * ‖B ω‖^ 3 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg (B ω)) 2)]
    calc |⟪A ω, B ω⟫| * ‖B ω‖^ 2 ≤ (‖A ω‖ * ‖B ω‖) * ‖B ω‖^ 2 :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)
      _ = ‖A ω‖ * ‖B ω‖ ^ 3 := by ring
  rw [Real.norm_eq_abs]
  refine h1.trans ?_
  have hy := young_one_three (norm_nonneg (A ω)) (norm_nonneg (B ω))
  linarith

/-- Second-moment identity for a finite sum of independent centred vectors. -/
lemma second_moment_sum [Fintype ι] [DecidableEq ι]
    (hX : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i))
    (hcenter : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hint2 : ∀ i, Integrable (fun ω => ‖X i ω‖^ 2) P)
    (s : Finset ι) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖^ 2 ∂P = ∑ i ∈ s, ∫ ω, ‖X i ω‖^ 2 ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      let A : Ω → Euc l := fun ω => ∑ i ∈ s, X i ω
      let Y : Ω → Euc l := fun ω => X a ω
      have hAmeas : Measurable A := Finset.measurable_sum s (fun i _ => hmeas i)
      have hA2 : Integrable (fun ω => ‖A ω‖^ 2) P :=
        integrable_norm2_sum X hmeas hint2 s
      have hY2 : Integrable (fun ω => ‖Y ω‖^ 2) P := hint2 a
      have hAint : Integrable A P := integrable_of_norm2 hA2 hAmeas.aestronglyMeasurable
      have hYint : Integrable Y P := integrable_of_norm2 hY2 (hmeas a).aestronglyMeasurable
      have hIndep : A ⟂ᵢ[P] Y := by
        have h := hX.indepFun_finsetSum_of_notMem hmeas ha
        have hAeq : (∑ j ∈ s, X j) = A := by
          funext ω
          simp [A, Finset.sum_apply]
        rw [hAeq] at h
        simpa [Y] using h
      have hinnerInt : Integrable (fun ω => ⟪A ω, Y ω⟫) P :=
        integrable_inner_of_norm2 hA2 hY2 hAmeas.aestronglyMeasurable
          (hmeas a).aestronglyMeasurable
      have hzeroA : (∫ ω, A ω ∂P) = 0 := by
        change (∫ ω, ∑ i ∈ s, X i ω ∂P) = 0
        rw [integral_finsetSum s (fun i _ => integrable_of_norm2 (hint2 i)
          (hmeas i).aestronglyMeasurable)]
        simp [hcenter]
      have hinnerZero : (∫ ω, ⟪A ω, Y ω⟫ ∂P) = 0 := by
        have hbil := hIndep.integral_bilin hAint hYint
          ((innerSL ℝ : Euc l →L[ℝ] Euc l →L[ℝ] ℝ))
        have hcomm : (∫ ω, ⟪A ω, Y ω⟫ ∂P) = ⟪∫ ω, A ω ∂P, ∫ ω, Y ω ∂P⟫ := by
          calc (∫ ω, ⟪A ω, Y ω⟫ ∂P)
              = ∫ ω, ((innerSL ℝ : Euc l →L[ℝ] Euc l →L[ℝ] ℝ) (A ω)) (Y ω) ∂P := by
                  apply integral_congr_ae
                  filter_upwards with ω
                  exact (innerSL_real_apply (A ω) (Y ω)).symm
            _ = ((innerSL ℝ : Euc l →L[ℝ] Euc l →L[ℝ] ℝ)
                  (∫ ω, A ω ∂P)) (∫ ω, Y ω ∂P) := hbil
            _ = ⟪∫ ω, A ω ∂P, ∫ ω, Y ω ∂P⟫ := innerSL_real_apply _ _
        rw [hcomm, hzeroA]
        simp
      have hfun : (fun ω => ‖∑ i ∈ insert a s, X i ω‖^ 2) =
          fun ω => ‖A ω‖^ 2 + 2 * ⟪A ω, Y ω⟫ + ‖Y ω‖^ 2 := by
        funext ω
        rw [Finset.sum_insert ha, add_comm]
        exact norm_add_sq_real (A ω) (Y ω)
      rw [hfun]
      have hInt1 : Integrable (fun ω => ‖A ω‖^ 2 + 2 * ⟪A ω, Y ω⟫) P :=
        hA2.add (hinnerInt.const_mul 2)
      rw [integral_add hInt1 hY2, integral_add hA2 (hinnerInt.const_mul 2),
        integral_const_mul]
      rw [hinnerZero, mul_zero, add_zero]
      rw [ih]
      simp only [Finset.sum_insert ha, Y]
      ring

lemma norm_add_fourth (A Y : Euc l) :
    ‖A + Y‖ ^ 4 =
      ‖A‖ ^ 4 + 4 * (‖A‖ ^ 2 * ⟪A, Y⟫) + 2 * (‖A‖ ^ 2 * ‖Y‖ ^ 2) +
        4 * ⟪A, Y⟫ ^ 2 + 4 * (⟪A, Y⟫ * ‖Y‖ ^ 2) + ‖Y‖ ^ 4 := by
  have h := norm_add_sq_real A Y
  have h4 : ‖A + Y‖ ^ 4 = (‖A + Y‖ ^ 2) ^ 2 := by ring
  rw [h4, h]
  ring

lemma inner_sq_le_norm_sq_mul (A Y : Euc l) :
    ⟪A, Y⟫ ^ 2 ≤ ‖A‖ ^ 2 * ‖Y‖ ^ 2 := by
  have h := abs_real_inner_le_norm A Y
  have hnn : 0 ≤ |⟪A, Y⟫| := abs_nonneg _
  have h2 := pow_le_pow_left₀ hnn h 2
  rw [sq_abs] at h2
  simpa [mul_pow] using h2

/-- Fourth-moment bound for a finite sum of independent centred vectors in a
real Hilbert space. -/
lemma fourth_moment_sum [Fintype ι] [DecidableEq ι]
    (hX : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i))
    (hcenter : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hint2 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 2) P)
    (hint4 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 4) P)
    (s : Finset ι) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 4 ∂P ≤
      ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 4 ∂P +
        3 * (∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      let A : Ω → Euc l := fun ω => ∑ i ∈ s, X i ω
      let Y : Ω → Euc l := fun ω => X a ω
      have hAmeas : Measurable A := Finset.measurable_sum s (fun i _ => hmeas i)
      have hYmeas : Measurable Y := hmeas a
      have hAmeasAe : AEStronglyMeasurable A P := hAmeas.aestronglyMeasurable
      have hYmeasAe : AEStronglyMeasurable Y P := hYmeas.aestronglyMeasurable
      have hA2 : Integrable (fun ω => ‖A ω‖ ^ 2) P :=
        integrable_norm2_sum X hmeas hint2 s
      have hA4 : Integrable (fun ω => ‖A ω‖ ^ 4) P :=
        integrable_norm4_sum X hmeas hint4 s
      have hY2 : Integrable (fun ω => ‖Y ω‖ ^ 2) P := hint2 a
      have hY4 : Integrable (fun ω => ‖Y ω‖ ^ 4) P := hint4 a
      have hA2eq : (∫ ω, ‖A ω‖ ^ 2 ∂P) = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P :=
        second_moment_sum X hX hmeas hcenter hint2 s
      have hIndep : A ⟂ᵢ[P] Y := by
        have h := hX.indepFun_finsetSum_of_notMem hmeas ha
        have hAeq : (∑ j ∈ s, X j) = A := by
          funext ω
          simp [A, Finset.sum_apply]
        rw [hAeq] at h
        simpa [Y] using h
      have hAint : Integrable A P := integrable_of_norm4 hA4 hAmeasAe
      have hYint : Integrable Y P := integrable_of_norm4 hY4 hYmeasAe
      have hzeroA : (∫ ω, A ω ∂P) = 0 := by
        change (∫ ω, ∑ i ∈ s, X i ω ∂P) = 0
        rw [integral_finsetSum s (fun i _ => integrable_of_norm2 (hint2 i)
          (hmeas i).aestronglyMeasurable)]
        simp [hcenter]
      have hzeroY : (∫ ω, Y ω ∂P) = 0 := by
        simp [Y, hcenter]
      -- term 1: ∫ ‖A‖² * ⟪A,Y⟫ = 0 via independence and E[A] = 0
      let φ : Euc l → Euc l := fun x => ‖x‖ ^ 2 • x
      have hφ_meas : Measurable φ := by
        unfold φ
        fun_prop
      have hφA_int : Integrable (φ ∘ A) P := by
        simpa [φ, Function.comp_def] using
          integrable_norm2_mul_self hA4 hAmeasAe
      have hIndepφ : (φ ∘ A) ⟂ᵢ[P] Y := hIndep.comp hφ_meas measurable_id
      have hφ_cont : Continuous φ := by
        unfold φ
        fun_prop
      have hinner1_int : Integrable (fun ω => ⟪φ (A ω), Y ω⟫) P := by
        have hms : AEStronglyMeasurable (fun ω => ⟪φ (A ω), Y ω⟫) P :=
          AEStronglyMeasurable.inner (hφ_cont.comp_aestronglyMeasurable hAmeasAe) hYmeasAe
        have hbd : Integrable
            (fun ω => (3 / 4) * ‖A ω‖ ^ 4 + (1 / 4) * ‖Y ω‖ ^ 4) P :=
          (hA4.const_mul (3 / 4)).add (hY4.const_mul (1 / 4))
        refine Integrable.mono' hbd hms ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        have hinner_eq : ⟪φ (A ω), Y ω⟫ = ‖A ω‖ ^ 2 * ⟪A ω, Y ω⟫ := by
          simp [φ, real_inner_smul_left]
        rw [hinner_eq, abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc ‖A ω‖ ^ 2 * |⟪A ω, Y ω⟫|
            ≤ ‖A ω‖ ^ 2 * (‖A ω‖ * ‖Y ω‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg _)
          _ = ‖A ω‖ ^ 3 * ‖Y ω‖ := by ring
          _ ≤ (3 / 4) * ‖A ω‖ ^ 4 + (1 / 4) * ‖Y ω‖ ^ 4 :=
              young_three_one (norm_nonneg _) (norm_nonneg _)
      have hterm1 : (∫ ω, ‖A ω‖ ^ 2 * ⟪A ω, Y ω⟫ ∂P) = 0 := by
        have hbil := hIndepφ.integral_bilin hφA_int hYint
          ((innerSL ℝ : Euc l →L[ℝ] Euc l →L[ℝ] ℝ))
        have hcomm : (∫ ω, ⟪φ (A ω), Y ω⟫ ∂P) =
            ⟪∫ ω, φ (A ω) ∂P, ∫ ω, Y ω ∂P⟫ := by
          calc (∫ ω, ⟪φ (A ω), Y ω⟫ ∂P)
              = ∫ ω, ((innerSL ℝ : Euc l →L[ℝ] Euc l →L[ℝ] ℝ)
                    (φ (A ω))) (Y ω) ∂P := by
                  apply integral_congr_ae
                  filter_upwards with ω
                  exact (innerSL_real_apply (φ (A ω)) (Y ω)).symm
            _ = ((innerSL ℝ : Euc l →L[ℝ] Euc l →L[ℝ] ℝ)
                  (∫ ω, φ (A ω) ∂P)) (∫ ω, Y ω ∂P) := hbil
            _ = ⟪∫ ω, φ (A ω) ∂P, ∫ ω, Y ω ∂P⟫ := innerSL_real_apply _ _
        have hzero : (∫ ω, ⟪φ (A ω), Y ω⟫ ∂P) = 0 := by
          rw [hcomm, hzeroY]
          simp
        have heq : (fun ω => ‖A ω‖ ^ 2 * ⟪A ω, Y ω⟫) =
            fun ω => ⟪φ (A ω), Y ω⟫ := by
          funext ω
          simp [φ, real_inner_smul_left]
        rw [heq, hzero]
      -- term 3: ∫ ‖A‖² * ‖Y‖² = (∫‖A‖²)(∫‖Y‖²)
      have hterm3 : (∫ ω, ‖A ω‖ ^ 2 * ‖Y ω‖ ^ 2 ∂P) =
          (∫ ω, ‖A ω‖ ^ 2 ∂P) * (∫ ω, ‖Y ω‖ ^ 2 ∂P) := by
        have hIndepNorms : (fun ω => ‖A ω‖ ^ 2) ⟂ᵢ[P] (fun ω => ‖Y ω‖ ^ 2) := by
          have h := hIndep.comp (by fun_prop : Measurable (fun x : Euc l => ‖x‖ ^ 2))
            (by fun_prop : Measurable (fun y : Euc l => ‖y‖ ^ 2))
          simpa [Function.comp_def] using h
        have hAms : AEStronglyMeasurable (fun ω => ‖A ω‖ ^ 2) P :=
          (continuous_norm.pow 2).comp_aestronglyMeasurable hAmeasAe
        have hYms : AEStronglyMeasurable (fun ω => ‖Y ω‖ ^ 2) P :=
          (continuous_norm.pow 2).comp_aestronglyMeasurable hYmeasAe
        exact hIndepNorms.integral_fun_mul_eq_mul_integral hAms hYms
      -- term 4: ∫ ⟪A,Y⟫² ≤ (∫‖A‖²)(∫‖Y‖²)
      have hterm4 : (∫ ω, ⟪A ω, Y ω⟫ ^ 2 ∂P) ≤
          (∫ ω, ‖A ω‖ ^ 2 ∂P) * (∫ ω, ‖Y ω‖ ^ 2 ∂P) := by
        have hprodInt : Integrable (fun ω => ‖A ω‖ ^ 2 * ‖Y ω‖ ^ 2) P := by
          have hbound : Integrable (fun ω => (‖A ω‖ ^ 4 + ‖Y ω‖ ^ 4) / 2) P :=
            (hA4.add hY4).div_const 2
          have hms : AEStronglyMeasurable (fun ω => ‖A ω‖ ^ 2 * ‖Y ω‖ ^ 2) P :=
            ((continuous_norm.pow 2).comp_aestronglyMeasurable hAmeasAe).mul
              ((continuous_norm.pow 2).comp_aestronglyMeasurable hYmeasAe)
          refine Integrable.mono' hbound hms ?_
          filter_upwards with ω
          have hnn : 0 ≤ ‖A ω‖ ^ 2 * ‖Y ω‖ ^ 2 :=
            mul_nonneg (sq_nonneg _) (sq_nonneg _)
          rw [Real.norm_of_nonneg hnn]
          nlinarith [sq_nonneg (‖A ω‖ ^ 2 - ‖Y ω‖ ^ 2)]
        have hsqInt : Integrable (fun ω => ⟪A ω, Y ω⟫ ^ 2) P :=
          integrable_inner_sq hA4 hY4 hAmeasAe hYmeasAe
        have hmono : (∫ ω, ⟪A ω, Y ω⟫ ^ 2 ∂P) ≤
            ∫ ω, ‖A ω‖ ^ 2 * ‖Y ω‖ ^ 2 ∂P := by
          apply integral_mono hsqInt hprodInt
          intro ω
          exact inner_sq_le_norm_sq_mul (A ω) (Y ω)
        rw [hterm3] at hmono
        exact hmono
      -- term 5: ∫ ⟪A,Y⟫ * ‖Y‖² = 0 via independence and E[A] = 0
      let ψ : Euc l → Euc l := fun y => ‖y‖ ^ 2 • y
      have hψ_meas : Measurable ψ := by
        unfold ψ
        fun_prop
      have hψY_int : Integrable (ψ ∘ Y) P := by
        simpa [ψ, Function.comp_def] using integrable_norm2_mul_self hY4 hYmeasAe
      have hIndepψ : A ⟂ᵢ[P] (ψ ∘ Y) := hIndep.comp measurable_id hψ_meas
      have hterm5 : (∫ ω, ⟪A ω, Y ω⟫ * ‖Y ω‖ ^ 2 ∂P) = 0 := by
        have hbil := hIndepψ.integral_bilin hAint hψY_int
          ((innerSL ℝ : Euc l →L[ℝ] Euc l →L[ℝ] ℝ))
        have hcomm : (∫ ω, ⟪A ω, ψ (Y ω)⟫ ∂P) =
            ⟪∫ ω, A ω ∂P, ∫ ω, ψ (Y ω) ∂P⟫ := by
          calc (∫ ω, ⟪A ω, ψ (Y ω)⟫ ∂P)
              = ∫ ω, ((innerSL ℝ : Euc l →L[ℝ] Euc l →L[ℝ] ℝ)
                    (A ω)) (ψ (Y ω)) ∂P := by
                  apply integral_congr_ae
                  filter_upwards with ω
                  exact (innerSL_real_apply (A ω) (ψ (Y ω))).symm
            _ = ((innerSL ℝ : Euc l →L[ℝ] Euc l →L[ℝ] ℝ)
                  (∫ ω, A ω ∂P)) (∫ ω, ψ (Y ω) ∂P) := hbil
            _ = ⟪∫ ω, A ω ∂P, ∫ ω, ψ (Y ω) ∂P⟫ := innerSL_real_apply _ _
        have hzero : (∫ ω, ⟪A ω, ψ (Y ω)⟫ ∂P) = 0 := by
          rw [hcomm, hzeroA]
          simp
        have heq : (fun ω => ⟪A ω, Y ω⟫ * ‖Y ω‖ ^ 2) =
            fun ω => ⟪A ω, ψ (Y ω)⟫ := by
          funext ω
          simp [ψ, real_inner_smul_right, mul_comm]
        rw [heq, hzero]
      -- assemble the pointwise identity and integrate
      have hfun : (fun ω => ‖∑ i ∈ insert a s, X i ω‖ ^ 4) =
          fun ω => ‖A ω‖ ^ 4 + 4 * (‖A ω‖ ^ 2 * ⟪A ω, Y ω⟫) +
            2 * (‖A ω‖ ^ 2 * ‖Y ω‖ ^ 2) + 4 * ⟪A ω, Y ω⟫ ^ 2 +
            4 * (⟪A ω, Y ω⟫ * ‖Y ω‖ ^ 2) + ‖Y ω‖ ^ 4 := by
        funext ω
        rw [Finset.sum_insert ha, add_comm]
        exact norm_add_fourth (A ω) (Y ω)
      rw [hfun]
      -- integrability of all pieces
      have hterm1_int : Integrable (fun ω => ‖A ω‖ ^ 2 * ⟪A ω, Y ω⟫) P := by
        have h := hinner1_int
        have heq : (fun ω => ⟪φ (A ω), Y ω⟫) =
            fun ω => ‖A ω‖ ^ 2 * ⟪A ω, Y ω⟫ := by
          funext ω
          simp [φ, real_inner_smul_left]
        rwa [heq] at h
      have h2int : Integrable (fun ω => 4 * (‖A ω‖ ^ 2 * ⟪A ω, Y ω⟫)) P :=
        hterm1_int.const_mul 4
      have hprodInt : Integrable (fun ω => ‖A ω‖ ^ 2 * ‖Y ω‖ ^ 2) P := by
        have hbound : Integrable (fun ω => (‖A ω‖ ^ 4 + ‖Y ω‖ ^ 4) / 2) P :=
          (hA4.add hY4).div_const 2
        have hms : AEStronglyMeasurable (fun ω => ‖A ω‖ ^ 2 * ‖Y ω‖ ^ 2) P :=
          ((continuous_norm.pow 2).comp_aestronglyMeasurable hAmeasAe).mul
            ((continuous_norm.pow 2).comp_aestronglyMeasurable hYmeasAe)
        refine Integrable.mono' hbound hms ?_
        filter_upwards with ω
        have hnn : 0 ≤ ‖A ω‖ ^ 2 * ‖Y ω‖ ^ 2 :=
          mul_nonneg (sq_nonneg _) (sq_nonneg _)
        rw [Real.norm_of_nonneg hnn]
        nlinarith [sq_nonneg (‖A ω‖ ^ 2 - ‖Y ω‖ ^ 2)]
      have h3int : Integrable (fun ω => 2 * (‖A ω‖ ^ 2 * ‖Y ω‖ ^ 2)) P :=
        hprodInt.const_mul 2
      have hinnerSqInt : Integrable (fun ω => ⟪A ω, Y ω⟫ ^ 2) P :=
        integrable_inner_sq hA4 hY4 hAmeasAe hYmeasAe
      have h4int : Integrable (fun ω => 4 * ⟪A ω, Y ω⟫ ^ 2) P :=
        hinnerSqInt.const_mul 4
      have hinnerMulInt : Integrable (fun ω => ⟪A ω, Y ω⟫ * ‖Y ω‖ ^ 2) P :=
        integrable_inner_mul_norm2 hA4 hY4 hAmeasAe hYmeasAe
      have h5int : Integrable (fun ω => 4 * (⟪A ω, Y ω⟫ * ‖Y ω‖ ^ 2)) P :=
        hinnerMulInt.const_mul 4
      have hInt12 : Integrable
          (fun ω => ‖A ω‖ ^ 4 + 4 * (‖A ω‖ ^ 2 * ⟪A ω, Y ω⟫)) P :=
        hA4.add h2int
      have hInt123 : Integrable
          (fun ω => (‖A ω‖ ^ 4 + 4 * (‖A ω‖ ^ 2 * ⟪A ω, Y ω⟫)) +
            2 * (‖A ω‖ ^ 2 * ‖Y ω‖ ^ 2)) P :=
        hInt12.add h3int
      have hInt1234 : Integrable
          (fun ω => ((‖A ω‖ ^ 4 + 4 * (‖A ω‖ ^ 2 * ⟪A ω, Y ω⟫)) +
            2 * (‖A ω‖ ^ 2 * ‖Y ω‖ ^ 2)) + 4 * ⟪A ω, Y ω⟫ ^ 2) P :=
        hInt123.add h4int
      have hInt12345 : Integrable
          (fun ω => (((‖A ω‖ ^ 4 + 4 * (‖A ω‖ ^ 2 * ⟪A ω, Y ω⟫)) +
            2 * (‖A ω‖ ^ 2 * ‖Y ω‖ ^ 2)) + 4 * ⟪A ω, Y ω⟫ ^ 2) +
            4 * (⟪A ω, Y ω⟫ * ‖Y ω‖ ^ 2)) P :=
        hInt1234.add h5int
      -- rewrite the integral of the sum
      rw [integral_add hInt12345 hY4, integral_add hInt1234 h5int,
        integral_add hInt123 h4int, integral_add hInt12 h3int, integral_add hA4 h2int]
      have hIntF2 : (∫ ω, 4 * (‖A ω‖ ^ 2 * ⟪A ω, Y ω⟫) ∂P) = 0 := by
        rw [integral_const_mul, hterm1, mul_zero]
      have hIntF3 : (∫ ω, 2 * (‖A ω‖ ^ 2 * ‖Y ω‖ ^ 2) ∂P) =
          2 * ((∫ ω, ‖A ω‖ ^ 2 ∂P) * (∫ ω, ‖Y ω‖ ^ 2 ∂P)) := by
        rw [integral_const_mul, hterm3]
      have hIntF5 : (∫ ω, 4 * (⟪A ω, Y ω⟫ * ‖Y ω‖ ^ 2) ∂P) = 0 := by
        rw [integral_const_mul, hterm5, mul_zero]
      have hIntF4le : (∫ ω, 4 * ⟪A ω, Y ω⟫ ^ 2 ∂P) ≤
          4 * ((∫ ω, ‖A ω‖ ^ 2 ∂P) * (∫ ω, ‖Y ω‖ ^ 2 ∂P)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hterm4 (by norm_num)
      rw [hIntF2, hIntF3, hIntF5]
      -- finish the algebra
      have hA4le : (∫ ω, ‖A ω‖ ^ 4 ∂P) ≤
          (∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 4 ∂P) +
            3 * (∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P) ^ 2 := by
        simpa [A] using ih
      have hM2A : (∫ ω, ‖A ω‖ ^ 2 ∂P) =
          ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P := hA2eq
      have hSnn : 0 ≤ ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P :=
        Finset.sum_nonneg (fun i _ => integral_nonneg (fun ω => sq_nonneg _))
      have hM2Ynn : 0 ≤ ∫ ω, ‖X a ω‖ ^ 2 ∂P :=
        integral_nonneg (fun ω => sq_nonneg _)
      have hF4le := hIntF4le
      rw [hM2A] at hF4le
      rw [hM2A]
      dsimp only [Y] at hF4le hM2Ynn ⊢
      simp only [Finset.sum_insert ha] at *
      nlinarith [hA4le, hF4le, hSnn, hM2Ynn]

end SumMoments

/-! ## One-coordinate replacement estimate -/


lemma moment_norm_le_fourth (m : Measure (Euc l)) [IsProbabilityMeasure m]
    (h4 : Integrable (fun x : Euc l => ‖x‖ ^ 4) m) :
    (∫ x : Euc l, ‖x‖ ∂m) ≤ (∫ x : Euc l, ‖x‖ ^ 4 ∂m) ^ (1 / 4 : ℝ) := by
  have hg : ∀ x : Euc l, 0 ≤ ‖x‖ := fun x => norm_nonneg x
  have hgmeas : AEStronglyMeasurable (fun x : Euc l => ‖x‖) m :=
    continuous_norm.aestronglyMeasurable
  have h1 : Integrable (fun x : Euc l => ‖x‖ ^ (1 : ℝ)) m := by
    simpa using (integrable_norm_pow_le 1 4 (by norm_num) h4)
  have h4' : Integrable (fun x : Euc l => ‖x‖ ^ (4 : ℝ)) m := by
    simpa using h4
  have h := lyapunov_integral (m := m) (g := fun x : Euc l => ‖x‖) hg hgmeas
    (p := 1) (q := 4) (by norm_num) (by norm_num) h1 h4'
  simpa using h

lemma moment_norm_sq_le_sqrt_fourth (m : Measure (Euc l)) [IsProbabilityMeasure m]
    (h4 : Integrable (fun x : Euc l => ‖x‖ ^ 4) m) :
    (∫ x : Euc l, ‖x‖ ^ 2 ∂m) ≤ Real.sqrt (∫ x : Euc l, ‖x‖ ^ 4 ∂m) := by
  have hg : ∀ x : Euc l, 0 ≤ ‖x‖ := fun x => norm_nonneg x
  have hgmeas : AEStronglyMeasurable (fun x : Euc l => ‖x‖) m :=
    continuous_norm.aestronglyMeasurable
  have h2 : Integrable (fun x : Euc l => ‖x‖ ^ (2 : ℝ)) m := by
    simpa using (integrable_norm_pow_le 2 4 (by norm_num) h4)
  have h4' : Integrable (fun x : Euc l => ‖x‖ ^ (4 : ℝ)) m := by
    simpa using h4
  have h := lyapunov_integral (m := m) (g := fun x : Euc l => ‖x‖) hg hgmeas
    (p := 2) (q := 4) (by norm_num) (by norm_num) h2 h4'
  have h' : (∫ x : Euc l, ‖x‖ ^ 2 ∂m) ^ (1 / 2 : ℝ) ≤
      (∫ x : Euc l, ‖x‖ ^ 4 ∂m) ^ (1 / 4 : ℝ) := by
    simpa using h
  -- h : (∫ ‖x‖^2)^(1/2) ≤ (∫ ‖x‖^4)^(1/4)
  have hA0 : 0 ≤ ∫ x : Euc l, ‖x‖ ^ 2 ∂m := integral_nonneg (fun x => sq_nonneg _)
  have hsq := Real.rpow_le_rpow (Real.rpow_nonneg hA0 (1 / 2 : ℝ)) h'
    (by norm_num : (0 : ℝ) ≤ 2)
  have hlhs : ((∫ x : Euc l, ‖x‖ ^ 2 ∂m) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
      ∫ x : Euc l, ‖x‖ ^ 2 ∂m := by
    rw [← Real.rpow_mul hA0]
    norm_num
  have hrhs : ((∫ x : Euc l, ‖x‖ ^ 4 ∂m) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) =
      Real.sqrt (∫ x : Euc l, ‖x‖ ^ 4 ∂m) := by
    rw [← Real.rpow_mul (integral_nonneg (fun x => pow_nonneg (norm_nonneg x) 4))]
    rw [show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [hlhs, hrhs] at hsq
  exact hsq

lemma moment_norm_cube_le_fourth (m : Measure (Euc l)) [IsProbabilityMeasure m]
    (h4 : Integrable (fun x : Euc l => ‖x‖ ^ 4) m) :
    (∫ x : Euc l, ‖x‖ ^ 3 ∂m) ≤ (∫ x : Euc l, ‖x‖ ^ 4 ∂m) ^ (3 / 4 : ℝ) := by
  have hg : ∀ x : Euc l, 0 ≤ ‖x‖ := fun x => norm_nonneg x
  have hgmeas : AEStronglyMeasurable (fun x : Euc l => ‖x‖) m :=
    continuous_norm.aestronglyMeasurable
  have h3 : Integrable (fun x : Euc l => ‖x‖ ^ (3 : ℝ)) m := by
    simpa using (integrable_norm_pow_le 3 4 (by norm_num) h4)
  have h4' : Integrable (fun x : Euc l => ‖x‖ ^ (4 : ℝ)) m := by
    simpa using h4
  have h := lyapunov_integral (m := m) (g := fun x : Euc l => ‖x‖) hg hgmeas
    (p := 3) (q := 4) (by norm_num) (by norm_num) h3 h4'
  have h' : (∫ x : Euc l, ‖x‖ ^ 3 ∂m) ^ (1 / 3 : ℝ) ≤
      (∫ x : Euc l, ‖x‖ ^ 4 ∂m) ^ (1 / 4 : ℝ) := by
    simpa using h
  have hA0 : 0 ≤ ∫ x : Euc l, ‖x‖ ^ 3 ∂m := integral_nonneg (fun x => pow_nonneg (norm_nonneg x) 3)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA0 (1 / 3 : ℝ)) h'
    (by norm_num : (0 : ℝ) ≤ 3)
  have hlhs : ((∫ x : Euc l, ‖x‖ ^ 3 ∂m) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) =
      ∫ x : Euc l, ‖x‖ ^ 3 ∂m := by
    rw [← Real.rpow_mul hA0]
    norm_num
  have hrhs : ((∫ x : Euc l, ‖x‖ ^ 4 ∂m) ^ (1 / 4 : ℝ)) ^ (3 : ℝ) =
      (∫ x : Euc l, ‖x‖ ^ 4 ∂m) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_mul (integral_nonneg (fun x => pow_nonneg (norm_nonneg x) 4))]
    congr 1
    norm_num
  rw [hlhs, hrhs] at hpow
  exact hpow

end
end RieszChaos.PathLossMixture
