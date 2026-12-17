module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.Basic

/-!
# Hoeffding's inequality for bounded independent sums (infrastructure I7)

Realises the use of Hoeffding's inequality in rev3 §7 (L2271-2281: "Hoeffding's inequality for
the initial sample", applied to the real and imaginary parts of the Fourier pairings); node
B.I7.6.

Lean form: statements in terms of Mathlib's `HasSubgaussianMGF`, `iIndepFun`
(`ProbabilityTheory.measure_sum_ge_le_of_iIndepFun`,
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`): for independent real random variables
`X_i ∈ [a_i, b_i]` almost surely,
`P(∑ (X_i - E X_i) ≥ ε) ≤ exp(-2 ε² / ∑ (b_i - a_i)²)`, and the two-sided version
`P(|∑ (X_i - E X_i)| ≥ ε) ≤ 2 exp(-2 ε² / ∑ (b_i - a_i)²)`.

Differs from the paper: the paper uses the inequality without stating it; the scalar version is
the one used (the pairings are complex numbers, treated through real and imaginary parts).
The denominator is `∑ (b_i - a_i)² > 0` by hypothesis (no division by zero).

Main declarations: `hoeffding_sum`, `hoeffding_sum_abs`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory

/-- **Hoeffding's inequality** (one-sided; rev3 L2271-2281, B.I7.6): for independent
`X_i ∈ [a_i, b_i]` a.s. on a finite index set with `∑ (b_i - a_i)² > 0`,
`P(ε ≤ ∑ (X_i - E X_i)) ≤ exp(-2 ε² / ∑ (b_i - a_i)²)` for `ε ≥ 0`. -/
theorem hoeffding_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} {a b : ι → ℝ} (hX : iIndepFun X P)
    (hm : ∀ i ∈ s, AEMeasurable (X i) P) (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i))
    (hpos : 0 < ∑ i ∈ s, (b i - a i) ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂P)} ≤
      Real.exp (-(2 * ε ^ 2) / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have hind : iIndepFun (fun i ω => X i ω - ∫ ω', X i ω' ∂P) P :=
    hX.comp (fun i x => x - ∫ ω', X i ω' ∂P) (fun i => by fun_prop)
  have hsub : ∀ i ∈ s, HasSubgaussianMGF (fun ω => X i ω - ∫ ω', X i ω' ∂P)
      ((‖b i - a i‖₊ / 2) ^ 2) P := fun i hi =>
    hasSubgaussianMGF_of_mem_Icc (hm i hi) (hb i hi)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hε
  refine h.trans (le_of_eq ?_)
  congr 1
  have hc : ((∑ i ∈ s, (((‖b i - a i‖₊ / 2) ^ 2 : NNReal)) : NNReal) : ℝ) =
      (∑ i ∈ s, (b i - a i) ^ 2) / 4 := by
    rw [NNReal.coe_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    norm_num
  rw [hc]
  field_simp
  ring

/-- **Hoeffding's inequality** (two-sided; rev3 L2271-2281, B.I7.6):
`P(ε ≤ |∑ (X_i - E X_i)|) ≤ 2 exp(-2 ε² / ∑ (b_i - a_i)²)`. -/
theorem hoeffding_sum_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} {a b : ι → ℝ} (hX : iIndepFun X P)
    (hm : ∀ i ∈ s, AEMeasurable (X i) P) (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i))
    (hpos : 0 < ∑ i ∈ s, (b i - a i) ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂P)|} ≤
      2 * Real.exp (-(2 * ε ^ 2) / ∑ i ∈ s, (b i - a i) ^ 2) := by
  set S := ∑ i ∈ s, (b i - a i) ^ 2
  have h1 := hoeffding_sum s hX hm hb hpos hε
  have hX' : iIndepFun (fun i ω => -X i ω) P := hX.comp (fun _ x => -x) (fun _ => by fun_prop)
  have h2 := hoeffding_sum (a := fun i => - b i) (b := fun i => - a i) s hX'
    (fun i hi => (hm i hi).neg)
    (fun i hi => by
      filter_upwards [hb i hi] with ω ⟨h1, h2⟩
      exact ⟨neg_le_neg h2, neg_le_neg h1⟩)
    (by
      have : ∑ i ∈ s, ((-a i) - (-b i)) ^ 2 = S := by
        simp only [S]; refine Finset.sum_congr rfl fun i _ => ?_; ring
      simpa only [this] using hpos) hε
  have hset : {ω | ε ≤ |∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂P)|} ⊆
      {ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂P)} ∪
      {ω | ε ≤ ∑ i ∈ s, (-X i ω - ∫ ω', -X i ω' ∂P)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have : ∑ i ∈ s, (-X i ω - ∫ ω', -X i ω' ∂P) = -∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂P) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_neg]; ring
    rw [this]
    rcases le_abs'.mp hω with h | h
    · right; linarith
    · left; exact h
  have hS : ∑ i ∈ s, ((-a i) - (-b i)) ^ 2 = S := by
    simp only [S]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [hS] at h2
  calc P.real _ ≤ P.real ({ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂P)} ∪
      {ω | ε ≤ ∑ i ∈ s, (-X i ω - ∫ ω', -X i ω' ∂P)}) := measureReal_mono hset
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith


end CoulombCutoff
