module

public import RieszChaos.Soft.Setup
public import RieszChaos.Setting.Measures
public import RieszChaos.Infra.TV
public import RieszChaos.Infra.Concentration
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Sequence form of the total-variation half of `theo:soft` (TeX 3262–3352),
for the regularised laws `S`, `fd`, the initial profile `fin` and the coefficient `β`.
For every strictly increasing `φ`, times `t j ∈ [0,T]`, marginal sizes
`1 ≤ k j ≤ φ j` with `k j ≥ φ j / log (φ j)`, and `x_j := (k j/φ j) √(ℓ_{φ j} β(t j))`:
* if `x_j → a ∈ [0,∞)`, the distance `tvDistPaper` between the `k j`-marginal of
  the particle law and the `k j`-fold product `(f_{t j})^{⊗ k j}` tends to
  `2 Φ(a/√2) - 1`;
* if `x_j → ∞`, the distance tends to `1`.
Here `Φ = RieszChaos.Concentration.standardNormalCDF`. -/
def RvsSeqStmt (σ : ℝ) (β : ℝ → ℝ) (T : ℝ) (fin : Phase → ℝ)
    (fd : ℕ → ℝ → Phase → ℝ) (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (t : ℕ → ℝ) (k : ℕ → ℕ) (hk : ∀ j, k j ≤ φ j),
    (∀ j, t j ∈ softTimeInterval T) → (∀ j, 1 ≤ k j) →
    (∀ j, (φ j : ℝ) / Real.log (φ j) ≤ (k j : ℝ)) →
    (∀ a : ℝ, 0 ≤ a →
      Tendsto (fun j => ((k j : ℝ) / (φ j : ℝ)) *
          Real.sqrt (softLogScale σ (φ j) * β (t j))) atTop (𝓝 a) →
      Tendsto (fun j => tvDistPaper (marginalLaw (S (φ j)) fin (t j) (k j) (hk j))
          (productLaw (fd (φ j)) (t j) (k j))) atTop
        (𝓝 (2 * RieszChaos.Concentration.standardNormalCDF (a / Real.sqrt 2) - 1))) ∧
    (Tendsto (fun j => ((k j : ℝ) / (φ j : ℝ)) *
          Real.sqrt (softLogScale σ (φ j) * β (t j))) atTop atTop →
      Tendsto (fun j => tvDistPaper (marginalLaw (S (φ j)) fin (t j) (k j) (hk j))
          (productLaw (fd (φ j)) (t j) (k j))) atTop (𝓝 1))

/-- The normal distribution function as an integral of the Gaussian density. -/
lemma rvs_Phi_eq_integral (x : ℝ) :
    RieszChaos.Concentration.standardNormalCDF x
      = ∫ y in Set.Iic x, gaussianPDFReal 0 1 y := by
  rw [RieszChaos.Concentration.standardNormalCDF_eq_real_Iic, Measure.real_def,
    gaussianReal_apply_eq_integral 0 (by norm_num : (1 : NNReal) ≠ 0) (Set.Iic x),
    ENNReal.toReal_ofReal (integral_nonneg fun y => gaussianPDFReal_nonneg 0 1 y)]

/-- The normal distribution function is continuous. -/
lemma rvs_Phi_continuous : Continuous RieszChaos.Concentration.standardNormalCDF := by
  have h_eq : RieszChaos.Concentration.standardNormalCDF
      = fun x : ℝ => ∫ y in Set.Iic x, gaussianPDFReal 0 1 y :=
    funext rvs_Phi_eq_integral
  rw [h_eq, continuous_iff_continuousAt]
  intro x
  have hcont : ContinuousOn (fun b : ℝ => ∫ y in Set.Iic b, gaussianPDFReal 0 1 y)
      (Set.Iic (x + 1)) :=
    MeasureTheory.IntegrableOn.continuousOn_Iic_primitive_Iic
      (f := fun y : ℝ => gaussianPDFReal 0 1 y)
      (μ := (volume : Measure ℝ)) (a₀ := x + 1)
      (integrable_gaussianPDFReal 0 1).integrableOn
  exact hcont.continuousAt (Iic_mem_nhds (lt_add_one x))

/-- Symmetry of the Gaussian law at zero: `Φ(0) = 1/2`. -/
lemma rvs_Phi_zero : RieszChaos.Concentration.standardNormalCDF 0 = 1 / 2 := by
  let μ : Measure ℝ := gaussianReal 0 1
  haveI : IsProbabilityMeasure μ := inferInstance
  have hmap : μ.map (fun y : ℝ => -y) = μ := by
    simpa [μ] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hmeas : μ (Set.Iic 0) = μ (Set.Ici 0) := by
    have h := congrArg (fun ν : Measure ℝ => ν (Set.Iic 0)) hmap
    rw [Measure.map_apply measurable_neg measurableSet_Iic] at h
    have hpre : (fun y : ℝ => -y) ⁻¹' Set.Iic 0 = Set.Ici 0 := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
      constructor <;> intro hy <;> linarith
    rw [hpre] at h
    exact h.symm
  have hno : μ {0} = 0 := by
    have hns : NullSingletonClass μ :=
      nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
    exact measure_singleton 0
  have hIci : μ (Set.Ici 0) = μ (Set.Ioi 0) := by
    have hset : Set.Ici (0 : ℝ) = Set.Ioi 0 ∪ {0} := by
      ext y
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
      constructor
      · intro hy
        rcases eq_or_lt_of_le hy with h | h
        · exact Or.inr h.symm
        · exact Or.inl h
      · rintro (h | h)
        · exact le_of_lt h
        · rw [h]
    rw [hset, measure_union (by simp) (measurableSet_singleton 0), hno, add_zero]
  have hsum : μ (Set.Iic 0) + μ (Set.Ioi 0) = 1 := by
    have hc : (Set.Ioi (0 : ℝ)) = (Set.Iic 0)ᶜ := by ext y; simp
    rw [hc, measure_add_measure_compl measurableSet_Iic, measure_univ]
  have hPhi : RieszChaos.Concentration.standardNormalCDF 0 = (μ (Set.Iic 0)).toReal := by
    rw [RieszChaos.Concentration.standardNormalCDF_eq_real_Iic]
    rfl
  have hsum' : (μ (Set.Iic 0)).toReal + (μ (Set.Ioi 0)).toReal = 1 := by
    have h1 : μ (Set.Iic 0) ≠ ⊤ := measure_ne_top _ _
    have h2 : μ (Set.Ioi 0) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.toReal_add h1 h2, hsum]
    simp
  rw [hPhi]
  have h3 : (μ (Set.Iic 0)).toReal = (μ (Set.Ioi 0)).toReal := by
    rw [hmeas, hIci]
  linarith

end RieszChaos.ProofsB
