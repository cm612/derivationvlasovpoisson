module

public import ChaosF.Section7.Proofs.ArrWeightedDyadic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! # Expected envelope for the maximal dyadic increment -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory

private theorem arr_weighted_sqrt_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ)
    (hm : Measurable U) (h₀ : ∀ z, 0 ≤ U z) (hU : Integrable U μ) :
    Integrable (fun z => Real.sqrt (U z)) μ ∧
      (∫ z, Real.sqrt (U z) ∂μ) ≤ Real.sqrt (∫ z, U z ∂μ) := by
  have hI : Integrable (fun z => Real.sqrt (U z)) μ := by
    refine (hU.add (integrable_const 1)).mono'
      (Real.continuous_sqrt.measurable.comp hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt (U z) ≤ U z + 1
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith [h₀ z, sq_nonneg (U z)]
  exact ⟨hI, Real.strictConcaveOn_sqrt.concaveOn.le_map_integral
    Real.continuous_sqrt.continuousOn isClosed_Ici (Filter.Eventually.of_forall h₀) hU hI⟩

theorem arr_weighted_max {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : ℕ → Ω → Pos) (d : ℕ) (V : ℝ) (_hV : 0 ≤ V)
    (hF : ∀ k, Measurable (F k))
    (hI : ∀ j ≤ d, ∀ i < 2^(d-j),
      Integrable (fun z => ‖F ((i+1)*2^j) z - F (i*2^j) z‖ ^ 2) μ)
    (h : ∀ j ≤ d, ∑ i ∈ Finset.range (2^(d-j)),
      (∫ z, ‖F ((i+1)*2^j) z - F (i*2^j) z‖ ^ 2 ∂μ) ≤ V) :
    ∃ G : Ω → ℝ, Integrable G μ ∧
      (∀ z k, k ≤ 2^d → ‖F k z - F 0 z‖ ≤ G z) ∧
      (∫ z, G z ∂μ) ≤ (d+1 : ℝ) * Real.sqrt V := by
  let U := fun j (z : Ω) => ∑ i ∈ Finset.range (2^(d-j)),
    ‖F ((i+1)*2^j) z - F (i*2^j) z‖ ^ 2
  have hU₀ (j z) : 0 ≤ U j z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hUm (j : ℕ) : Measurable (U j) :=
    Finset.measurable_sum _ fun i _ =>
      (((hF ((i+1)*2^j)).sub (hF (i*2^j))).norm.pow_const 2)
  have hlevel (j : ℕ) (hj : j ≤ d) :
      Integrable (fun z => Real.sqrt (U j z)) μ ∧
        (∫ z, Real.sqrt (U j z) ∂μ) ≤ Real.sqrt V := by
    have hpair (i : ℕ) (hi : i ∈ Finset.range (2^(d-j))) :=
      hI j hj i (Finset.mem_range.mp hi)
    have hUi : Integrable (U j) μ := integrable_finsetSum _ hpair
    obtain ⟨hi, hmean⟩ := arr_weighted_sqrt_integral μ (U j) (hUm j) (hU₀ j) hUi
    refine ⟨hi, hmean.trans ?_⟩
    apply Real.sqrt_le_sqrt
    change (∫ z, ∑ i ∈ Finset.range (2^(d-j)),
      ‖F ((i+1)*2^j) z - F (i*2^j) z‖ ^ 2 ∂μ) ≤ V
    rw [integral_finsetSum _ hpair]
    exact h j hj
  let G := fun z => ∑ j ∈ Finset.range (d+1), Real.sqrt (U j z)
  have hj (j) (hj : j ∈ Finset.range (d+1)) : j ≤ d := by
    have := Finset.mem_range.mp hj
    omega
  refine ⟨G, integrable_finsetSum _ (fun j hj' => (hlevel j (hj j hj')).1),
    (fun z k hk => arr_weighted_dyadic (fun l => F l z) d hk), ?_⟩
  calc
    _ = ∑ j ∈ Finset.range (d+1), ∫ z, Real.sqrt (U j z) ∂μ :=
      integral_finsetSum _ (fun j hj' => (hlevel j (hj j hj')).1)
    _ ≤ ∑ _j ∈ Finset.range (d+1), Real.sqrt V :=
      Finset.sum_le_sum fun j hj' => (hlevel j (hj j hj')).2
    _ = _ := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end ChaosF.Proofs
