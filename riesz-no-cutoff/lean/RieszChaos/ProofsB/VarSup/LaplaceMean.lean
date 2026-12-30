module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped ENNReal

/-- Bounds on all positive truncation levels imply that the exponential
likelihood is integrable and has mean one. -/
theorem varSup_laplace_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    (hupper : ∀ K : ℝ, 0 < K → (∫ z, min (Real.exp (Y z)) K ∂μ) ≤ 1)
    (hlower : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      1 - ε < ∫ z, min (Real.exp (Y z)) K ∂μ) :
    Integrable (fun z => Real.exp (Y z)) μ ∧ (∫ z, Real.exp (Y z) ∂μ) = 1 := by
  let f (z : Ω) := Real.exp (Y z)
  have hf : AEMeasurable f μ := Real.continuous_exp.measurable.comp_aemeasurable hY
  have hf₀ (z : Ω) : 0 ≤ f z := (Real.exp_pos _).le
  have htrunc (K : ℝ) (hK : 0 ≤ K) : Integrable (fun z => min (f z) K) μ := by
    refine (integrable_const K).mono' (hf.min aemeasurable_const).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (le_min (hf₀ z) hK)]
      exact min_le_right _ _
  let b (n : ℕ) : ℝ := (n : ℝ) + 1
  let F (n : ℕ) (z : Ω) := ENNReal.ofReal (min (f z) (b n))
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hF (n : ℕ) : AEMeasurable (F n) μ := (hf.min aemeasurable_const).ennreal_ofReal
  have hmono (z : Ω) : Monotone (fun n => F n z) := by
    intro n m hnm
    have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (add_le_add_left hnm' 1))
  have hsup (z : Ω) : (⨆ n, F n z) = ENNReal.ofReal (f z) := by
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (f z)
    have ht : f z ≤ b n := hn.trans (le_add_of_nonneg_right zero_le_one)
    refine le_iSup_of_le n ?_
    change ENNReal.ofReal (f z) ≤ ENNReal.ofReal (min (f z) (b n))
    rw [min_eq_left ht]
  have hlin : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ 1 := by
    simp_rw [← hsup]
    rw [lintegral_iSup' hF (Eventually.of_forall hmono)]
    refine iSup_le fun n => ?_
    have he : (∫⁻ z, F n z ∂μ) = ENNReal.ofReal (∫ z, min (f z) (b n) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (htrunc (b n) (hb n).le)
        (Eventually.of_forall fun z => le_min (hf₀ z) (hb n).le)).symm
    rw [he, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hupper (b n) (hb n))
  have hint : Integrable f μ :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf₀)).mpr
      (hlin.trans_lt ENNReal.one_lt_top)⟩
  refine ⟨hint, le_antisymm ?_ ?_⟩
  · apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf₀), ENNReal.ofReal_one]
    exact hlin
  · by_contra! hlt
    let ε := (1 - ∫ z, f z ∂μ) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨K, hK, hKlower⟩ := hlower ε hε
    have hmonoInt : (∫ z, min (f z) K ∂μ) ≤ ∫ z, f z ∂μ :=
      integral_mono (htrunc K hK.le) hint (fun _ => min_le_left _ _)
    change 1 - ε < ∫ z, min (f z) K ∂μ at hKlower
    dsimp [ε] at hKlower
    linarith

end RieszChaos.ProofsB
