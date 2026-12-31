module

public import RieszChaos.ProofsB.Mid.MidUniformRawL2
public import RieszChaos.ProofsB.IndCMom

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos CoulombCutoff MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 500000 in
theorem cut_sym_P_row_L2_real (μ : Measure Phase) [IsProbabilityMeasure μ]
    (p : Phase → Phase → ℝ) (hpm : Measurable (Function.uncurry p)) {P₀ P : ℝ}
    (hP₀ : 0 ≤ P₀) (hP : 0 ≤ P) (hpb : ∀ i j, |p i j| ≤ P₀)
    (hProw : rowNorm μ p ≤ ENNReal.ofReal P) :
    ∀ i, (∫ j,p i j^2 ∂μ) ≤ P^2 := by
  intro i
  have hpm' : Measurable (p i) := hpm.comp (measurable_prodMk_left (x := i))
  have hI : Integrable (fun j => p i j^2) μ :=
    (integrable_const (P₀^2)).mono' (hpm'.pow_const 2).aestronglyMeasurable (ae_of_all _ fun j => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpb i j) 2)
  have hLp : eLpNorm (p i) 2 μ ≤ ENNReal.ofReal P :=
    (le_iSup (fun j => eLpNorm (p j) 2 μ) i).trans hProw
  have H := (mid_real_L2_eq (p i) hpm'.aestronglyMeasurable hI).le.trans
    (ENNReal.toReal_le_of_le_ofReal hP hLp)
  exact (Real.sqrt_le_iff.mp H).2


end RieszChaos.ProofsB
