module

public import RieszChaos.ProofsB.VarSup.ProcessCompL2

/-! # Linearity in the backward kernel (TeX 580–626) -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

theorem varSup_process_comp_sub {μ : Measure Phase} {P S Q : Phase → Phase → ℝ}
    {M : ℝ≥0∞} (hQ : VarSupUniform μ Q M)
    (hp : Measurable (Function.uncurry P)) (hs : Measurable (Function.uncurry S))
    {C : ℝ} (hb : ∀ x y, |P x y| ≤ C) (hc : ∀ x y, |S x y| ≤ C) :
    let H := fun x y => P x y - S x y
    (fun x y => (kernelComposition μ P Q x y + kernelComposition μ (transposedKernel Q) P x y) -
      (kernelComposition μ S Q x y + kernelComposition μ (transposedKernel Q) S x y)) =
    (fun x y => kernelComposition μ H Q x y + kernelComposition μ (transposedKernel Q) H x y) := by
  intro H
  have hi (y : Phase) : Integrable (fun x => Q x y) μ :=
    ⟨hQ.meas.of_uncurry_right.aestronglyMeasurable, (hQ.col y).trans_lt hQ.fin⟩
  funext x y
  dsimp only [H,kernelComposition,transposedKernel]
  simp_rw [sub_mul,mul_sub]
  rw [integral_sub
      ((hi y).bdd_mul hp.of_uncurry_left.aestronglyMeasurable
        (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb x z)))
      ((hi y).bdd_mul hs.of_uncurry_left.aestronglyMeasurable
        (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hc x z))),
    integral_sub
      ((hi x).mul_bdd hp.of_uncurry_right.aestronglyMeasurable
        (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb z y)))
      ((hi x).mul_bdd hs.of_uncurry_right.aestronglyMeasurable
        (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hc z y)))]
  ring

end RieszChaos.ProofsB
