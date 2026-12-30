module

public import RieszChaos.Infra.Isonormal
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix

namespace RieszChaos.ProofsB

/-- Independent isonormal processes combine to an isonormal process on the
Hilbert product. -/
theorem varSup_gaussian_product {H Ω Ω' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : H → Ω → ℝ} {Z : H → Ω' → ℝ}
    (hW : IsonormalProcess μ W) (hZ : IsonormalProcess ν Z) :
    IsonormalProcess (μ.prod ν)
      (fun x : WithLp 2 (H × H) => fun z => W x.ofLp.1 z.1 + Z x.ofLp.2 z.2) := by
  constructor
  · intro x
    exact ((hW.measurable_coord x.ofLp.1).comp measurable_fst).add
      ((hZ.measurable_coord x.ofLp.2).comp measurable_snd)
  · intro n a
    let x (i : Fin n) := (a i).ofLp.1
    let y (i : Fin n) := (a i).ofLp.2
    let X (ω : Ω) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => W (x i) ω)
    let Y (ω : Ω') : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Z (y i) ω)
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => ⟪x i, x j⟫_ℝ)
    let T : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => ⟪y i, y j⟫_ℝ)
    let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => ⟪a i, a j⟫_ℝ)
    have hX : Measurable X := hW.measurable_joint x
    have hY : Measurable Y := hZ.measurable_joint y
    have hXlaw : (μ.prod ν).map (X ∘ Prod.fst) = multivariateGaussian 0 S := by
      rw [← Measure.map_map hX measurable_fst, measurePreserving_fst.map_eq]
      exact hW.joint_law x
    have hYlaw : (μ.prod ν).map (Y ∘ Prod.snd) = multivariateGaussian 0 T := by
      rw [← Measure.map_map hY measurable_snd, measurePreserving_snd.map_eq]
      exact hZ.joint_law y
    have hS : S.PosSemidef := Matrix.posSemidef_gram ℝ x
    have hT : T.PosSemidef := Matrix.posSemidef_gram ℝ y
    have hR : R.PosSemidef := Matrix.posSemidef_gram ℝ a
    have hsum : R = S + T := by
      ext i j
      exact WithLp.prod_inner_apply (a i) (a j)
    change (μ.prod ν).map (fun p => (X ∘ Prod.fst) p + (Y ∘ Prod.snd) p) =
      multivariateGaussian 0 R
    apply Measure.ext_of_charFun
    have hindep : IndepFun (X ∘ Prod.fst) (Y ∘ Prod.snd) (μ.prod ν) := indepFun_prod hX hY
    rw [hindep.charFun_map_fun_add_eq_mul (hX.comp measurable_fst).aemeasurable
      (hY.comp measurable_snd).aemeasurable, hXlaw, hYlaw]
    funext u
    simp only [Pi.mul_apply, charFun_multivariateGaussian hS, charFun_multivariateGaussian hT,
      charFun_multivariateGaussian hR, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    rw [← Complex.exp_add, hsum, Matrix.add_mulVec, dotProduct_add]
    push_cast
    congr 1
    ring

end RieszChaos.ProofsB
