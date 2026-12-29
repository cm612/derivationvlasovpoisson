module

public import RieszChaos.ProofsB.VarSup.GaussianRotation
public import RieszChaos.ProofsB.VarSup.GaussianOrthogonal
public import RieszChaos.ProofsB.VarSup.GaussianVector
public import RieszChaos.ProofsB.VarSup.GaussianSequence

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

/-- The rotated observed sequence and scaled residual vector have a product law. -/
theorem varSup_rotation_pair {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WithLp 2 (H × H) → Ω → ℝ} (hW : IsonormalProcess μ W)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {d : ℕ} (a : Fin d → H) (b : ℕ → H)
    (_hb : Orthonormal ℝ b) {ν : Measure (ℕ → ℝ)} (hν : GaussianCoordinateLaw b 1 ν) :
    let η := (multivariateGaussian 0 (Matrix.of (fun i j => ⟪a i, a j⟫_ℝ))).map
      (fun x => Real.sqrt (1 - p) • x)
    μ.map (fun z => ((fun i => W (varSupObserved p (b i)) z),
      WithLp.toLp 2 (fun i => Real.sqrt (1 - p) * W (varSupResidual p (a i)) z))) =
      ν.prod η := by
  let U (z : Ω) (i : ℕ) := W (varSupObserved p (b i)) z
  let V (z : Ω) (i : Fin d) := W (varSupResidual p (a i)) z
  let L (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i => Real.sqrt (1 - p) * x i)
  have hL : Measurable L :=
    (WithLp.measurable_toLp 2 _).comp
      (Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i))
  have hU : Measurable U := Measurable.of_eval fun i => hW.measurable_coord (varSupObserved p (b i))
  have hV : Measurable V := Measurable.of_eval fun i => hW.measurable_coord (varSupResidual p (a i))
  have hindep : IndepFun U V μ :=
    varSup_gaussian_orthogonal hW (fun i => varSupObserved p (b i))
      (fun i => varSupResidual p (a i)) fun i j => varSup_rotation_orthogonal hp (b i) (a j)
  have hindepL : IndepFun U (L ∘ V) μ := hindep.comp measurable_id hL
  obtain ⟨hobs, hres⟩ := varSup_rotation_iso hW hp
  have hUlaw : μ.map U = ν :=
    varSup_gaussian_sequence hobs b b 1 hν (fun _ _ => by simp)
  have hVlaw : μ.map (L ∘ V) =
      (multivariateGaussian 0 (Matrix.of fun i j => ⟪a i, a j⟫_ℝ)).map
        (fun x => Real.sqrt (1 - p) • x) := varSup_gaussian_vector hres a (1 - p)
  change μ.map (fun z => (U z, (L ∘ V) z)) = _
  rw [hindepL.map_prod_eq_prod_map_map hU.aemeasurable (hL.comp hV).aemeasurable, hUlaw, hVlaw]

end RieszChaos.ProofsB
