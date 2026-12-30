module

public import RieszChaos.ProofsB.VarSup.GaussianRecover

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

/-- A finite vector of isonormal observations, scaled by a square root, has
the corresponding scaled multivariate Gaussian law. -/
theorem varSup_gaussian_vector {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : H → Ω → ℝ}
    (hW : IsonormalProcess μ W) {d : ℕ} (a : Fin d → H) (p : ℝ) :
    μ.map (fun z => WithLp.toLp 2 (fun i => Real.sqrt p * W (a i) z)) =
      (multivariateGaussian 0 (Matrix.of fun i j => ⟪a i, a j⟫_ℝ)).map
        (fun x => Real.sqrt p • x) := by
  rw [← hW.joint_law a, Measure.map_map (by fun_prop) (hW.measurable_joint a)]
  rfl

/-- A finite vector of scaled isonormal coordinates can be recovered from a
countable family with dense linear span, retaining its Gaussian law. -/
theorem varSup_gaussian_recover_vec {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) (b : ℕ → H)
    (hb : (Submodule.span ℝ (Set.range b)).topologicalClosure = ⊤)
    {d : ℕ} (a : Fin d → H) (p : ℝ) :
    ∃ g : (ℕ → ℝ) → EuclideanSpace ℝ (Fin d), Measurable g ∧
      (∀ᵐ z ∂μ, g (fun i => W (b i) z) =
        WithLp.toLp 2 (fun i => Real.sqrt p * W (a i) z)) ∧
      (μ.map (fun z i => W (b i) z)).map g =
        (multivariateGaussian 0 (Matrix.of fun i j => ⟪a i, a j⟫_ℝ)).map
          (fun x => Real.sqrt p • x) := by
  choose f hf hfae using fun i : Fin d => varSup_gaussian_recover hW b hb (a i)
  let g (s : ℕ → ℝ) := WithLp.toLp 2 (fun i => Real.sqrt p * f i s)
  have hg : Measurable g :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => measurable_const.mul (hf i))
  have hga (z : Ω) (hz : ∀ i, f i (fun j => W (b j) z) = W (a i) z) :
      g (fun j => W (b j) z) = WithLp.toLp 2 (fun i => Real.sqrt p * W (a i) z) := by
    simp only [g, hz]
  have heq := (ae_all_iff.2 hfae).mono hga
  refine ⟨g, hg, heq, ?_⟩
  have hbmeas : Measurable (fun z i => W (b i) z) :=
    Measurable.of_eval fun i => hW.measurable_coord (b i)
  rw [Measure.map_map hg hbmeas]
  exact (Measure.map_congr heq).trans (varSup_gaussian_vector hW a p)

end RieszChaos.ProofsB
