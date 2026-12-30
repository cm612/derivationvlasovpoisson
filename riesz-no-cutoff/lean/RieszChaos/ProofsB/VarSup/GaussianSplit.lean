module

public import RieszChaos.ProofsB.VarSup.GaussianRotationPair
public import RieszChaos.ProofsB.VarSup.GaussianLinear

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

/-- The full Gaussian vector is an observed component recovered from the countable
sequence plus a residual with independent Gaussian law. -/
theorem varSup_gaussian_split {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WithLp 2 (H × H) → Ω → ℝ} (hW : IsonormalProcess μ W)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {d : ℕ} (a : Fin d → H) (b : ℕ → H)
    (hb : Orthonormal ℝ b) (hdense : (Submodule.span ℝ (Set.range b)).topologicalClosure = ⊤)
    {ν : Measure (ℕ → ℝ)} (hν : GaussianCoordinateLaw b 1 ν) :
    let O (z : Ω) (i : ℕ) := W (varSupObserved p (b i)) z
    let V (z : Ω) : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i => Real.sqrt (1 - p) * W (varSupResidual p (a i)) z)
    let X (z : Ω) : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i => W (WithLp.toLp 2 (a i, 0)) z)
    let G (r : ℝ) := (multivariateGaussian 0 (Matrix.of fun i j => ⟪a i, a j⟫_ℝ)).map
      (fun x => Real.sqrt r • x)
    ∃ g : (ℕ → ℝ) → EuclideanSpace ℝ (Fin d), Measurable g ∧ ν.map g = G p ∧
      (∀ᵐ z ∂μ, X z = g (O z) + V z) ∧
      μ.map (fun z => (O z, V z)) = ν.prod (G (1 - p)) := by
  obtain ⟨hobs, _⟩ := varSup_rotation_iso hW hp
  obtain ⟨g, hg, hrecover, hpush⟩ := varSup_gaussian_recover_vec hobs b hdense a p
  have hOlaw : μ.map (fun z i => W (varSupObserved p (b i)) z) = ν :=
    varSup_gaussian_sequence hobs b b 1 hν (fun _ _ => by simp)
  rw [hOlaw] at hpush
  refine ⟨g, hg, hpush, ?_, varSup_rotation_pair hW hp a b hb hν⟩
  have hcoord (i : Fin d) : ∀ᵐ z ∂μ, W (WithLp.toLp 2 (a i, 0)) z =
      Real.sqrt p * W (varSupObserved p (a i)) z +
        Real.sqrt (1 - p) * W (varSupResidual p (a i)) z := by
    have h := varSup_gaussian_linear hW (varSupObserved p (a i)) (varSupResidual p (a i))
      (Real.sqrt p) (Real.sqrt (1 - p))
    rwa [varSup_rotation_sum hp (a i)] at h
  filter_upwards [hrecover, ae_all_iff.mpr hcoord] with z hz hcoords
  change WithLp.toLp 2 (fun i => W (WithLp.toLp 2 (a i, 0)) z) =
    g (fun i => W (varSupObserved p (b i)) z) +
      WithLp.toLp 2 (fun i => Real.sqrt (1 - p) * W (varSupResidual p (a i)) z)
  rw [hz]
  exact PiLp.ext hcoords

end RieszChaos.ProofsB
