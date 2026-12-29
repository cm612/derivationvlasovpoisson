module

public import RieszChaos.ProofsB.VarSup.GaussianField
public import RieszChaos.ProofsB.VarSup.GaussianSplit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

/-- Under the endpoint tilt, the field decomposes into a part recovered from
the observed Gaussian sequence and an independent Gaussian residual. -/
theorem varSup_gaussian_endpoint {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) (h : P.Joint) (t : processTimeInterval T)
    {p : ℝ} (hp : p ∈ Icc 0 1) {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0)) :
    letI := P.W.mΩ
    letI := P.D.finiteMeasure
    ∀ (B : CountableCentredBasis (vlasovMeasure f 0)) {ν : Measure (ℕ → ℝ)},
      GaussianCoordinateLaw B.b 1 ν →
      let O := fun z i => P.prodField t (varSupObserved p (B.b i)) z
      let G := fun r : ℝ => (multivariateGaussian 0 (varSupTestGram a)).map (fun x => Real.sqrt r • x)
      ∃ (g : (ℕ → ℝ) → EuclideanSpace ℝ (Fin d))
        (V : P.W.Ω × P.W.Ω → EuclideanSpace ℝ (Fin d)),
        Measurable g ∧ Measurable V ∧ ν.map g = G p ∧
        (∀ᵐ z ∂(P.tilt t).prod P.W.μ, P.field a t z.1 = g (O z) + V z) ∧
        ((P.tilt t).prod P.W.μ).map (fun z => (O z,V z)) = ν.prod (G (1-p)) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := P.D.finiteMeasure
  let _ := (varSup_cylinder_tilt P t).2.2.2
  intro B ν hν O G
  let μ := vlasovMeasure f 0
  let c (i : Fin d) : centredL2 μ := ⟨(a i).x, by
    apply (mem_centredL2_iff μ _).mpr
    exact (integral_congr_ae (a i).mem.coeFn_toLp).trans (a i).mean⟩
  let W := P.prodField t
  let V (z : P.W.Ω × P.W.Ω) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i => Real.sqrt (1-p) * W (varSupResidual p (c i)) z)
  have hW := varSup_prod_field P h t
  have hV : Measurable V :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => measurable_const.mul (hW.measurable_coord _))
  obtain ⟨g, hg, hgpush, hsum, hpair⟩ :=
    varSup_gaussian_split hW hp c B.b B.orthonormal (top_unique B.dense) hν
  have hzero : ∀ᵐ z ∂P.W.μ, P.W.W 0 z = 0 := by
    simpa using varSup_gaussian_linear P.W.isonormal (0 : Lp ℝ 2 μ) 0 0 0
  have hzero' : ∀ᵐ z ∂(P.tilt t).prod P.W.μ, P.W.W 0 z.2 = 0 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hzero
  refine ⟨g, V, hg, hV, hgpush, ?_, hpair⟩
  filter_upwards [hsum, hzero'] with z hsz hz
  change WithLp.toLp 2 (fun i => W (WithLp.toLp 2 (c i, 0)) z) = g (O z) + V z at hsz
  rw [← hsz]
  apply PiLp.ext
  intro i
  change P.Y t (a i).x z.1 = P.Y t (a i).x z.1 + P.W.W 0 z.2
  rw [hz, add_zero]

end RieszChaos.ProofsB
