module

public import RieszChaos.ProofsB.VarSup.GaussianEndpoint
public import RieszChaos.ProofsB.VarSup.GaussianShiftLaw
public import RieszChaos.ProofsB.VarSup.ProjectionCut
public import RieszChaos.ProofsB.VarSup.ProjectionProd
public import RieszChaos.ProofsB.VarSup.ProjectionTwo

/-! # Bounding the Gaussian TV distance by a finite cylinder (TeX 677–731) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory ProbabilityTheory
open scoped InnerProduct

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- Use the same clipped overlap as on the particle side. The observed
law under the starting tilt carries the shifted covariance, while
under the terminal tilt the residual is independent of the observation. -/
theorem varSup_projection_gaussian_cut (P : VarSupExperiment hf) (h : P.Joint)
    {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (s t : processTimeInterval T) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    (hH : ∀ x, 0 ≤ H x) {K : ℝ} (hK : 0 < K) :
    letI := P.W.mΩ
    letI := P.D.finiteMeasure
    ∀ (B : CountableCentredBasis (vlasovMeasure f 0))
      (A : centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0)),
    (∀ x : centredL2 (vlasovMeasure f 0),
      (A x : Lp ℝ 2 (vlasovMeasure f 0)) = (P.D.Ufam t s * (P.D.Ufam t s)†) x) →
    ∀ {ρ ν : Measure (ℕ → ℝ)}, GaussianCoordinateLaw B.b (1 + p • (A - 1)) ρ →
      GaussianCoordinateLaw B.b 1 ν →
    let G (r : ℝ) := (multivariateGaussian 0 (varSupTestGram a)).map (fun x => Real.sqrt r • x)
    |tvDistPaper ρ ν - ∫ u, max ((∫ v, H (u+v) ∂G (1-p)) - 1) 0 ∂G p| ≤
      1 + (∫ x, H x ∂multivariateGaussian 0 (varSupTestGram a)) -
        2 * ∫ z, min (min (Real.exp (-P.logL s z))
          (Real.exp (-P.logL t z) * H (P.field a t z))) K ∂P.W.μ := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := P.D.finiteMeasure
  let _ := (varSup_cylinder_tilt P s).2.2.2
  let _ := (varSup_cylinder_tilt P t).2.2.2
  intro B A hA ρ ν hρ hν G
  let _ := hν.1
  let : IsProbabilityMeasure (G (1 - p)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let O := fun z i => P.prodField t (varSupObserved p (B.b i)) z
  have hO : Measurable O := Measurable.of_eval fun i =>
    (varSup_prod_field P h t).measurable_coord _
  have hs : ((P.tilt s).prod P.W.μ).map O = ρ :=
    varSup_gaussian_shift_law P h s t hp B A hA hρ
  obtain ⟨g,V,hg,hV,hgmap,hX,hpair⟩ := varSup_gaussian_endpoint P h t hp a B hν
  let L := fun u z => Real.exp (-P.logL u z)
  have hL (u) : AEMeasurable (L u) P.W.μ :=
    (varSup_cylinder_tilt P u).2.1.aestronglyMeasurable.aemeasurable
  have ht := varSup_cylinder_field_meas P a t
  have hfst : MeasurePreserving Prod.fst (P.W.μ.prod P.W.μ) P.W.μ := measurePreserving_fst
  have hbound := varSup_projection_two (μ := P.W.μ.prod P.W.μ)
    (fun z => L s z.1) (fun z => L t z.1)
    ((hL s).comp_quasiMeasurePreserving hfst.quasiMeasurePreserving)
    ((hL t).comp_quasiMeasurePreserving hfst.quasiMeasurePreserving)
    (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    ((P.tilt s).prod P.W.μ) ((P.tilt t).prod P.W.μ)
    (varSup_projection_prod (hL s)) (varSup_projection_prod (hL t))
    (ν := ν) (η := G (1-p)) O hO V hV g hg (fun z => P.field a t z.1)
    (ht.comp measurable_fst) hX hpair H
  have hsum : (∫ z, H (P.field a t z.1) ∂(P.tilt t).prod P.W.μ) =
      ∫ x, H x ∂multivariateGaussian 0 (varSupTestGram a) := by
    rw [varSup_projection_fst_integral (ν := P.W.μ)
      (g := fun z => H (P.field a t z)) (H.continuous.measurable.comp ht).aemeasurable,
      ← integral_map ht.aemeasurable H.continuous.aestronglyMeasurable,
      varSup_cylinder_smooth P h a t]
  let R := fun z => L t z * H (P.field a t z)
  have hR : AEMeasurable R P.W.μ :=
    (hL t).mul (H.continuous.measurable.comp ht).aemeasurable
  have hcut := varSup_projection_overlap (varSup_cylinder_tilt P s).2.1 hR
    (fun _ => (Real.exp_pos _).le)
    (fun _ => mul_nonneg (Real.exp_pos _).le (hH _)) hK
  have hmin := varSup_projection_fst_integral (ν := P.W.μ) ((hL s).min hR)
  rw [hs, hgmap, hsum, hmin] at hbound
  exact hbound.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hcut (by norm_num)) _)

end RieszChaos.ProofsB
