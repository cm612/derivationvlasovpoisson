module

public import RieszChaos.ProofsB.VarSup.ShiftBasis
public import RieszChaos.ProofsB.VarSup.ShiftGaussian
public import RieszChaos.ProofsB.VarSup.ShiftWeak
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RieszChaos.ProofsB

/-- A norm limit of covariance operators must be the identity when their Gaussian
coordinate laws converge in total variation to the identity law. -/
theorem varSup_shift_identify {μ : Measure Phase} [IsFiniteMeasure μ]
    (B : CountableCentredBasis μ) (A : ℕ → centredL2 μ →L[ℝ] centredL2 μ)
    (C : centredL2 μ →L[ℝ] centredL2 μ)
    (ν : ℕ → Measure (ℕ → ℝ)) (η : Measure (ℕ → ℝ))
    (hν : ∀ n, GaussianCoordinateLaw B.b (A n) (ν n))
    (hη : GaussianCoordinateLaw B.b 1 η)
    (hlim : Tendsto A atTop (𝓝 C))
    (htv : Tendsto (fun n => tvDistPaper (ν n) η) atTop (𝓝 0)) :
    C = 1 := by
  apply varSup_shift_basis B
  intro J
  let S : ℕ → Matrix J J ℝ := fun n => covMatrix B.b (A n) J
  let Q : Matrix J J ℝ := covMatrix B.b C J
  let I : Matrix J J ℝ := covMatrix B.b 1 J
  have hS (n : ℕ) : (S n).PosSemidef := covMatrix_posSemidef _ _ (hν n).2.1 J
  have hI : I.PosSemidef := covMatrix_posSemidef _ _ hη.2.1 J
  have hentry (i j : J) : Tendsto (fun n => S n i j) atTop (𝓝 (Q i j)) :=
    varSup_shift_covMatrix_tendsto B A C hlim J i j
  have hQ : Q.PosSemidef := by
    have hmat : Tendsto S atTop (𝓝 Q) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hentry i j
    have hclosed : IsClosed {D : Matrix J J ℝ | D.PosSemidef} :=
      isClosed_setOfPred_posSemidef
    exact hclosed.mem_of_tendsto hmat (Eventually.of_forall hS)
  let e := EuclideanSpace.equiv J ℝ
  let f : (ℕ → ℝ) → EuclideanSpace ℝ J := e.symm ∘ J.restrict
  have hf : Measurable f := e.symm.continuous.measurable.comp (Finset.measurable_restrict J)
  let gaussian (D : Matrix J J ℝ) : ProbabilityMeasure (EuclideanSpace ℝ J) :=
    ⟨multivariateGaussian 0 D, inferInstance⟩
  haveI (n : ℕ) : IsProbabilityMeasure (ν n) := (hν n).1
  haveI : IsProbabilityMeasure η := hη.1
  let mapped (ρ : Measure (ℕ → ℝ)) [IsProbabilityMeasure ρ] :
      ProbabilityMeasure (EuclideanSpace ℝ J) :=
    ⟨ρ.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩
  have hmapped (D : centredL2 μ →L[ℝ] centredL2 μ) (ρ : Measure (ℕ → ℝ))
      [IsProbabilityMeasure ρ] (hρ : GaussianCoordinateLaw B.b D ρ) :
      mapped ρ = gaussian (covMatrix B.b D J) := by
    apply Subtype.ext
    change ρ.map (e.symm ∘ J.restrict) = multivariateGaussian 0 (covMatrix B.b D J)
    rw [← Measure.map_map e.symm.continuous.measurable (Finset.measurable_restrict J)]
    change (ρ.map (fun x : ℕ → ℝ => fun i : J => x (i : ℕ))).map e.symm = _
    rw [hρ.2.2 J, Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    have he : (e.symm ∘ e : EuclideanSpace ℝ J → EuclideanSpace ℝ J) = id :=
      funext e.symm_apply_apply
    rw [he, Measure.map_id]
  have hweak := varSup_shift_weak ν η htv f hf
  change Tendsto (fun n => mapped (ν n)) atTop (𝓝 (mapped η)) at hweak
  have hseq : (fun n => mapped (ν n)) = (fun n => gaussian (S n)) :=
    funext fun n => hmapped _ _ (hν n)
  rw [hseq, hmapped _ _ hη] at hweak
  have hgauss : Tendsto (fun n => gaussian (S n)) atTop (𝓝 (gaussian Q)) :=
    varSup_shift_gaussian S Q hS hQ hentry
  have heq := tendsto_nhds_unique hgauss hweak
  exact varSup_shift_gaussian_covariance_eq hQ hI
    (congrArg (ProbabilityMeasure.toMeasure (Ω := EuclideanSpace ℝ J)) heq)

end RieszChaos.ProofsB
