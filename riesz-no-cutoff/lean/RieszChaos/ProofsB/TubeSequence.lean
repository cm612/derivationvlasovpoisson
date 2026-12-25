module

public import RieszChaos.ProofsB.AssemblyAux

/-!
# A total sequence of tube test families

`GaussianTubeData.family` exists only for `m ≥ m₀`.  For sequence-level
statements (CLT, pathwise comparison, quadratic loss) we package a total
family at every `m`, using the empty family below `m₀`.  All structural
properties hold for every `N`; the tube lower bound holds once
`m ≥ m₀`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

noncomputable section

/-- A tube test family at a given `m`, with all pointwise bounds and the
conditional tube lower bound. -/
structure GaussianTubeFamilyData {T : ℝ} {f : ℝ → Phase → ℝ}
    {D : LinearisedPropagatorData 2 T f} [IsFiniteMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) (m : ℕ) where
  l : ℕ
  φ : Fin l → Phase → ℝ
  hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)
  hl : (l : ℝ) ≤ Gd.C6 * (m : ℝ) ^ 6
  horth : Orthonormal ℝ
    (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a))
  hCb3 : ∀ a : Fin l, IsCbBound 3 (φ a) (Gd.Cj 3 * (m : ℝ) ^ 6)
  hCb1 : ∀ a : Fin l,
    IsCbOneBound (φ a) (2 * (Gd.Cj 1 * (m : ℝ) ^ 4))
  hlow : Gd.m0 ≤ m → ∀ (choice : TubeOperatorChoice) (t : ℝ),
    smallTubeStart m ≤ t → t ≤ Gd.tStar →
    Gd.c * t * Real.log (m : ℝ) ≤
      tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam choice t)
        (fun a : Fin l =>
          centredTestClass (vlasovMeasure f 0) (φ a) (hφ a))

/-- The total tube family at `m`: the tube-lemma witness above `m₀`, and the
empty family below it. -/
noncomputable def gaussianTubeFamilyData {T : ℝ} {f : ℝ → Phase → ℝ}
    {D : LinearisedPropagatorData 2 T f} [IsFiniteMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) (m : ℕ) :
    GaussianTubeFamilyData Gd m := by
  classical
  by_cases hm : Gd.m0 ≤ m
  · have h := gaussianTubeData_family_bounds Gd hm
    let l := Classical.choose h
    let h1 := Classical.choose_spec h
    let φ := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let hφ := Classical.choose h2
    have h3 : (l : ℝ) ≤ Gd.C6 * (m : ℝ) ^ 6 ∧
        Orthonormal ℝ
          (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) ∧
        (∀ a : Fin l, IsCbBound 3 (φ a) (Gd.Cj 3 * (m : ℝ) ^ 6)) ∧
        (∀ a : Fin l, IsCbOneBound (φ a) (2 * (Gd.Cj 1 * (m : ℝ) ^ 4))) ∧
        ∀ (choice : TubeOperatorChoice) (t : ℝ),
          smallTubeStart m ≤ t → t ≤ Gd.tStar →
          Gd.c * t * Real.log (m : ℝ) ≤
            tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam choice t)
              (fun a : Fin l =>
                centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) :=
      Classical.choose_spec h2
    exact ⟨l, φ, hφ, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, fun _ => h3.2.2.2.2⟩
  · let φ0 : Fin 0 → Phase → ℝ := fun a => Fin.elim0 a
    have hφ0 : ∀ a : Fin 0, IsCentredTest (vlasovMeasure f 0) (φ0 a) :=
      fun a => Fin.elim0 a
    have horth0 : Orthonormal ℝ
        (fun a : Fin 0 => centredTestClass (vlasovMeasure f 0) (φ0 a) (hφ0 a)) := by
      rw [orthonormal_iff_ite]
      intro i
      exact Fin.elim0 i
    have hl0 : ((0 : ℕ) : ℝ) ≤ Gd.C6 * (m : ℝ) ^ 6 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      simpa using mul_nonneg (le_of_lt Gd.hC6) (pow_nonneg hm0 6)
    exact
      { l := 0
        φ := φ0
        hφ := hφ0
        hl := hl0
        horth := horth0
        hCb3 := fun a => Fin.elim0 a
        hCb1 := fun a => Fin.elim0 a
        hlow := fun hm' => (hm hm').elim }

/-- The total family along the headline sequence `m(N) = max 2 ⌊N^{1/500}⌋`. -/
noncomputable def gaussianHeadlineFamily {T : ℝ} {f : ℝ → Phase → ℝ}
    {D : LinearisedPropagatorData 2 T f} [IsFiniteMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) (N : ℕ) :
    GaussianTubeFamilyData Gd (gaussianHeadlineM N) :=
  gaussianTubeFamilyData Gd (gaussianHeadlineM N)

/-- The `GaussPLTestFamily` packaged from the headline tube family. -/
noncomputable def gaussianHeadlineTestFamily {T : ℝ} {f : ℝ → Phase → ℝ}
    {D : LinearisedPropagatorData 2 T f} [IsFiniteMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) (N : ℕ) :
    GaussPLTestFamily (vlasovMeasure f 0) gaussianHeadlineM (Gd.Cj 3) N
      (gaussianHeadlineFamily Gd N).l where
  φ := (gaussianHeadlineFamily Gd N).φ
  hφ := (gaussianHeadlineFamily Gd N).hφ
  horth := (gaussianHeadlineFamily Gd N).horth
  hCb := (gaussianHeadlineFamily Gd N).hCb3

end

end RieszChaos
