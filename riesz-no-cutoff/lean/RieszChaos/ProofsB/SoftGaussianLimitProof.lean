module

public import RieszChaos.Soft.GaussianApproxDefs
public import RieszChaos.ProofsB.BrownianExistence

/-!
# Assembly of `exists_softGaussianLimit` (`Soft/GaussianApprox.lean`)

This module proves the existence of the joint Gaussian limit model of Theorem 19:
`ProofsB.nonempty_softGaussianLimit_of_continuousOn` constructs independent standard
Brownian motions on a product Wiener space (using the proved module
`ProofsB.BrownianExistence`) and continuous paths realising `t ↦ B(2 β(t))` and
`u ↦ κ u + B̃(2κ u)`, using only continuity of `β` on `[0,T]`.

The frozen root in `Soft.GaussianApprox` applies this generic constructor to
`softBeta f`, using `continuousOn_softBeta` from `Soft.Coefficient`.
-/

@[expose] public section

/-! ## Assembly of `exists_softGaussianLimit` -/

namespace RieszChaos.ProofsB

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

/-- The first continuous path `t ↦ w(toNNReal (2 β t))` on `[0,T]`, for continuous `β`. -/
noncomputable def softPathFirst (β : ℝ → ℝ) {T : ℝ}
    (hβ : ContinuousOn β (softTimeInterval T)) (w : C(ℝ≥0, ℝ)) :
    C(softTimeInterval T, ℝ) where
  toFun t := w (Real.toNNReal (2 * β t.1))
  continuous_toFun := by
    have hβ' : Continuous fun t : softTimeInterval T => β t.1 :=
      continuousOn_iff_continuous_domRestrict.mp hβ
    exact w.continuous.comp (continuous_real_toNNReal.comp (continuous_const.mul hβ'))

/-- The second continuous path `u ↦ κ u + w(toNNReal (2 κ u))` on `[0,M]`. -/
noncomputable def softPathSecond (κ : ℝ) {M : ℝ} (w : C(ℝ≥0, ℝ)) :
    C(softTimeInterval M, ℝ) where
  toFun u := κ * u.1 + w (Real.toNNReal (2 * κ * u.1))
  continuous_toFun := by
    have h1 : Continuous fun u : softTimeInterval M => κ * u.1 := by fun_prop
    have h2 : Continuous fun u : softTimeInterval M => 2 * κ * u.1 := by fun_prop
    exact Continuous.add h1 (w.continuous.comp (continuous_real_toNNReal.comp h2))

/-- **Existence of the Gaussian limit model from continuity of `β` alone.**  For every
continuous `β` on `[0,T]`, every `κ : ℝ` and `T, M > 0`, there is a probability space with
two independent standard Brownian motions and continuous paths realising
`t ↦ B(2β(t))` and `u ↦ κ u + B̃(2κ u)` almost surely.  No positivity of `β` or `κ` is
needed, because `Real.toNNReal` is continuous and the path identities hold definitionally. -/
theorem nonempty_softGaussianLimit_of_continuousOn
    {β : ℝ → ℝ} {κ T M : ℝ}
    (hβ : ContinuousOn β (softTimeInterval T)) (_hT : 0 < T) (_hM : 0 < M) :
    Nonempty (SoftGaussianLimit β κ T M) := by
  obtain ⟨μW, hprobW, hB⟩ := Wiener.exists_brownian
  have hprob : IsProbabilityMeasure (μW.prod μW) := by
    refine ⟨?_⟩
    rw [← Set.univ_prod_univ, Measure.prod_prod]
    simp [hprobW.measure_univ]
  have hBf : IsBrownianReal
      (fun (t : ℝ≥0) (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) => ω.1 t) (μW.prod μW) :=
    @Wiener.isBrownianReal_fst_prod μW hprobW hB
  have hBs : IsBrownianReal
      (fun (t : ℝ≥0) (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) => ω.2 t) (μW.prod μW) :=
    @Wiener.isBrownianReal_snd_prod μW hprobW hB
  have hind : softIndependentBrownian
      (fun (t : ℝ≥0) (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) => ω.1 t)
      (fun (t : ℝ≥0) (ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) => ω.2 t) (μW.prod μW) :=
    @Wiener.indepFun_fst_snd_prod μW hprobW
  refine ⟨{
    Ω := C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)
    mΩ := inferInstance
    μ := μW.prod μW
    prob := hprob
    B := fun t ω => ω.1 t
    Btilde := fun t ω => ω.2 t
    brownian_B := hBf
    brownian_Btilde := hBs
    independent := hind
    pathFirst := fun ω => softPathFirst β hβ ω.1
    pathSecond := fun ω => softPathSecond κ ω.2
    measurable_pair := ?_
    ae_pathFirst := ?_
    ae_pathSecond := ?_ }⟩
  · refine Measurable.prodMk ?_ ?_
    · rw [ContinuousMap.measurable_iff_eval]
      intro t
      show Measurable (fun a : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) =>
        a.1 (Real.toNNReal (2 * β t.1)))
      exact (ContinuousMap.measurable_eval (X := ℝ≥0) (Y := ℝ)
        (Real.toNNReal (2 * β t.1))).comp measurable_fst
    · rw [ContinuousMap.measurable_iff_eval]
      intro u
      show Measurable (fun a : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) =>
        κ * u.1 + a.2 (Real.toNNReal (2 * κ * u.1)))
      have heval : Measurable (fun ω : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) =>
          ω.2 (Real.toNNReal (2 * κ * u.1))) :=
        (ContinuousMap.measurable_eval (X := ℝ≥0) (Y := ℝ)
          (Real.toNNReal (2 * κ * u.1))).comp measurable_snd
      exact measurable_const.add heval
  · exact Filter.Eventually.of_forall fun ω => fun t => rfl
  · exact Filter.Eventually.of_forall fun ω => fun u => rfl

/-- Non-vacuity witness: the degenerate zero coefficient gives a Gaussian limit model
(standard Brownian motions with constant zero paths on both intervals). -/
theorem nonempty_softGaussianLimit_zero :
    Nonempty (SoftGaussianLimit (fun _ => 0) 0 1 1) :=
  nonempty_softGaussianLimit_of_continuousOn continuousOn_const (by norm_num) (by norm_num)

end RieszChaos.ProofsB
