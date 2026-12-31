module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import RieszChaos.ProofsB.S3.GoodRowDefs
public import RieszChaos.ProofsB.S4.S4Aux
public import RieszChaos.ProofsB.S4.S4GoodDefs
public import RieszChaos.ProofsB.S6.Integration
public import RieszChaos.ProofsB.S7.S7Core
public import RieszChaos.ProofsB.Sign.SignSwitchGeom


@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators


namespace RieszChaos.ProofsB.S7

open RieszChaos


def fiberGoodRow (α : ℝ) (T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (Z : Config N) (z : Phase) : Prop :=
  PredictionGoodRow 1 α T f χ row flow s N (Function.update Z j z)

structure m7rf_S5FiberInput (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (Z : Config N) where
  S : Set Phase
  measurable_good : MeasurableSet {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z}
  continuous_X : ContinuousOn (fiberX α χ row flow n s N i j u Z) S
  good_zone : ∀ z z' : Phase, fiberGoodRow α T f χ row flow n s N i j Z z →
    fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1 → z' ∈ S
  diff_x : ∀ z ∈ S,
    DifferentiableAt ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
      (position z)
  deriv_x_bound : ∀ z ∈ S,
    ‖fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
        (position z) - ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ)
  diff_v : ∀ z ∈ S,
    DifferentiableAt ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
      (velocity z)
  deriv_v_bound : ∀ z ∈ S,
    ‖fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
        (velocity z) - u • ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ) * u
  det_x_lower : ∀ z ∈ S,
    (1 / 2 : ℝ) ≤
      |(fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
        (position z)).det|
  det_v_lower : ∀ z ∈ S,
    u ^ 3 / 2 ≤
      |(fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
        (velocity z)).det|
  preimage_close_x : ∀ z z' : Phase,
    fiberGoodRow α T f χ row flow n s N i j Z z →
    fiberGoodRow α T f χ row flow n s N i j Z z' →
    velocity z = velocity z' → fiberX α χ row flow n s N i j u Z z =
      fiberX α χ row flow n s N i j u Z z' →
    ‖position z - position z'‖ ≤ (1 / 2 : ℝ) * signBPrime row N
  preimage_close_v : ∀ z z' : Phase,
    fiberGoodRow α T f χ row flow n s N i j Z z →
    fiberGoodRow α T f χ row flow n s N i j Z z' →
    position z = position z' → fiberX α χ row flow n s N i j u Z z =
      fiberX α χ row flow n s N i j u Z z' →
    ‖velocity z - velocity z'‖ ≤ (1 / 2 : ℝ) * (signBPrime row N / signH row N)

lemma m7rf_S5FiberInput.good_subset_S {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    {N : ℕ} {i j : Fin N} {u : ℝ} {Z : Config N}
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z) :
    {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z} ⊆ hS5.S := by
  intro z hz
  exact hS5.good_zone z z hz (by rw [fiberScaledDist_self]; norm_num)

end RieszChaos.ProofsB.S7
