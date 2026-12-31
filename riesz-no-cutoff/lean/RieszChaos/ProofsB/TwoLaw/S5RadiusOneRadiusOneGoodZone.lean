module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S5.RadiusOne.RadiusOneGoodZone
public import RieszChaos.ProofsB.TwoLaw.S5FiniteStepS5FiniteStepGeom01

/-! Version for two laws of
`RieszChaos.ProofsB.S5.RadiusOne.RadiusOneGoodZone`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.M2RadiusOne

open RieszChaos
open RieszChaos.ProofsB.S7

theorem fiberX_differentiableAt_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} {N : ℕ} {i j : Fin N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : GPath α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hij : i ≠ j) (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (Z : Config N)
    (z : Phase) :
    DifferentiableAt ℝ (fiberX α χ row flow n s N i j u Z) z := by
  have hbpos : 0 < signBPrime row N := signBPrime_pos' row hN
  have hhpos : 0 < signH row N := signH_pos'' row hN
  obtain ⟨H, _⟩ := testedFamily_step_inputs_all_gen (α := α) (T := T) (f := f)
    (Φ := flow.Φ) (χ := χ) hα hχ hf flow.characteristic hrow hd hdα hN hs hT
    n i j j Z (Or.inr rfl)
  let Γ : Phase → Phase := scaledPath (signBPrime row N) (signH row N)
    (testedFamily α χ row flow.Φ n s N i j j Z n) u
  have hcd : ContDiff ℝ (1 : ℕ∞) Γ := by
    simpa [Γ] using (H n).contDiff u hu
  have hΓdiff : DifferentiableAt ℝ Γ (scalePhase (signBPrime row N) (signH row N) z) :=
    hcd.differentiable (by simp) _
  have hEq : ∀ z' : Phase,
      fiberX α χ row flow n s N i j u Z z' =
        signBPrime row N • position
          (Γ (scalePhase (signBPrime row N) (signH row N) z')) := by
    intro z'
    simpa [Γ] using RieszChaos.ProofsB.S5TwoPreimage.fiberX_eq_scaledPosition_testedFamily
      (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
      hij hN u Z z'
  have hFD := RieszChaos.ProofsB.S5TwoPreimage.hasFDerivAt_fiberX_of_scaledPath
    (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j) (u := u) (Z := Z)
    hEq hΓdiff.hasFDerivAt
  exact hFD.differentiableAt

theorem fiberX_x_section_differentiableAt_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} {N : ℕ} {i j : Fin N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : GPath α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hij : i ≠ j) (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (Z : Config N)
    (z : Phase) :
    DifferentiableAt ℝ
      (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
      (position z) := by
  have hFD := fiberX_differentiableAt_gen (flow := flow) (s := s) (N := N) (i := i)
    (j := j) hα hχ hf hrow hd hdα hN hij hs hT n hu Z z
  have hmap : HasFDerivAt (fun x' : Pos => (x', velocity z))
      (ContinuousLinearMap.inl ℝ Pos Pos) (position z) :=
    hasFDerivAt_prodMk_left (position z) (velocity z)
  exact (hFD.hasFDerivAt.comp (position z) hmap).differentiableAt

theorem fiberX_v_section_differentiableAt_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} {N : ℕ} {i j : Fin N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : GPath α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hij : i ≠ j) (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (Z : Config N)
    (z : Phase) :
    DifferentiableAt ℝ
      (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
      (velocity z) := by
  have hFD := fiberX_differentiableAt_gen (flow := flow) (s := s) (N := N) (i := i)
    (j := j) hα hχ hf hrow hd hdα hN hij hs hT n hu Z z
  have hmap : HasFDerivAt (fun v' : Pos => (position z, v'))
      (ContinuousLinearMap.inr ℝ Pos Pos) (velocity z) :=
    hasFDerivAt_prodMk_right (position z) (velocity z)
  exact (hFD.hasFDerivAt.comp (velocity z) hmap).differentiableAt

end RieszChaos.ProofsB.M2RadiusOne
