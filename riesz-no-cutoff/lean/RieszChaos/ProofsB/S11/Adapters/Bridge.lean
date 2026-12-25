module

public import RieszChaos.ProofsB.S11.Weighted.Bounds
public import RieszChaos.ProofsB.S11Inputs

/-!
# Bridge between the S11 integrands and the fibre kernels of `M1S11`

The live `S11Input` fields are stated with `goodInd`, `derivFactor` and
`predRelPos` on full configurations; the `M1S11` estimate is stated with
`fiberGoodK` and `oneParticleMeasure`.  This module identifies the two
pointwise on the fibre `Function.update W j z`, and records the elementary
measurability and nonnegativity facts used by the adapters.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11.Adapters

open RieszChaos
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S11

/-- On the fibre `Function.update W j z`, the good-event indicator times the
derivative factor `u k_3 + k_2` of `S11Defs` equals the `M1S11` fibre kernel
`fiberGoodK` evaluated on the environment `W` and the fibre phase `z`. -/
lemma goodInd_mul_derivFactor_update_eq_fiberGoodK
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} (hij : i ≠ j) (u : ℝ) (W : Config N) (z : Phase) :
    goodInd α T f χ flow s N (Function.update W j z) *
        derivFactor row N u
          (predRelPos χ row flow n s N i j u (Function.update W j z)) =
      fiberGoodK α χ row flow n s N i j u W z := by
  classical
  -- `fiberGood` unfolds to the good event at `Function.update W j z`.
  have hgood_def : fiberGood α T f χ row flow n s N i j W z ↔
      PredictionGood 1 α T f χ flow s N (Function.update W j z) := Iff.rfl
  by_cases hG : PredictionGood 1 α T f χ flow s N (Function.update W j z)
  · have hGf : fiberGood α T f χ row flow n s N i j W z := hG
    have hgoodInd : goodInd α T f χ flow s N (Function.update W j z) = 1 := by
      simp [goodInd, hG]
    have hK : fiberGoodK α χ row flow n s N i j u W z =
        fiberKSum α χ row flow n s N i j u W z :=
      fiberGoodK_eq_of_mem (u := u) (Z := W) (z := z) hGf
    rw [hgoodInd, hK]
    -- Pointwise equality of the two profiles on the good fibre.
    have hYnorm : ‖predRelPos χ row flow n s N i j u
          (Function.update W j z)‖ = fiberRel α χ row flow n s N i j u W z := by
      have hFi : predictedPos α χ row flow n s N i j i u
            (Function.update W j z) = fiberTarget α χ row flow n s N i j u W :=
        fiberTarget_eq (α := α) (T := T) (f := f) (χ := χ) (row := row)
          (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
          hij u W z
      have hFj : predictedPos α χ row flow n s N i j j u
            (Function.update W j z) = fiberX α χ row flow n s N i j u W z := rfl
      unfold predRelPos fiberRel
      rw [← hFi, ← hFj]
      exact norm_sub_rev _ _
    have hrelGood : fiberRelGood α χ row flow n s N i j u W z =
        fiberRel α χ row flow n s N i j u W z :=
      fiberRelGood_eq_of_mem (u := u) (Z := W) (z := z) hGf
    have hKsingle : ∀ l : ℝ,
        truncKernel row N l (predRelPos χ row flow n s N i j u
            (Function.update W j z)) = fiberK l α χ row flow n s N i j u W z := by
      intro l
      unfold truncKernel fiberK
      rw [hrelGood, ← hYnorm]
      by_cases hle : ‖predRelPos χ row flow n s N i j u
          (Function.update W j z)‖ ≤ 2 * signRstar row N <;>
        simp [hle]
    unfold derivFactor fiberKSum
    rw [hKsingle 3, hKsingle 2]
    simp
  · have hGf : ¬ fiberGood α T f χ row flow n s N i j W z := hG
    have hgoodInd : goodInd α T f χ flow s N (Function.update W j z) = 0 := by
      simp [goodInd, hG]
    have hK : fiberGoodK α χ row flow n s N i j u W z = 0 :=
      fiberGoodK_eq_zero_of_not_mem (u := u) (Z := W) (z := z) hGf
    rw [hgoodInd, hK]
    ring

/-- `goodInd` is measurable once the good event is measurable. -/
lemma measurable_goodInd
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hgood_meas : MeasurableSet
      {Z : Config N | PredictionGood 1 α T f χ flow s N Z}) :
    Measurable (goodInd α T f χ flow s N) := by
  classical
  unfold goodInd
  exact Measurable.ite hgood_meas measurable_const measurable_const

/-- `goodInd` lies in `[0, 1]`. -/
lemma goodInd_mem_Icc
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} (Z : Config N) :
    0 ≤ goodInd α T f χ flow s N Z ∧
      goodInd α T f χ flow s N Z ≤ 1 := by
  classical
  unfold goodInd
  split_ifs <;> norm_num

lemma goodInd_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} (Z : Config N) :
    0 ≤ goodInd α T f χ flow s N Z :=
  (goodInd_mem_Icc Z).1

end RieszChaos.ProofsB.S11.Adapters
