module

public import RieszChaos.Estimates.SignDefsPart1
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Bilinear cross-product calculus helpers for `Q_l`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators

namespace RieszChaos

noncomputable def crossPosLeftL (u : Pos) : Pos →L[ℝ] Pos :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => crossPos u v
      map_add' := by
        intro a b
        ext i
        fin_cases i <;> simp [crossPos_apply] <;> ring
      map_smul' := by
        intro c a
        ext i
        fin_cases i <;> simp [crossPos_apply] <;> ring }

noncomputable def crossPosRightL (v : Pos) : Pos →L[ℝ] Pos :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => crossPos u v
      map_add' := by
        intro a b
        ext i
        fin_cases i <;> simp [crossPos_apply] <;> ring
      map_smul' := by
        intro c a
        ext i
        fin_cases i <;> simp [crossPos_apply] <;> ring }

lemma crossPosLeftL_apply (u v : Pos) : crossPosLeftL u v = crossPos u v := rfl
lemma crossPosRightL_apply (v u : Pos) : crossPosRightL v u = crossPos u v := rfl

lemma curlSecond_crossPos (v : Pos) (p : Pos × Pos) :
    curlSecond (fun q : Pos × Pos => crossPos v q.2) p = (2 : ℝ) • v := by
  unfold curlSecond
  have hderiv : HasFDerivAt (fun q : Pos × Pos => crossPos v q.2)
      ((crossPosLeftL v).comp (ContinuousLinearMap.snd ℝ Pos Pos)) p :=
    (crossPosLeftL v).hasFDerivAt.comp p hasFDerivAt_snd
  rw [hderiv.fderiv]
  ext i
  fin_cases i <;> simp [sureBasis, crossPosLeftL, crossPos_apply] <;> ring

end RieszChaos
