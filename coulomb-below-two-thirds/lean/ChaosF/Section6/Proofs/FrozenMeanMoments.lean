module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory
open scoped RealInnerProductSpace

local notation "X" => EuclideanSpace ℝ (Fin 3)

/-- The vanishing coordinate-product moments of the fine force imply
the continuous multilinear moment condition used by Taylor cancellation. -/
theorem frozen_multilinear_moment (D : X → X) (hD : Continuous D)
    (hcs : HasCompactSupport D) (j : ℕ)
    (hcoord : ∀ w : Fin j → X, ∫ x, (∏ i, inner ℝ (w i) x) • D x = 0)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => X) ℝ) :
    ∫ x, L (fun _ => x) • D x = 0 := by
  classical
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let a (r : Fin j → Fin 3) : ℝ := L (fun i => b (r i))
  let P (r : Fin j → Fin 3) (x : X) : ℝ := ∏ i, inner ℝ (b (r i)) x
  have hexp (x : X) : L (fun _ => x) = ∑ r : Fin j → Fin 3, a r * P r x := by
    calc
      _ = L (fun _ => ∑ k : Fin 3, inner ℝ (b k) x • b k) := by
        exact congrArg L (funext fun _ => (b.sum_repr' x).symm)
      _ = ∑ r : Fin j → Fin 3, L (fun i => inner ℝ (b (r i)) x • b (r i)) :=
        L.map_sum (g := fun _ k => inner ℝ (b k) x • b k)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        rw [L.map_smul_univ]
        exact mul_comm _ _
  have hPc (r : Fin j → Fin 3) : Continuous (P r) :=
    continuous_finsetProd _ fun i _ => continuous_const.inner continuous_id
  have hterm (r : Fin j → Fin 3) :
      Integrable (fun x : X => a r • (P r x • D x)) := by
    change Integrable ((fun _ : X => a r) • (P r • D)) volume
    exact (continuous_const.smul ((hPc r).smul hD)).integrable_of_hasCompactSupport (μ := volume)
      (HasCompactSupport.smul_left (HasCompactSupport.smul_left hcs))
  calc
    _ = ∫ x, ∑ r : Fin j → Fin 3, a r • (P r x • D x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change (L (fun _ => x)) • D x = _
        rw [hexp,Finset.sum_smul]
        simp only [mul_smul]
    _ = ∑ r : Fin j → Fin 3, ∫ x, a r • (P r x • D x) :=
      integral_finsetSum _ fun r _ => hterm r
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      rw [integral_smul,show (∫ x, P r x • D x) = 0 from hcoord (fun i => b (r i)),smul_zero]

end ChaosF.S6
