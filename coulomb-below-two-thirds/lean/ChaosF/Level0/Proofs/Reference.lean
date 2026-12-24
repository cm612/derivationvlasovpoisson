module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic

@[expose] public section

namespace ChaosF.Proofs
open MeasureTheory
universe u

theorem ref_position_difference_proof {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (x v F : ℝ → V) (hx : ∀ u, HasDerivAt x (v u) u) (hv : ∀ u, HasDerivAt v (F u) u) (hF : Continuous F)
    (E : ℝ → ℝ → V) (hE : ∀ s, Continuous (E s)) (s s' t : ℝ) :
    (x s' + (t - s') • v s' + ∫ u in s'..t, (t - u) • E s' u) -
        (x s + (t - s) • v s + ∫ u in s..t, (t - u) • E s u) =
      (∫ u in s..s', (t - u) • (F u - E s u)) + ∫ u in s'..t, (t - u) • (E s' u - E s u) := by
  let X := fun u => x u+(t-u)•v u
  have hd (u : ℝ) : HasDerivAt X ((t-u)•F u) u := by
    have h1 : HasDerivAt (fun y : ℝ=>t-y) (-1) u := by simpa [Pi.sub_def, id_def] using (hasDerivAt_const u t).sub (hasDerivAt_id u)
    have h2 := (hx u).add (h1.smul (hv u))
    simpa [X,Pi.add_def,Pi.smul_def,add_assoc,add_left_comm,add_comm] using h2
  have hc : Continuous (fun u=> (t-u)•F u) := (continuous_const.sub continuous_id).smul hF
  have hi : (∫ u in s..s', (t-u)•F u) = X s' - X s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>hd u) (hc.intervalIntegrable _ _)
  have he (r a b : ℝ) : IntervalIntegrable (fun u => (t-u)•E r u) volume a b :=
    ((continuous_const.sub continuous_id).smul (hE r)).intervalIntegrable _ _
  simp_rw [smul_sub]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (he s s s'),
    intervalIntegral.integral_sub (he s' s' t) (he s s' t),hi]
  rw [←intervalIntegral.integral_add_adjacent_intervals (he s s s') (he s s' t)]
  dsimp [X]
  abel

end ChaosF.Proofs
