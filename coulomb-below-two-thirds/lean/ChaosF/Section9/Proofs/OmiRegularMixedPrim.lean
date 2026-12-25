module

public import ChaosF.Section9.Proofs.OmiRegularMeas

/-! # A primitive for the mixed force of a fixed set -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set MeasureTheory Classical

theorem omi_regular_mixed_prim {N : ℕ} (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ)
    (Z : ℝ → Config N) (hZ : E.Solution Z) (U : Finset (Fin N)) (a b : ℝ) :
    let F := fun u => ∑ i ∈ U, ∑ j ∈ Finset.univ.filter
      (fun j => j ∉ U ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ dm N),
        charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖
    (∫ u in a..b, F u) = (∫ u in (0:ℝ)..b, F u) - (∫ u in (0:ℝ)..a, F u) := by
  intro F
  have hF (x y : ℝ) : IntervalIntegrable F volume x y :=
    omi_regular_meas E Z hZ x y U Finset.univ (fun _ j => j ∉ U)
      (fun r d : ℝ => r ≤ d) (measurableSet_Iic (a := dm N))
      (fun u i j => charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖)
      (omi_regular_F_cont hN E hζ Z hZ)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF 0 a) (hF a b), add_sub_cancel_left]

end ChaosF.Proofs
