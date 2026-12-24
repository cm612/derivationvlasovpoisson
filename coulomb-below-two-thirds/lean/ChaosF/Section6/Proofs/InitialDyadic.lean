module
public import ChaosF.Section6.Proofs.FrozenMajorant

@[expose] public section
namespace ChaosF.Proofs
open Finset ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem initial_dyadic_sum (ε ρ : ℝ) (hε : 0 < ε) (k : ℕ)
    (hk : ε*2^k/2 ≤ ρ) : ∑ j ∈ range (k+1), min ρ (ε*2^j) ≤ 4*ρ := by
  have hgeom (k : ℕ) : ∑ j ∈ range (k+1), (2:ℝ)^j = 2*2^k-1 := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [sum_range_succ,ih,pow_succ]; ring
  calc
    _ ≤ ∑ j ∈ range (k+1), ε*2^j := sum_le_sum fun j _ => min_le_right _ _
    _ = ε*(2*2^k-1) := by rw [←mul_sum,hgeom]
    _ ≤ 4*ρ := by linarith

end ChaosF.Proofs
