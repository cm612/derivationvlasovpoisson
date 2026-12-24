module

public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs

/-- The distinct-source term has a smaller mass than the diagonal term. -/
theorem signed_tau_sq_le_g (N : ℕ) (hN : 2 ≤ N) : scTau N^2 ≤ gg N := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  unfold gg charge scTau scRf powScale
  rw [←Real.rpow_neg_one,←Real.rpow_mul_natCast hn.le,←Real.rpow_mul_natCast hn.le,
    ←Real.rpow_add hn,←Real.rpow_sub hn]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])

/-- Tuple masses before logarithmic factors. The second estimate contains
both diagonal and distinct-source classes, with their own correct number
of labels. The last two masses are the two restoration prices. -/
theorem signed_tuple_masses (N : ℕ) (hN : 2 ≤ N) :
    let n : ℝ := N
    let R := scRf N
    let τ := scTau N
    let q := charge N
    let B := q/R^2
    let J := τ*R^2
    let H := q*τ^2
    n^3*B*J*H = n*τ^3 ∧
      n^3*B*J*(H*gg N) = n*τ^3*gg N ∧
      n^4*B*J*H*H ≤ n*τ^3*gg N ∧
      n^4*B*J*J*H = n*τ^3*ff N ∧
      n^5*B*J*J*H*H = n*τ^5*ff N := by
  dsimp only
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hR,_,hτ,_,_⟩ := coarse_scale_bounds N hN
  have h1 : (N:ℝ)^3*(charge N/scRf N^2)*(scTau N*scRf N^2)*
      (charge N*scTau N^2) = N*scTau N^3 := by
    unfold charge
    field_simp [hn.ne',hR.ne']
  have h2 : (N:ℝ)^4*(charge N/scRf N^2)*(scTau N*scRf N^2)*
      (charge N*scTau N^2)*(charge N*scTau N^2) = N*scTau N^3*scTau N^2 := by
    unfold charge
    field_simp [hn.ne',hR.ne']
  refine ⟨h1,?_,?_,?_,?_⟩
  · rw [←mul_assoc,h1]
  · rw [h2]
    exact mul_le_mul_of_nonneg_left (signed_tau_sq_le_g N hN) (by positivity)
  · unfold ff charge
    field_simp [hn.ne',hR.ne']
  · unfold ff charge
    field_simp [hn.ne',hR.ne']

end ChaosF.S7
