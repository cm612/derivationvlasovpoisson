module
public import ChaosF.Section6.Proofs.InitialScales

@[expose] public section
namespace ChaosF.Proofs
open ChaosF.S6 MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem initial_p_tau (N : ℕ) (hN : 1 ≤ N) : 1 ≤ likelihoodScale N*scTau N := by
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold likelihoodScale scTau powScale
  rw [←Real.rpow_add hx]
  exact Real.one_le_rpow h1 (by norm_num [eta])

theorem initial_final_savings (c d : ℝ) (hc : 0 < c) (hd : 0 ≤ d) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      d*((N:ℝ)^(-c)*(likelihoodScale N*scTau N) + (N:ℝ)^(-0.1:ℝ) + (N:ℝ)^(-0.1:ℝ)) +
        (N:ℝ)^(-0.1:ℝ) ≤ (N:ℝ)^(-c')*(likelihoodScale N*scTau N) := by
  let c' := min (c/2) (0.05:ℝ)
  have hc' : 0 < c' := lt_min (half_pos hc) (by norm_num)
  obtain ⟨N₀,h₀⟩ := RepulsiveChaos.rpow_threshold_nat c' (3*d+1) hc'
  refine ⟨c',hc',max 2 N₀,?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by omega
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hc1 : 2*c' ≤ c := by unfold c'; linarith [min_le_left (c/2) (0.05:ℝ)]
  have hc2 : 2*c' ≤ 0.1 := by unfold c'; linarith [min_le_right (c/2) (0.05:ℝ)]
  have hpt := initial_p_tau N hN1
  let X := (N:ℝ)^(-2*c')*(likelihoodScale N*scTau N)
  have hX : 0 ≤ X := mul_nonneg (by positivity) (by linarith)
  have hA : (N:ℝ)^(-c)*(likelihoodScale N*scTau N) ≤ X :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by linarith)
  have hB : (N:ℝ)^(-0.1:ℝ) ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (-0.1:ℝ) ≤ -2*c')).trans (le_mul_of_one_le_right (by positivity) hpt)
  calc
    _ ≤ d*(X+X+X)+X := add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA hB) hB) hd) hB
    _ = (3*d+1)*X := by ring
    _ ≤ (N:ℝ)^c'*X := mul_le_mul_of_nonneg_right (h₀ N (by omega)) hX
    _ = _ := by unfold X; rw [←mul_assoc,←Real.rpow_add hx]; congr 2; ring

theorem initial_confidence_absorb (N : ℕ) (hN : 1 ≤ N) (a D : ℝ) (hD : 0 ≤ D) :
    ENNReal.ofReal D * ENNReal.ofReal (Real.exp (-(a+D)*likelihoodScale N)) ≤
      ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow hx (by norm_num [eta])
  rw [←ENNReal.ofReal_mul hD]
  apply ENNReal.ofReal_le_ofReal
  have hDexp : D ≤ Real.exp (D*likelihoodScale N) :=
    (by linarith [Real.add_one_le_exp D] : D ≤ Real.exp D).trans
      (Real.exp_le_exp.mpr (le_mul_of_one_le_right hD hp))
  calc
    _ ≤ Real.exp (D*likelihoodScale N)*Real.exp (-(a+D)*likelihoodScale N) :=
      mul_le_mul_of_nonneg_right hDexp (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring
end ChaosF.Proofs
