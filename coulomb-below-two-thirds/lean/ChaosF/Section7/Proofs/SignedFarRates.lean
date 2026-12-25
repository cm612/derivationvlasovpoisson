module

public import ChaosF.Section7.RestartDefs

@[expose] public section
namespace ChaosF.S7
open S6

/-- The two uniform far-row Bernstein costs at the chosen splitting
radius, normalized by the impulse scale. -/
theorem signed_far_rate_margins {N : ℕ} (L : Restart N) (hL : L.Outer) (hN : 1 ≤ N) :
    let x : ℝ := N
    let y := x^(-0.09:ℝ)
    let p := likelihoodScale N
    let q := charge N
    let h := L.I.h
    Real.sqrt (p*q*h^2/y) ≤ L.sq*x^(-0.014634:ℝ) ∧
      p*q*h/y^2 ≤ L.sq*x^(-0.3294765:ℝ) := by
  let x : ℝ := N
  have hx : 1 ≤ x := by change (1:ℝ) ≤ (N:ℝ); exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hq : charge N = x^(-1:ℝ) := by simp [charge,x,Real.rpow_neg_one]
  have hh : L.I.h = x^(-0.219583:ℝ) := by rw [hL.1]; norm_num [sch1,powScale,eta,x]
  have hp : likelihoodScale N = x^(0.100315:ℝ) := by norm_num [likelihoodScale,eta,x]
  have hsq : L.sq = x^(-0.6097915:ℝ) := by
    rw [Restart.sq,hq,hh,←Real.rpow_add hx0,Real.sqrt_eq_rpow,←Real.rpow_mul hx0.le]; norm_num
  change Real.sqrt (likelihoodScale N*charge N*L.I.h^2/x^(-0.09:ℝ)) ≤ _ ∧
    likelihoodScale N*charge N*L.I.h/(x^(-0.09:ℝ))^2 ≤ _
  rw [hq,hh,hp,hsq]
  constructor
  · rw [←Real.rpow_mul_natCast hx0.le,←Real.rpow_add hx0,←Real.rpow_add hx0,
      ←Real.rpow_sub hx0,Real.sqrt_eq_rpow,←Real.rpow_mul hx0.le,←Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
  · rw [←Real.rpow_mul_natCast hx0.le,←Real.rpow_add hx0,←Real.rpow_add hx0,
      ←Real.rpow_sub hx0,←Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num

end ChaosF.S7
