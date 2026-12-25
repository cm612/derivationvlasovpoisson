module
public import ChaosF.Section7.Proofs.CurReceiverScales
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace ChaosF.Proofs

/-- Bernstein's cap and square-root terms at the far radius
(r_0^3=pq) are both exactly of the scale (r_0). -/
theorem cur_receiver_bernstein_scale {N : ℕ} (hN : 2≤N)
    (r A a : ℝ) (hr : 0<r) (hA : 0≤A) (ha : 0≤a)
    (hrcube : r^3=charge N*likelihoodScale N) :
    Real.sqrt 3 * (Real.sqrt (2*((N:ℝ)*(A*charge N^2/r))*(a*likelihoodScale N))+
      2/3*(2*(16*charge N/r^2))*(a*likelihoodScale N)) =
      (Real.sqrt 3*(Real.sqrt (2*A*a)+64*a/3))*r := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hq : (N:ℝ)*charge N=1 := by unfold charge; field_simp
  have h₁ : 2*((N:ℝ)*(A*charge N^2/r))*(a*likelihoodScale N)=(2*A*a)*r^2 := by
    calc
      _ = (2*A*a)*((N:ℝ)*charge N)*(charge N*likelihoodScale N)/r := by ring
      _ = _ := by rw [hq,mul_one,←hrcube]; field_simp
  have h₂ : 2/3*(2*(16*charge N/r^2))*(a*likelihoodScale N)=64*a/3*r := by
    calc
      _ = 64*a/3*(charge N*likelihoodScale N)/r^2 := by ring
      _ = _ := by rw [←hrcube]; field_simp
  rw [h₁,h₂,Real.sqrt_mul (by positivity),Real.sqrt_sq hr.le]
  ring

end ChaosF.Proofs
