module
public import ChaosF.Section7.Proofs.SignedRepeatedRateArithmetic

@[expose] public section
namespace ChaosF.S7

/-- For the visit cost, the right extension is chosen on the scale
(R/U). For the suffix cost the two time intervals have length at
most one. These are the elementary reductions of the two raw
repeated-source coefficients before converting their class counts. -/
theorem signed_repeated_geometry_rates (q τ R A C K M y δ U h h' : ℝ)
    (hq : 0≤q) (hτ : 0≤τ) (hR : 0<R) (hA : 0<A) (hC : 0≤C) (hK : 0≤K) (hM : 0≤M)
    (hy : y∈Set.Icc (0:ℝ) 1) (hh : h∈Set.Icc (0:ℝ) 1) (hh' : h'∈Set.Icc (0:ℝ) 1)
    (hδ : 0<δ) (hU : A*R/δ≤U) (k l : ℕ) :
    let V := ((k:ℝ)+1)*((100*q)*(2*(A*R)/δ)*C*(2*(A*R))^2)
    let H := (q*τ)*h'*(((k:ℝ)+1)*(100*q*K*M*y)*h)+
      ((k:ℝ)+1)*((l:ℝ)+1)*(100*q*(8*(q*τ))*C)
    V ≤ (800*((k:ℝ)+1)*U*C*A^2)*q*R^2 ∧
      H ≤ (100*((k:ℝ)+1)*(K*M+8*((l:ℝ)+1)*C))*q^2*τ := by
  dsimp only
  constructor
  · calc
      _ = (800*((k:ℝ)+1)*C*A^2*q*R^2)*(A*R/δ) := by ring
      _ ≤ (800*((k:ℝ)+1)*C*A^2*q*R^2)*U := mul_le_mul_of_nonneg_left hU (by positivity)
      _ = _ := by ring
  · have hprod : h'*y*h ≤ 1 := by
      calc
        _ ≤ (1*y)*h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh'.2 hy.1) hh.1
        _ ≤ 1 := by rw [one_mul]; exact (mul_le_mul_of_nonneg_right hy.2 hh.1).trans (by simpa using hh.2)
    calc
      _ = (100*((k:ℝ)+1)*K*M*q^2*τ)*(h'*y*h)+
          ((k:ℝ)+1)*((l:ℝ)+1)*(100*q*(8*(q*τ))*C) := by ring
      _ ≤ (100*((k:ℝ)+1)*K*M*q^2*τ)*1+
          ((k:ℝ)+1)*((l:ℝ)+1)*(100*q*(8*(q*τ))*C) :=
        add_le_add (mul_le_mul_of_nonneg_left hprod (by positivity)) le_rfl
      _ = _ := by ring

end ChaosF.S7
