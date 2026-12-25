module
public import ChaosF.Setting.Scales
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs

/-- Current cutoff and displacement scales, in scalar form before
specializing to the inner restart. -/
theorem cur_exponents {N : ℕ} (hN : 2≤N) :
    let r := ((N:ℝ)*scH N)^(-(1/2:ℝ))*powScale (-11500) N
    r=(N:ℝ)^(-381060*eta) ∧
    (scH N)^2*charge N/r^2=(N:ℝ)^(-759640*eta) := by
  intro r
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hd : ((N:ℝ)*scH N)^(-(1/2:ℝ))=(N:ℝ)^(-369560*eta) := by
    unfold scH powScale
    rw [show (N:ℝ)*(N:ℝ)^(((-260880:ℤ):ℝ)*eta)=(N:ℝ)^(1+((-260880:ℤ):ℝ)*eta) from by rw [Real.rpow_add hn,Real.rpow_one]]
    rw [←Real.rpow_mul hn.le]
    congr 1
    norm_num [eta]
  have hr : r=(N:ℝ)^(-381060*eta) := by
    unfold r
    rw [hd]
    unfold powScale
    rw [←Real.rpow_add hn]
    congr 1
    norm_num [eta]
  refine ⟨hr,?_⟩
  rw [hr]
  unfold scH powScale charge
  rw [←Real.rpow_neg_one]
  simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
  congr 1
  norm_num [eta]

/-- The slow-pair mass saves (26066\eta) relative to (ph).
A normalization at (hN^{-10000\eta}) retains a polynomial
margin (16066\eta) in the pair expectation. -/
theorem cur_slow_exponent {N : ℕ} (hN : 2≤N) :
    let s := scH N*(N:ℝ)^(-10000*eta)
    let b := powScale (-90000) N
    charge N*scH N*scRho N*b^4 =
      (N:ℝ)^(-16066*eta)*(s*likelihoodScale N/(N:ℝ)^2) := by
  intro s b
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  unfold s b scH scRho likelihoodScale powScale charge
  rw [←Real.rpow_neg_one]
  simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
  congr 1
  norm_num [eta]

end ChaosF.Proofs
