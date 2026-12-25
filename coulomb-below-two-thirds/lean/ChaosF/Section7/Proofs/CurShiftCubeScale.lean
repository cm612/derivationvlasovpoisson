module
public import ChaosF.Section7.Proofs.CurScaledExponents

@[expose] public section
namespace ChaosF.Proofs

/-- The subcritical inverse-cube moment used by the checked receiver
law loses r^{-1/4}. The displacement term still saves 28729η, so
there is no need to formalize the borderline logarithmic integral. -/
theorem cur_shift_cube_cost {N : ℕ} (hN : 2≤N) :
    let h := scH N
    let r := (N:ℝ)^(-381060*eta)
    let R := scRf N
    (N:ℝ)*h^3*R*r^(-(1/4:ℝ))=(N:ℝ)^(-28729*eta)*(likelihoodScale N*h) := by
  intro h r R
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  unfold h r R scH scRf powScale likelihoodScale
  rw [←Real.rpow_mul hn.le]
  nth_rw 1 [←Real.rpow_one (N:ℝ)]
  simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
  congr 1
  norm_num [eta]

end ChaosF.Proofs
