module

public import RieszChaos.ProofsB.InfoGram.Average

/-! # Specialize the averaged information loss to a prescribed logarithmic rate -/

@[expose] public section
namespace RieszChaos

/-- The common exponential bound converts to either finite power decay
(take R = log N) or a prescribed sublogarithmic decay (take R = L_N).
The positive lower bound t₀ determines the needed frequency. -/
theorem infoGram_posterior_rate (c L t t₀ ε R A m : ℝ)
    (hc : 0 ≤ c) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hl : ε*R ≤ Real.log m) (hA : A ≤ c*L^2*t₀*ε) :
    Real.exp (-(c*L^2*t*Real.log m)) ≤ Real.exp (-(A*R)) := by
  apply Real.exp_le_exp.mpr
  have h₁ : c*L^2*t₀*ε*R ≤ c*L^2*t₀*Real.log m := by
    rw [mul_assoc (c*L^2*t₀) ε R]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have h₂ : c*L^2*t₀*Real.log m ≤ c*L^2*t*Real.log m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity))
      ((mul_nonneg hε hR).trans hl)
  exact neg_le_neg ((mul_le_mul_of_nonneg_right hA hR).trans (h₁.trans h₂))

/-- The mesh N^(-4P-4) costs only C N^(-2P-3/2), including
the factor sqrt(N) in the time modulus. -/
theorem infoGram_grid_mesh_price (N P C : ℝ) (hN : 0 < N) :
    C * Real.sqrt (N*(N ^ (-4*P-4))) = C*(N ^ (-2*P-3/2)) := by
  congr 1
  nth_rw 1 [← Real.rpow_one N]
  rw [← Real.rpow_add hN, Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
  congr 1
  ring

end RieszChaos
