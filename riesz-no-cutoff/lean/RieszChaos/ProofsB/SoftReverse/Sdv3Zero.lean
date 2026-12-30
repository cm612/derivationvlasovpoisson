module

public import RieszChaos.ProofsB.SoftReverse.RvsSoftInput

/-! # The degenerate reversed term at `t₀ = 0` (G5, prefix `sdv3_`)

At `t₀ = 0` the reversed kernel vanishes: `H = 0`, `𝒞 = 0`, `D = 0`. -/

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

open RieszChaos

/-- The zero reversed-kernel term for any one-particle measure `μ` and any non-negative constants. -/
noncomputable def sdv3_zeroTerm (μ : Measure Phase) (ℓ C θ : ℝ) (hℓ : 0 ≤ ℓ) (hC : 0 ≤ C)
    (hθ : 0 ≤ θ) : RvsRevKernel μ ℓ C C θ where
  H := fun _ _ => 0
  𝒞 := 0
  D := 0
  meas := measurable_const
  symm := fun _ _ => rfl
  centred := fun _ => by simp
  bdd := fun _ _ => by simpa using hC
  rowL2 := fun _ => by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    exact mul_nonneg hC hℓ
  rep := by
    intro f
    simp only [zero_mul, integral_zero]
    exact (Lp.coeFn_zero ℝ 2 μ).mono fun x hx => by simpa using hx
  norm_le := by simpa using hθ
  inv_left := by simp
  inv_right := by simp
  hsD := isHilbertSchmidt_zero
  res := ⟨hasSpectralResolution_zero⟩

/-- **G5.** For every measure `μ` and constants `ℓ, C, θ ≥ 0`, there is a reversed-kernel term with
`H = 0`, `𝒞 = 0`, `D = 0`; this is the case `t₀ = 0`. -/
theorem sdv3_zero (μ : Measure Phase) (ℓ C θ : ℝ) (hℓ : 0 ≤ ℓ) (hC : 0 ≤ C) (hθ : 0 ≤ θ) :
    ∃ r : RvsRevKernel μ ℓ C C θ, (∀ z w, r.H z w = 0) ∧ r.𝒞 = 0 ∧ r.D = 0 :=
  ⟨sdv3_zeroTerm μ ℓ C θ hℓ hC hθ, fun _ _ => rfl, rfl, rfl⟩

end RieszChaos.ProofsB
