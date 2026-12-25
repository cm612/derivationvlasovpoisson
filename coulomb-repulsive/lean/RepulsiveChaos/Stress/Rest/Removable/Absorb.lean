module

public import RepulsiveChaos.Stress.Rest.Removable.Defs

/-! # Removable work: real absorption for the removal loop (blueprint `R6`). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos

/-- (R6) Real absorption for the removal loop: `Z ≤ R + c1 κ (k + E + Z)` with `c1 κ ≤ 1/2` gives
`Z ≤ 2 R + 2 c1 κ (k + E)`. -/
theorem absorb_removal {Z R k E c1 κ : ℝ} (hZ : 0 ≤ Z) (hR : 0 ≤ R) (hk : 0 ≤ k) (hE : 0 ≤ E) (hc : 0 ≤ c1)
    (hκ : 0 ≤ κ) (hhalf : c1 * κ ≤ 1 / 2) (h : Z ≤ R + c1 * κ * (k + E + Z)) :
    Z ≤ 2 * R + 2 * (c1 * κ) * (k + E) := by
  have hx0 : 0 ≤ c1 * κ := mul_nonneg hc hκ
  have hx1 : 0 ≤ 1/2 - c1 * κ := by linarith
  -- (1 - x) Z ≤ R + x (k + E), and Z ≤ 2 (1 - x) Z because x ≤ 1/2
  have hA : 0 ≤ R + c1 * κ * (k + E) := by
    have : 0 ≤ c1 * κ * (k + E) := mul_nonneg hx0 (by linarith)
    linarith
  nlinarith [mul_nonneg hx1 hZ, mul_nonneg hx0 hZ]

end RepulsiveChaos
