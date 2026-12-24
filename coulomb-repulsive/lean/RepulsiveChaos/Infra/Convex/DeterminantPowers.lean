module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scalar algebra for the determinant estimate. -/
@[expose] public section
namespace RepulsiveChaos.ConvexProof

theorem detPower_pointwise {d v m s a : ℝ}
    (hd : 0 < d) (hv : 0 < v) (hm : 0 < m)
    (hs : 0 ≤ s) (_ha : 0 ≤ a) (h : v*s/m ≤ a) {D : ℝ} (hD : 0 ≤ D)
    (hcap : s ≤ D^(1/d)) :
    (d+1)*(v/m)^(1/(d+1))*s ≤ (d+1)*(D*a)^(1/(d+1)) := by
  let α := 1/(d+1)
  have hα : 0 < α := by dsimp [α]; positivity
  have hpow : s^d ≤ D := by
    have hb := Real.rpow_le_rpow hs hcap hd.le
    rwa [← Real.rpow_mul hD, show (1/d)*d = 1 by field_simp, Real.rpow_one] at hb
  have hprod : s^d * ((v/m)*s) ≤ D*a := by
    apply mul_le_mul hpow _ (by positivity) hD
    convert h using 1
    ring
  have hp := Real.rpow_le_rpow (show 0 ≤ s^d * ((v/m)*s) by positivity) hprod hα.le
  rw [Real.mul_rpow (by positivity : 0 ≤ s^d) (by positivity : 0 ≤ (v/m)*s),
    Real.mul_rpow (by positivity : 0 ≤ v/m) hs, ← Real.rpow_mul hs,
    show s^(d*α)*((v/m)^α*s^α) = (v/m)^α*(s^(d*α)*s^α) by ring,
    ← Real.rpow_add_of_nonneg hs (by positivity) hα.le,
    show d*α+α = 1 by dsimp [α]; field_simp, Real.rpow_one] at hp
  simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ d+1)

theorem detPower_mass {d v m B : ℝ}
    (hd : 0 < d) (hv : 0 < v) (hm : 0 < m) (hB : 0 ≤ B)
    (h : ((d+1)*(v/m)^(1/(d+1)))*m ≤ B) :
    m ≤ (((d+1)*v^(1/(d+1)))⁻¹)^(1+1/d) * B^(1+1/d) := by
  let α := 1/(d+1)
  let β := d/(d+1)
  let c := (d+1)*v^α
  have hβ : 0 < β := by dsimp [β]; positivity
  have hc : 0 < c := by dsimp [c,α]; positivity
  have hpow : (d+1)*(v/m)^α*m = c*m^β := by
    rw [Real.div_rpow hv.le hm.le]
    have e : β = 1-α := by dsimp [β,α]; field_simp; ring
    rw [e, Real.rpow_sub hm, Real.rpow_one]
    dsimp [c]
    ring
  change (d+1)*(v/m)^α*m ≤ B at h
  rw [hpow] at h
  have H : m^β ≤ c⁻¹*B := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using h)
  have hβ' : β⁻¹ = 1+1/d := by dsimp [β]; field_simp
  have HH := Real.rpow_le_rpow (Real.rpow_nonneg hm.le β) H (inv_nonneg.mpr hβ.le)
  rw [← Real.rpow_mul hm.le, mul_inv_cancel₀ hβ.ne', Real.rpow_one,
    hβ', Real.mul_rpow (inv_nonneg.mpr hc.le) hB] at HH
  exact HH

end RepulsiveChaos.ConvexProof
