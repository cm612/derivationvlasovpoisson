module

public import RieszChaos.Infra.Asymptotics

/-!
# Restrictions imposed by the estimates (`rem:limits`)

This module proves the exponent implications of Remark 10
(`rem:limits`) of `Coulomb-subcritical-rev1.tex`, TeX 2018–2035.  These are
limitations of the particular estimates, not optimality assertions about the
particle model.  The intermediate inequalities are retained as conclusions
so that each numerical restriction can be checked independently.
-/

@[expose] public section

namespace RieszChaos

/-- The subcritical restrictions of `rem:limits`: from
`x < 2dz_*`, `1 < 4x+dz_*+(1+d)Y_*`, `(4-d)Y_* < 2+5x` and
`z_* < Y_*`, obtain the two displayed inequalities, `d > 2/31`, and hence
`α < 60/31` when `d ≤ 2-α`. -/
theorem remark_limits_subcritical {x d z Y α : ℝ}
    (hd : 0 < d) (_hx : 0 < x) (hzY : z < Y)
    (hxz : x < 2 * d * z)
    (htrans : 1 < 4 * x + d * z + (1 + d) * Y)
    (hclose : (4 - d) * Y < 2 + 5 * x)
    (hdα : d ≤ 2 - α) :
    1 < (1 + 10 * d) * Y ∧ (4 - 11 * d) * Y < 2 ∧
      2 / 31 < d ∧ α < 60 / 31 := by
  have h2d : 0 < 2 * d := by linarith
  have hzY' : 2 * d * z < 2 * d * Y := mul_lt_mul_of_pos_left hzY h2d
  have hxY : x < 2 * d * Y := hxz.trans hzY'
  have hfirst : 1 < (1 + 10 * d) * Y := by
    nlinarith
  have hsecond : (4 - 11 * d) * Y < 2 := by
    nlinarith
  have hd31 : 2 / 31 < d := by
    by_contra! hle
    have hcoef : 0 < 4 - 11 * d := by
      nlinarith
    have hden : 0 < 1 + 10 * d := by
      nlinarith
    have hm1 := mul_lt_mul_of_pos_right hfirst hcoef
    have hm2 := mul_lt_mul_of_pos_right hsecond hden
    nlinarith [hm1, hm2]
  exact ⟨hfirst, hsecond, hd31, by linarith⟩

/-- The Coulomb restrictions of `rem:limits`: the transcost and repeated-pair
conditions imply `y < 11x/2`, `3 < 5y+9x/2 < 32x`, and therefore
`ω = x/2 > 3/64`. -/
theorem remark_limits_coulomb {x y q₀ Y ω : ℝ}
    (_hx : 0 < x)
    (hY : 1 - 9 * x / 2 < Y)
    (hyY : y + Y < 1 + x)
    (hm : 1 - 2 * q₀ - y < x / 2)
    (hpair : 1 - 2 * x - 2 * y + q₀ < 0)
    (hω : ω = x / 2) :
    y < 11 * x / 2 ∧ 3 < 5 * y + 9 * x / 2 ∧
      5 * y + 9 * x / 2 < 32 * x ∧ 3 / 64 < ω := by
  have hy : y < 11 * x / 2 := by
    linarith
  have hlower : 3 < 5 * y + 9 * x / 2 := by
    linarith
  have hupper : 5 * y + 9 * x / 2 < 32 * x := by
    linarith
  have hx32 : 3 / 32 < x := by
    linarith
  exact ⟨hy, hlower, hupper, by rw [hω]; linarith⟩

end RieszChaos
