module

public import RieszChaos.ProofsB.S5.Local.S5LocalSmallness
public import RieszChaos.ProofsB.S5.Local.S5IndependentDerivExplicit
public import RieszChaos.ProofsB.S5.RadiusOne.RadiusOnePrelim

/-!
# Scale arithmetic for the radius-one neighbourhood

The radius-one neighbourhood uses the reverse ratio
`b'/b = N^{b-b'} → 0` (in both sign rows).  This module records the generic
eventual bound `b' * c ≤ b / d` for any fixed `c ≥ 0` and `d > 0`, and the
uniform bound on the radius-one contraction constant `m2Dstar`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.M2RadiusOne

open RieszChaos

/-- The ratio `b'/b = N^{b-b'}` tends to `0` in both sign rows. -/
lemma signBPrime_div_signB_tendsto_zero
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ => signBPrime row N / signB row N) atTop (𝓝 0) := by
  have hexp : (row.b : ℝ) - (row.bPrime : ℝ) < 0 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hlim := tendsto_nat_rpow_zero_of_neg hexp
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (signBPrime_div_signB_eq_rpow row hN).symm

/-- For any fixed `c ≥ 0` and `d > 0`, eventually `b' * c ≤ b / d`. -/
lemma eventually_signBPrime_mul_le_div
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, signBPrime row N * c ≤ signB row N / d := by
  have hratio := signBPrime_div_signB_tendsto_zero row hrow
  have hprod := eventually_const_mul_le_one
    (f := fun N : ℕ => signBPrime row N / signB row N)
    (a := c * d) hratio
  filter_upwards [hprod, eventually_ge_atTop 1] with N hN hN1
  have hbpos : 0 < signB row N := signB_pos' row hN1
  have hbd : 0 < signBPrime row N / signB row N :=
    div_pos (signBPrime_pos' row hN1) hbpos
  -- multiply `c d (b'/b) ≤ 1` by `b > 0`
  have hmul := mul_le_mul_of_nonneg_left hN hbpos.le
  have hleft : signB row N * (c * d * (signBPrime row N / signB row N)) =
      c * d * signBPrime row N := by
    field_simp [hbpos.ne']
  have hright : signB row N * 1 = signB row N := mul_one _
  rw [hleft, hright] at hmul
  have hmul' : c * d * signBPrime row N ≤ signB row N := hmul
  have h1 : d * (signBPrime row N * c) ≤ signB row N := by
    calc d * (signBPrime row N * c) = c * d * signBPrime row N := by ring
      _ ≤ signB row N := hmul'
  exact (le_div_iff₀' hd).mpr h1

/-- The radius-one `Dstar` with the explicit independent derivative bound. -/
noncomputable def m2Dstar
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    (row : ScalesRow) (N : ℕ) (C C1 : ℝ) : ℝ :=
  max (m2IndependentDerivBound (α := α) (T := T) (f := f) hf)
    (2 / (1 - 9 * C1 * ((C + 1) * predictionTarget row N 0)))

/-- Eventually the contraction factor is at most `1/2`, and hence `m2Dstar`
is bounded by the `N`-independent constant `max Dind 4`. -/
lemma eventually_m2Dstar_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ N : ℕ in atTop,
      m2Dstar (α := α) (T := T) (f := f) hf row N 1 M ≤
        max (m2IndependentDerivBound (α := α) (T := T) (f := f) hf) 4 := by
  have hT0lim := tendsto_predictionTarget_zero_zero row hrow
  have hKsmall := eventually_const_mul_le_one
    (f := fun N : ℕ => predictionTarget row N 0)
    (a := 36 * M) hT0lim
  filter_upwards [hKsmall, eventually_ge_atTop 1] with N hK hN
  let Dind := m2IndependentDerivBound (α := α) (T := T) (f := f) hf
  let K : ℝ := 9 * M * ((1 + 1 : ℝ) * predictionTarget row N 0)
  have hT0pos : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
  have hKnonneg : 0 ≤ K := by
    dsimp [K]
    positivity
  have hKle : K ≤ 1 / 2 := by
    dsimp [K]
    nlinarith
  have hden : 1 - K ≥ 1 / 2 := by linarith
  have hfrac : 2 / (1 - K) ≤ 4 := by
    have hpos : 0 < 1 - K := by linarith
    rw [div_le_iff₀ hpos]
    linarith
  have hDindnonneg : 0 ≤ Dind := m2IndependentDerivBound_nonneg hf
  change max Dind (2 / (1 - K)) ≤ max Dind 4
  exact max_le_max (le_refl Dind) hfrac

end RieszChaos.ProofsB.M2RadiusOne
