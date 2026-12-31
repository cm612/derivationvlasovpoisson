module

public import RieszChaos.ProofsB.SignCore.SgmC4Link
public import RieszChaos.ProofsB.Cut.ForestVisitGood

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- Measurability of the value of one block in the configuration. -/
theorem sgmc4_block_meas (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (s u : ℝ)
    (b : SignBlock N) (hb : b.valid) : Measurable (fun Z : Config N => cut_block_value D n b s u Z) := by
  cases b with
  | pair i j hij => exact cut_visit_fixed_meas D n N hN s u i j
  | triple i j k hij hik hjk Θ =>
    have hΘ : Measurable (Function.uncurry Θ) := hb
    have hpair : Measurable (fun Z : Config N => (Z i, Z k)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    have hc : Measurable (fun Z : Config N => Θ (Z i) (Z k)) := hΘ.comp hpair
    exact hc.mul (cut_visit_fixed_meas D n N hN s u i j)

/-- Measurability of the product of the block values. -/
theorem sgmc4_X_meas (D : CutTrial) (n : ℕ) {N r : ℕ} (hN : 1 ≤ N) (blocks : Fin r → SignBlock N)
    (hb : ∀ e, (blocks e).valid) (s : ℝ) (u : Fin r → ℝ) :
    Measurable (sgmcX D n blocks s u) := by
  unfold sgmcX
  exact Finset.measurable_prod Finset.univ fun e _ => sgmc4_block_meas D n hN s (u e) (blocks e) (hb e)

/-- The negligible part is measurable. -/
theorem sgmc4_rest_meas (D : CutTrial) (n : ℕ) {N r : ℕ} (hN : 1 ≤ N)
    (blocks : Fin r → SignBlock N) (hb : ∀ e, (blocks e).valid) (s : ℝ) (u : Fin r → ℝ)
    (δ₀ C : ℝ) (hgood : MeasurableSet (sgmGood D N s δ₀)) :
    Measurable (sgmcRest D δ₀ C n blocks s u) := by
  unfold sgmcRest
  refine Measurable.indicator ?_ hgood.compl
  have hX := sgmc4_X_meas D n hN blocks hb s u
  have hA : Measurable (fun Z : Config N => ENNReal.ofReal |sgmcX D n blocks s u Z|) :=
    (continuous_abs.measurable.comp hX).ennreal_ofReal
  exact Measurable.add measurable_const hA

theorem sgmc4_tc_le {N r : ℕ} (blocks : Fin r → SignBlock N) : signTripleCount blocks ≤ r := by
  unfold signTripleCount
  calc ∑ e : Fin r, (if (blocks e).isTriple then 1 else 0)
      ≤ ∑ _e : Fin r, (1 : ℕ) := Finset.sum_le_sum fun e _ => by split_ifs <;> norm_num
    _ = r := by simp

theorem sgmc4_lengthScale_rpow (p q : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (lengthScale p N) ^ q = (N : ℝ) ^ (-p * q) := by
  have hN0 : (0 : ℝ) ≤ N := by positivity
  unfold lengthScale
  rw [← Real.rpow_mul hN0]

/-- The rate with the power of the multipliers is a power of `N` bounded below uniformly
in the number of triples. -/
theorem sgmc4_target (row : ScalesRow) (r : ℕ) (hr : r ≤ 64) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ N : ℕ, 1 ≤ N → ∀ tc : ℕ, tc ≤ r →
      (N : ℝ) ^ (-P) ≤ (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r * signM row N ^ tc := by
  set a : ℝ := -(row.Rstar : ℝ) * (2 + (row.d : ℝ)) - -(row.h : ℝ) with ha_def
  set b : ℝ := -(row.m : ℝ) + -(row.b : ℝ) * 2 with hb_def
  refine ⟨64 * (|a| + |b|), by positivity, fun N hN tc htc => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hR : signRstar row N ^ (2 + (row.d : ℝ)) = (N : ℝ) ^ (-(row.Rstar : ℝ) * (2 + (row.d : ℝ))) :=
    sgmc4_lengthScale_rpow _ _ hN
  have hdiv : signRstar row N ^ (2 + (row.d : ℝ)) / signH row N = (N : ℝ) ^ a := by
    rw [hR]
    unfold signH lengthScale
    rw [← Real.rpow_sub hNpos]
  have hM : signM row N = (N : ℝ) ^ b := by
    unfold signM signm signB lengthScale
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-(row.b : ℝ))) 2, ← Real.rpow_mul hNpos.le,
      ← Real.rpow_add hNpos]
    congr 1
  rw [hdiv, hM]
  have hE : ((N : ℝ) ^ a) ^ r * ((N : ℝ) ^ b) ^ tc = (N : ℝ) ^ (a * r + b * tc) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ a) r, ← Real.rpow_natCast ((N : ℝ) ^ b) tc,
      ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
  rw [hE]
  apply Real.rpow_le_rpow_of_exponent_le hN1
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have htc0 : (0 : ℝ) ≤ tc := Nat.cast_nonneg tc
  have hr64 : (r : ℝ) ≤ 64 := by exact_mod_cast hr
  have htcr : (tc : ℝ) ≤ r := by exact_mod_cast htc
  have ha1 : -|a| ≤ a := neg_abs_le a
  have hb1 : -|b| ≤ b := neg_abs_le b
  have h1 : -|a| * r ≤ a * r := mul_le_mul_of_nonneg_right ha1 hr0
  have h2 : -|b| * tc ≤ b * tc := mul_le_mul_of_nonneg_right hb1 htc0
  have h3 : |a| * r ≤ |a| * 64 := mul_le_mul_of_nonneg_left hr64 (abs_nonneg a)
  have h4 : |b| * tc ≤ |b| * 64 :=
    mul_le_mul_of_nonneg_left (htcr.trans hr64) (abs_nonneg b)
  nlinarith

end RieszChaos.ProofsB
