module

public import ChaosF.Level0.Proofs.RlogCore
public import RepulsiveChaos.Blocks.MixedBounds
public import ChaosF.Level0.Proofs.Reference
public import ChaosF.Level0.Proofs.Median
public import ChaosF.MathlibImports
public import RepulsiveChaos.Blocks.Impulse
public import RepulsiveChaos.Infra.Product

@[expose] public section

/-!
# Part F, Level0: finite lemmas (medians, sampling, reference positions) and the impulse inequalities of F119

Statements and docstrings VERBATIM from `harness/blueprint/lean/Level0.lean` (library split by topic).
Every theorem of this file is proved, with no `sorry` in the library: the proofs are in
this file or reduce to lemmas of the modules imported above.  6 theorems.
-/

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace PartF.Level0

universe u v

/-- **`median_separation`** (F44): if every window `{p | |t_p - x| < D}` has at most `w` (= `ε m`) elements then some
`x` has at least `n/2 - w` points `≤ x - D` and at least `n/2 - w` points `≥ x + D`.
Route: `x` a median value of `t` (`#{t ≤ x} ≥ n/2` and `#{t ≥ x} ≥ n/2`, by sorting `Finset.sort` or the
`Finset.exists_median`-type argument via `Finset.max'` of the lower half); `(x-D, x]` and `[x, x+D)` lie in the
window.  About 60 lines.
Edges: `n = 0`: any `x`, `0 ≥ -w` since `w ≥ 0` follows from `hwin` (a cardinality is `≥ 0`).  `D > 0` is needed
(for `D = 0` the window is empty and the statement `#{t ≤ x}+#{t ≥ x}` double counts: still true, but the
paper's use needs `D > 0`).  Ties in `t` are allowed. -/
theorem median_separation {n : ℕ} (t : Fin n → ℝ) (D w : ℝ) (hD : 0 < D)
    (hwin : ∀ x : ℝ, ((Finset.univ.filter (fun p => |t p - x| < D)).card : ℝ) ≤ w) :
    ∃ x : ℝ, (n : ℝ) / 2 - w ≤ ((Finset.univ.filter (fun p => t p ≤ x - D)).card : ℝ) ∧
      (n : ℝ) / 2 - w ≤ ((Finset.univ.filter (fun p => x + D ≤ t p)).card : ℝ) :=
  ChaosF.Proofs.median_separation_proof t D w hD hwin

/-- **`sampling_miss_prob`** (F44 existence sampling): each label is selected independently with probability
`π = min 1 (L2/m)`; the probability that a set `S` of at least `c m` labels contains no selected label is
`(1 - π)^{|S|} ≤ exp(-c L2)`.  Stated for the finite quantity `(1-π)^{|S|}` (the product measure identity
`P(no selection in S) = (1-π)^{|S|}` is `Measure.pi_pi` for `bernoulli`, one line once the measure is chosen).
Route: `1 - π ≤ exp(-π)` (`Real.add_one_le_exp`), `|S| π ≥ c m π`; if `π = L2/m` this is `c L2`, if `π = 1` the
left side is `0` (or `1 ≤ exp(-c L2)` when `S = ∅`, because then `c m ≤ 0`).  About 30 lines.
Edges: `S = ∅`: `c ≤ 0` forced by `hS`, so `exp(-c L2) ≥ 1` (needs `L2 ≥ 0`).  `L2 < 0` is excluded (`π` would be
negative).  `L2 ≥ m`: `π = 1`.  `c < 0`: the bound is `≥ 1`, trivial. **proved** -/
theorem sampling_miss_prob (m : ℕ) (hm : 0 < m) (L2 c : ℝ) (hL2 : 0 ≤ L2) (S : Finset ℕ)
    (hS : c * m ≤ S.card) :
    (1 - min 1 (L2 / m)) ^ S.card ≤ Real.exp (-(c * L2)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set π := min 1 (L2 / m) with hπ
  have hπ0 : 0 ≤ π := le_min zero_le_one (div_nonneg hL2 hmR.le)
  have hπ1 : π ≤ 1 := min_le_left _ _
  have hk : (1 - π) ^ S.card ≤ Real.exp (-(π * S.card)) := by
    calc (1 - π) ^ S.card ≤ (Real.exp (-π)) ^ S.card := by
          apply pow_le_pow_left₀ (by linarith)
          have := Real.add_one_le_exp (-π); linarith
      _ = Real.exp (-(π * S.card)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  rcases le_total (L2 / m) 1 with h | h
  · rw [hπ, min_eq_right h] at hk ⊢
    refine hk.trans (Real.exp_le_exp.2 ?_)
    have : L2 / m * (c * m) = c * L2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hS (div_nonneg hL2 hmR.le)]
  · rw [hπ, min_eq_left h] at *
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · rw [h0]
      have : c * m ≤ 0 := by simpa [h0] using hS
      have hc : c ≤ 0 := by nlinarith
      simp; nlinarith
    · simp [h0.ne']; exact (Real.exp_pos _).le

/-- **`ref_position_difference`** (F104 (K2), exact identity): for `x' = v`, `v' = F` (continuous) and reference
paths `x^s(t) = x s + (t - s) v s + ∫_s^t (t-u) E^s(u) du`:
`x^{s'}(t) - x^s(t) = ∫_s^{s'} (t-u)(F u - E^s u) du + ∫_{s'}^t (t-u)(E^{s'} u - E^s u) du`, for all real `s, s', t`
(oriented interval integrals).
Route: Taylor with integral remainder for `x`, `v` (fundamental theorem of calculus,
`intervalIntegral.integral_eq_sub_of_hasDerivAt`), `(s'-u) + (t-s') = t-u`, `integral_add_adjacent_intervals`,
`integral_sub`.  About 50 lines.
Edges: any order of `s, s', t` (orientation handles `s' < s`); `s = s'`: the first integral vanishes; `V` is a
Banach space so the vector-valued integrals exist; continuity of `F`, `E^s` (needed for interval integrability, not
for the algebra). -/
theorem ref_position_difference {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (x v F : ℝ → V) (hx : ∀ u, HasDerivAt x (v u) u) (hv : ∀ u, HasDerivAt v (F u) u) (hF : Continuous F)
    (E : ℝ → ℝ → V) (hE : ∀ s, Continuous (E s)) (s s' t : ℝ) :
    (x s' + (t - s') • v s' + ∫ u in s'..t, (t - u) • E s' u) -
        (x s + (t - s) • v s + ∫ u in s..t, (t - u) • E s u) =
      (∫ u in s..s', (t - u) • (F u - E s u)) + ∫ u in s'..t, (t - u) • (E s' u - E s u) :=
  ChaosF.Proofs.ref_position_difference_proof x v F hx hv hF E hE s s' t

/-! ### Impulse inequalities of F119 (Part D definitions `radialLog`, `velocityJ`) -/

open RepulsiveChaos in
/-- **`velocityJ_norm_le`**: `‖velocityJ U v‖ = ‖v‖/(U²+‖v‖²) ≤ 1/(2U)`.  Route: `nlinarith [sq_nonneg (‖v‖ - U)]`
after `norm_smul` (`velocityJ U v = (U²+‖v‖²)⁻¹ • v`, `Blocks/ImpulseDefs.lean`).  10 lines.
Edges: `U > 0` needed (for `U = 0`, `v ≠ 0` the left side is `1/‖v‖` unbounded as `‖v‖ → 0`, and `1/(2·0) = 0` in Lean). **proved** -/
theorem velocityJ_norm_le (U : ℝ) (hU : 0 < U) (v : Pos) : ‖velocityJ U v‖ ≤ 1 / (2 * U) := by
  unfold velocityJ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by positivity))]
  set a := ‖v‖
  have ha : 0 ≤ a := norm_nonneg v
  rw [inv_mul_le_iff₀ (by positivity), mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - U)]

open RepulsiveChaos in
/-- **`mixed_summand_nonpos`**: `⟨radialLog ε x, velocityJ U v⟩ - (C_G/2) L / U ≤ 0` if `‖radialLog ε x‖ ≤ C_G L`.
Route: `real_inner_le_norm`, `velocityJ_norm_le`, `mul_le_mul`.  10 lines.
Edges: needs `C_G L ≥ 0` only through `‖·‖ ≥ 0` (automatic from `hG`); `U > 0`; `ε` plays no role. **proved** -/
theorem mixed_summand_nonpos (ε U CG L : ℝ) (hU : 0 < U) (x v : Pos)
    (hG : ‖radialLog ε x‖ ≤ CG * L) :
    inner ℝ (radialLog ε x) (velocityJ U v) - (CG / 2) * L / U ≤ 0 := by
  have h1 := real_inner_le_norm (radialLog ε x) (velocityJ U v)
  have h2 := velocityJ_norm_le U hU v
  have h3 : ‖radialLog ε x‖ * ‖velocityJ U v‖ ≤ (CG * L) * (1 / (2 * U)) :=
    mul_le_mul hG h2 (norm_nonneg _) (le_trans (norm_nonneg _) hG)
  have e : (CG * L) * (1 / (2 * U)) = (CG / 2) * L / U := by field_simp
  linarith

open RepulsiveChaos in
/-- **`rlog_transport_lower`** (F119): for `U/2 ≤ ‖v‖ ≤ 2U` and `‖e‖ ≤ d`,
`⟨D radialLog(x)(v+e), velocityJ U v⟩ ≥ (1/5)/(ε+‖x‖) - d · (2(1+log(1+‖x‖/ε))/(ε+‖x‖)) / (2U)`.
Route: linearity of `fderiv`; main term `⟨D r v, v⟩/(U²+‖v‖²) ≥ ‖v‖²/((ε+‖x‖)(U²+‖v‖²)) ≥ (1/5)/(ε+‖x‖)` from
`RepulsiveChaos.radialLog_facts` (Hessian lower bound for all `x`) and monotonicity of `s ↦ s²/(U²+s²)`
(value `1/5` at `s = U/2`); error `|⟨D r e, J v⟩| ≤ ‖D r‖ d /(2U)` with
`‖D r‖ ≤ 2 rlogCoef ε ‖x‖ ≤ 2(1+log(1+‖x‖/ε))/(ε+‖x‖)` (D: `fderiv_rlog_opNorm_le`,
`rlogCoef_mul_add_le` in `Blocks/MixedBounds.lean`, source present, `.olean` not built at the time of writing).
About 60 lines.
Edges: `ε, U > 0`; `x = 0` is covered by `radialLog_facts`; `d` may be `0`; the bound is meaningful only for
`d ≤ U/20`-type regimes, but it is a valid inequality for all `d ≥ 0`.
Audit note (auditor 2, 2026-12-24): TRUE, but NOT via D's `fderiv_rlog_opNorm_le` (`‖Dr‖ ≤ 2 rlogCoef`) which gives `4(1+log)/(ε+‖x‖)`, twice the constant claimed.  The exact norm is `‖Dr(x)‖ = rlogCoef ε ‖x‖` (eigenvalues `c` tangential, `1/(ε+a) ≤ c` radial; from `fderiv_rlog_apply_ne`, `|κ|‖x‖² = c - 1/(ε+a) ≤ c`), so a ~30-line lemma `‖Dr‖ ≤ rlogCoef` is needed, then `rlogCoef_mul_add_le`. -/
theorem rlog_transport_lower (ε U d : ℝ) (hε : 0 < ε) (hU : 0 < U) (hd : 0 ≤ d) (x v e : Pos)
    (hv : U / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * U) (he : ‖e‖ ≤ d) :
    (1 / 5) / (ε + ‖x‖) -
        d * (2 * (1 + Real.log (1 + ‖x‖ / ε)) / (ε + ‖x‖)) / (2 * U) ≤
      inner ℝ (fderiv ℝ (radialLog ε) x (v + e)) (velocityJ U v) := by
  let A := fderiv ℝ (radialLog ε) x
  have hpos : 0 < ε+‖x‖ := by positivity
  have hr := rlogCoef_bounds ε hε ‖x‖ (norm_nonneg x)
  have hnorm : ‖A‖ ≤ rlogCoef ε ‖x‖ := by
    apply ChaosF.Proofs.radial_opNorm_le A x _ (1/(ε+‖x‖)) (by positivity) hr.1
    · intro hx w
      subst x
      change fderiv ℝ (radialLog ε) 0 w = _
      rw [(rlog_hasFDerivAt_zero ε hε).fderiv, norm_zero]
      simp [rlogCoef]
    · intro hx w
      exact fderiv_rlog_apply_ne ε hε x hx w
  have hAn : ‖A‖ ≤ 2*(1+Real.log (1+‖x‖/ε))/(ε+‖x‖) := by
    apply hnorm.trans
    apply (le_div_iff₀ hpos).mpr
    linarith [rlogCoef_mul_add_le ε ‖x‖ hε (norm_nonneg x)]
  exact ChaosF.Proofs.rlog_transport_lower_of ε U d hε hU hd x v e hv he A (velocityJ U v)
    rfl (RepulsiveChaos.velocityJ_norm_le U hU v)
    ((radialLog_facts ε U hε hU).2.2.1 x v) hAn

end PartF.Level0
