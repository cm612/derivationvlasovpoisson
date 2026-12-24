module

public import RieszChaos.Setting.Prelude
public import RieszChaos.Setting.Profile
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Infra.TV
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.PSeries

/-!
# Prescribed-time separation (`theo:fixed`, B14)

Formalisation of Theorem 14 (`theo:fixed`, `eq:fixed`, `eq:fixed-inf`) of
`riesz-no-cutoff/Coulomb-subcritical-rev1.tex`, TeX 2492–2509, with the
standing Coulomb profile assumptions of TeX 2274–2276 and the reference
laws of TeX 2485–2489.  The target production module is
`RieszChaos/Information/Fixed.lean`.  The supporting affinity modulus
`eq:aff-mod` (TeX 2748–2751) is included as an explicit open node.

## Principal declarations

* `fixedW`, `fixedWMarginal`, `fixedQ`, `fixedReferenceMeasure`,
  `fixedReferenceLaw`, `fixedReferenceMarginalLaw`: the comparison law
  `W(z) = 6 π^{-3} ⟨z⟩^{-8}` and the two choices
  `q_t = f_t` or `q_t = (1 - N^{-1}) f_t + N^{-1} W`, with their product
  laws `Q_t` and `Q_t^{(k)}` (TeX 2485–2489).
* `fixedLN`, `IsDyadicNat`: `L_N = log N / log(2 + log N)` and dyadic
  integers `N = 2^j` (TeX 2501–2508).
* `IsFixedClassicalVlasovOn`, `FixedBoundedLipschitzOn`,
  `FixedDatumRaw`, `FixedDatumCore`, `IsFiniteFixedDatum`,
  `IsSmoothFixedDatum`: the datum packages.  `IsFiniteFixedDatum M T x`
  records positivity, the classical Vlasov equation on `[0,T]`, unit mass
  at every time, bounded Lipschitz field and velocity score, Newton flows
  for every `N`, `C^M` regularity, and uniform rapid decay of all phase
  derivatives through order `M`.  `IsSmoothFixedDatum` is the `C^∞`
  all-orders analogue (TeX 2492–2501).
* `FixedDataLaw`: a probability space of smooth data, with `μ` a
  probability measure, `μ`-almost every datum satisfying
  `IsSmoothFixedDatum T`, explicit measurability of the random fields
  `initial`, `profile`, `flows`, and measurability of every
  event-probability map `ω ↦ fixedEventProbability ...` (TeX
  2499–2508; the m9 F16 interface).  `fixedAveragedEventProbability_eq_integral`
  proves that the averaged quantity really is the expectation
  `E_{f₀} F_t{Λ_t≤x}`.  `SmoothFixedDatumSpace` and
  `FiniteFixedDatumSpace` expose the corresponding measurable data
  spaces.
* `fixedLogLikelihood`, `fixedMarginalLogLikelihood`,
  `fixedDensityRatioLog`: `Λ_t = log(F_t/Q_t)` and
  `Λ_t^{(k)} = log(F_t^{(k)}/Q_t^{(k)})` via Radon–Nikodym derivatives,
  together with the pointwise density-ratio logarithm.
  `fixedLogLikelihood_ae_eq_densityRatioLog` identifies them under
  explicit density, positivity and measurability hypotheses.
* `fixedEventProbability`, `fixedEventSupProbability`,
  `fixedAveragedEventProbability`, `fixedAveragedEventSupProbability`:
  `F_t{Λ_t ≤ x}`, its supremum over `t ∈ [T/2,T]`, and the averaged
  `E_{f₀}` supremum in `eq:fixed-inf` (using the nonnegative Lebesgue
  integral `∫⁻ ENNReal.ofReal`, which is bounded by one and hence is the
  genuine expectation).
* `rnAffinity`, `rnAffinityReal`, `fixedAffinity`: the Hellinger affinity
  `𝒜(F,Q) = ∫ sqrt{FQ}` of TeX 2521–2522.

## Headline statements and open nodes

The paper's theorem is split coherently into three headline declarations:

* `theorem_fixed_finite` — finite-regularity construction and `eq:fixed`
  for every `M ≥ 6`, `P ≥ 1`, both choices of `Q_t`, and all large `N`;
* `theorem_fixed_distribution` — smooth random data and `eq:fixed-inf`;
* `theorem_fixed_dyadic` — the prescribed-time almost-every-datum
  dyadic-`N` assertion after decreasing `c`.

`theorem_fixed_dyadic` is proved from the averaged bound by Markov's
inequality and dyadic Borel–Cantelli (using the proved summability lemma
`summable_exp_fixedLN_dyadic`).  The remaining four nodes
(`theorem_fixed_finite`, `theorem_fixed_distribution`,
`fixedEventProbability_le_exp_mul_affinity` and
`theorem_fixed_affinity_modulus`) are explicitly marked OPEN with
`sorry`.  Every other declaration in this file is proved and passes the
standard-axiom audit `[propext, Classical.choice, Quot.sound]`; see
`B14_audit.md`.

## Degenerate conventions

All definitions are total.  `N = 0` and `N = 1` are handled explicitly
(`fixedQ_mixture_zero`, `fixedQ_mixture_one`, `fixedLN_zero`,
`fixedLN_one`, and the positivity of the denominator
`log(2 + log N)` for every `N`).  For `T < 0` the interval `[T/2,T]` is
empty and the real `sSup` is `0`; for `T = 0` it is `{0}`; the theorem
statements require `T > 0` and a threshold `N₀ ≥ 2`.  Integrals are
always written with explicit parenthesised integrands, so no expression
of the form `∫ x, f x + C` (which parses as `∫ x, (f x + C)`) is relied
upon.
-/

set_option linter.style.haveILetI false

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

namespace RieszChaos

/-! ## Time windows -/

/-- The closed horizon `[0,T]` used in `theo:fixed` (TeX 2492–2509). -/
def fixedTimeInterval (T : ℝ) : Set ℝ := Set.Icc 0 T

/-- The observation window `[T/2,T]` in `eq:fixed` and `eq:fixed-inf`. -/
noncomputable def fixedMidTimeInterval (T : ℝ) : Set ℝ := Set.Icc (T / 2) T

lemma fixedMidTimeInterval_subset_timeInterval {T : ℝ} (hT : 0 ≤ T) :
    fixedMidTimeInterval T ⊆ fixedTimeInterval T := by
  intro t ht
  refine ⟨?_, ht.2⟩
  have h0 : 0 ≤ T / 2 := by positivity
  linarith [ht.1]

lemma fixedMidTimeInterval_nonempty {T : ℝ} (hT : 0 ≤ T) :
    (fixedMidTimeInterval T).Nonempty :=
  ⟨T, by unfold fixedMidTimeInterval; constructor <;> linarith⟩

lemma fixedMidTimeInterval_eq_empty_of_neg {T : ℝ} (hT : T < 0) :
    fixedMidTimeInterval T = ∅ := by
  ext t
  simp only [fixedMidTimeInterval, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1
  have : T < T / 2 := by linarith
  linarith

/-! ## The fixed comparison density `W` -/

/-- The reference comparison density
`W(z) = 6 π^{-3} ⟨z⟩^{-8}` of TeX 2486–2487 (`⟨z⟩ = (1+|z|²)^{1/2}`). -/
noncomputable def fixedW (z : Phase) : ℝ :=
  6 / Real.pi ^ 3 / (japaneseBracket z) ^ 8

lemma fixedW_pos (z : Phase) : 0 < fixedW z := by
  unfold fixedW
  have hb : 0 < japaneseBracket z := japaneseBracket_pos z
  positivity

lemma phaseNormSq_continuous : Continuous phaseNormSq := by
  unfold phaseNormSq
  fun_prop

lemma japaneseBracket_continuous : Continuous japaneseBracket := by
  unfold japaneseBracket
  exact Real.continuous_sqrt.comp (continuous_const.add phaseNormSq_continuous)

lemma fixedW_continuous : Continuous fixedW := by
  unfold fixedW
  have hnum : Continuous (fun _ : Phase => 6 / Real.pi ^ 3) := continuous_const
  have hden : Continuous (fun z : Phase => (japaneseBracket z) ^ 8) :=
    japaneseBracket_continuous.pow 8
  have hne : ∀ z : Phase, (japaneseBracket z) ^ 8 ≠ 0 := fun z =>
    pow_ne_zero 8 (ne_of_gt (japaneseBracket_pos z))
  exact hnum.div hden hne

lemma fixedW_measurable : Measurable fixedW := fixedW_continuous.measurable

lemma fixedW_eq_rpow (z : Phase) :
    fixedW z = (6 / Real.pi ^ 3) * (1 + phaseNormSq z) ^ (-4 : ℝ) := by
  unfold fixedW
  have h1 : (japaneseBracket z) ^ 8 = (1 + phaseNormSq z) ^ 4 := by
    have hb2 : japaneseBracket z ^ 2 = 1 + phaseNormSq z := japaneseBracket_sq z
    calc (japaneseBracket z) ^ 8 = ((japaneseBracket z) ^ 2) ^ 4 := by ring
      _ = (1 + phaseNormSq z) ^ 4 := by rw [hb2]
  rw [h1]
  have hpos : 0 < 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
  have hneg : (1 + phaseNormSq z) ^ (-4 : ℝ) =
      ((1 + phaseNormSq z) ^ (4 : ℕ) : ℝ)⁻¹ := by
    rw [show (-4 : ℝ) = -(4 : ℝ) by norm_num, Real.rpow_neg hpos.le]
    norm_num
  rw [hneg, div_eq_mul_inv]

/-! ## Integrability and marginal bound for `W` -/

lemma integrable_one_add_norm_sq_neg_two :
    Integrable (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Pos)
    (μ := (volume : Measure Pos)) (r := 4) (by
      rw [finrank_euclideanSpace_fin]
      norm_num)
  convert h using 1
  ext x
  norm_num

lemma fixedW_le_prod_majorant (z : Phase) :
    |fixedW z| ≤ (6 / Real.pi ^ 3) *
      ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) := by
  rw [abs_of_pos (fixedW_pos z), fixedW_eq_rpow]
  have hJ : 1 + phaseNormSq z = 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    unfold phaseNormSq; ring
  rw [hJ]
  set a := ‖z.1‖ ^ 2
  set b := ‖z.2‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hA : 0 < 1 + a := by positivity
  have hB : 0 < 1 + b := by positivity
  have hJpos : 0 < 1 + a + b := by positivity
  have hsq : (1 + a) * (1 + b) ≤ (1 + a + b) ^ 2 := by
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
  have hprodpos : 0 < (1 + a) * (1 + b) := mul_pos hA hB
  have hinv : (((1 + a + b) ^ (2 : ℕ) : ℝ)⁻¹) ≤ (((1 + a) * (1 + b))⁻¹) := by
    have hpos2 : 0 < (1 + a + b) ^ (2 : ℕ) := by positivity
    exact inv_anti₀ hprodpos hsq
  have h2 : (((1 + a + b) ^ (2 : ℕ) : ℝ)⁻¹) ^ 2 ≤
      (((1 + a) * (1 + b))⁻¹) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hinv 2
  have hleft : (1 + a + b) ^ (-4 : ℝ) =
      (((1 + a + b) ^ (2 : ℕ) : ℝ)⁻¹) ^ 2 := by
    calc
      (1 + a + b) ^ (-4 : ℝ) = ((1 + a + b) ^ (4 : ℝ))⁻¹ := by
        rw [show (-4 : ℝ) = -(4 : ℝ) by norm_num, Real.rpow_neg hJpos.le]
      _ = (((1 + a + b) ^ (4 : ℕ)) : ℝ)⁻¹ := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = (((1 + a + b) ^ (2 : ℕ)) ^ 2 : ℝ)⁻¹ := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
      _ = (((1 + a + b) ^ (2 : ℕ) : ℝ)⁻¹) ^ 2 := by
        rw [inv_pow]
  have hright : ((1 + a) * (1 + b)) ^ (-2 : ℝ) =
      (((1 + a) * (1 + b))⁻¹) ^ 2 := by
    calc
      ((1 + a) * (1 + b)) ^ (-2 : ℝ) =
          (((1 + a) * (1 + b)) ^ (2 : ℝ))⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hprodpos.le]
      _ = (((1 + a) * (1 + b)) ^ (2 : ℕ) : ℝ)⁻¹ := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = (((1 + a) * (1 + b))⁻¹) ^ 2 := by
        rw [inv_pow]
  have hprod_rpow : ((1 + a) * (1 + b)) ^ (-2 : ℝ) =
      (1 + a) ^ (-2 : ℝ) * (1 + b) ^ (-2 : ℝ) := by
    rw [Real.mul_rpow hA.le hB.le]
  have hmain : (1 + a + b) ^ (-4 : ℝ) ≤
      (1 + a) ^ (-2 : ℝ) * (1 + b) ^ (-2 : ℝ) := by
    rw [hleft, ← hprod_rpow, hright]
    exact h2
  have hc : 0 ≤ 6 / Real.pi ^ 3 := by positivity
  exact mul_le_mul_of_nonneg_left hmain hc

lemma fixedW_integrable : Integrable fixedW (volume : Measure Phase) := by
  have hg : Integrable (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_neg_two
  have hmaj : Integrable (fun z : Phase =>
      (6 / Real.pi ^ 3) * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) *
        (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ))) (volume : Measure Phase) := by
    have hprod : Integrable (fun z : Phase =>
        (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ))
        ((volume : Measure Pos).prod (volume : Measure Pos)) :=
      hg.mul_prod hg
    have hvol : (volume : Measure Phase) =
        (volume : Measure Pos).prod (volume : Measure Pos) := rfl
    rw [hvol]
    exact hprod.const_mul (6 / Real.pi ^ 3)
  exact hmaj.mono' fixedW_continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using fixedW_le_prod_majorant z)

/-- The spatial marginal `ρ_W(x) = ∫_v W(x,v) dv`. -/
noncomputable def fixedWMarginal (x : Pos) : ℝ :=
  ∫ v : Pos, fixedW (x, v)

/-- A crude uniform bound on the spatial marginal of `W` (the "bounded
spatial marginal" property of TeX 2282 and 2486–2487). -/
lemma fixedWMarginal_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Pos, |fixedWMarginal x| ≤ M := by
  let M : ℝ := (6 / Real.pi ^ 3) * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
  have hM_nonneg : 0 ≤ M := by
    have hnn : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) :=
      integral_nonneg (fun v => Real.rpow_nonneg (by positivity) _)
    have hc : 0 ≤ 6 / Real.pi ^ 3 := by positivity
    positivity
  refine ⟨M, hM_nonneg, ?_⟩
  intro x
  have hg : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_neg_two
  have hbound : ∀ v : Pos, |fixedW (x, v)| ≤
      (6 / Real.pi ^ 3) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
        (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
    intro v
    have h := fixedW_le_prod_majorant (x, v)
    simpa [mul_assoc] using h
  have hcont : Continuous (fun v : Pos => fixedW (x, v)) :=
    fixedW_continuous.comp (continuous_const.prodMk continuous_id)
  have hconst : Integrable (fun v : Pos =>
      (6 / Real.pi ^ 3) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
        (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    hg.const_mul ((6 / Real.pi ^ 3) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ))
  have hint : Integrable (fun v : Pos => fixedW (x, v)) (volume : Measure Pos) :=
    hconst.mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun v => by simpa [Real.norm_eq_abs] using hbound v)
  have hxpow : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
    have hx1 : 1 ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hintnn : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) :=
    integral_nonneg (fun v => Real.rpow_nonneg (by positivity) _)
  calc |fixedWMarginal x| ≤ ∫ v : Pos, |fixedW (x, v)| := by
        unfold fixedWMarginal
        exact abs_integral_le_integral_abs
    _ ≤ ∫ v : Pos, (6 / Real.pi ^ 3) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
          (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
        exact integral_mono hint.abs hconst
          (fun v => by simpa [Real.norm_eq_abs] using hbound v)
    _ = (6 / Real.pi ^ 3) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
          ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
        rw [integral_const_mul]
    _ ≤ M := by
        unfold M
        have hc : 0 ≤ 6 / Real.pi ^ 3 := by positivity
        calc (6 / Real.pi ^ 3) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
              ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)
            = (6 / Real.pi ^ 3) * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
                ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) := by ring
          _ ≤ (6 / Real.pi ^ 3) * (1 *
                ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) := by
              gcongr
          _ = (6 / Real.pi ^ 3) * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) := by ring

/-! ## Reference one-particle law and `Q_t` -/

/-- The two reference choices in TeX 2485–2487: `q_t = f_t` or
`q_t = (1-N^{-1}) f_t + N^{-1} W`. -/
inductive FixedQChoice where
  | pure
  | mixture
  deriving DecidableEq, Fintype

/-- One-particle reference density for either choice.  Total for all
`N : ℕ` and all `t, z`; at `N = 0` Lean's inverse makes `mixture` equal
`pure`, and at `N = 1` it equals `W`. -/
noncomputable def fixedQ (choice : FixedQChoice) (f : ℝ → Phase → ℝ) (N : ℕ)
    (t : ℝ) (z : Phase) : ℝ :=
  match choice with
  | .pure => f t z
  | .mixture => (1 - (N : ℝ)⁻¹) * f t z + (N : ℝ)⁻¹ * fixedW z

@[simp] lemma fixedQ_pure (f : ℝ → Phase → ℝ) (N : ℕ) (t : ℝ) (z : Phase) :
    fixedQ .pure f N t z = f t z := rfl

lemma fixedQ_mixture (f : ℝ → Phase → ℝ) (N : ℕ) (t : ℝ) (z : Phase) :
    fixedQ .mixture f N t z =
      (1 - (N : ℝ)⁻¹) * f t z + (N : ℝ)⁻¹ * fixedW z := rfl

lemma one_sub_inv_nat_nonneg (N : ℕ) : 0 ≤ 1 - (N : ℝ)⁻¹ := by
  cases N with
  | zero => simp
  | succ n =>
      have hinv : (((n + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
        rw [inv_le_one₀]
        · exact_mod_cast Nat.succ_pos n
        · exact_mod_cast Nat.succ_pos n
      have : (((n + 1 : ℕ) : ℝ))⁻¹ = ((n + 1 : ℕ) : ℝ)⁻¹ := rfl
      linarith [hinv]

lemma fixedQ_nonneg (choice : FixedQChoice) {f : ℝ → Phase → ℝ} {N : ℕ} {t : ℝ}
    (hf : ∀ z, 0 ≤ f t z) (z : Phase) : 0 ≤ fixedQ choice f N t z := by
  cases choice with
  | pure => exact hf z
  | mixture =>
      unfold fixedQ
      have h1 := one_sub_inv_nat_nonneg N
      have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
      have hw : 0 ≤ fixedW z := le_of_lt (fixedW_pos z)
      exact add_nonneg (mul_nonneg h1 (hf z)) (mul_nonneg h2 hw)

/-- The one-particle reference measure `q_t dz`. -/
noncomputable def fixedReferenceMeasure (choice : FixedQChoice) (f : ℝ → Phase → ℝ)
    (N : ℕ) (t : ℝ) : Measure Phase :=
  oneParticleMeasure (fixedQ choice f N t)

/-- The product reference law `Q_t = q_t^{⊗N}` (TeX 2485–2487). -/
noncomputable def fixedReferenceLaw (choice : FixedQChoice) (f : ℝ → Phase → ℝ)
    (N : ℕ) (t : ℝ) : Measure (Config N) :=
  productMeasure (fixedReferenceMeasure choice f N t) N

/-- The first-`k` reference product law `Q_t^{(k)} = q_t^{⊗k}`, where
`q_t` uses the system size `N` in the mixture coefficient
`1 - N^{-1}` (TeX 2485–2489). -/
noncomputable def fixedReferenceMarginalLaw (choice : FixedQChoice)
    (f : ℝ → Phase → ℝ) (N k : ℕ) (t : ℝ) : Measure (Config k) :=
  productMeasure (fixedReferenceMeasure choice f N t) k


abbrev WNormE := WithLp 2 (Pos × Pos)

lemma WNormE_finrank : Module.finrank ℝ WNormE = 6 := by
  have h := (WithLp.linearEquiv 2 ℝ (Pos × Pos)).finrank_eq
  rw [h, Module.finrank_prod]
  simp

lemma phaseNormSq_ofLp (w : WNormE) : phaseNormSq (WithLp.ofLp w) = ‖w‖ ^ 2 := by
  rw [phaseNormSq_def, WithLp.prod_norm_sq_eq_of_L2]
  rfl

lemma WNorm_level_equiv (t : ℝ) (ht : 0 < t) (w : WNormE) :
    t ≤ (1 + ‖w‖ ^ 2) ^ (-4 : ℝ) ↔
      ‖w‖ ^ 2 ≤ t ^ (-1 / 4 : ℝ) - 1 := by
  set A : ℝ := 1 + ‖w‖ ^ 2 with hAdef
  have hA : 0 < A := by rw [hAdef]; positivity
  have ht14 : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht _
  have hiff1 : t ≤ A ^ (-4 : ℝ) ↔ t ^ (1 / 4 : ℝ) ≤ (A ^ (-4 : ℝ)) ^ (1 / 4 : ℝ) :=
    (Real.rpow_le_rpow_iff ht.le (Real.rpow_nonneg hA.le _) (by norm_num : (0 : ℝ) < 1 / 4)).symm
  have hpow : (A ^ (-4 : ℝ)) ^ (1 / 4 : ℝ) = A⁻¹ := by
    rw [← Real.rpow_mul hA.le]
    norm_num
    exact Real.rpow_neg_one A
  rw [hpow] at hiff1
  have hiff2 : t ^ (1 / 4 : ℝ) ≤ A⁻¹ ↔ A ≤ t ^ (-1 / 4 : ℝ) := by
    have hneg : t ^ (-1 / 4 : ℝ) = (t ^ (1 / 4 : ℝ))⁻¹ := by
      rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg ht.le]
    rw [hneg]
    constructor
    · intro h; exact le_inv_of_le_inv₀ ht14 h
    · intro h; exact le_inv_of_le_inv₀ hA h
  rw [hiff1, hiff2]
  constructor
  · intro h; rw [hAdef] at h; linarith
  · intro h; rw [hAdef]; linarith

lemma WNorm_levelSet_eq_ball (t : ℝ) (ht : 0 < t) :
    {w : WNormE | t ≤ (1 + ‖w‖ ^ 2) ^ (-4 : ℝ)} =
      if t ≤ 1 then Metric.closedBall (0 : WNormE) (Real.sqrt (t ^ (-1 / 4 : ℝ) - 1)) else ∅ := by
  ext w
  by_cases ht1 : t ≤ 1
  · simp only [Set.mem_ofPred_eq, ite_eq_left ht1, Metric.mem_closedBall, dist_zero_right]
    rw [WNorm_level_equiv t ht w]
    have ht14 : 1 ≤ t ^ (-1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_ge ht ht1 (z := (-1 / 4 : ℝ)) (y := 0) (by norm_num)
      simpa using h
    have hsub : 0 ≤ t ^ (-1 / 4 : ℝ) - 1 := by linarith
    rw [Real.le_sqrt (norm_nonneg _) hsub]
  · simp only [Set.mem_ofPred_eq, ite_eq_right ht1]
    constructor
    · intro h
      have hlt : t ^ (-1 / 4 : ℝ) < 1 := by
        have hlt2 : 1 < t := lt_of_not_ge ht1
        exact Real.rpow_lt_one_of_one_lt_of_neg hlt2 (by norm_num : (-1 / 4 : ℝ) < 0)
      have := WNorm_level_equiv t ht w
      rw [this] at h
      have hsq : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
      linarith
    · intro h; exact h.elim

lemma WNorm_level_volume (t : ℝ) (ht : 0 < t) :
    volume {w : WNormE | t ≤ (1 + ‖w‖ ^ 2) ^ (-4 : ℝ)} =
      if t ≤ 1 then ENNReal.ofReal ((t ^ (-1 / 4 : ℝ) - 1) ^ 3 * (Real.pi ^ 3 / 6)) else 0 := by
  rw [WNorm_levelSet_eq_ball t ht]
  by_cases ht1 : t ≤ 1
  · simp only [ite_eq_left ht1]
    have ht14 : 1 ≤ t ^ (-1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_ge ht ht1 (z := (-1 / 4 : ℝ)) (y := 0) (by norm_num)
      simpa using h
    have hu : 0 ≤ t ^ (-1 / 4 : ℝ) - 1 := by linarith
    have hvol := InnerProductSpace.volume_closedBall_of_dim_even
      (E := WNormE) (k := 3) (by rw [WNormE_finrank]) (0 : WNormE)
      (Real.sqrt (t ^ (-1 / 4 : ℝ) - 1))
    rw [hvol]
    rw [WNormE_finrank]
    have hpow : (ENNReal.ofReal (Real.sqrt (t ^ (-1 / 4 : ℝ) - 1))) ^ (6 : ℕ) =
        ENNReal.ofReal ((t ^ (-1 / 4 : ℝ) - 1) ^ 3) := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
      congr 1
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hu]
    rw [hpow]
    have hfac : (Real.pi ^ 3 / ((3 : ℕ).factorial : ℝ)) = Real.pi ^ 3 / 6 := by norm_num
    rw [hfac]
    rw [← ENNReal.ofReal_mul (pow_nonneg hu 3)]
  · simp only [ite_eq_right ht1, measure_empty]

lemma WNorm_cube_identity {t : ℝ} (ht : 0 ≤ t) :
    (t ^ (-1 / 4 : ℝ) - 1) ^ 3 =
      t ^ (-3 / 4 : ℝ) - 3 * t ^ (-1 / 2 : ℝ) + 3 * t ^ (-1 / 4 : ℝ) - 1 := by
  rcases eq_or_lt_of_le ht with h0 | htpos
  · subst t
    norm_num
  · have h2 : (t ^ (-1 / 4 : ℝ)) ^ 2 = t ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (t ^ (-1 / 4 : ℝ)) 2, ← Real.rpow_mul htpos.le]
      norm_num
    have h3 : (t ^ (-1 / 4 : ℝ)) ^ 3 = t ^ (-3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (t ^ (-1 / 4 : ℝ)) 3, ← Real.rpow_mul htpos.le]
      norm_num
    nlinarith [h2, h3]

lemma WNorm_cube_intervalIntegrable :
    IntervalIntegrable (fun t : ℝ => (t ^ (-1 / 4 : ℝ) - 1) ^ 3) volume 0 1 := by
  have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := 1) (r := -3/4) (by norm_num)
  have h2 := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := 1) (r := -1/2) (by norm_num)
  have h3 := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := 1) (r := -1/4) (by norm_num)
  have h4 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 := intervalIntegrable_const
  have hexp : IntervalIntegrable
      (fun t : ℝ => t ^ (-3 / 4 : ℝ) - 3 * t ^ (-1 / 2 : ℝ) + 3 * t ^ (-1 / 4 : ℝ) - 1)
      volume 0 1 :=
    ((h1.sub (h2.const_mul 3)).add (h3.const_mul 3)).sub h4
  refine hexp.congr_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
  have ht0 : 0 ≤ t := by
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact le_of_lt ht.1
  exact (WNorm_cube_identity ht0).symm

lemma WNorm_integral_cube :
    (∫ t in (0 : ℝ)..1, (t ^ (-1 / 4 : ℝ) - 1) ^ 3) = 1 := by
  have hcongr : Set.EqOn (fun t : ℝ => (t ^ (-1 / 4 : ℝ) - 1) ^ 3)
      (fun t : ℝ => t ^ (-3 / 4 : ℝ) - 3 * t ^ (-1 / 2 : ℝ) + 3 * t ^ (-1 / 4 : ℝ) - 1)
      (Set.uIcc 0 1) := by
    intro t ht
    have ht0 : 0 ≤ t := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ht.1
    exact WNorm_cube_identity ht0
  rw [intervalIntegral.integral_congr hcongr]
  have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := 1) (r := -3/4) (by norm_num)
  have h2 := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := 1) (r := -1/2) (by norm_num)
  have h3 := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := 1) (r := -1/4) (by norm_num)
  have h4 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 := intervalIntegrable_const
  have hA : IntervalIntegrable
      (fun t : ℝ => t ^ (-3 / 4 : ℝ) - 3 * t ^ (-1 / 2 : ℝ) + 3 * t ^ (-1 / 4 : ℝ))
      volume 0 1 := (h1.sub (h2.const_mul 3)).add (h3.const_mul 3)
  rw [intervalIntegral.integral_sub hA h4]
  rw [intervalIntegral.integral_add (h1.sub (h2.const_mul 3)) (h3.const_mul 3)]
  rw [intervalIntegral.integral_sub h1 (h2.const_mul 3)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_const]
  have hi1 : (∫ t in (0:ℝ)..1, t ^ (-3 / 4 : ℝ)) = 4 := by
    rw [integral_rpow]; norm_num; left; norm_num
  have hi2 : (∫ t in (0:ℝ)..1, t ^ (-1 / 2 : ℝ)) = 2 := by
    rw [integral_rpow]; norm_num; left; norm_num
  have hi3 : (∫ t in (0:ℝ)..1, t ^ (-1 / 4 : ℝ)) = 4 / 3 := by
    rw [integral_rpow]; norm_num; left; norm_num
  rw [hi1, hi2, hi3]
  simp
  norm_num

lemma WNorm_g_integrable :
    Integrable (fun w : WNormE => (1 + ‖w‖ ^ 2) ^ (-4 : ℝ)) (volume : Measure WNormE) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := WNormE)
    (μ := (volume : Measure WNormE)) (r := 8) (by
      rw [WNormE_finrank]; norm_num)
  convert h using 1
  ext w; norm_num

lemma WNorm_g_continuous :
    Continuous (fun w : WNormE => (1 + ‖w‖ ^ 2) ^ (-4 : ℝ)) := by
  have hbase : Continuous (fun w : WNormE => 1 + ‖w‖ ^ 2) := by fun_prop
  exact hbase.rpow_const (fun w => Or.inl (by positivity))

lemma WNorm_E_integral_real :
    (∫ w : WNormE, (1 + ‖w‖ ^ 2) ^ (-4 : ℝ) ∂volume) = Real.pi ^ 3 / 6 := by
  let g : WNormE → ℝ := fun w => (1 + ‖w‖ ^ 2) ^ (-4 : ℝ)
  have hg_cont : Continuous g := WNorm_g_continuous
  have hg_int : Integrable g (volume : Measure WNormE) := WNorm_g_integrable
  have hnn : 0 ≤ᵐ[volume] g := Eventually.of_forall fun w => Real.rpow_nonneg (by positivity) _
  have hlayer := MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul
    (μ := (volume : Measure WNormE)) (f := g) hnn hg_cont.aemeasurable (p := 1) (by norm_num)
  have hlayer' : (∫⁻ w : WNormE, ENNReal.ofReal (g w) ∂volume) =
      ∫⁻ t in Set.Ioi (0 : ℝ), volume {w : WNormE | t ≤ g w} := by
    have hleft : (∫⁻ w : WNormE, ENNReal.ofReal (g w ^ (1:ℝ)) ∂volume) =
        ∫⁻ w : WNormE, ENNReal.ofReal (g w) ∂volume := by
      congr with w; rw [Real.rpow_one]
    have hright : ENNReal.ofReal (1:ℝ) * ∫⁻ t in Set.Ioi (0:ℝ),
        volume {w : WNormE | t ≤ g w} * ENNReal.ofReal (t ^ ((1:ℝ) - 1)) =
        ∫⁻ t in Set.Ioi (0:ℝ), volume {w : WNormE | t ≤ g w} := by
      rw [show (1:ℝ) = 1 by norm_num, ENNReal.ofReal_one, one_mul]
      congr with t
      rw [sub_self, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    rw [hleft, hright] at hlayer
    exact hlayer
  have hcongr : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))),
      volume {w : WNormE | t ≤ g w} =
        if t ≤ 1 then ENNReal.ofReal ((t ^ (-1 / 4 : ℝ) - 1) ^ 3 * (Real.pi ^ 3 / 6)) else 0 := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact WNorm_level_volume t ht
  have hstep2 : (∫⁻ t in Set.Ioi (0 : ℝ),
        volume {w : WNormE | t ≤ g w}) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((t ^ (-1 / 4 : ℝ) - 1) ^ 3 * (Real.pi ^ 3 / 6)) := by
    rw [lintegral_congr_ae hcongr]
    have hIf : (∫⁻ t in Set.Ioi (0 : ℝ),
          (if t ≤ 1 then ENNReal.ofReal ((t ^ (-1 / 4 : ℝ) - 1) ^ 3 * (Real.pi ^ 3 / 6)) else 0)) =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          (Set.Ioc (0 : ℝ) 1).indicator
            (fun t : ℝ => ENNReal.ofReal ((t ^ (-1 / 4 : ℝ) - 1) ^ 3 * (Real.pi ^ 3 / 6))) t := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [Set.indicator_apply]
      by_cases h : t ≤ 1
      · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, h⟩
        rw [ite_eq_left h, ite_eq_left hmem]
      · have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun hm => h hm.2
        rw [ite_eq_right h, ite_eq_right hnot]
    rw [hIf, setLIntegral_indicator measurableSet_Ioc]
    have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 := by
      ext x; constructor
      · intro hx; exact hx.1
      · intro hx; exact ⟨hx, hx.1⟩
    rw [hinter]
  have hFintble : IntegrableOn
      (fun t : ℝ => (t ^ (-1 / 4 : ℝ) - 1) ^ 3 * (Real.pi ^ 3 / 6))
      (Set.Ioc (0 : ℝ) 1) volume := by
    have h := WNorm_cube_intervalIntegrable.mul_const (Real.pi ^ 3 / 6)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact h
  have hFnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
      (fun t : ℝ => (t ^ (-1 / 4 : ℝ) - 1) ^ 3 * (Real.pi ^ 3 / 6)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have ht14 : 1 ≤ t ^ (-1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (z := (-1 / 4 : ℝ)) (y := 0) (by norm_num)
      simpa using h
    have hu : 0 ≤ t ^ (-1 / 4 : ℝ) - 1 := by linarith
    exact mul_nonneg (pow_nonneg hu 3) (by positivity)
  have hlintegral_eq_integral :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((t ^ (-1 / 4 : ℝ) - 1) ^ 3 * (Real.pi ^ 3 / 6))) =
        ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1,
          (t ^ (-1 / 4 : ℝ) - 1) ^ 3 * (Real.pi ^ 3 / 6)) := by
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hFintble hFnonneg).symm
  have hreal_int : (∫ t in Set.Ioc (0 : ℝ) 1,
        (t ^ (-1 / 4 : ℝ) - 1) ^ 3 * (Real.pi ^ 3 / 6)) = Real.pi ^ 3 / 6 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcomm : (fun t : ℝ => (t ^ (-1 / 4 : ℝ) - 1) ^ 3 * (Real.pi ^ 3 / 6)) =
        fun t : ℝ => (Real.pi ^ 3 / 6) * (t ^ (-1 / 4 : ℝ) - 1) ^ 3 := by
      funext t; ring
    rw [hcomm, intervalIntegral.integral_const_mul, WNorm_integral_cube]
    ring
  have hresult : (∫⁻ w : WNormE, ENNReal.ofReal (g w) ∂volume) =
      ENNReal.ofReal (Real.pi ^ 3 / 6) := by
    rw [hlayer', hstep2, hlintegral_eq_integral, hreal_int]
  have hof : ENNReal.ofReal (∫ w : WNormE, g w ∂volume) =
      ENNReal.ofReal (Real.pi ^ 3 / 6) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hnn]
    exact hresult
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun w => Real.rpow_nonneg (by positivity) _))
    (by positivity)).1 hof

theorem fixedW_integral_one :
    (∫ z : Phase, fixedW z ∂(volume : Measure Phase)) = 1 := by
  have hWof (w : WNormE) : fixedW (WithLp.ofLp w) =
      (6 / Real.pi ^ 3) * (1 + ‖w‖ ^ 2) ^ (-4 : ℝ) := by
    rw [fixedW_eq_rpow, phaseNormSq_ofLp]
  have hmp := WithLp.volume_preserving_ofLp Pos Pos
  have hmeas : Measurable (fun z : Phase => ENNReal.ofReal (fixedW z)) :=
    ENNReal.measurable_ofReal.comp fixedW_measurable
  have hcomp := hmp.lintegral_comp hmeas
  have hlint_phase : (∫⁻ z : Phase, ENNReal.ofReal (fixedW z) ∂volume) =
      ENNReal.ofReal 1 := by
    rw [← hcomp]
    have hfun : (fun w : WNormE => ENNReal.ofReal (fixedW (WithLp.ofLp w))) =
        fun w : WNormE => ENNReal.ofReal (6 / Real.pi ^ 3) *
          ENNReal.ofReal ((1 + ‖w‖ ^ 2) ^ (-4 : ℝ)) := by
      funext w
      rw [hWof w]
      rw [ENNReal.ofReal_mul (by positivity)]
    rw [hfun]
    have hgmeas : Measurable (fun w : WNormE => ENNReal.ofReal ((1 + ‖w‖ ^ 2) ^ (-4 : ℝ))) :=
      ENNReal.measurable_ofReal.comp WNorm_g_continuous.measurable
    rw [lintegral_const_mul _ hgmeas]
    have hglin : (∫⁻ w : WNormE, ENNReal.ofReal ((1 + ‖w‖ ^ 2) ^ (-4 : ℝ)) ∂volume) =
        ENNReal.ofReal (Real.pi ^ 3 / 6) := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal WNorm_g_integrable
        (Eventually.of_forall fun w => Real.rpow_nonneg (by positivity) _)]
      rw [WNorm_E_integral_real]
    rw [hglin, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [ne_of_gt Real.pi_pos]
  have hnonneg : 0 ≤ ∫ z : Phase, fixedW z ∂(volume : Measure Phase) :=
    integral_nonneg (fun z => le_of_lt (fixedW_pos z))
  have hof : ENNReal.ofReal (∫ z : Phase, fixedW z ∂(volume : Measure Phase)) = 1 := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal fixedW_integrable
      (Eventually.of_forall fun z => le_of_lt (fixedW_pos z))]
    simpa using hlint_phase
  have h := congrArg ENNReal.toReal hof
  simpa [ENNReal.toReal_ofReal hnonneg] using h





/-! ## `L_N`, dyadic integers and Radon–Nikodym log likelihoods -/

/-- `L_N = log N / log(2 + log N)` of TeX 2501 (`eq:fixed-inf`).  It is total
for every `N : ℕ`; at `N = 0` and `N = 1`, Mathlib's `Real.log` gives
`L_N = 0`, while the denominator is always strictly positive. -/
noncomputable def fixedLN (N : ℕ) : ℝ :=
  Real.log (N : ℝ) / Real.log (2 + Real.log (N : ℝ))

lemma fixedLN_denom_pos (N : ℕ) :
    0 < Real.log (2 + Real.log (N : ℝ)) := by
  apply Real.log_pos
  have hlog : 0 ≤ Real.log (N : ℝ) := by
    cases N with
    | zero => simp
    | succ n =>
        apply Real.log_nonneg
        show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  linarith

lemma fixedLN_nonneg (N : ℕ) : 0 ≤ fixedLN N := by
  unfold fixedLN
  apply div_nonneg
  · cases N with
    | zero => simp
    | succ n =>
        apply Real.log_nonneg
        show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  · exact le_of_lt (fixedLN_denom_pos N)

lemma fixedLN_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) : 0 < fixedLN N := by
  unfold fixedLN
  apply div_pos
  · apply Real.log_pos
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  · exact fixedLN_denom_pos N

@[simp] lemma fixedLN_zero : fixedLN 0 = 0 := by
  unfold fixedLN
  simp

@[simp] lemma fixedLN_one : fixedLN 1 = 0 := by
  unfold fixedLN
  simp

/-- A natural number is dyadic if it is a power of two (TeX 2508). -/
def IsDyadicNat (N : ℕ) : Prop := ∃ j : ℕ, N = 2 ^ j

lemma isDyadicNat_one : IsDyadicNat 1 := ⟨0, by norm_num⟩

lemma isDyadicNat_two_pow (j : ℕ) : IsDyadicNat (2 ^ j) := ⟨j, rfl⟩

/-! ## Radon–Nikodym log density -/

/-- The logarithm of the Radon–Nikodym density `dμ/dν`, as a total real-valued
function: `log ((μ.rnDeriv ν x).toReal)`.  It is measurable for every pair of
measures (`Measure.measurable_rnDeriv`); outside the absolutely continuous
case it carries the total convention of `Measure.rnDeriv`. -/
noncomputable def rnLogLikelihood {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) : α → ℝ :=
  fun x => Real.log ((μ.rnDeriv ν x).toReal)

lemma rnLogLikelihood_measurable {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) : Measurable (rnLogLikelihood μ ν) := by
  unfold rnLogLikelihood
  exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv μ ν))

/-- `Λ_t^{(k)} = log(F_t^{(k)} / Q_t^{(k)})` of TeX 2488–2489 for the fixed
reference laws, where `F_t^{(k)}` is the first-`k` marginal of the particle law
and `Q_t^{(k)}` is the `k`-fold product of `q_t`. -/
noncomputable def fixedMarginalLogLikelihood {N : ℕ} (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) {k : ℕ} (hk : k ≤ N)
    (t : ℝ) : Config k → ℝ :=
  rnLogLikelihood (marginalLaw S (f 0) t k hk)
    (fixedReferenceMarginalLaw choice f N k t)

/-- The full log-likelihood `Λ_t := Λ_t^{(N)} = log(F_t/Q_t)` of TeX
2488–2489. -/
noncomputable def fixedLogLikelihood (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ) : Config N → ℝ :=
  rnLogLikelihood (particleLaw S (f 0) t) (fixedReferenceLaw choice f N t)

lemma marginalLaw_self {N : ℕ} (S : ℝ → Config N → Config N)
    (fin : Phase → ℝ) (t : ℝ) :
    marginalLaw S fin t N le_rfl = particleLaw S fin t := by
  unfold marginalLaw firstKMarginal
  have h : (fun Z : Config N => fun i : Fin N => Z (Fin.castLE le_rfl i)) = id := by
    funext Z i
    simp
  rw [h, Measure.map_id]

lemma fixedMarginalLogLikelihood_self {N : ℕ} (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ) :
    fixedMarginalLogLikelihood choice S f (k := N) le_rfl t =
      fixedLogLikelihood N choice S f t := by
  unfold fixedMarginalLogLikelihood fixedLogLikelihood
  rw [marginalLaw_self]
  rfl

lemma fixedLogLikelihood_measurable (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ) :
    Measurable (fixedLogLikelihood N choice S f t) := by
  unfold fixedLogLikelihood
  exact rnLogLikelihood_measurable _ _

lemma fixedLogLikelihood_event_measurableSet (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t x : ℝ) :
    MeasurableSet {Z : Config N | fixedLogLikelihood N choice S f t Z ≤ x} := by
  exact measurableSet_le (fixedLogLikelihood_measurable N choice S f t) measurable_const

/-! ## Event probabilities `F_t {Λ_t ≤ x}` and the supremum over `[T/2,T]` -/

/-- The probability `F_t {Λ_t ≤ x}` where `F_t` is the particle law (TeX
2496, 2503). -/
noncomputable def fixedEventProbability (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ :=
  (particleLaw S (f 0) t).real
    {Z : Config N | fixedLogLikelihood N choice S f t Z ≤ x}

/-- The supremum `sup_{T/2 ≤ t ≤ T} F_t {Λ_t ≤ x}`.  For `T ≤ 0` the range is
empty when `T < 0` (`sSup ∅ = 0`) and `[0,0]` at `T = 0`; the theorem
statements require `T > 0`. -/
noncomputable def fixedEventSupProbability (T : ℝ) (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (x : ℝ) : ℝ :=
  sSup (Set.range (fun t : fixedMidTimeInterval T =>
    fixedEventProbability N choice S f t.1 x))

lemma fixedEventProbability_nonneg (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t x : ℝ) :
    0 ≤ fixedEventProbability N choice S f t x := by
  unfold fixedEventProbability
  exact measureReal_nonneg

lemma fixedEventProbability_le_one (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t x : ℝ)
    [IsProbabilityMeasure (particleLaw S (f 0) t)] :
    fixedEventProbability N choice S f t x ≤ 1 := by
  unfold fixedEventProbability
  have hle : particleLaw S (f 0) t
      {Z : Config N | fixedLogLikelihood N choice S f t Z ≤ x} ≤
      particleLaw S (f 0) t Set.univ := measure_mono (Set.subset_univ _)
  have hfin : particleLaw S (f 0) t Set.univ ≠ ⊤ := by
    rw [measure_univ]
    simp
  calc (particleLaw S (f 0) t
        {Z : Config N | fixedLogLikelihood N choice S f t Z ≤ x}).toReal
      ≤ (particleLaw S (f 0) t Set.univ).toReal :=
        ENNReal.toReal_mono hfin hle
    _ = (1 : ℝ≥0∞).toReal := by rw [measure_univ]
    _ = 1 := by simp

lemma fixedEventSupProbability_nonneg {T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (choice : FixedQChoice) (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (x : ℝ)
    (hprob : ∀ t ∈ fixedMidTimeInterval T,
      IsProbabilityMeasure (particleLaw S (f 0) t)) :
    0 ≤ fixedEventSupProbability T N choice S f x := by
  unfold fixedEventSupProbability
  obtain ⟨t₀, ht₀⟩ := fixedMidTimeInterval_nonempty (T := T) hT
  have hmem : fixedEventProbability N choice S f t₀ x ∈
      Set.range (fun t : fixedMidTimeInterval T =>
        fixedEventProbability N choice S f t.1 x) := ⟨⟨t₀, ht₀⟩, rfl⟩
  have hbdd : BddAbove (Set.range (fun t : fixedMidTimeInterval T =>
      fixedEventProbability N choice S f t.1 x)) := by
    refine ⟨1, ?_⟩
    rintro s ⟨t, rfl⟩
    haveI := hprob t.1 t.2
    exact fixedEventProbability_le_one N choice S f t.1 x
  exact le_trans (fixedEventProbability_nonneg N choice S f t₀ x)
    (le_csSup hbdd hmem)

lemma fixedEventSupProbability_le_one {T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (choice : FixedQChoice) (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (x : ℝ)
    (hprob : ∀ t ∈ fixedMidTimeInterval T,
      IsProbabilityMeasure (particleLaw S (f 0) t)) :
    fixedEventSupProbability T N choice S f x ≤ 1 := by
  unfold fixedEventSupProbability
  obtain ⟨t₀, ht₀⟩ := fixedMidTimeInterval_nonempty (T := T) hT
  refine csSup_le ⟨fixedEventProbability N choice S f t₀ x, ⟨⟨t₀, ht₀⟩, rfl⟩⟩ ?_
  rintro s ⟨t, rfl⟩
  have hinst := hprob t.1 t.2
  letI : IsProbabilityMeasure (particleLaw S (f 0) t.1) := hinst
  exact fixedEventProbability_le_one N choice S f t.1 x

lemma fixedEventSupProbability_eq_zero_of_midTimeInterval_empty {T : ℝ}
    (hT : T < 0) (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (x : ℝ) :
    fixedEventSupProbability T N choice S f x = 0 := by
  unfold fixedEventSupProbability
  have hempty : fixedMidTimeInterval T = ∅ := fixedMidTimeInterval_eq_empty_of_neg hT
  have hrange : Set.range (fun t : fixedMidTimeInterval T =>
      fixedEventProbability N choice S f t.1 x) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨t, rfl⟩
    have h : t.1 ∈ fixedMidTimeInterval T := t.2
    have h1 : T / 2 ≤ t.1 := h.1
    have h2 : t.1 ≤ T := h.2
    linarith
  rw [hrange, Real.sSup_empty]



/-! ## Comparison-density normalisation (proved by layer cake) -/

/-- Conditional version of the `W` normalisation.  The unconditional proof is
`fixedW_integral_one` in the preceding section. -/
lemma fixedW_integral_one_of_mass (hW : (∫ z : Phase, fixedW z ∂(volume : Measure Phase)) = 1) :
    (∫ z : Phase, fixedW z ∂(volume : Measure Phase)) = 1 := hW

/-! ## Basic properties of the reference densities and laws -/

lemma fixedQ_integrable (choice : FixedQChoice) {f : ℝ → Phase → ℝ} {N : ℕ} {t : ℝ}
    (hf : Integrable (f t) (volume : Measure Phase)) :
    Integrable (fixedQ choice f N t) (volume : Measure Phase) := by
  cases choice with
  | pure =>
      rwa [show fixedQ .pure f N t = f t from rfl]
  | mixture =>
      have hsum := (hf.const_mul (1 - (N : ℝ)⁻¹)).add
        (fixedW_integrable.const_mul (N : ℝ)⁻¹)
      convert hsum using 1
      funext z
      simp [fixedQ]

lemma fixedQ_integral_one_of_mass (choice : FixedQChoice) {f : ℝ → Phase → ℝ} {N : ℕ} {t : ℝ}
    (hf : Integrable (f t) (volume : Measure Phase))
    (hf_int : (∫ z : Phase, f t z ∂(volume : Measure Phase)) = 1)
    (hW : (∫ z : Phase, fixedW z ∂(volume : Measure Phase)) = 1) :
    (∫ z : Phase, fixedQ choice f N t z ∂(volume : Measure Phase)) = 1 := by
  cases choice with
  | pure => simpa [fixedQ] using hf_int
  | mixture =>
      have hWint := fixedW_integrable
      unfold fixedQ
      rw [integral_add (hf.const_mul _) (hWint.const_mul _),
        integral_const_mul, integral_const_mul, hf_int, hW]
      ring

lemma fixedQ_nonneg_of_pos (choice : FixedQChoice) {f : ℝ → Phase → ℝ} {N : ℕ} {t : ℝ}
    (hf : ∀ z : Phase, 0 ≤ f t z) (z : Phase) :
    0 ≤ fixedQ choice f N t z := by
  cases choice with
  | pure => exact hf z
  | mixture =>
      unfold fixedQ
      have h1 := one_sub_inv_nat_nonneg N
      have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
      have hw : 0 ≤ fixedW z := le_of_lt (fixedW_pos z)
      exact add_nonneg (mul_nonneg h1 (hf z)) (mul_nonneg h2 hw)

lemma fixedReferenceMeasure_isProbability (choice : FixedQChoice) {f : ℝ → Phase → ℝ} {N : ℕ}
    {t : ℝ} (hf : Integrable (f t) (volume : Measure Phase))
    (hf_pos : ∀ z : Phase, 0 ≤ f t z)
    (hf_int : (∫ z : Phase, f t z ∂(volume : Measure Phase)) = 1)
    (hW : (∫ z : Phase, fixedW z ∂(volume : Measure Phase)) = 1) :
    IsProbabilityMeasure (fixedReferenceMeasure choice f N t) := by
  unfold fixedReferenceMeasure
  apply isProbabilityMeasure_oneParticleMeasure
  · exact fixedQ_integrable choice hf
  · exact fixedQ_nonneg_of_pos choice hf_pos
  · exact fixedQ_integral_one_of_mass choice hf hf_int hW

lemma fixedReferenceLaw_isProbability (choice : FixedQChoice) {f : ℝ → Phase → ℝ} {N : ℕ}
    {t : ℝ} (hμ : IsProbabilityMeasure (fixedReferenceMeasure choice f N t)) :
    IsProbabilityMeasure (fixedReferenceLaw choice f N t) := by
  have := hμ
  unfold fixedReferenceLaw productMeasure
  infer_instance

lemma fixedReferenceMarginalLaw_isProbability (choice : FixedQChoice)
    {f : ℝ → Phase → ℝ} {N k : ℕ} {t : ℝ}
    (hμ : IsProbabilityMeasure (fixedReferenceMeasure choice f N t)) :
    IsProbabilityMeasure (fixedReferenceMarginalLaw choice f N k t) := by
  have := hμ
  unfold fixedReferenceMarginalLaw productMeasure
  infer_instance

/-! ## Vlasov regularity windows and bounded-Lipschitz predicates -/

/-- Classical Vlasov solution on the closed window `[0,T]` (compare
`IsClassicalVlasovOnInterval` of `Setting/Profile`, whose interval is
`[0,T+1]`).  This is the form used in TeX 2274–2276 and 2492–2509. -/
structure IsFixedClassicalVlasovOn (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2)
    ((fixedTimeInterval T) ×ˢ (Set.univ : Set Phase))
  integrable : ∀ t ∈ fixedTimeInterval T, Integrable (f t)
  spatialDensity_integrable : ∀ t ∈ fixedTimeInterval T, ∀ x : Pos,
    Integrable (fun v : Pos => f t (x, v))
  field_integrable : ∀ t ∈ fixedTimeInterval T, ∀ x : Pos,
    Integrable (fun y : Pos => spatialDensity f t y • rieszKernel α (x - y))
  equation : ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
    fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
      ((fixedTimeInterval T) ×ˢ (Set.univ : Set Phase)) (t, z)
      (1, (velocity z, rieszField α f t (position z))) = 0

/-- Uniform boundedness and Lipschitz continuity on `[0,T]` in the phase
variable, with respect to the paper's Euclidean phase distance. -/
structure FixedBoundedLipschitzOn (T : ℝ) (g : ℝ → Phase → Pos) : Prop where
  bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ fixedTimeInterval T, ∀ z : Phase, ‖g t z‖ ≤ C
  lipschitz : ∃ L : ℝ, 0 ≤ L ∧
    ∀ t ∈ fixedTimeInterval T, ∀ z z' : Phase,
      ‖g t z - g t z'‖ ≤ L * phaseDist z z'

/-! ## Initial data packages -/

/-- Raw bundled datum: `(f₀, (f_t), (S_N))`, where `f₀` is the initial
one-particle density, `f_t` its Vlasov profile, and `S_N` the `N`-particle
Newton flows defining `F_t = (S_t)_# G_0`. -/
abbrev FixedDatumRaw : Type :=
  (Phase → ℝ) × (ℝ → Phase → ℝ) × ((N : ℕ) → ℝ → Config N → Config N)

/-- Initial probability density of a bundled datum. -/
def fixedDatumInitial (x : FixedDatumRaw) : Phase → ℝ := x.1

/-- Vlasov profile of a bundled datum. -/
def fixedDatumProfile (x : FixedDatumRaw) : ℝ → Phase → ℝ := x.2.1

/-- Family of `N`-particle flows of a bundled datum. -/
def fixedDatumFlows (x : FixedDatumRaw) :
    (N : ℕ) → ℝ → Config N → Config N := x.2.2

/-- Core properties of a datum for `theo:fixed`: positivity, classical Vlasov
solution on `[0,T]`, unit mass at every time, bounded Lipschitz field and
score, and Riesz Newton flows for every `N` (TeX 2274–2276, 2485–2497). -/
structure FixedDatumCore (T : ℝ) (x : FixedDatumRaw) : Prop where
  hT : 0 < T
  initial_eq : fixedDatumProfile x 0 = fixedDatumInitial x
  positive : ∀ t ∈ fixedTimeInterval T, ∀ z : Phase, 0 < fixedDatumProfile x t z
  classical : IsFixedClassicalVlasovOn 2 T (fixedDatumProfile x)
  mass_one : ∀ t ∈ fixedTimeInterval T,
    (∫ z : Phase, fixedDatumProfile x t z ∂(volume : Measure Phase)) = 1
  field_boundedLipschitz : FixedBoundedLipschitzOn T
    (fun t z => rieszField 2 (fixedDatumProfile x) t (position z))
  score_boundedLipschitz : FixedBoundedLipschitzOn T (velocityScore (fixedDatumProfile x))
  flows : ∀ N : ℕ, IsRieszParticleFlow 2 (fixedDatumFlows x N)

/-- Finite-regularity datum of `theo:fixed`: `f₀` and all `f_t` are `C^M`
in the phase variable, every phase derivative through order `M` has rapid
decay uniformly on `[0,T]`, and the core properties hold. -/
structure IsFiniteFixedDatum (M : ℕ) (T : ℝ) (x : FixedDatumRaw) : Prop
    extends FixedDatumCore T x where
  contDiff_initial : ContDiff ℝ (M : ℕ∞) (fixedDatumInitial x)
  contDiff_time : ∀ t ∈ fixedTimeInterval T,
    ContDiff ℝ (M : ℕ∞) (fixedDatumProfile x t)
  rapid_decay : ∀ j : ℕ, j ≤ M → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k *
        ‖iteratedFDeriv ℝ j (fixedDatumProfile x t) z‖ ≤ C

/-- Smooth datum of `theo:fixed`: `C^∞` with rapid decay at all orders. -/
structure IsSmoothFixedDatum (T : ℝ) (x : FixedDatumRaw) : Prop
    extends FixedDatumCore T x where
  contDiff_initial : ContDiff ℝ (⊤ : ℕ∞) (fixedDatumInitial x)
  contDiff_time : ∀ t ∈ fixedTimeInterval T,
    ContDiff ℝ (⊤ : ℕ∞) (fixedDatumProfile x t)
  rapid_decay : ∀ j k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k *
        ‖iteratedFDeriv ℝ j (fixedDatumProfile x t) z‖ ≤ C

lemma IsSmoothFixedDatum.toFinite {T : ℝ} {x : FixedDatumRaw}
    (hx : IsSmoothFixedDatum T x) (M : ℕ) :
    IsFiniteFixedDatum M T x where
  toFixedDatumCore := hx.toFixedDatumCore
  contDiff_initial := hx.contDiff_initial.of_le (by simp)
  contDiff_time t ht := (hx.contDiff_time t ht).of_le (by simp)
  rapid_decay j _ k := hx.rapid_decay j k

lemma FixedDatumCore.initial_mass_one {T : ℝ} {x : FixedDatumRaw}
    (hx : FixedDatumCore T x) :
    (∫ z : Phase, fixedDatumInitial x z ∂(volume : Measure Phase)) = 1 := by
  have h0 : (0 : ℝ) ∈ fixedTimeInterval T := ⟨le_rfl, le_of_lt hx.hT⟩
  have hm := hx.mass_one 0 h0
  rw [hx.initial_eq] at hm
  exact hm

lemma FixedDatumCore.initial_nonneg {T : ℝ} {x : FixedDatumRaw}
    (hx : FixedDatumCore T x) (z : Phase) : 0 ≤ fixedDatumInitial x z := by
  have h0 : (0 : ℝ) ∈ fixedTimeInterval T := ⟨le_rfl, le_of_lt hx.hT⟩
  have hpos := hx.positive 0 h0 z
  rw [hx.initial_eq] at hpos
  exact le_of_lt hpos

lemma FixedDatumCore.initial_integrable {T : ℝ} {x : FixedDatumRaw}
    (hx : FixedDatumCore T x) :
    Integrable (fixedDatumInitial x) (volume : Measure Phase) := by
  have h0 : (0 : ℝ) ∈ fixedTimeInterval T := ⟨le_rfl, le_of_lt hx.hT⟩
  have hint := hx.classical.integrable 0 h0
  rwa [hx.initial_eq] at hint

lemma FixedDatumCore.initialProductLaw_isProbability {T : ℝ} {x : FixedDatumRaw}
    (hx : FixedDatumCore T x) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (fixedDatumInitial x) N) := by
  apply isProbabilityMeasure_initialProductLaw
  apply isProbabilityMeasure_oneParticleMeasure
  · exact hx.initial_integrable
  · exact hx.initial_nonneg
  · exact hx.initial_mass_one

lemma FixedDatumCore.particleLaw_isProbability {T : ℝ} {x : FixedDatumRaw}
    (hx : FixedDatumCore T x) (N : ℕ) (t : ℝ) :
    IsProbabilityMeasure (particleLaw (fixedDatumFlows x N) (fixedDatumInitial x) t) := by
  have hprob := hx.initialProductLaw_isProbability N
  unfold particleLaw pushforwardLaw
  infer_instance

lemma FixedDatumCore.particleLaw_isProbability_profile {T : ℝ} {x : FixedDatumRaw}
    (hx : FixedDatumCore T x) (N : ℕ) (t : ℝ) :
    IsProbabilityMeasure
      (particleLaw (fixedDatumFlows x N) ((fixedDatumProfile x) 0) t) := by
  have h := hx.particleLaw_isProbability N t
  rw [hx.initial_eq]
  exact h

lemma FixedDatumCore.referenceMeasure_isProbability_of_mass {T : ℝ} {x : FixedDatumRaw}
    (hx : FixedDatumCore T x) (choice : FixedQChoice) {N : ℕ} {t : ℝ}
    (ht : t ∈ fixedTimeInterval T)
    (hW : (∫ z : Phase, fixedW z ∂(volume : Measure Phase)) = 1) :
    IsProbabilityMeasure (fixedReferenceMeasure choice (fixedDatumProfile x) N t) := by
  apply fixedReferenceMeasure_isProbability choice
  · exact hx.classical.integrable t ht
  · intro z; exact le_of_lt (hx.positive t ht z)
  · exact hx.mass_one t ht
  · exact hW

lemma FixedDatumCore.mid_particleLaw_isProbability {T : ℝ} {x : FixedDatumRaw}
    (hx : FixedDatumCore T x) (N : ℕ) :
    ∀ t ∈ fixedMidTimeInterval T,
      IsProbabilityMeasure
        (particleLaw (fixedDatumFlows x N) ((fixedDatumProfile x) 0) t) := by
  intro t ht
  exact hx.particleLaw_isProbability_profile N t

lemma FixedDatumCore.mid_particleLaw_isProbability_initial {T : ℝ} {x : FixedDatumRaw}
    (hx : FixedDatumCore T x) (N : ℕ) :
    ∀ t ∈ fixedMidTimeInterval T,
      IsProbabilityMeasure (particleLaw (fixedDatumFlows x N) (fixedDatumInitial x) t) := by
  intro t ht
  exact hx.particleLaw_isProbability N t

/-! ## Degenerate `N = 0, 1` conventions -/

lemma fixedQChoice_cases (choice : FixedQChoice) :
    choice = FixedQChoice.pure ∨ choice = FixedQChoice.mixture := by
  cases choice <;> simp

@[simp] lemma fixedQ_mixture_zero (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) :
    fixedQ .mixture f 0 t z = f t z := by
  simp [fixedQ]

@[simp] lemma fixedQ_mixture_one (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) :
    fixedQ .mixture f 1 t z = fixedW z := by
  simp [fixedQ]

lemma FixedDatumCore.referenceMeasure_isProbability {T : ℝ} {x : FixedDatumRaw}
    (hx : FixedDatumCore T x) (choice : FixedQChoice) {N : ℕ} {t : ℝ}
    (ht : t ∈ fixedTimeInterval T) :
    IsProbabilityMeasure (fixedReferenceMeasure choice (fixedDatumProfile x) N t) :=
  hx.referenceMeasure_isProbability_of_mass choice ht fixedW_integral_one

lemma FixedDatumCore.referenceLaw_isProbability {T : ℝ} {x : FixedDatumRaw}
    (hx : FixedDatumCore T x) (choice : FixedQChoice) (N : ℕ) {t : ℝ}
    (ht : t ∈ fixedTimeInterval T) :
    IsProbabilityMeasure (fixedReferenceLaw choice (fixedDatumProfile x) N t) :=
  fixedReferenceLaw_isProbability choice
    (hx.referenceMeasure_isProbability choice ht)

lemma FixedDatumCore.referenceMarginalLaw_isProbability {T : ℝ} {x : FixedDatumRaw}
    (hx : FixedDatumCore T x) (choice : FixedQChoice) (N k : ℕ) {t : ℝ}
    (ht : t ∈ fixedTimeInterval T) :
    IsProbabilityMeasure
      (fixedReferenceMarginalLaw choice (fixedDatumProfile x) N k t) :=
  fixedReferenceMarginalLaw_isProbability choice
    (hx.referenceMeasure_isProbability choice ht)


/-! ## Random data laws and averaged probabilities -/

/-- The measurable space of smooth data satisfying the `theo:fixed`
conditions at horizon `T`.  Its carrier is a subtype of the product
`FixedDatumRaw`, so it inherits the product σ-algebra. -/
abbrev SmoothFixedDatumSpace (T : ℝ) : Type :=
  {x : FixedDatumRaw // IsSmoothFixedDatum T x}

/-- The measurable space of `C^M` data satisfying the `theo:fixed`
conditions at horizon `T` and regularity `M`. -/
abbrev FiniteFixedDatumSpace (M : ℕ) (T : ℝ) : Type :=
  {x : FixedDatumRaw // IsFiniteFixedDatum M T x}

/-- A probability space of random smooth data for `eq:fixed-inf`
(TeX 2499–2508): a probability measure `μ` on a measurable space `Ω`,
random initial densities `initial ω`, Vlasov profiles `profile ω` and
Newton flow families `flows ω`, such that `μ`-almost every `ω` satisfies
`IsSmoothFixedDatum T`.  No measurable-selection or regularity hypothesis
beyond the stated a.e. datum property is hidden: the expectation below is
formed with the nonnegative Lebesgue integral, which is total and bounded
because every event probability lies in `[0,1]` a.e. -/
structure FixedDataLaw (T : ℝ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  initial : Ω → Phase → ℝ
  profile : Ω → ℝ → Phase → ℝ
  flows : Ω → (N : ℕ) → ℝ → Config N → Config N
  datum_ae : ∀ᵐ ω ∂μ,
    IsSmoothFixedDatum T ((initial ω, profile ω, flows ω) : FixedDatumRaw)
  /-- Measurability of the random initial density as a map into the product
  measurable space `(Phase → ℝ)` (evaluation coordinates are measurable). -/
  measurable_initial : Measurable initial
  /-- Measurability of the random Vlasov profile into the product measurable
  space `(ℝ → Phase → ℝ)`. -/
  measurable_profile : Measurable profile
  /-- Measurability of the random Newton flow family into the dependent
  product measurable space. -/
  measurable_flows : Measurable flows
  /-- Measurability of every event-probability random variable
  `ω ↦ F_t{Λ_t ≤ x}(ω)`.  This is the interface (m9's F16) that makes
  `fixedAveragedEventProbability` an actual expectation rather than a lower
  integral of a possibly nonmeasurable function, and it makes all
  Borel–Cantelli bad-event sets measurable. -/
  event_measurable : ∀ (N : ℕ) (choice : FixedQChoice) (t x : ℝ),
    Measurable (fun ω =>
      fixedEventProbability N choice (flows ω N) (profile ω) t x)

/-- Conditional a.e. positivity of the initial density. -/
lemma FixedDataLaw.ae_initial_nonneg {T : ℝ} (L : FixedDataLaw T) :
    ∀ᵐ ω ∂L.μ, ∀ z : Phase, 0 ≤ L.initial ω z := by
  filter_upwards [L.datum_ae] with ω hω z
  exact hω.initial_nonneg z

lemma FixedDataLaw.ae_particleLaw_isProbability {T : ℝ} (L : FixedDataLaw T)
    (N : ℕ) (t : ℝ) :
    ∀ᵐ ω ∂L.μ,
      IsProbabilityMeasure
        (particleLaw (L.flows ω N) ((L.profile ω) 0) t) := by
  filter_upwards [L.datum_ae] with ω hω
  exact hω.particleLaw_isProbability_profile N t

/-- The averaged event probability `E_{f₀} F_t {Λ_t ≤ x}` (TeX 2503).
The integral is the `ℝ≥0∞` Lebesgue integral of `ENNReal.ofReal`; because
the integrand lies in `[0,1]` almost surely, this agrees with the ordinary
expectation and is automatically finite. -/
noncomputable def fixedAveragedEventProbability {T : ℝ} (L : FixedDataLaw T)
    (N : ℕ) (choice : FixedQChoice) (t x : ℝ) : ℝ :=
  (∫⁻ ω, ENNReal.ofReal
    (fixedEventProbability N choice (L.flows ω N) (L.profile ω) t x) ∂L.μ).toReal

lemma fixedAveragedEventProbability_nonneg {T : ℝ} (L : FixedDataLaw T)
    (N : ℕ) (choice : FixedQChoice) (t x : ℝ) :
    0 ≤ fixedAveragedEventProbability L N choice t x :=
  ENNReal.toReal_nonneg

lemma fixedAveragedEventProbability_le_one {T : ℝ} (L : FixedDataLaw T)
    (N : ℕ) (choice : FixedQChoice) (t x : ℝ) :
    fixedAveragedEventProbability L N choice t x ≤ 1 := by
  letI : IsProbabilityMeasure L.μ := L.prob
  unfold fixedAveragedEventProbability
  have hae : ∀ᵐ ω ∂L.μ,
      ENNReal.ofReal
        (fixedEventProbability N choice (L.flows ω N) (L.profile ω) t x) ≤ 1 := by
    filter_upwards [L.ae_particleLaw_isProbability N t] with ω hω
    have hprob := fixedEventProbability_le_one N choice (L.flows ω N)
      (L.profile ω) t x
    have hle : fixedEventProbability N choice (L.flows ω N) (L.profile ω) t x ≤ 1 := by
      simpa using hprob
    exact (ENNReal.ofReal_le_one).2 hle
  have hlint : (∫⁻ ω, ENNReal.ofReal
      (fixedEventProbability N choice (L.flows ω N) (L.profile ω) t x) ∂L.μ) ≤ 1 := by
    calc (∫⁻ ω, ENNReal.ofReal
          (fixedEventProbability N choice (L.flows ω N) (L.profile ω) t x) ∂L.μ)
        ≤ ∫⁻ _ : L.Ω, (1 : ℝ≥0∞) ∂L.μ := lintegral_mono_ae hae
      _ = L.μ Set.univ := lintegral_one
      _ = 1 := measure_univ
  exact ENNReal.toReal_mono (by simp) hlint

/-- Integrability of the event-probability random variable on a
`FixedDataLaw`: it is measurable by `event_measurable`, nonnegative
everywhere and bounded by `1` almost surely. -/
lemma FixedDataLaw.integrable_eventProbability {T : ℝ} (L : FixedDataLaw T)
    (N : ℕ) (choice : FixedQChoice) (t x : ℝ) :
    Integrable (fun ω =>
      fixedEventProbability N choice (L.flows ω N) (L.profile ω) t x) L.μ := by
  letI : MeasurableSpace L.Ω := L.mΩ
  letI : IsProbabilityMeasure L.μ := L.prob
  let f : L.Ω → ℝ := fun ω =>
    fixedEventProbability N choice (L.flows ω N) (L.profile ω) t x
  have hmeas : Measurable f := L.event_measurable N choice t x
  have hnonneg : ∀ ω, 0 ≤ f ω := fun ω =>
    fixedEventProbability_nonneg N choice (L.flows ω N) (L.profile ω) t x
  have hbound : ∀ᵐ ω ∂L.μ, ‖f ω‖ ≤ 1 := by
    filter_upwards [L.ae_particleLaw_isProbability N t] with ω hω
    letI : IsProbabilityMeasure
        (particleLaw (L.flows ω N) ((L.profile ω) 0) t) := hω
    have hle : f ω ≤ 1 :=
      fixedEventProbability_le_one N choice (L.flows ω N) (L.profile ω) t x
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg ω)]
    exact hle
  exact (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable hbound

/-- The averaged quantity in `eq:fixed-inf` is the genuine real expectation
`E_{f₀} F_t{Λ_t ≤ x}` (Bochner integral), not merely a lower
`lintegral`.  This uses `FixedDataLaw.event_measurable` and the a.e. bound
`0 ≤ F_t{...} ≤ 1`. -/
lemma fixedAveragedEventProbability_eq_integral {T : ℝ} (L : FixedDataLaw T)
    (N : ℕ) (choice : FixedQChoice) (t x : ℝ) :
    fixedAveragedEventProbability L N choice t x =
      ∫ ω, fixedEventProbability N choice (L.flows ω N) (L.profile ω) t x ∂L.μ := by
  letI : MeasurableSpace L.Ω := L.mΩ
  letI : IsProbabilityMeasure L.μ := L.prob
  let f : L.Ω → ℝ := fun ω =>
    fixedEventProbability N choice (L.flows ω N) (L.profile ω) t x
  have hint : Integrable f L.μ := L.integrable_eventProbability N choice t x
  have hnn_point : ∀ ω, 0 ≤ f ω := fun ω =>
    fixedEventProbability_nonneg N choice (L.flows ω N) (L.profile ω) t x
  have hnn : 0 ≤ᵐ[L.μ] f := Eventually.of_forall hnn_point
  have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn
  unfold fixedAveragedEventProbability
  change (∫⁻ ω, ENNReal.ofReal (f ω) ∂L.μ).toReal = ∫ ω, f ω ∂L.μ
  rw [← hof, ENNReal.toReal_ofReal (integral_nonneg hnn_point)]

/-- Monotonicity of the event probability in the threshold `x`, under the
probability measure instance. -/
lemma fixedEventProbability_mono (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ) {x y : ℝ}
    (hxy : x ≤ y) [IsProbabilityMeasure (particleLaw S (f 0) t)] :
    fixedEventProbability N choice S f t x ≤
      fixedEventProbability N choice S f t y := by
  unfold fixedEventProbability
  apply measureReal_mono ?_ ?_
  · intro Z hZ
    exact le_trans hZ hxy
  · have hle : particleLaw S (f 0) t
        {Z : Config N | fixedLogLikelihood N choice S f t Z ≤ y} ≤
        particleLaw S (f 0) t Set.univ := measure_mono (Set.subset_univ _)
    have huniv : particleLaw S (f 0) t Set.univ = 1 := measure_univ
    rw [huniv] at hle
    exact ne_top_of_le_ne_top (by simp) hle

/-- Monotonicity of the averaged event probability in the threshold `x`. -/
lemma fixedAveragedEventProbability_mono {T : ℝ} (L : FixedDataLaw T)
    (N : ℕ) (choice : FixedQChoice) (t : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    fixedAveragedEventProbability L N choice t x ≤
      fixedAveragedEventProbability L N choice t y := by
  rw [fixedAveragedEventProbability_eq_integral,
    fixedAveragedEventProbability_eq_integral]
  refine integral_mono_ae (L.integrable_eventProbability N choice t x)
    (L.integrable_eventProbability N choice t y) ?_
  filter_upwards [L.ae_particleLaw_isProbability N t] with ω hω
  letI : IsProbabilityMeasure
      (particleLaw (L.flows ω N) ((L.profile ω) 0) t) := hω
  exact fixedEventProbability_mono N choice (L.flows ω N) (L.profile ω) t hxy

/-- The averaged supremum in `eq:fixed-inf` (TeX 2502–2505). -/
noncomputable def fixedAveragedEventSupProbability {T : ℝ} (L : FixedDataLaw T)
    (N : ℕ) (choice : FixedQChoice) (x : ℝ) : ℝ :=
  sSup (Set.range (fun t : fixedMidTimeInterval T =>
    fixedAveragedEventProbability L N choice t.1 x))

lemma fixedAveragedEventSupProbability_nonneg {T : ℝ} (hT : 0 ≤ T)
    (L : FixedDataLaw T) (N : ℕ) (choice : FixedQChoice) (x : ℝ) :
    0 ≤ fixedAveragedEventSupProbability L N choice x := by
  unfold fixedAveragedEventSupProbability
  obtain ⟨t₀, ht₀⟩ := fixedMidTimeInterval_nonempty (T := T) hT
  have hmem : fixedAveragedEventProbability L N choice t₀ x ∈
      Set.range (fun t : fixedMidTimeInterval T =>
        fixedAveragedEventProbability L N choice t.1 x) := ⟨⟨t₀, ht₀⟩, rfl⟩
  have hbdd : BddAbove (Set.range (fun t : fixedMidTimeInterval T =>
      fixedAveragedEventProbability L N choice t.1 x)) := by
    refine ⟨1, ?_⟩
    rintro s ⟨t, rfl⟩
    exact fixedAveragedEventProbability_le_one L N choice t.1 x
  exact le_trans (fixedAveragedEventProbability_nonneg L N choice t₀ x)
    (le_csSup hbdd hmem)

lemma fixedAveragedEventSupProbability_le_one {T : ℝ} (hT : 0 ≤ T)
    (L : FixedDataLaw T) (N : ℕ) (choice : FixedQChoice) (x : ℝ) :
    fixedAveragedEventSupProbability L N choice x ≤ 1 := by
  unfold fixedAveragedEventSupProbability
  obtain ⟨t₀, ht₀⟩ := fixedMidTimeInterval_nonempty (T := T) hT
  refine csSup_le ⟨fixedAveragedEventProbability L N choice t₀ x,
    ⟨⟨t₀, ht₀⟩, rfl⟩⟩ ?_
  rintro s ⟨t, rfl⟩
  exact fixedAveragedEventProbability_le_one L N choice t.1 x

/-- For `t ∈ [T/2,T]`, the averaged event probability is bounded by the
averaged supremum over `[T/2,T]`. -/
lemma fixedAveragedEventProbability_le_sup {T : ℝ} (_hT : 0 ≤ T)
    (L : FixedDataLaw T) (N : ℕ) (choice : FixedQChoice) {t : ℝ}
    (ht : t ∈ fixedMidTimeInterval T) (x : ℝ) :
    fixedAveragedEventProbability L N choice t x ≤
      fixedAveragedEventSupProbability L N choice x := by
  unfold fixedAveragedEventSupProbability
  have hmem : fixedAveragedEventProbability L N choice t x ∈
      Set.range (fun s : fixedMidTimeInterval T =>
        fixedAveragedEventProbability L N choice s.1 x) := ⟨⟨t, ht⟩, rfl⟩
  have hbdd : BddAbove (Set.range (fun s : fixedMidTimeInterval T =>
      fixedAveragedEventProbability L N choice s.1 x)) := by
    refine ⟨1, ?_⟩
    rintro s ⟨u, rfl⟩
    exact fixedAveragedEventProbability_le_one L N choice u.1 x
  exact le_csSup hbdd hmem

lemma fixedAveragedEventSupProbability_eq_zero_of_midTimeInterval_empty
    {T : ℝ} (hT : T < 0) (L : FixedDataLaw T) (N : ℕ)
    (choice : FixedQChoice) (x : ℝ) :
    fixedAveragedEventSupProbability L N choice x = 0 := by
  unfold fixedAveragedEventSupProbability
  have hrange : Set.range (fun t : fixedMidTimeInterval T =>
      fixedAveragedEventProbability L N choice t.1 x) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨t, rfl⟩
    have h : t.1 ∈ fixedMidTimeInterval T := t.2
    have h1 : T / 2 ≤ t.1 := h.1
    have h2 : t.1 ≤ T := h.2
    linarith
  rw [hrange, Real.sSup_empty]

/-! ## Pointwise density-ratio log likelihood -/

/-- The pointwise density-ratio logarithm
`log(jointDensity / productDensity q_t)` of TeX 95–99, evaluated at the
observed configuration.  Under the flow volume-preservation and inverse
identities it agrees a.e. with `fixedLogLikelihood`; see
`fixedLogLikelihood_ae_eq_densityRatioLog` below. -/
noncomputable def fixedDensityRatioLog (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ)
    (Z : Config N) : ℝ :=
  Real.log (jointDensity S (f 0) t Z / productDensity (fixedQ choice f N t) Z)

lemma fixedDensityRatioLog_measurable (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ)
    (hfin : Measurable (f 0)) (hft : Measurable (f t))
    (hS : Measurable (S (-t))) :
    Measurable (fixedDensityRatioLog N choice S f t) := by
  unfold fixedDensityRatioLog jointDensity productDensity
  have hq : Measurable (fixedQ choice f N t) := by
    cases choice with
    | pure =>
        rwa [show fixedQ .pure f N t = f t from rfl]
    | mixture =>
        have hcomp : Measurable (fun z : Phase =>
            (1 - (N : ℝ)⁻¹) * f t z + (N : ℝ)⁻¹ * fixedW z) :=
          (hft.const_mul _).add (fixedW_measurable.const_mul _)
        rwa [show fixedQ .mixture f N t = fun z : Phase =>
          (1 - (N : ℝ)⁻¹) * f t z + (N : ℝ)⁻¹ * fixedW z from rfl]
  have hnum : Measurable (fun Z : Config N =>
      ∏ i : Fin N, f 0 ((S (-t) Z) i)) := by
    exact Finset.measurable_prod _ fun i _ =>
      hfin.comp (((measurable_pi_apply i).comp hS))
  have hden : Measurable (fun Z : Config N =>
      ∏ i : Fin N, fixedQ choice f N t (Z i)) := by
    exact Finset.measurable_prod _ fun i _ =>
      hq.comp (measurable_pi_apply i)
  exact Real.measurable_log.comp (hnum.div hden)

/-- Identification of the Radon–Nikodym log likelihood with the pointwise
density-ratio logarithm under the density representation of `F_t` and
`Q_t`, positivity of the reference density, joint-density nonnegativity
and measurability of the two densities.  This is the bridge between TeX
2488–2489 (`Λ_t = log(F_t/Q_t)`) and TeX 95–99. -/
theorem fixedLogLikelihood_ae_eq_densityRatioLog (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ)
    (hF : particleLaw S (f 0) t =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (jointDensity S (f 0) t Z)))
    (hQ : fixedReferenceLaw choice f N t =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (productDensity (fixedQ choice f N t) Z)))
    (hjoint_meas : Measurable (fun Z : Config N => jointDensity S (f 0) t Z))
    (hprod_meas : Measurable (fun Z : Config N => productDensity (fixedQ choice f N t) Z))
    (hjoint_nonneg : ∀ Z : Config N, 0 ≤ jointDensity S (f 0) t Z)
    (hq_pos : ∀ᵐ Z ∂(volume : Measure (Config N)),
      0 < productDensity (fixedQ choice f N t) Z) :
    fixedLogLikelihood N choice S f t =ᵐ[fixedReferenceLaw choice f N t]
      fixedDensityRatioLog N choice S f t := by
  let lam : Measure (Config N) := (volume : Measure (Config N))
  haveI hlam_sf : SigmaFinite lam := by
    dsimp [lam]
    exact sigmaFinite_volume_config N
  let g : Config N → ℝ≥0∞ := fun Z => ENNReal.ofReal (jointDensity S (f 0) t Z)
  let q : Config N → ℝ≥0∞ := fun Z => ENNReal.ofReal (productDensity (fixedQ choice f N t) Z)
  have hQm : fixedReferenceLaw choice f N t = lam.withDensity q := hQ
  haveI hQ_sf : SigmaFinite (fixedReferenceLaw choice f N t) := by
    rw [hQm]
    dsimp [q]
    infer_instance
  have hQac : fixedReferenceLaw choice f N t ≪ lam := by
    rw [hQm]
    exact withDensity_absolutelyContinuous lam q
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp hjoint_meas
  have hq_meas : Measurable q := ENNReal.measurable_ofReal.comp hprod_meas
  have hq_ne_zero : ∀ᵐ Z ∂lam, q Z ≠ 0 := by
    filter_upwards [hq_pos] with Z hZ
    exact (ENNReal.ofReal_ne_zero_iff).2 hZ
  have hq_ne_top : ∀ᵐ Z ∂lam, q Z ≠ ⊤ :=
    Eventually.of_forall fun Z => ENNReal.ofReal_ne_top
  have hleft : (particleLaw S (f 0) t).rnDeriv (fixedReferenceLaw choice f N t)
      =ᵐ[fixedReferenceLaw choice f N t] fun Z => g Z * lam.rnDeriv
        (fixedReferenceLaw choice f N t) Z := by
    rw [hF]
    exact Measure.rnDeriv_withDensity_left (μ := lam)
      (ν := fixedReferenceLaw choice f N t) (f := g)
      hg_meas.aemeasurable (Eventually.of_forall fun Z => ENNReal.ofReal_ne_top)
  have hright_lam : lam.rnDeriv (fixedReferenceLaw choice f N t) =ᵐ[lam]
      fun Z => (q Z)⁻¹ := by
    rw [hQm]
    have h2 := Measure.rnDeriv_withDensity_right (μ := lam) (ν := lam)
      (f := q) hq_meas.aemeasurable hq_ne_zero hq_ne_top
    have hself := Measure.rnDeriv_self lam
    filter_upwards [h2, hself] with Z h2Z hselfZ
    rw [h2Z, hselfZ, mul_one]
  have hright : lam.rnDeriv (fixedReferenceLaw choice f N t)
      =ᵐ[fixedReferenceLaw choice f N t] fun Z => (q Z)⁻¹ :=
    hQac.ae_eq hright_lam
  have hrat : (particleLaw S (f 0) t).rnDeriv (fixedReferenceLaw choice f N t)
      =ᵐ[fixedReferenceLaw choice f N t] fun Z => g Z * (q Z)⁻¹ := by
    filter_upwards [hleft, hright] with Z h1Z h2Z
    rw [h1Z, h2Z]
  have hq_pos_Q : ∀ᵐ Z ∂fixedReferenceLaw choice f N t,
      0 < productDensity (fixedQ choice f N t) Z := hQac.ae_le hq_pos
  filter_upwards [hrat, hq_pos_Q] with Z hZ hpos
  unfold fixedLogLikelihood rnLogLikelihood fixedDensityRatioLog
  rw [hZ]
  have hqZ_ne0 : q Z ≠ 0 := (ENNReal.ofReal_ne_zero_iff).2 hpos
  have hqZ_toReal : (q Z).toReal = productDensity (fixedQ choice f N t) Z :=
    ENNReal.toReal_ofReal (le_of_lt hpos)
  have hg_toReal : (g Z).toReal = jointDensity S (f 0) t Z :=
    ENNReal.toReal_ofReal (hjoint_nonneg Z)
  have htoReal : (g Z * (q Z)⁻¹).toReal =
      jointDensity S (f 0) t Z / productDensity (fixedQ choice f N t) Z := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, hqZ_toReal, hg_toReal]
    rw [div_eq_mul_inv]
  rw [htoReal]

/-! ## Affinity and its modulus (eq:aff-mod) -/

/-- Generic Hellinger affinity `∫ sqrt((dμ/dλ)(dν/dλ)) dλ`, in `ℝ≥0∞`. -/
noncomputable def rnAffinity {α : Type*} [MeasurableSpace α]
    (base μ ν : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.sqrt
    (((μ.rnDeriv base x).toReal) * ((ν.rnDeriv base x).toReal))) ∂base

/-- Real-valued version of `rnAffinity` (total; finite in the probability
applications). -/
noncomputable def rnAffinityReal {α : Type*} [MeasurableSpace α]
    (base μ ν : Measure α) : ℝ :=
  (rnAffinity base μ ν).toReal

/-- The affinity `𝒜(F_t, Q_t) = ∫ sqrt{F_t Q_t}` of TeX 2521–2522 in the
`theo:fixed` setting. -/
noncomputable def fixedAffinity (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  rnAffinityReal (volume : Measure (Config N))
    (particleLaw S (f 0) t) (fixedReferenceLaw choice f N t)

lemma rnAffinityReal_nonneg {α : Type*} [MeasurableSpace α]
    (base μ ν : Measure α) : 0 ≤ rnAffinityReal base μ ν :=
  ENNReal.toReal_nonneg

lemma fixedAffinity_nonneg (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ) :
    0 ≤ fixedAffinity N choice S f t :=
  rnAffinityReal_nonneg _ _ _

/-! ## Event-affinity comparison and affinity modulus (support nodes) -/

/-- **Open support node (event–affinity comparison, TeX 2734).**
Under the density representation of `F_t` and `Q_t` with positive
reference density, `F_t {Λ_t ≤ x} ≤ e^{x/2} 𝒜(F_t, Q_t)`, obtained by
writing `dF = e^{Λ} dQ` and using `e^{Λ} ≤ e^{x/2} e^{Λ/2}` on
`{Λ ≤ x}`.  The density hypotheses are explicit because without them
the `Rₙ`-derivative convention is not tied to the Lebesgue density. -/
theorem fixedEventProbability_le_exp_mul_affinity (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t x : ℝ)
    [IsProbabilityMeasure (particleLaw S (f 0) t)]
    [IsProbabilityMeasure (fixedReferenceLaw choice f N t)]
    (hF : particleLaw S (f 0) t =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (jointDensity S (f 0) t Z)))
    (hQ : fixedReferenceLaw choice f N t =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (productDensity (fixedQ choice f N t) Z)))
    (hq_pos : ∀ᵐ Z ∂(volume : Measure (Config N)),
      0 < productDensity (fixedQ choice f N t) Z) :
    fixedEventProbability N choice S f t x ≤
      Real.exp (x / 2) * fixedAffinity N choice S f t := by
  sorry

/-- **Open support node (`eq:aff-mod`, TeX 2748–2751).**  The affinity modulus
`|𝒜(F_t,Q_t) - 𝒜(F_u,Q_u)| ≤ C_L sqrt{N |t-u|}` on `[0,T]`, with `C_L`
independent of `N, t, u`. -/
theorem theorem_fixed_affinity_modulus
    {T : ℝ} (x : FixedDatumRaw) (hx : IsFiniteFixedDatum 1 T x)
    (choice : FixedQChoice) :
    ∃ C_aff : ℝ, 0 ≤ C_aff ∧
      ∀ N : ℕ, 1 ≤ N → ∀ t u : ℝ,
        t ∈ fixedTimeInterval T → u ∈ fixedTimeInterval T →
        |fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) t -
            fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) u| ≤
          C_aff * Real.sqrt ((N : ℝ) * |t - u|) := by
  sorry

/-! ## Dyadic summability for `theorem_fixed_dyadic` -/

lemma fixedLN_two_pow_eq (j : ℕ) :
    fixedLN (2 ^ j) =
      (j : ℝ) * Real.log 2 / Real.log (2 + (j : ℝ) * Real.log 2) := by
  unfold fixedLN
  have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by
    rw [Nat.cast_pow]
    norm_num
  rw [hcast, Real.log_pow]

/-- For every `δ > 0`, the dyadic sequence
`j ↦ exp (-δ L_{2^j})` is summable: `L_{2^j} ~ j log 2 / log j`, so the
decay is faster than every power of `j`.  This is the quantitative input
to the Markov + dyadic Borel–Cantelli proof of `theorem_fixed_dyadic`. -/
lemma summable_exp_fixedLN_dyadic {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun j : ℕ => Real.exp (-(δ * fixedLN (2 ^ j)))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  let c0 : ℝ := 64 / (δ * Real.log 2)
  have hc0 : 0 < c0 := by
    dsimp [c0]
    positivity
  obtain ⟨J0, hJ0⟩ := exists_nat_ge (c0 ^ 2)
  let J : ℕ := max J0 2
  have hps : Summable (fun j : ℕ => (((j : ℝ) ^ 2))⁻¹) := by
    exact (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
  refine hps.of_norm_bounded_eventually_nat ?_
  rw [Filter.eventually_atTop]
  refine ⟨J, ?_⟩
  intro j hj
  have hj2 : 2 ≤ j := le_trans (le_max_right J0 2) hj
  have hjJ0 : J0 ≤ j := le_trans (le_max_left J0 2) hj
  have hjpos : 0 < (j : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hj2)
  have hjone : (1 : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2) hj2)
  have hjt : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
  have hjc : c0 ^ 2 ≤ (j : ℝ) := by
    have hcast : (J0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjJ0
    exact le_trans hJ0 hcast
  have hsqrt : c0 ≤ Real.sqrt (j : ℝ) := by
    rw [Real.le_sqrt hc0.le (by positivity)]
    exact hjc
  have hlogj_nonneg : 0 ≤ Real.log (j : ℝ) := by
    apply Real.log_nonneg
    simpa using hjone
  have hlogj_le : Real.log (j : ℝ) ≤ 4 * (j : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div (x := (j : ℝ)) (ε := (1 / 4 : ℝ))
      (by positivity) (by norm_num)
    have hdiv : (j : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) =
        4 * (j : ℝ) ^ (1 / 4 : ℝ) := by ring
    rwa [hdiv] at h
  have hpow_one : (1 : ℝ) ≤ (j : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow hjone (by norm_num)
  have hsumlog_le : Real.log (j : ℝ) + Real.log 2 ≤ 8 * (j : ℝ) ^ (1 / 4 : ℝ) := by
    have h2bound : Real.log 2 ≤ 4 * (j : ℝ) ^ (1 / 4 : ℝ) := by
      calc Real.log 2 ≤ 1 := hlog2_le_one
        _ ≤ (j : ℝ) ^ (1 / 4 : ℝ) := hpow_one
        _ ≤ 4 * (j : ℝ) ^ (1 / 4 : ℝ) := by linarith
    linarith
  have hsqrt_sq : (j : ℝ) ^ (1 / 4 : ℝ) * (j : ℝ) ^ (1 / 4 : ℝ) =
      Real.sqrt (j : ℝ) := by
    rw [← Real.rpow_add hjpos]
    have hhalf : (1 / 4 : ℝ) + 1 / 4 = 1 / 2 := by norm_num
    rw [hhalf, ← Real.sqrt_eq_rpow]
  have hprod_le : 2 * Real.log (j : ℝ) * (Real.log (j : ℝ) + Real.log 2) ≤
      64 * Real.sqrt (j : ℝ) := by
    have h1 : Real.log (j : ℝ) * (Real.log (j : ℝ) + Real.log 2) ≤
        (4 * (j : ℝ) ^ (1 / 4 : ℝ)) * (8 * (j : ℝ) ^ (1 / 4 : ℝ)) := by
      have hlogsum_nonneg : 0 ≤ Real.log (j : ℝ) + Real.log 2 := by
        linarith [hlogj_nonneg, hlog2]
      exact mul_le_mul hlogj_le hsumlog_le hlogsum_nonneg (by positivity)
    calc 2 * Real.log (j : ℝ) * (Real.log (j : ℝ) + Real.log 2)
        = 2 * (Real.log (j : ℝ) * (Real.log (j : ℝ) + Real.log 2)) := by ring
      _ ≤ 2 * ((4 * (j : ℝ) ^ (1 / 4 : ℝ)) * (8 * (j : ℝ) ^ (1 / 4 : ℝ))) := by
            gcongr
      _ = 64 * ((j : ℝ) ^ (1 / 4 : ℝ) * (j : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = 64 * Real.sqrt (j : ℝ) := by rw [hsqrt_sq]
  have h64_le : 64 ≤ δ * Real.log 2 * Real.sqrt (j : ℝ) := by
    have hc0eq : c0 * (δ * Real.log 2) = 64 := by
      dsimp [c0]
      field_simp [ne_of_gt hδ, ne_of_gt hlog2]
    calc 64 = c0 * (δ * Real.log 2) := hc0eq.symm
      _ ≤ Real.sqrt (j : ℝ) * (δ * Real.log 2) := by gcongr
      _ = δ * Real.log 2 * Real.sqrt (j : ℝ) := by ring
  have hsqrt_nonneg : 0 ≤ Real.sqrt (j : ℝ) := Real.sqrt_nonneg _
  have h64_sqrt : 64 * Real.sqrt (j : ℝ) ≤ δ * Real.log 2 * (j : ℝ) := by
    have h := mul_le_mul_of_nonneg_right h64_le hsqrt_nonneg
    calc 64 * Real.sqrt (j : ℝ)
        ≤ (δ * Real.log 2 * Real.sqrt (j : ℝ)) * Real.sqrt (j : ℝ) := h
      _ = δ * Real.log 2 * (j : ℝ) := by
          rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
  have hprod_le' : 2 * Real.log (j : ℝ) * (Real.log 2 + Real.log (j : ℝ)) ≤
      δ * Real.log 2 * (j : ℝ) := by
    have h := le_trans hprod_le h64_sqrt
    have hcomm : Real.log (j : ℝ) + Real.log 2 = Real.log 2 + Real.log (j : ℝ) := by ring
    rwa [hcomm] at h
  have hden_pos : 0 < Real.log (2 + (j : ℝ) * Real.log 2) := by
    apply Real.log_pos
    have hmul_nn : 0 ≤ (j : ℝ) * Real.log 2 := mul_nonneg hjpos.le hlog2.le
    linarith
  have hden_lower_pos : 0 < Real.log 2 + Real.log (j : ℝ) := by linarith
  have hlog_den_le : Real.log (2 + (j : ℝ) * Real.log 2) ≤
      Real.log 2 + Real.log (j : ℝ) := by
    have harg : 2 + (j : ℝ) * Real.log 2 ≤ 2 * (j : ℝ) := by
      have hmul_le : (j : ℝ) * Real.log 2 ≤ (j : ℝ) := by
        nlinarith [hlog2_le_one, hjpos]
      linarith
    have hmono := Real.log_le_log (by positivity : 0 < 2 + (j : ℝ) * Real.log 2) harg
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hjpos)] at hmono
  have hL_ge : (j : ℝ) * Real.log 2 / (Real.log 2 + Real.log (j : ℝ)) ≤
      fixedLN (2 ^ j) := by
    rw [fixedLN_two_pow_eq]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hlog_den_le
  have h2le : 2 * Real.log (j : ℝ) ≤
      δ * ((j : ℝ) * Real.log 2 / (Real.log 2 + Real.log (j : ℝ))) := by
    have hrewrite : δ * ((j : ℝ) * Real.log 2 / (Real.log 2 + Real.log (j : ℝ))) =
        (δ * ((j : ℝ) * Real.log 2)) / (Real.log 2 + Real.log (j : ℝ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hrewrite, le_div_iff₀ hden_lower_pos]
    calc (2 * Real.log (j : ℝ)) * (Real.log 2 + Real.log (j : ℝ))
        ≤ δ * Real.log 2 * (j : ℝ) := hprod_le'
      _ = δ * ((j : ℝ) * Real.log 2) := by ring
  have h2le_L : 2 * Real.log (j : ℝ) ≤ δ * fixedLN (2 ^ j) := by
    refine le_trans h2le ?_
    exact mul_le_mul_of_nonneg_left hL_ge hδ.le
  have hexp_le : Real.exp (-(δ * fixedLN (2 ^ j))) ≤
      Real.exp (-(2 * Real.log (j : ℝ))) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hexp_eq : Real.exp (-(2 * Real.log (j : ℝ))) = (((j : ℝ) ^ 2))⁻¹ := by
    rw [Real.exp_neg]
    have hpow : Real.exp ((2 : ℝ) * Real.log (j : ℝ)) = (j : ℝ) ^ 2 := by
      rw [show (2 : ℝ) * Real.log (j : ℝ) = ((2 : ℕ) : ℝ) * Real.log (j : ℝ) by norm_num,
        Real.exp_natCast_mul, Real.exp_log hjpos]
    rw [hpow]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact le_trans hexp_le (le_of_eq hexp_eq)

/-! ## Headline statements of `theo:fixed` -/

/-- **OPEN analytic theorem (finite-regularity construction, `eq:fixed`,
TeX 2492–2499).**  For every integer `M ≥ 6` and real `P ≥ 1` there are a
positive `C^M` initial probability density (encoded by `IsFiniteFixedDatum`)
and constants `T, C > 0` such that, for both reference choices `Q_t`, for
all sufficiently large `N`,
`sup_{T/2 ≤ t ≤ T} F_t {Λ_t ≤ P log N} ≤ C N^{-P}`.
The derivatives of `f_t` through order `M` decay rapidly on `[0,T]` and
`ψ_t` is bounded and Lipschitz by the fields of `IsFiniteFixedDatum`. -/
theorem theorem_fixed_finite (M : ℕ) (hM : 6 ≤ M) (P : ℝ) (hP : 1 ≤ P) :
    ∃ (T C : ℝ) (x : FixedDatumRaw) (N₀ : ℕ),
      0 < C ∧ IsFiniteFixedDatum M T x ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        fixedEventSupProbability T N choice (fixedDatumFlows x N)
            (fixedDatumProfile x) (P * Real.log (N : ℝ)) ≤
          C * (N : ℝ) ^ (-P) := by
  sorry

/-- **OPEN analytic theorem (smooth distribution, `eq:fixed-inf`,
TeX 2499–2506).**  There are a probability law `L` of `C^∞` rapidly
decreasing data (all data satisfying `IsSmoothFixedDatum T` a.e.), some
`c, C, T > 0`, and a threshold such that, for both choices of `Q_t` and all
sufficiently large `N`,
`sup_{T/2 ≤ t ≤ T} E_{f₀} F_t {Λ_t ≤ c L_N} ≤ C e^{-c L_N}`
with `L_N = log N / log(2 + log N)`. -/
theorem theorem_fixed_distribution :
    ∃ (T : ℝ) (L : FixedDataLaw T) (c C : ℝ) (N₀ : ℕ),
      0 < T ∧ 0 < c ∧ 0 < C ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        fixedAveragedEventSupProbability L N choice (c * fixedLN N) ≤
          C * Real.exp (-(c * fixedLN N)) := by
  sorry

/-- Prescribed-time dyadic assertion (TeX 2506–2508), proved from the
averaged bound by Markov's inequality and dyadic Borel–Cantelli using
`0 < c' < c` and the summability lemma `summable_exp_fixedLN_dyadic`.
Given a smooth data law satisfying `eq:fixed-inf` with constants `c, C`,
decreasing `c` to `c' ∈ (0,c)` makes the bound hold, at every prescribed
`t ∈ [T/2,T]`, for `μ`-almost every datum, for both choices of `Q_t`
simultaneously, and for all sufficiently large dyadic `N = 2^j`.  The
quantifier order is `t` prescribed before the null set; the dyadic `N` is
quantified as `j → ∞`.  No `sorry` is used here. -/
theorem theorem_fixed_dyadic
    {T : ℝ} (hT : 0 < T) (L : FixedDataLaw T)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hinf : ∀ᶠ N in Filter.atTop, ∀ choice : FixedQChoice,
      fixedAveragedEventSupProbability L N choice (c * fixedLN N) ≤
        C * Real.exp (-(c * fixedLN N))) :
    ∃ c' : ℝ, 0 < c' ∧ c' < c ∧
      ∀ t : ℝ, t ∈ fixedMidTimeInterval T →
        ∀ᵐ ω ∂L.μ, ∀ᶠ j : ℕ in Filter.atTop, ∀ choice : FixedQChoice,
          fixedEventProbability (2 ^ j) choice (L.flows ω (2 ^ j))
              (L.profile ω) t (c' * fixedLN (2 ^ j)) ≤
            C * Real.exp (-(c' * fixedLN (2 ^ j))) := by
  letI : MeasurableSpace L.Ω := L.mΩ
  letI : IsProbabilityMeasure L.μ := L.prob
  refine ⟨c / 2, by positivity, by linarith, ?_⟩
  intro t ht
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hinf
  -- For each choice, prove the dyadic eventual bound a.e.
  have key : ∀ choice : FixedQChoice,
      ∀ᵐ ω ∂L.μ, ∀ᶠ j : ℕ in Filter.atTop,
        fixedEventProbability (2 ^ j) choice (L.flows ω (2 ^ j))
            (L.profile ω) t (c / 2 * fixedLN (2 ^ j)) ≤
          C * Real.exp (-(c / 2 * fixedLN (2 ^ j))) := by
    intro choice
    let b : ℕ → ℝ := fun j =>
      Real.exp (-((c - c / 2) * fixedLN (2 ^ j)))
    have hb_summable : Summable b := by
      apply summable_exp_fixedLN_dyadic
      linarith
    -- Markov bound on the bad event for all large dyadic indices j.
    have hbad_bound : ∀ᶠ j : ℕ in Filter.atTop,
        L.μ {ω : L.Ω | C * Real.exp (-(c / 2 * fixedLN (2 ^ j))) <
          fixedEventProbability (2 ^ j) choice (L.flows ω (2 ^ j))
            (L.profile ω) t (c / 2 * fixedLN (2 ^ j))} ≤
          ENNReal.ofReal (b j) := by
      rw [Filter.eventually_atTop]
      refine ⟨max N₀ 2, ?_⟩
      intro j hj
      have hjN : N₀ ≤ j := le_trans (le_max_left N₀ 2) hj
      have hNge : N₀ ≤ 2 ^ j :=
        le_trans hjN (le_of_lt (Nat.lt_two_pow_self))
      let f : L.Ω → ℝ := fun ω =>
        fixedEventProbability (2 ^ j) choice (L.flows ω (2 ^ j))
          (L.profile ω) t (c / 2 * fixedLN (2 ^ j))
      let ε : ℝ := C * Real.exp (-(c / 2 * fixedLN (2 ^ j)))
      have hε_pos : 0 < ε := by
        dsimp [ε]
        positivity
      have hf_meas : Measurable f := by
        dsimp [f]
        exact L.event_measurable (2 ^ j) choice t (c / 2 * fixedLN (2 ^ j))
      have hf_nonneg : ∀ ω, 0 ≤ f ω := fun ω =>
        fixedEventProbability_nonneg (2 ^ j) choice (L.flows ω (2 ^ j))
          (L.profile ω) t (c / 2 * fixedLN (2 ^ j))
      -- averaged bound from `hinf`, using monotonicity in the threshold
      have hthreshold_le : (c / 2) * fixedLN (2 ^ j) ≤ c * fixedLN (2 ^ j) := by
        have hLnn : 0 ≤ fixedLN (2 ^ j) := fixedLN_nonneg (2 ^ j)
        nlinarith [hc, hLnn]
      have hprob_bound :
          fixedAveragedEventProbability L (2 ^ j) choice t
              (c / 2 * fixedLN (2 ^ j)) ≤
            C * Real.exp (-(c * fixedLN (2 ^ j))) := by
        refine le_trans (fixedAveragedEventProbability_mono L (2 ^ j) choice t
          hthreshold_le) ?_
        refine le_trans (fixedAveragedEventProbability_le_sup (le_of_lt hT) L
          (2 ^ j) choice ht (c * fixedLN (2 ^ j))) ?_
        exact hN₀ (2 ^ j) hNge choice
      -- Markov's inequality for the ENNReal integral of `ofReal f`
      let A : Set L.Ω := {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (f ω)}
      have hmarkov := MeasureTheory.mul_meas_ge_le_lintegral
        (μ := L.μ) (f := fun ω => ENNReal.ofReal (f ω))
        (ENNReal.measurable_ofReal.comp hf_meas) (ENNReal.ofReal ε)
      have hRHS : (∫⁻ ω, ENNReal.ofReal (f ω) ∂L.μ) =
          ENNReal.ofReal (fixedAveragedEventProbability L (2 ^ j) choice t
            (c / 2 * fixedLN (2 ^ j))) := by
        dsimp [f]
        rw [fixedAveragedEventProbability_eq_integral]
        exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          (L.integrable_eventProbability (2 ^ j) choice t
            (c / 2 * fixedLN (2 ^ j)))
          (Eventually.of_forall fun ω =>
            fixedEventProbability_nonneg (2 ^ j) choice (L.flows ω (2 ^ j))
              (L.profile ω) t (c / 2 * fixedLN (2 ^ j)))).symm
      have hbad_sub : {ω : L.Ω | ε < f ω} ⊆ A := by
        intro ω hω
        exact ENNReal.ofReal_le_ofReal (le_of_lt hω)
      have hmarkov_bad : ENNReal.ofReal ε *
          L.μ {ω : L.Ω | ε < f ω} ≤
            ENNReal.ofReal (C * Real.exp (-(c * fixedLN (2 ^ j)))) := by
        calc ENNReal.ofReal ε * L.μ {ω : L.Ω | ε < f ω}
            ≤ ENNReal.ofReal ε * L.μ A := by
                gcongr
          _ ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂L.μ := hmarkov
          _ ≤ ENNReal.ofReal (C * Real.exp (-(c * fixedLN (2 ^ j)))) := by
                rw [hRHS]
                exact ENNReal.ofReal_le_ofReal hprob_bound
      have hε_ne0 : ENNReal.ofReal ε ≠ 0 := by
        exact (ENNReal.ofReal_ne_zero_iff).2 hε_pos
      have hε_ne_top : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
      have hdivide : L.μ {ω : L.Ω | ε < f ω} ≤
          ENNReal.ofReal (C * Real.exp (-(c * fixedLN (2 ^ j)))) /
            ENNReal.ofReal ε := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hε_ne0) (Or.inl hε_ne_top)]
        rw [mul_comm]
        exact hmarkov_bad
      have hratio : ENNReal.ofReal (C * Real.exp (-(c * fixedLN (2 ^ j)))) /
            ENNReal.ofReal ε ≤ ENNReal.ofReal (b j) := by
        have hdenpos : 0 < ε := hε_pos
        rw [← ENNReal.ofReal_div_of_pos hdenpos]
        apply ENNReal.ofReal_le_ofReal
        have hratio_real :
            (C * Real.exp (-(c * fixedLN (2 ^ j)))) / ε = b j := by
          dsimp [ε, b]
          have hCne : C ≠ 0 := ne_of_gt hC
          have hexp_ne : Real.exp (-(c / 2 * fixedLN (2 ^ j))) ≠ 0 :=
            ne_of_gt (Real.exp_pos _)
          field_simp [hCne, hexp_ne]
          rw [← Real.exp_add]
          congr 1
          ring
        exact le_of_eq hratio_real
      exact le_trans hdivide hratio
    -- Finite modification majorant for the ENNReal Borel–Cantelli sum.
    obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp hbad_bound
    let g : ℕ → ℝ := fun j => if j < J0 then 1 else b j
    have hg_summable : Summable g := by
      let gfin : ℕ → ℝ := fun j => if j < J0 then 1 else 0
      let gtail : ℕ → ℝ := fun j => if J0 ≤ j then b j else 0
      have hgfin : Summable gfin := by
        apply summable_of_ne_finset_zero (s := Finset.range J0)
        intro j hj
        have hnot : ¬ j < J0 := by
          intro hlt
          exact hj (Finset.mem_range.mpr hlt)
        simp [gfin, hnot]
      have hgtail : Summable gtail := by
        refine hb_summable.congr_cofinite ?_
        change ∀ᶠ j : ℕ in Filter.cofinite, b j = gtail j
        rw [Filter.eventually_cofinite]
        refine (Set.finite_lt_nat J0).subset ?_
        intro j hj
        change j < J0
        have hnot : ¬ J0 ≤ j := by
          intro hge
          apply hj
          dsimp [gtail]
          rw [ite_eq_left hge]
        exact Nat.lt_of_not_ge hnot
      have hg_eq : g = fun j => gfin j + gtail j := by
        funext j
        by_cases h : j < J0
        · have hnot : ¬ J0 ≤ j := by omega
          simp [g, gfin, gtail, h, hnot]
        · have hge : J0 ≤ j := Nat.le_of_not_gt h
          simp [g, gfin, gtail, h, hge]
      rw [hg_eq]
      exact hgfin.add hgtail
    have hge : ∀ j : ℕ, L.μ {ω : L.Ω |
        C * Real.exp (-(c / 2 * fixedLN (2 ^ j))) <
          fixedEventProbability (2 ^ j) choice (L.flows ω (2 ^ j))
            (L.profile ω) t (c / 2 * fixedLN (2 ^ j))} ≤
        ENNReal.ofReal (g j) := by
      intro j
      by_cases h : j < J0
      · have hle : L.μ {ω : L.Ω |
            C * Real.exp (-(c / 2 * fixedLN (2 ^ j))) <
              fixedEventProbability (2 ^ j) choice (L.flows ω (2 ^ j))
                (L.profile ω) t (c / 2 * fixedLN (2 ^ j))} ≤
            L.μ Set.univ := measure_mono (Set.subset_univ _)
        have huniv : L.μ Set.univ = 1 := measure_univ
        rw [huniv] at hle
        simpa [g, h] using hle
      · have hgeJ : J0 ≤ j := Nat.le_of_not_gt h
        have := hJ0 j hgeJ
        simpa [g, h] using this
    have hsum_ne_top : (∑' j : ℕ, L.μ {ω : L.Ω |
        C * Real.exp (-(c / 2 * fixedLN (2 ^ j))) <
          fixedEventProbability (2 ^ j) choice (L.flows ω (2 ^ j))
            (L.profile ω) t (c / 2 * fixedLN (2 ^ j))}) ≠ ⊤ := by
      have hsum_le : (∑' j : ℕ, L.μ {ω : L.Ω |
          C * Real.exp (-(c / 2 * fixedLN (2 ^ j))) <
            fixedEventProbability (2 ^ j) choice (L.flows ω (2 ^ j))
              (L.profile ω) t (c / 2 * fixedLN (2 ^ j))}) ≤
          ∑' j : ℕ, ENNReal.ofReal (g j) :=
        tsum_le_tsum hge
      have hfin : (∑' j : ℕ, ENNReal.ofReal (g j)) ≠ ⊤ :=
        hg_summable.tsum_ofReal_ne_top
      exact ne_top_of_le_ne_top hfin hsum_le
    have hae := MeasureTheory.ae_eventually_notMem (μ := L.μ) hsum_ne_top
    filter_upwards [hae] with ω hω
    filter_upwards [hω] with j hj
    exact not_lt.mp hj
  -- combine the two choices
  have hp := key FixedQChoice.pure
  have hm := key FixedQChoice.mixture
  filter_upwards [hp, hm] with ω hωp hωm
  filter_upwards [hωp, hωm] with j hjp hjm
  intro choice
  cases choice with
  | pure => exact hjp
  | mixture => exact hjm

end RieszChaos
