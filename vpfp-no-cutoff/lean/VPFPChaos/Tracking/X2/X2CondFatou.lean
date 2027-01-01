module

public import VPFPChaos.Tracking.X2.ExpMartingaleCondMGF
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# X2: conditional MGF bound by localisation and monotone convergence

For each cutoff level `n` we have positive `m`-measurable weights `Y n`, `Z n`
with `1 / Y n` and `Y n`, `Z n` bounded, a bounded-test weighted identity
`∫ h * Z n = ∫ h * Y n` for every bounded `m`-measurable `h`, and a good event
`E n` on which the target `X` is bounded by `K * Z n / Y n`.  The events increase
and cover almost everywhere.  Then `P[X | m] ≤ K` almost everywhere.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open MeasureTheory ProbabilityTheory Filter Set Classical Topology
open scoped NNReal ENNReal

/-- Bounded-test identity plus increasing localisations implies integrability and a
conditional expectation bound. -/
theorem trkX2_condExp_le_of_localized_core
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) [SigmaFinite (P.trim hm)]
    {X : Ω → ℝ} (hXmeas : AEStronglyMeasurable[m0] X P) (hXnn : 0 ≤ᵐ[P] X)
    {Y Z : ℕ → Ω → ℝ}
    (hYmeas : ∀ n, Measurable[m] (Y n)) (hYpos : ∀ n ω, 0 < Y n ω)
    (hYbdd : ∀ n, ∃ C, ∀ ω, |Y n ω| ≤ C)
    (hYinv_bdd : ∀ n, ∃ C, ∀ ω, |(Y n ω)⁻¹| ≤ C)
    (hZmeas : ∀ n, AEStronglyMeasurable[m0] (Z n) P)
    (hZnn : ∀ n, 0 ≤ᵐ[P] Z n)
    (hZbdd : ∀ n, ∃ C, ∀ ω, |Z n ω| ≤ C)
    (hDyn : ∀ n (h : Ω → ℝ), Measurable[m] h → (∃ C, ∀ ω, |h ω| ≤ C) →
      ∫ ω, h ω * Z n ω ∂P = ∫ ω, h ω * Y n ω ∂P)
    {E : ℕ → Set Ω} (hEmeas : ∀ n, MeasurableSet[m0] (E n))
    (hEmono : ∀ n, E n ⊆ E (n + 1))
    (hEcover : ∀ᵐ ω ∂P, ∃ n0, ∀ n ≥ n0, ω ∈ E n)
    {K : ℝ} (hK : 0 ≤ K)
    (hpoint : ∀ n, ∀ᵐ ω ∂P, ω ∈ E n → X ω ≤ K * (Z n ω / Y n ω)) :
    Integrable X P ∧ (P[X | m]) ≤ᵐ[P] fun _ => K := by
  have hEmono_le : ∀ {m k : ℕ}, m ≤ k → E m ⊆ E k := by
    intro m k hmk
    induction hmk with
    | refl => exact subset_rfl
    | @step k _ ih => exact ih.trans (hEmono k)
  -- Step 1: the weighted identity yields `∫_B Z n / Y n = P.real B` for all `m`-sets `B`.
  have hZY : ∀ (n : ℕ) (B : Set Ω), MeasurableSet[m] B → P B < ⊤ →
      ∫ x in B, Z n x / Y n x ∂P = P.real B := by
    intro n B hB _hfin
    let h : Ω → ℝ := fun ω => if ω ∈ B then (Y n ω)⁻¹ else 0
    have hhmeas : Measurable[m] h := by
      classical
      have hzero : Measurable[m] (fun _ : Ω => (0 : ℝ)) := measurable_const
      exact Measurable.ite hB (hYmeas n).inv hzero
    obtain ⟨C, hC⟩ := hYinv_bdd n
    haveI : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (Classical.arbitrary Ω))
    have hhbdd : ∃ C', ∀ ω, |h ω| ≤ C' := by
      refine ⟨C, fun ω => ?_⟩
      dsimp [h]
      split_ifs
      · exact hC ω
      · simpa using hC0
    have hEq := hDyn n h hhmeas hhbdd
    have hleft : (fun ω => h ω * Z n ω) = B.indicator (fun ω => Z n ω / Y n ω) := by
      funext ω
      dsimp [h]
      by_cases hω : ω ∈ B
      · simp [hω, div_eq_mul_inv, mul_comm]
      · simp [hω]
    have hright : (fun ω => h ω * Y n ω) = B.indicator (fun _ => (1 : ℝ)) := by
      funext ω
      dsimp [h]
      by_cases hω : ω ∈ B
      · simp [hω, mul_comm, ne_of_gt (hYpos n ω)]
      · simp [hω]
    rw [hleft, hright] at hEq
    rw [← integral_indicator (hm B hB)]
    rw [hEq]
    rw [integral_indicator_const (1 : ℝ) (hm B hB)]
    simp [Measure.real]
  -- Step 2: fixed level `n`, set `B`.
  have hlevel : ∀ (n : ℕ) (B : Set Ω), MeasurableSet[m] B → P B < ⊤ →
      (∫⁻ x in B, ENNReal.ofReal ((E n).indicator X x) ∂P)
        ≤ ENNReal.ofReal (K * P.real B) := by
    intro n B hB hfin
    have hcmp : (fun x => ENNReal.ofReal ((E n).indicator X x)) ≤ᵐ[P.restrict B]
        fun x => ENNReal.ofReal (K * (Z n x / Y n x)) := by
      filter_upwards [ae_restrict_of_ae (hpoint n), ae_restrict_of_ae (hXnn),
        ae_restrict_of_ae (hZnn n)] with x hpx hxn hzn
      by_cases hx : x ∈ E n
      · rw [Set.indicator_of_mem hx]
        exact ENNReal.ofReal_le_ofReal (hpx hx)
      · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
        exact bot_le
    have hmono := lintegral_mono_ae hcmp
    refine hmono.trans (le_of_eq ?_)
    -- Integrability of `Z n / Y n` on `B` and its integral.
    obtain ⟨Cz, hCz⟩ := hZbdd n
    obtain ⟨Cy, hCy⟩ := hYinv_bdd n
    have hZYmeas : AEStronglyMeasurable[m0] (fun x => Z n x / Y n x) P := by
      have hinv : Measurable[m0] (fun x => (Y n x)⁻¹) :=
        ((hYmeas n).mono hm le_rfl).inv
      have heq : (fun x => Z n x / Y n x) = fun x => Z n x * (Y n x)⁻¹ := by
        funext x; rw [div_eq_mul_inv]
      rw [heq]
      exact (hZmeas n).mul hinv.aestronglyMeasurable
    have hZYint_global : Integrable (fun x => Z n x / Y n x) P := by
      haveI : Nonempty Ω := nonempty_of_isProbabilityMeasure P
      have hCz0 : 0 ≤ Cz := le_trans (abs_nonneg _) (hCz (Classical.arbitrary Ω))
      have hCy0 : 0 ≤ Cy := le_trans (abs_nonneg _) (hCy (Classical.arbitrary Ω))
      refine Integrable.of_bound hZYmeas (Cz * Cy) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv]
      have h1 : |Z n x| ≤ Cz := hCz x
      have h2 : (|Y n x|)⁻¹ ≤ Cy := by
        rw [← abs_inv]; exact hCy x
      exact mul_le_mul h1 h2 (inv_nonneg.mpr (abs_nonneg _)) hCz0
    have hZYint : IntegrableOn (fun x => Z n x / Y n x) B P :=
      hZYint_global.integrableOn
    have hKint : IntegrableOn (fun x => K * (Z n x / Y n x)) B P :=
      hZYint.const_mul K
    have hKnn : 0 ≤ᵐ[P.restrict B] fun x => K * (Z n x / Y n x) := by
      filter_upwards [ae_restrict_of_ae (hZnn n)] with x hx
      exact mul_nonneg hK (div_nonneg hx (le_of_lt (hYpos n x)))
    rw [(ofReal_integral_eq_lintegral_ofReal hKint hKnn).symm]
    congr 1
    rw [integral_const_mul, hZY n B hB hfin]
  -- Step 3: pass to the cutoff limit.
  have hbound_enn : ∀ (B : Set Ω), MeasurableSet[m] B → P B < ⊤ →
      (∫⁻ x in B, ENNReal.ofReal (X x) ∂P) ≤ ENNReal.ofReal (K * P.real B) := by
    intro B hB hfin
    let f : ℕ → Ω → ℝ≥0∞ := fun n x => ENNReal.ofReal ((E n).indicator X x)
    have hfm : ∀ n, AEMeasurable (f n) (P.restrict B) := by
      intro n
      have hind : AEStronglyMeasurable[m0] ((E n).indicator X) P :=
        hXmeas.indicator (hEmeas n)
      exact (hind.mono_measure Measure.restrict_le_self).aemeasurable.ennreal_ofReal
    have hmono : ∀ᵐ x ∂(P.restrict B), Monotone fun n => f n x := by
      filter_upwards [ae_restrict_of_ae hXnn] with x hx
      intro m k hmk
      dsimp [f]
      apply ENNReal.ofReal_le_ofReal
      by_cases hmem : x ∈ E m
      · rw [Set.indicator_of_mem hmem,
          Set.indicator_of_mem (hEmono_le hmk hmem)]
      · rw [Set.indicator_of_notMem hmem]
        exact Set.indicator_nonneg (fun _ _ => hx) x
    have htend : ∀ᵐ x ∂(P.restrict B),
        Tendsto (fun n => f n x) atTop (𝓝 (ENNReal.ofReal (X x))) := by
      filter_upwards [ae_restrict_of_ae hEcover] with x hcov
      obtain ⟨n0, hn0⟩ := hcov
      have hev : ∀ᶠ n in atTop, f n x = ENNReal.ofReal (X x) := by
        filter_upwards [eventually_atTop.mpr ⟨n0, hn0⟩] with n hn
        dsimp [f]
        rw [Set.indicator_of_mem hn]
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
    have hlim := lintegral_tendsto_of_tendsto_of_monotone hfm hmono htend
    have hle : (∫⁻ x in B, ENNReal.ofReal (X x) ∂P) ≤ ENNReal.ofReal (K * P.real B) :=
      le_of_tendsto hlim (Eventually.of_forall fun n => hlevel n B hB hfin)
    exact hle
  -- Integrability of `X` from the bound on the whole space.
  have hXlint : ∫⁻ x, ENNReal.ofReal (X x) ∂P ≠ ⊤ := by
    have h := hbound_enn Set.univ MeasurableSet.univ (by simp)
    rw [Measure.restrict_univ] at h
    have hreal : P.real Set.univ = 1 := by simp [Measure.real]
    rw [hreal, mul_one] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne h
  have hXint : Integrable X P :=
    (lintegral_ofReal_ne_top_iff_integrable hXmeas hXnn).mp hXlint
  have hrealBound : ∀ B : Set Ω, MeasurableSet[m] B → P B < ⊤ →
      ∫ x in B, X x ∂P ≤ K * P.real B := by
    intro B hB hfin
    have h := hbound_enn B hB hfin
    have heq : (∫⁻ x in B, ENNReal.ofReal (X x) ∂P)
        = ENNReal.ofReal (∫ x in B, X x ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hXint.integrableOn
        (ae_restrict_of_ae hXnn)).symm
    rw [heq] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK ENNReal.toReal_nonneg)).mp h
  -- Conclude via the weighted-martingale criterion with weight `1`.
  have hcond : (P[X | m]) ≤ᵐ[P] fun _ => K := by
    refine trkX2_condExp_le_of_weighted_martingale (P := P) (m := m)
      (Y := fun _ => (1 : ℝ)) (f := X) (K := K) hm
      stronglyMeasurable_const (by intro ω; norm_num) (integrable_const 1) ?_ hXint ?_
    · simpa using hXint
    · intro s hs hfin
      have h1 : ∫ x in s, (1 : ℝ) * X x ∂P = ∫ x in s, X x ∂P := by
        simp only [one_mul]
      rw [h1]
      have h2 : (∫ x in s, (1 : ℝ) ∂P) = P.real s := by
        rw [setIntegral_const, smul_eq_mul]
        simp [Measure.real]
      rw [h2]
      exact hrealBound s hs hfin
  exact ⟨hXint, hcond⟩

/-- Bounded-test identity plus increasing localisations implies a conditional
expectation bound. -/
theorem trkX2_condExp_le_of_localized
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) [SigmaFinite (P.trim hm)]
    {X : Ω → ℝ} (hXmeas : AEStronglyMeasurable[m0] X P) (hXnn : 0 ≤ᵐ[P] X)
    {Y Z : ℕ → Ω → ℝ}
    (hYmeas : ∀ n, Measurable[m] (Y n)) (hYpos : ∀ n ω, 0 < Y n ω)
    (hYbdd : ∀ n, ∃ C, ∀ ω, |Y n ω| ≤ C)
    (hYinv_bdd : ∀ n, ∃ C, ∀ ω, |(Y n ω)⁻¹| ≤ C)
    (hZmeas : ∀ n, AEStronglyMeasurable[m0] (Z n) P)
    (hZnn : ∀ n, 0 ≤ᵐ[P] Z n)
    (hZbdd : ∀ n, ∃ C, ∀ ω, |Z n ω| ≤ C)
    (hDyn : ∀ n (h : Ω → ℝ), Measurable[m] h → (∃ C, ∀ ω, |h ω| ≤ C) →
      ∫ ω, h ω * Z n ω ∂P = ∫ ω, h ω * Y n ω ∂P)
    {E : ℕ → Set Ω} (hEmeas : ∀ n, MeasurableSet[m0] (E n))
    (hEmono : ∀ n, E n ⊆ E (n + 1))
    (hEcover : ∀ᵐ ω ∂P, ∃ n0, ∀ n ≥ n0, ω ∈ E n)
    {K : ℝ} (hK : 0 ≤ K)
    (hpoint : ∀ n, ∀ᵐ ω ∂P, ω ∈ E n → X ω ≤ K * (Z n ω / Y n ω)) :
    (P[X | m]) ≤ᵐ[P] fun _ => K :=
  (trkX2_condExp_le_of_localized_core hm hXmeas hXnn hYmeas hYpos hYbdd hYinv_bdd
    hZmeas hZnn hZbdd hDyn hEmeas hEmono hEcover hK hpoint).2

end VPFPChaos.Tracking.X2
