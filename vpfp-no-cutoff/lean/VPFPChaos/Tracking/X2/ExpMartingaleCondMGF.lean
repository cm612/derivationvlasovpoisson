module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# X2: conditional MGF from a weighted exponential martingale identity

If a positive `Y` is `𝓕`-measurable and `Y_t = Y * exp(λ ΔM) * e` with `e` bounded
below by `exp(-(λ² Q δ))`, then the `𝓕`-weighted martingale identity
`E[1_B Y_t] = E[1_B Y]` implies `E[1_B Y exp(λ ΔM)] ≤ exp(λ² Q δ) E[1_B Y]`.
Testing against all `𝓕`-measurable sets yields the conditional MGF bound
`E[exp(λ ΔM) | 𝓕] ≤ exp(λ² Q δ)`.

This is the final elementary step converting the signed killed-Dynkin
exponential-martingale identity into the `condMGF` field of
`trkX2_MartMeshHyp`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open MeasureTheory ProbabilityTheory Filter Set Classical Topology
open scoped NNReal ENNReal

/-- A measurable function whose integral over every `m`-measurable finite-measure set is
nonpositive is nonpositive almost everywhere. -/
private lemma trkX2_ae_nonpos_of_forall_setIntegral_nonpos_filt
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) [SigmaFinite (P.trim hm)]
    {h : Ω → ℝ} (hhm : StronglyMeasurable[m] h) (hint : Integrable h P)
    (hset : ∀ s, MeasurableSet[m] s → P s < ⊤ → ∫ x in s, h x ∂P ≤ 0) :
    h ≤ᵐ[P] 0 := by
  change ∀ᵐ x ∂P, h x ≤ 0
  rw [ae_iff]
  by_contra hne
  have hpos : 0 < P {x : Ω | ¬ h x ≤ 0} := by
    have hz : (0 : ℝ≥0∞) ≤ P {x : Ω | ¬ h x ≤ 0} := bot_le
    rcases eq_or_lt_of_le hz with h0 | hlt
    · exact absurd h0.symm hne
    · exact hlt
  let A : ℕ → Set Ω := fun n => {x : Ω | (1 / ((n : ℝ) + 1)) ≤ h x}
  have hAU : {x : Ω | ¬ h x ≤ 0} = ⋃ n : ℕ, A n := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A, not_le]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      refine ⟨n, le_of_lt ?_⟩
      simpa [one_div] using hn
    · rintro ⟨n, hn⟩
      have hposn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hsome : ∃ n : ℕ, P (A n) ≠ 0 := by
    by_contra hAll
    push Not at hAll
    exact hne (by rw [hAU]; exact measure_iUnion_null hAll)
  obtain ⟨n, hn⟩ := hsome
  have hAm : MeasurableSet[m] (A n) :=
    measurableSet_le measurable_const (hhm.measurable)
  have hAne : P (A n) ≠ ⊤ := measure_ne_top P _
  have hAreal : 0 < P.real (A n) := ENNReal.toReal_pos hn hAne
  have hge := setIntegral_ge_of_const_le_real (μ := P) (hm (A n) hAm) hAne
    (fun x hx => hx) (hint.integrableOn (s := A n))
  have hAne' : P (A n) < ⊤ := lt_top_iff_ne_top.mpr hAne
  have hle := hset (A n) hAm hAne'
  have : 0 < (1 / ((n : ℝ) + 1)) * P.real (A n) :=
    mul_pos (by positivity) hAreal
  linarith [hge, hle]

/-- Weighted-martingale criterion for a conditional MGF bound. -/
theorem trkX2_condExp_le_of_weighted_martingale
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) [SigmaFinite (P.trim hm)]
    {Y f : Ω → ℝ} {K : ℝ}
    (hYmeas : StronglyMeasurable[m] Y) (hYpos : ∀ ω, 0 < Y ω)
    (hYint : Integrable Y P) (hYfint : Integrable (fun ω => Y ω * f ω) P)
    (hfint : Integrable f P)
    (hweighted : ∀ s, MeasurableSet[m] s → P s < ⊤ →
      ∫ x in s, Y x * f x ∂P ≤ K * ∫ x in s, Y x ∂P) :
    (P[f | m]) ≤ᵐ[P] fun _ => K := by
  -- The weighted function `Y * (P[f | m] - K)` is `m`-measurable and integrable.
  have hcondmeas : StronglyMeasurable[m] (P[f | m]) := stronglyMeasurable_condExp
  have hmul_eq := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := m)
    hYmeas hYfint hfint
  have hYcond_int : Integrable (fun ω => Y ω * P[f | m] ω) P := by
    have h1 : Integrable (P[fun ω => Y ω * f ω | m]) P := integrable_condExp
    exact h1.congr hmul_eq
  have hKint : Integrable (fun ω => K * Y ω) P := hYint.const_mul K
  have hhint : Integrable (fun ω => Y ω * (P[f | m] ω - K)) P := by
    have hsub := hYcond_int.sub hKint
    refine hsub.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  have hhm : StronglyMeasurable[m] (fun ω => Y ω * (P[f | m] ω - K)) :=
    hYmeas.mul (hcondmeas.sub stronglyMeasurable_const)
  have hset : ∀ s, MeasurableSet[m] s → P s < ⊤ →
      ∫ x in s, Y x * (P[f | m] x - K) ∂P ≤ 0 := by
    intro s hs hfin
    have hsm : MeasurableSet[m0] s := hm s hs
    have hsplit : (fun ω => Y ω * (P[f | m] ω - K)) =
        fun ω => Y ω * P[f | m] ω - K * Y ω := by
      funext ω; ring
    rw [hsplit, integral_sub (hYcond_int.integrableOn (s := s))
      (hKint.integrableOn (s := s)), integral_const_mul]
    have hcond_on : ∫ x in s, Y x * P[f | m] x ∂P =
        ∫ x in s, Y x * f x ∂P := by
      calc ∫ x in s, Y x * P[f | m] x ∂P
          = ∫ x in s, P[fun ω => Y ω * f ω | m] x ∂P :=
            setIntegral_congr_ae hsm (hmul_eq.symm.mono fun x hx _ => hx)
        _ = ∫ x in s, Y x * f x ∂P := setIntegral_condExp hm hYfint hs
    rw [hcond_on]
    have hw := hweighted s hs hfin
    linarith
  have hle := trkX2_ae_nonpos_of_forall_setIntegral_nonpos_filt hm hhm hhint hset
  filter_upwards [hle] with x hx
  change Y x * (P[f | m] x - K) ≤ 0 at hx
  have hYx := hYpos x
  by_contra hgt
  push Not at hgt
  have hposmul : 0 < Y x * (P[f | m] x - K) :=
    mul_pos hYx (sub_pos.mpr hgt)
  linarith

/-- Conditional MGF bound from the exponential-martingale identity with exponent
`exp(-λ² V_t)` and increment bound `V_t - V_s ≤ Q δ`. -/
theorem trkX2_condMGF_of_exp_martingale
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) [SigmaFinite (P.trim hm)]
    {ΔM : Ω → ℝ} {Y Yt : Ω → ℝ} {lam Q δ : ℝ}
    (hYmeas : StronglyMeasurable[m] Y) (hYpos : ∀ ω, 0 < Y ω)
    (hYint : Integrable Y P) (hYtint : Integrable Yt P)
    (hY_eq : ∀ s, MeasurableSet[m] s → P s < ⊤ →
      ∫ x in s, Yt x ∂P = ∫ x in s, Y x ∂P)
    (hfint : Integrable (fun ω => Real.exp (lam * ΔM ω)) P)
    (hYfint : Integrable (fun ω => Y ω * Real.exp (lam * ΔM ω)) P)
    (hpoint : ∀ ω, Y ω * Real.exp (lam * ΔM ω) ≤
      Real.exp (lam ^ 2 * Q * δ) * Yt ω) :
    (P[fun ω => Real.exp (lam * ΔM ω) | m]) ≤ᵐ[P]
      fun _ => Real.exp (lam ^ 2 * Q * δ) := by
  let K : ℝ := Real.exp (lam ^ 2 * Q * δ)
  have hKpos : 0 ≤ K := Real.exp_nonneg _
  refine trkX2_condExp_le_of_weighted_martingale hm hYmeas hYpos hYint hYfint
    hfint ?_
  intro s hs hfin
  have hsm : MeasurableSet[m0] s := hm s hs
  have hmono : ∫ x in s, Y x * Real.exp (lam * ΔM x) ∂P ≤
      ∫ x in s, K * Yt x ∂P := by
    refine setIntegral_mono_ae (hYfint.integrableOn (s := s))
      ((hYtint.const_mul K).integrableOn (s := s)) ?_
    exact Filter.Eventually.of_forall fun x => hpoint x
  rw [integral_const_mul, hY_eq s hs hfin] at hmono
  exact hmono

/-- Conditional Fatou: if `0 ≤ X_n`, `X_n → X` a.e. and `P[X_n | m] ≤ K` for every `n`,
then `P[X | m] ≤ K`. -/
theorem trkX2_condExp_le_of_tendsto_nonneg
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) [SigmaFinite (P.trim hm)]
    {X : Ω → ℝ} {Xn : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hXmeas : AEStronglyMeasurable[m0] X P)
    (hXn_int : ∀ n : ℕ, Integrable (Xn n) P)
    (hXn_nn : ∀ n : ℕ, 0 ≤ᵐ[P] Xn n)
    (hX_nn : 0 ≤ᵐ[P] X)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n => Xn n ω) atTop (𝓝 (X ω)))
    (hbound : ∀ n : ℕ, (P[Xn n | m]) ≤ᵐ[P] fun _ => K) :
    (P[X | m]) ≤ᵐ[P] fun _ => K := by
  have hsetBound : ∀ (n : ℕ) (B : Set Ω), MeasurableSet[m] B → P B < ⊤ →
      ∫ x in B, Xn n x ∂P ≤ K * P.real B := by
    intro n B hB hfin
    have hcond_int : Integrable (P[Xn n | m]) P := integrable_condExp
    have h1 : ∫ x in B, P[Xn n | m] x ∂P ≤ ∫ x in B, K ∂P := by
      refine setIntegral_mono_ae hcond_int.integrableOn
        (integrable_const K).integrableOn (hbound n)
    rw [setIntegral_condExp hm (hXn_int n) hB] at h1
    have h2 : ∫ x in B, (K : ℝ) ∂P = K * P.real B := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rwa [h2] at h1
  have hFatouLE : ∀ B : Set Ω, MeasurableSet[m] B → P B < ⊤ →
      (∫⁻ x, ENNReal.ofReal (X x) ∂(P.restrict B))
        ≤ ENNReal.ofReal (K * P.real B) := by
    intro B hB hfin
    have hfinMeas : ∀ n : ℕ,
        AEMeasurable (fun x => ENNReal.ofReal (Xn n x)) (P.restrict B) :=
      fun n => ((hXn_int n).integrableOn (s := B)).aemeasurable.ennreal_ofReal
    have hfat := lintegral_liminf_le' (μ := P.restrict B) (u := atTop)
      (f := fun n x => ENNReal.ofReal (Xn n x)) hfinMeas
    have hlim : ∀ᵐ x ∂(P.restrict B),
        Filter.liminf (fun n => ENNReal.ofReal (Xn n x)) atTop = ENNReal.ofReal (X x) := by
      filter_upwards [ae_restrict_of_ae htend] with x hxlim
      have hcont : Tendsto (fun n => ENNReal.ofReal (Xn n x)) atTop
          (𝓝 (ENNReal.ofReal (X x))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hxlim
      exact hcont.liminf_eq
    have hleft : (∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (Xn n x)) atTop
          ∂(P.restrict B))
        = ∫⁻ x, ENNReal.ofReal (X x) ∂(P.restrict B) := by
      exact lintegral_congr_ae hlim
    rw [hleft] at hfat
    have hright : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal (Xn n x) ∂(P.restrict B))
        = ENNReal.ofReal (∫ x in B, Xn n x ∂P) := by
      intro n
      exact (ofReal_integral_eq_lintegral_ofReal (hXn_int n).integrableOn
        (ae_restrict_of_ae (hXn_nn n))).symm
    simp_rw [hright] at hfat
    have hle : Filter.liminf (fun n => ENNReal.ofReal (∫ x in B, Xn n x ∂P)) atTop
        ≤ ENNReal.ofReal (K * P.real B) := by
      refine Filter.liminf_le_of_frequently_le ?_ ?_
      · refine Filter.Eventually.frequently
          (Filter.Eventually.of_forall fun n => ?_)
        exact ENNReal.ofReal_le_ofReal (hsetBound n B hB hfin)
      · refine isBoundedUnder_of ⟨(0 : ℝ≥0∞), fun n => ?_⟩
        exact bot_le
    exact hfat.trans hle
  -- Integrability of the limit from the `B = univ` case.
  have hXlint : ∫⁻ x, ENNReal.ofReal (X x) ∂P ≠ ⊤ := by
    have huniv : P (Set.univ : Set Ω) < ⊤ := by simp
    have h := hFatouLE Set.univ (show MeasurableSet[m] (Set.univ : Set Ω) from MeasurableSet.univ) huniv
    rw [Measure.restrict_univ] at h
    have hreal : P.real Set.univ = 1 := by simp [Measure.real, measure_univ]
    rw [hreal, mul_one] at h
    have hlt : ENNReal.ofReal K < ⊤ := ENNReal.ofReal_lt_top
    exact ne_top_of_le_ne_top hlt.ne h
  have hXint : Integrable X P :=
    (lintegral_ofReal_ne_top_iff_integrable hXmeas hX_nn).mp hXlint
  -- Real-integral bound over every `m`-measurable set.
  have hrealBound : ∀ B : Set Ω, MeasurableSet[m] B → P B < ⊤ →
      ∫ x in B, X x ∂P ≤ K * P.real B := by
    intro B hB hfin
    have h := hFatouLE B hB hfin
    have heq : (∫⁻ x, ENNReal.ofReal (X x) ∂(P.restrict B))
        = ENNReal.ofReal (∫ x in B, X x ∂P) := by
      exact (ofReal_integral_eq_lintegral_ofReal (hXint.integrableOn (s := B))
        (ae_restrict_of_ae hX_nn)).symm
    rw [heq] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK ENNReal.toReal_nonneg)).mp h
  -- Conclude with the conditional expectation criterion.
  have hcond_int : Integrable (P[X | m]) P := integrable_condExp
  have hhint : Integrable (fun ω => P[X | m] ω - K) P :=
    hcond_int.sub (integrable_const K)
  have hhm : StronglyMeasurable[m] (fun ω => P[X | m] ω - K) :=
    stronglyMeasurable_condExp.sub stronglyMeasurable_const
  have hset : ∀ B : Set Ω, MeasurableSet[m] B → P B < ⊤ →
      ∫ x in B, (P[X | m] x - K) ∂P ≤ 0 := by
    intro B hB hfin
    have hsplit : ∫ x in B, (P[X | m] x - K) ∂P =
        ∫ x in B, P[X | m] x ∂P - ∫ x in B, K ∂P :=
      integral_sub hcond_int.integrableOn (integrable_const K).integrableOn
    rw [hsplit, setIntegral_condExp hm hXint hB, setIntegral_const, smul_eq_mul]
    have := hrealBound B hB hfin
    linarith
  have hle := trkX2_ae_nonpos_of_forall_setIntegral_nonpos_filt hm hhm hhint hset
  filter_upwards [hle] with x hx
  change P[X | m] x - K ≤ 0 at hx
  linarith

end VPFPChaos.Tracking.X2
