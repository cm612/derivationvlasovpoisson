module

public import VPFPChaos.Tracking.X2.TailMoment
public import Mathlib.Probability.Martingale.OptionalStopping

/-!
# X2: maximal inequalities for martingales with bounded bracket rate

This file proves the Doob maximal inequality for a nonnegative supermartingale
(`trkX2_supermartingale_max_le`), defines the conditional exponential-moment hypothesis
`trkX2_CondMGF` for the increments of a discrete sequence, and builds the exponential
supermartingale `trkX2_exp_supermartingale` from that hypothesis.  The latter is the
discrete-time form of a bounded bracket rate: if the conditional moment generating
function of each increment is bounded by `exp (v_k * lam^2 / 2)`, then the exponential
with the accumulated variance removed is a supermartingale.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal


/-- A nonnegative supermartingale satisfies the Doob maximal inequality. -/
theorem trkX2_supermartingale_max_le {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {f : ℕ → Ω → ℝ}
    (hf : Supermartingale f ℱ μ) (hnn : 0 ≤ f) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ENNReal.ofReal ε *
        μ {ω | ε ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => f k ω}
      ≤ ENNReal.ofReal (∫ ω, f 0 ω ∂μ) := by
  set A : Set Ω :=
    {ω | ε ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => f k ω} with hAdef
  have hfmeas : ∀ k, Measurable (f k) := fun k =>
    (hf.stronglyMeasurable k).measurable.le (ℱ.le k)
  have hAmeas : MeasurableSet A :=
    measurableSet_le measurable_const (Finset.measurable_range_sup'' fun k _ => hfmeas k)
  -- the hitting time of `[ε, ∞)` among `0,...,n`
  set τ : Ω → WithTop ℕ :=
    fun ω => ((fun k => f k ω).hittingBtwn {y : ℝ | ε ≤ y} 0 n : ℕ) with hτdef
  have hτstop : IsStoppingTime ℱ τ := by
    have h := hf.stronglyAdapted.adapted.isStoppingTime_hittingBtwn (u := f)
      (s := {y : ℝ | ε ≤ y}) (n := (0 : ℕ)) (n' := n) measurableSet_Ici
    simpa [hτdef] using h
  have hτbdd : ∀ ω, τ ω ≤ (n : WithTop ℕ) := fun ω => by
    simp only [hτdef]
    exact_mod_cast Function.hittingBtwn_le (fun k => f k ω) {y : ℝ | ε ≤ y} 0 n
  have hτnonneg : (fun _ : Ω => (0 : WithTop ℕ)) ≤ τ := fun ω => by
    show (0 : WithTop ℕ) ≤ ↑((fun k => f k ω).hittingBtwn {y : ℝ | ε ≤ y} 0 n : ℕ)
    exact WithTop.coe_le_coe.2 (Nat.zero_le _)
  -- `-f` is a submartingale, so optional stopping gives `∫ f_τ ≤ ∫ f_0`
  have hsub : Submartingale (-f) ℱ μ := hf.neg
  have hstopint : Integrable (stoppedValue f τ) μ := by
    have h := hsub.integrable_stoppedValue hτstop hτbdd
    -- `stoppedValue (-f) τ = - stoppedValue f τ`
    have hneg : stoppedValue (-f) τ = - stoppedValue f τ := by
      funext ω
      simp [stoppedValue]
    rw [hneg] at h
    simpa using h.neg
  have hopt : ∫ ω, stoppedValue f τ ω ∂μ ≤ ∫ ω, f 0 ω ∂μ := by
    have hmono := hsub.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτstop
      hτnonneg (N := n) hτbdd
    have hmono' : ∫ ω, (- f 0 ω) ∂μ ≤ ∫ ω, (- stoppedValue f τ ω) ∂μ := by
      simpa [stoppedValue, Pi.neg_apply] using hmono
    rw [integral_neg, integral_neg] at hmono'
    linarith
  -- on `A`, the stopped value is at least `ε`
  have hA_le : ∀ ω ∈ A, ε ≤ stoppedValue f τ ω := by
    intro ω hω
    obtain ⟨k, hk, hge⟩ := (Finset.le_sup'_iff (s := Finset.range (n + 1))
      (Finset.nonempty_range_add_one) (f := fun k => f k ω)).mp hω
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmem : ∃ j ∈ Set.Icc (0 : ℕ) n, f j ω ∈ {y : ℝ | ε ≤ y} :=
      ⟨k, ⟨Nat.zero_le _, hk'⟩, hge⟩
    simpa [hτdef] using (stoppedValue_hittingBtwn_mem (u := fun k ω => f k ω)
      (s := {y : ℝ | ε ≤ y}) (n := (0 : ℕ)) (m := n) (ω := ω) hmem)
  have hnonneg_τ : ∀ ω, 0 ≤ stoppedValue f τ ω := fun ω => hnn (τ ω).untopA ω
  have hAfin : μ A ≠ ∞ := measure_ne_top μ A
  have h1 : ε * μ.real A ≤ ∫ ω in A, stoppedValue f τ ω ∂μ := by
    refine setIntegral_ge_of_const_le_real hAmeas hAfin hA_le (hstopint.integrableOn)
  have h2 : ∫ ω in A, stoppedValue f τ ω ∂μ ≤ ∫ ω, stoppedValue f τ ω ∂μ :=
    setIntegral_le_integral hstopint (ae_of_all _ hnonneg_τ)
  have h3 : ε * μ.real A ≤ ∫ ω, f 0 ω ∂μ := le_trans h1 (le_trans h2 hopt)
  have hof : ENNReal.ofReal ε * μ A = ENNReal.ofReal (ε * μ.real A) := by
    rw [ENNReal.ofReal_mul hε.le, MeasureTheory.ofReal_measureReal hAfin]
  rw [hof]
  exact ENNReal.ofReal_le_ofReal h3


/-- The conditional exponential-moment bound for the increments of a sequence `M`. -/
def trkX2_CondMGF {Ω : Type*} [m0 : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℕ m0) (M : ℕ → Ω → ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (lam : ℝ), ∀ᵐ ω ∂P,
    P[fun ω' => Real.exp (lam * (M (k + 1) ω' - M k ω')) | ℱ k] ω
      ≤ Real.exp (v k * lam ^ 2 / 2)

/-- The exponential supermartingale built from a sequence with conditional MGF bound. -/
lemma trkX2_exp_supermartingale {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {v : ℕ → ℝ}
    (hada : StronglyAdapted ℱ M)
    (hIntExp : ∀ (k : ℕ) (lam : ℝ), Integrable (fun ω => Real.exp (lam * M k ω)) P)
    (hIntIncr : ∀ (k : ℕ) (lam : ℝ),
      Integrable (fun ω => Real.exp (lam * (M (k + 1) ω - M k ω))) P)
    (hMGF : trkX2_CondMGF P ℱ M v) (lam : ℝ) :
    Supermartingale
      (fun k ω => Real.exp (lam * M k ω -
        (lam ^ 2 / 2) * ∑ i ∈ Finset.range k, v i)) ℱ P := by
  set Z : ℕ → Ω → ℝ := fun k ω =>
    Real.exp (lam * M k ω - (lam ^ 2 / 2) * ∑ i ∈ Finset.range k, v i) with hZdef
  -- strong adaptedness
  have hZmeas : ∀ k, StronglyMeasurable[ℱ k] (Z k) := by
    intro k
    have hMk : Measurable[ℱ k] (M k) := (hada k).measurable
    have hlin : Measurable[ℱ k] (fun ω => lam * M k ω -
        (lam ^ 2 / 2) * ∑ i ∈ Finset.range k, v i) :=
      (measurable_const.mul hMk).sub measurable_const
    exact (Real.measurable_exp.comp hlin).stronglyMeasurable
  have hZad : StronglyAdapted ℱ Z := fun k => hZmeas k
  -- integrability
  have hZint : ∀ k, Integrable (Z k) P := by
    intro k
    have hc : Z k = fun ω => Real.exp (-((lam ^ 2 / 2) * ∑ i ∈ Finset.range k, v i)) *
        Real.exp (lam * M k ω) := by
      funext ω
      rw [hZdef]
      simp only
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hc]
    exact (hIntExp k lam).const_mul _
  -- one-step inequality
  have hstep : ∀ k : ℕ, P[Z (k + 1) | ℱ k] ≤ᵐ[P] Z k := by
    intro k
    set c : ℝ := Real.exp (-(lam ^ 2 / 2) * v k) with hcdef
    set h : Ω → ℝ := fun ω => Real.exp (lam * (M (k + 1) ω - M k ω)) with hhdef
    set g : Ω → ℝ := fun ω => c * h ω with hgdef
    have hZsucc : Z (k + 1) = Z k * g := by
      funext ω
      simp only [Pi.mul_apply, hZdef, hgdef, hhdef, hcdef]
      rw [Finset.sum_range_succ]
      simp only [← Real.exp_add]
      congr 1
      ring_nf
    have hgint : Integrable g P := by
      have h1 : g = fun ω => c * h ω := rfl
      rw [h1]
      exact (hIntIncr k lam).const_mul c
    have hprod : Integrable (Z k * g) P := by
      rw [← hZsucc]
      exact hZint (k + 1)
    have hcm := condExp_mul_of_stronglyMeasurable_left (hZmeas k) hprod hgint
    -- pull the constant out of the conditional expectation of `g`
    have hcg : P[g | ℱ k] =ᵐ[P] (c • P[h | ℱ k]) := by
      have hsm : g = c • h := by
        funext ω
        simp [g, Pi.smul_apply, smul_eq_mul]
      rw [hsm]
      exact condExp_smul (μ := P) (m := ℱ k) c h
    have hMGFk := hMGF k lam
    have hle : P[g | ℱ k] ≤ᵐ[P] fun _ => (1 : ℝ) := by
      filter_upwards [hcg, hMGFk] with ω hω hmgf
      rw [hω]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hcpos : 0 ≤ c := (Real.exp_pos _).le
      calc c * P[h | ℱ k] ω
          ≤ c * Real.exp (v k * lam ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hmgf hcpos
        _ = 1 := by
          rw [hcdef, ← Real.exp_add]
          have : -(lam ^ 2 / 2) * v k + v k * lam ^ 2 / 2 = 0 := by ring
          rw [this, Real.exp_zero]
    have hZkmeas : StronglyMeasurable[ℱ k] (Z k) := hZmeas k
    -- combine
    filter_upwards [hcm, hle] with ω hcmω hleω
    rw [hZsucc]
    rw [hcmω]
    have hZk_nonneg : 0 ≤ Z k ω := (Real.exp_pos _).le
    calc Z k ω * P[g | ℱ k] ω ≤ Z k ω * 1 :=
          mul_le_mul_of_nonneg_left hleω hZk_nonneg
      _ = Z k ω := mul_one _
  exact supermartingale_nat hZad hZint hstep


end VPFPChaos.Tracking.X2
