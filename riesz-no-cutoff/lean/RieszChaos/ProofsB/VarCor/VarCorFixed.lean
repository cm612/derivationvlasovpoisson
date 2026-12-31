module

public import RieszChaos.Information.Fixed
public import RieszChaos.Infra.TV
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Total variation of the fixed datum (TeX 2511-2512) -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

/-- Markov bound for the likelihood-ratio event: `Q{log(dF/dQ) > b} ≤ exp(-b)` for `b ≥ 0`
when `F` is a probability measure. -/
lemma vcor_markov_loglik {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 ≤ b) :
    ν.real {z | b < rnLogLikelihood μ ν z} ≤ Real.exp (-b) := by
  set K : ℝ := Real.exp b with hKdef
  have hKpos : 0 < K := Real.exp_pos b
  have hsub : {z | b < rnLogLikelihood μ ν z} ⊆
      {z | ENNReal.ofReal K ≤ μ.rnDeriv ν z} := by
    intro z hz
    simp only [mem_setOf_eq, rnLogLikelihood] at hz ⊢
    have hpos : 0 < (μ.rnDeriv ν z).toReal := by
      by_contra hnp
      push_neg at hnp
      have h1 : (μ.rnDeriv ν z).toReal = 0 := le_antisymm hnp ENNReal.toReal_nonneg
      rw [h1, Real.log_zero] at hz
      linarith
    have hKlt : K < (μ.rnDeriv ν z).toReal := by
      have h1 : Real.exp b < Real.exp (Real.log (μ.rnDeriv ν z).toReal) :=
        Real.exp_lt_exp.2 hz
      rwa [Real.exp_log hpos] at h1
    have hne : μ.rnDeriv ν z ≠ ⊤ := (ENNReal.toReal_pos_iff.1 hpos).2.ne
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_le_ofReal hKlt.le)
  have hmeas : AEMeasurable (μ.rnDeriv ν) ν := (Measure.measurable_rnDeriv μ ν).aemeasurable
  have hMarkov := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal K)
  have hint : ∫⁻ z, μ.rnDeriv ν z ∂ν ≤ 1 := by
    have h := Measure.lintegral_rnDeriv_le (μ := μ) (ν := ν)
    rwa [measure_univ] at h
  have hc0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hKpos).ne'
  have hctop : ENNReal.ofReal K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : ν {z | ENNReal.ofReal K ≤ μ.rnDeriv ν z} ≤ (ENNReal.ofReal K)⁻¹ := by
    have h := hMarkov.trans hint
    have h2 : (ENNReal.ofReal K)⁻¹ * (ENNReal.ofReal K * ν {z | ENNReal.ofReal K ≤
        μ.rnDeriv ν z}) ≤ (ENNReal.ofReal K)⁻¹ * 1 := by gcongr
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul, mul_one] at h2
    exact h2
  have hνA : ν {z | b < rnLogLikelihood μ ν z} ≤ (ENNReal.ofReal K)⁻¹ :=
    (measure_mono hsub).trans hm
  have hfin : (ENNReal.ofReal K)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hc0
  unfold Measure.real
  calc (ν {z | b < rnLogLikelihood μ ν z}).toReal
      ≤ ((ENNReal.ofReal K)⁻¹).toReal := (ENNReal.toReal_le_toReal (measure_ne_top _ _) hfin).2
        hνA
    _ = Real.exp (-b) := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hKpos.le, hKdef, Real.exp_neg]

end RieszChaos.ProofsB

namespace RieszChaos

/-- TeX 2511-2512: for the data of `eq:fixed` the distance in total variation tends to one,
uniformly on `[T/2, T]`; both assertions hold for the same datum. -/
theorem fixed_finite_tv (M : ℕ) (hM : 6 ≤ M) (P : ℝ) (hP : 1 ≤ P) :
    ∃ (T C : ℝ) (x : FixedDatumRaw), 0 < C ∧ IsFiniteFixedDatum M T x ∧
      ∀ choice : FixedQChoice,
        (∀ᶠ N : ℕ in atTop, fixedEventSupProbability T N choice (fixedDatumFlows x N)
          (fixedDatumProfile x) (P * Real.log N) ≤ C * (N : ℝ) ^ (-P)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (T / 2) T,
          1 - ε ≤ tvDistPaper (particleLaw (fixedDatumFlows x N) (fixedDatumProfile x 0) t)
            (fixedReferenceLaw choice (fixedDatumProfile x) N t) := by
  obtain ⟨T, C, x, N₀, hC, hx, hN₀, hbound⟩ := theorem_fixed_finite M hM P hP
  refine ⟨T, C, x, hC, hx, fun choice => ⟨?_, ?_⟩⟩
  · exact Filter.eventually_atTop.2 ⟨N₀, fun N hN => hbound N hN choice⟩
  intro ε hε
  have hT : 0 < T := hx.hT
  have hlim : Tendsto (fun N : ℕ => (C + 1) * (N : ℝ) ^ (-P)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-P)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    simpa using h0.const_mul (C + 1)
  have hev : ∀ᶠ N : ℕ in atTop, (C + 1) * (N : ℝ) ^ (-P) < ε :=
    hlim.eventually (gt_mem_nhds hε)
  filter_upwards [hev, Filter.eventually_ge_atTop N₀] with N hN hNN
  intro t ht
  have htI : t ∈ fixedTimeInterval T := ⟨by linarith [ht.1], ht.2⟩
  have hmid : t ∈ fixedMidTimeInterval T := ht
  have hμ : IsProbabilityMeasure (particleLaw (fixedDatumFlows x N) (fixedDatumProfile x 0) t) :=
    hx.particleLaw_isProbability_profile N t
  have hν : IsProbabilityMeasure (fixedReferenceLaw choice (fixedDatumProfile x) N t) :=
    hx.referenceLaw_isProbability choice N htI
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hB : 0 ≤ P * Real.log (N : ℝ) := mul_nonneg (by linarith) hlog0
  -- the event `{Λ_t > P log N}`
  have hmeasA : MeasurableSet {Z : Config N |
      P * Real.log (N : ℝ) < fixedLogLikelihood N choice (fixedDatumFlows x N)
        (fixedDatumProfile x) t Z} :=
    measurableSet_lt measurable_const (fixedLogLikelihood_measurable N choice _ _ t)
  -- mass of the event under `F_t`
  have hμA : 1 - C * (N : ℝ) ^ (-P) ≤ (particleLaw (fixedDatumFlows x N) (fixedDatumProfile x 0) t).real
      {Z : Config N | P * Real.log (N : ℝ) < fixedLogLikelihood N choice (fixedDatumFlows x N)
        (fixedDatumProfile x) t Z} := by
    have hcompl : {Z : Config N | P * Real.log (N : ℝ) < fixedLogLikelihood N choice
        (fixedDatumFlows x N) (fixedDatumProfile x) t Z} =
        {Z : Config N | fixedLogLikelihood N choice (fixedDatumFlows x N) (fixedDatumProfile x) t Z
          ≤ P * Real.log (N : ℝ)}ᶜ := by
      ext Z
      simp [not_le]
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le
      (fixedLogLikelihood_measurable N choice _ _ t) measurable_const)]
    have hpt : fixedEventProbability N choice (fixedDatumFlows x N) (fixedDatumProfile x) t
        (P * Real.log (N : ℝ)) ≤ fixedEventSupProbability T N choice (fixedDatumFlows x N)
          (fixedDatumProfile x) (P * Real.log (N : ℝ)) := by
      apply le_csSup
      · refine ⟨1, ?_⟩
        rintro _ ⟨⟨s, hs⟩, rfl⟩
        have hs' : IsProbabilityMeasure (particleLaw (fixedDatumFlows x N) (fixedDatumProfile x 0) s) :=
          hx.particleLaw_isProbability_profile N s
        exact fixedEventProbability_le_one N choice _ _ s _
      · exact ⟨⟨t, hmid⟩, rfl⟩
    have hsup := hbound N hNN choice
    have heq : fixedEventProbability N choice (fixedDatumFlows x N) (fixedDatumProfile x) t
        (P * Real.log (N : ℝ)) = (particleLaw (fixedDatumFlows x N) (fixedDatumProfile x 0) t).real
        {Z : Config N | fixedLogLikelihood N choice (fixedDatumFlows x N) (fixedDatumProfile x) t Z
          ≤ P * Real.log (N : ℝ)} := rfl
    linarith
  -- the reference mass of the event: Markov
  have hν2 : (fixedReferenceLaw choice (fixedDatumProfile x) N t).real
      {Z : Config N | P * Real.log (N : ℝ) < fixedLogLikelihood N choice (fixedDatumFlows x N)
        (fixedDatumProfile x) t Z} ≤ (N : ℝ) ^ (-P) := by
    have hexp : Real.exp (-(P * Real.log (N : ℝ))) = (N : ℝ) ^ (-P) := by
      rw [Real.rpow_def_of_pos hNpos]
      congr 1
      ring
    rw [← hexp]
    exact ProofsB.vcor_markov_loglik (particleLaw (fixedDatumFlows x N) (fixedDatumProfile x 0) t)
      (fixedReferenceLaw choice (fixedDatumProfile x) N t) hB
  have htv := abs_measureReal_sub_le_tvDistPaper
    (particleLaw (fixedDatumFlows x N) (fixedDatumProfile x 0) t)
    (fixedReferenceLaw choice (fixedDatumProfile x) N t) _ hmeasA
  have hsplit : (C + 1) * (N : ℝ) ^ (-P) = C * (N : ℝ) ^ (-P) + (N : ℝ) ^ (-P) := by ring
  have hle := le_abs_self ((particleLaw (fixedDatumFlows x N) (fixedDatumProfile x 0) t).real
      {Z : Config N | P * Real.log (N : ℝ) < fixedLogLikelihood N choice (fixedDatumFlows x N)
        (fixedDatumProfile x) t Z} -
    (fixedReferenceLaw choice (fixedDatumProfile x) N t).real
      {Z : Config N | P * Real.log (N : ℝ) < fixedLogLikelihood N choice (fixedDatumFlows x N)
        (fixedDatumProfile x) t Z})
  linarith

end RieszChaos
