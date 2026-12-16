module

public import CoulombCutoff.Short.S2Log.EntropyBound
public import CoulombCutoff.Short.S1Intro.TVBound
public import CoulombCutoff.Short.S2Log.Bootstrap
public import CoulombCutoff.Infra.Probability.Entropy
public import CoulombCutoff.Infra.Probability.Superadditivity
public import CoulombCutoff.Infra.Probability.Pinsker

/-!
# Entropy to total variation (Theorem 1, step 8)

Realises step 8 of the proof of rev4 Theorem 1 (node A.S2.15): superadditivity of relative
entropy on `⌊N/k⌋` disjoint blocks, exchangeability of `F_N` and Pinsker's inequality give
`eq:tv`; the arithmetic is `√(k p / N) = √k N^{-43/100}`.

Black boxes used (sorry'd, separate nodes): `klDiv_marginal_mul_le` (A.I6.9),
`law_exchangeable` (A.I6.10) and `vp_bounds_holds` (A.S2.1; only for `∫ f_t = 1`).

Differs from the paper (D2, Q7): `tvDist` is the full `L¹` mass `|μ - ν|(univ)`, the paper's "total variation" (same
normalisation); the factor `2` from `⌊N/k⌋ ≥ N/(2k)` and Pinsker's constant are absorbed in `C`.  Infrastructure:
A.I6.8 (Pinsker), A.I6.9 (blocks), A.I6.10 (symmetry), A.I2.5 (density).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 Theorem 1, step 8 (A.S2.15): the entropy bound implies `eq:tv`. -/
theorem tv_marginal_le (h : EntropyBoundStatement) : TVBoundStatement := by
  intro ω hω T hT c hc M B
  obtain ⟨C, hC⟩ := h ω hω T hT c hc M B
  obtain ⟨c', hc', Cb, hVP⟩ := vp_bounds_holds ω hω T hT c hc M B
  refine ⟨2 * Real.sqrt (max C 0), ?_⟩
  intro fin hfin f hf h0 N hN Φ hΦ k hk hk1 t ht
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hε : 0 < shortCutoff N := by unfold shortCutoff; positivity
  obtain ⟨C₀, hC₀, hKer⟩ := isCutoffKernel_maxCutoffKernel_of_pos (ω := ω) hε
  have hprob := isProbabilityMeasure_initialLaw hfin N
  have hΦm := measurable_particleFlow hΦ t
  -- the one-particle measure is a probability measure
  have hν : IsProbabilityMeasure (vlasovMeasure f t) := by
    refine ⟨?_⟩
    have hb := hVP fin hfin f hf h0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    unfold vlasovMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf.integrable t)
        (Filter.Eventually.of_forall fun z => hf.nonneg t z), hb.integral_eq_one]
    simp
  have hP : IsProbabilityMeasure ((initialLaw fin N).map (Φ t)) :=
    (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).2 hprob
  have hmeasproj : Measurable (fun (Z : Config N) (i : Fin k) => Z (Fin.castLE hk i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hPk : IsProbabilityMeasure (marginalLaw Φ fin t k hk) :=
    (Measure.isProbabilityMeasure_map_iff hmeasproj.aemeasurable).2 hP
  -- block count
  set n : ℕ := N / k with hn
  have hkpos : 0 < k := hk1
  have hnk : n * k ≤ N := Nat.div_mul_le_self N k
  have hn1 : 1 ≤ n := Nat.div_pos hk hkpos
  have hNlt : N < 2 * n * k := by
    have h1 := Nat.div_add_mod N k
    have h2 := Nat.mod_lt N hkpos
    have h3 : k ≤ n * k := Nat.le_mul_of_pos_left k hn1
    nlinarith
  have hsym : ∀ σ : Equiv.Perm (Fin N),
      ((initialLaw fin N).map (Φ t)).map (fun Z i => Z (σ i)) = (initialLaw fin N).map (Φ t) :=
    fun σ => law_exchangeable hKer hΦ fin hfin.contDiff.continuous.measurable
      (fun z => (hfin.pos z).le) σ t
  have hsup := klDiv_marginal_mul_le (vlasovMeasure f t) hnk ((initialLaw fin N).map (Φ t)) hsym hk
  have hent := hC fin hfin f hf h0 N hN Φ hΦ t ht
  have hle : (n : ENNReal) * InformationTheory.klDiv (marginalLaw Φ fin t k hk)
      (productLaw f t k) ≤ ENNReal.ofReal (C * pScale N) := hsup.trans hent
  have hfin_ne : InformationTheory.klDiv (marginalLaw Φ fin t k hk) (productLaw f t k) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (by exact_mod_cast (by omega : n ≠ 0))] at hle
    exact absurd (top_le_iff.1 hle) ENNReal.ofReal_ne_top
  have hprodk : IsProbabilityMeasure (productLaw f t k) := by
    show IsProbabilityMeasure (Measure.pi fun _ : Fin k => vlasovMeasure f t)
    infer_instance
  have hpin := tvDist_le_sqrt_klDiv (marginalLaw Φ fin t k hk) (productLaw f t k) hfin_ne
  have hp0 : 0 < pScale N := by unfold pScale; positivity
  -- real form of the entropy inequality
  have hreal : (n : ℝ) * (InformationTheory.klDiv (marginalLaw Φ fin t k hk)
      (productLaw f t k)).toReal ≤ max C 0 * pScale N := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal'] at this
    refine this.trans (max_le ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp0.le
  set a := (InformationTheory.klDiv (marginalLaw Φ fin t k hk) (productLaw f t k)).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hkr : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hNlt' : (N : ℝ) ≤ 2 * n * k := by exact_mod_cast hNlt.le
  have ha1 : 2 * a ≤ 4 * max C 0 * k * (pScale N / N) := by
    have h1 : a * N ≤ 2 * (max C 0 * pScale N) * k := by
      calc a * N ≤ a * (2 * n * k) := by gcongr
        _ = 2 * ((n : ℝ) * a) * k := by ring
        _ ≤ 2 * (max C 0 * pScale N) * k := by gcongr
    have : 4 * max C 0 * k * (pScale N / N) = 4 * max C 0 * k * pScale N / N := by ring
    rw [this, le_div_iff₀ hNpos]
    nlinarith
  have hrhs : 2 * Real.sqrt (max C 0) * Real.sqrt k * (N : ℝ) ^ (-(43 / 100 : ℝ)) =
      Real.sqrt (4 * max C 0 * k * (pScale N / N)) := by
    rw [← sqrt_pScale_div N hN1]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), h4, Real.sqrt_sq (by norm_num)]
  rw [hrhs]
  exact hpin.trans (Real.sqrt_le_sqrt ha1)

end CoulombCutoff
