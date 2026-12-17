module

public import CoulombCutoff.Long.S2Law.PropPaths
public import CoulombCutoff.Long.S2Law.PropLog
public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S2Law.Transfer
public import CoulombCutoff.Short.S2Log.TVDeduction
public import CoulombCutoff.Short.S2Log.EntropyBound

/-!
# Auxiliary facts for the deduction of Theorem 1 relative to `g` (rev3 §2.3): marginals

Part of node B.2.12 (rev3 L698-754): elementary facts on the data of rev3 and the last step of
the deduction, "superadditivity on `⌊N/k⌋` disjoint blocks and Pinsker for the marginals"
(rev3 L746-754), in the form needed by `long_deduction`.

* `continuous_fin_of_isLongDatum`: a datum of `eq:data` is continuous
  (`f_in = W ((f_in/W)^{1/2})²`);
* `isProbabilityMeasure_initialLaw_of_isLongDatum`: `f_in^{⊗N} dZ` is a probability measure;
* `continuous_particleFlow_of_isCutoffKernel`: `(t, Z) ↦ Φ_t Z` is continuous for a cutoff kernel;
* `isProbabilityMeasure_vlasovMeasure_of_pos`: `g_t dz` is a probability measure when `g_t > 0`
  and `∫ g_t = 1`;
* `long_tv_of_entropy`: `Ent(F_N(t) | G_t) ≤ C_e p` gives
  `‖F_N^{(k)}(t) - g_t^{⊗k}‖_TV ≤ C √(k p / N)` (superadditivity on blocks, exchangeability,
  Pinsker), as in rev4 `tv_marginal_le` (A.S2.15).

Differs from the paper: the conditioning on the good event (rev3 L746-750) is not needed relative
to `g`, since the entropy bound holds for the law itself (`long_entropy_of_event`); hence no
`δ` term.

Main declarations: `continuous_fin_of_isLongDatum`, `long_tv_of_entropy`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A datum of `eq:data` is continuous (B.2.12): `f_in = W ((f_in/W)^{1/2})²` with
`(f_in/W)^{1/2} ∈ C¹` and `W > 0` continuous. -/
theorem continuous_fin_of_isLongDatum {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (h : IsLongDatum W n fin) : Continuous fin := by
  obtain ⟨h1, -, -⟩ := h.holder (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num)
    (by norm_num)
  have hc : Continuous (fun z => W z * ((fin z / W z) ^ (1 / 2 : ℝ)) ^ 2) :=
    h.W_contDiff.continuous.mul (h1.continuous.pow 2)
  refine hc.congr fun z => ?_
  have hW := h.W_pos z
  have hq : 0 ≤ fin z / W z := div_nonneg (h.nonneg z) hW.le
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
  norm_num
  field_simp

/-- The initial law `f_in^{⊗N} dZ` of a datum of `eq:data` is a probability measure (B.2.12). -/
theorem isProbabilityMeasure_initialLaw_of_isLongDatum {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (h : IsLongDatum W n fin) (N : ℕ) :
    IsProbabilityMeasure (initialLaw fin N) := by
  have h1 : IsProbabilityMeasure (initialMeasure fin) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h.integrable
        (Filter.Eventually.of_forall fun z => h.nonneg z), h.integral_eq_one]
    simp
  unfold initialLaw
  infer_instance

/-- Joint continuity of `(t, Z) ↦ Φ_t Z` for a flow of a cutoff kernel (B.2.12, A.I1.4). -/
theorem continuous_particleFlow_of_isCutoffKernel {ω ε C₀ : ℝ} {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) {N : ℕ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) : Continuous (fun q : ℝ × Config N => Φ q.1 q.2) :=
  continuous_flow (hK.particleField_lipschitz N) ((isParticleFlow_iff_isFlow _ Φ).1 hΦ)

/-- `g_t dz` is a probability measure when `g_t > 0` and `∫ g_t = 1` (B.2.12). -/
theorem isProbabilityMeasure_vlasovMeasure_of_pos {g : ℝ → Phase → ℝ} {t : ℝ}
    (hpos : ∀ z, 0 < g t z) (hint : ∫ z, g t z = 1) :
    IsProbabilityMeasure (vlasovMeasure g t) := by
  have hI : Integrable (g t) := Integrable.of_integral_ne_zero (by rw [hint]; norm_num)
  refine ⟨?_⟩
  unfold vlasovMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun z => (hpos z).le),
    hint]
  simp

/-- **Entropy to marginals relative to `g`** (rev3 L746-754; B.2.12): an entropy bound
`Ent(F_N(t) | g_t^{⊗N}) ≤ C_e p` on `[0, T]` gives
`‖F_N^{(k)}(t) - g_t^{⊗k}‖_TV ≤ C √(k p/N)`, `C = 2 √(max C_e 0)`, by superadditivity of the
relative entropy on `⌊N/k⌋` disjoint blocks (exchangeability of `F_N`) and Pinsker. -/
theorem long_tv_of_entropy :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ Ce : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        InformationTheory.klDiv ((initialLaw fin N).map (Φ t))
            (Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)) ≤
          ENNReal.ofReal (Ce * pLong β κ N)) →
      ∀ k : ℕ, ∀ hk : k ≤ N, 1 ≤ k → ∀ t ∈ Set.Icc (0 : ℝ) T,
        tvDist (marginalLaw Φ fin t k hk)
            (Measure.pi (fun _ : Fin k => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)) ≤
          C * Real.sqrt (k * pLong β κ N / N) := by
  intro ω T β c κ W n fin ϕ Cg hdata C₀ Ce
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hdata.sign hdata.time_pos hdata.datum
    hdata.mollifier hdata.mollifierConstant
  refine ⟨2 * Real.sqrt (max Ce 0), ?_⟩
  intro f φ hsol N hN Kε hK Φ hΦ hent k hk hk1 t ht
  set g := referenceDensity ϕ Cg W fin φ N with hg
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hprob := isProbabilityMeasure_initialLaw_of_isLongDatum hdata.datum N
  have hΦm : Measurable (Φ t) :=
    ((continuous_particleFlow_of_isCutoffKernel hK hΦ).comp
      (Continuous.prodMk_right t)).measurable
  have hRDt := hRD f hsol.solution hsol.initial φ hsol.characteristic N hN
  obtain ⟨-, -, hRDt⟩ := hRDt
  obtain ⟨-, hgpos, hgint, -⟩ := hRDt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hν : IsProbabilityMeasure (vlasovMeasure g t) :=
    isProbabilityMeasure_vlasovMeasure_of_pos hgpos hgint
  have hP : IsProbabilityMeasure ((initialLaw fin N).map (Φ t)) :=
    (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).2 hprob
  have hmeasproj : Measurable (fun (Z : Config N) (i : Fin k) => Z (Fin.castLE hk i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hPk : IsProbabilityMeasure (marginalLaw Φ fin t k hk) :=
    (Measure.isProbabilityMeasure_map_iff hmeasproj.aemeasurable).2 hP
  -- block count
  set m : ℕ := N / k with hm
  have hkpos : 0 < k := hk1
  have hmk : m * k ≤ N := Nat.div_mul_le_self N k
  have hm1 : 1 ≤ m := Nat.div_pos hk hkpos
  have hNlt : N < 2 * m * k := by
    have h1 := Nat.div_add_mod N k
    have h2 := Nat.mod_lt N hkpos
    have h3 : k ≤ m * k := Nat.le_mul_of_pos_left k hm1
    nlinarith
  have hsym : ∀ σ : Equiv.Perm (Fin N),
      ((initialLaw fin N).map (Φ t)).map (fun Z i => Z (σ i)) = (initialLaw fin N).map (Φ t) :=
    fun σ => law_exchangeable hK hΦ fin (continuous_fin_of_isLongDatum hdata.datum).measurable
      hdata.datum.nonneg σ t
  have hsup := klDiv_marginal_mul_le (vlasovMeasure g t) hmk ((initialLaw fin N).map (Φ t))
    hsym hk
  have hle : (m : ENNReal) * InformationTheory.klDiv (marginalLaw Φ fin t k hk)
      (Measure.pi (fun _ : Fin k => vlasovMeasure g t)) ≤ ENNReal.ofReal (Ce * pLong β κ N) :=
    hsup.trans (hent t ht)
  have hfin_ne : InformationTheory.klDiv (marginalLaw Φ fin t k hk)
      (Measure.pi (fun _ : Fin k => vlasovMeasure g t)) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (by exact_mod_cast (by omega : m ≠ 0))] at hle
    exact absurd (top_le_iff.1 hle) ENNReal.ofReal_ne_top
  have hpin := tvDist_le_sqrt_klDiv (marginalLaw Φ fin t k hk)
    (Measure.pi (fun _ : Fin k => vlasovMeasure g t)) hfin_ne
  have hp0 : 0 ≤ pLong β κ N := by
    unfold pLong lScale; positivity
  have hreal : (m : ℝ) * (InformationTheory.klDiv (marginalLaw Φ fin t k hk)
      (Measure.pi (fun _ : Fin k => vlasovMeasure g t))).toReal ≤ max Ce 0 * pLong β κ N := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal'] at this
    refine this.trans (max_le ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
  set a := (InformationTheory.klDiv (marginalLaw Φ fin t k hk)
    (Measure.pi (fun _ : Fin k => vlasovMeasure g t))).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
  have hkr : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hNlt' : (N : ℝ) ≤ 2 * m * k := by exact_mod_cast hNlt.le
  have ha1 : 2 * a ≤ 4 * max Ce 0 * (k * pLong β κ N / N) := by
    have h1 : a * N ≤ 2 * (max Ce 0 * pLong β κ N) * k := by
      calc a * N ≤ a * (2 * m * k) := by gcongr
        _ = 2 * ((m : ℝ) * a) * k := by ring
        _ ≤ 2 * (max Ce 0 * pLong β κ N) * k := by gcongr
    have : 4 * max Ce 0 * (k * pLong β κ N / N) = 4 * max Ce 0 * k * pLong β κ N / N := by ring
    rw [this, le_div_iff₀ hNpos]
    nlinarith
  have hrhs : 2 * Real.sqrt (max Ce 0) * Real.sqrt (k * pLong β κ N / N) =
      Real.sqrt (4 * max Ce 0 * (k * pLong β κ N / N)) := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), h4,
      Real.sqrt_sq (by norm_num)]
  rw [hrhs]
  exact hpin.trans (Real.sqrt_le_sqrt ha1)

end CoulombCutoff
