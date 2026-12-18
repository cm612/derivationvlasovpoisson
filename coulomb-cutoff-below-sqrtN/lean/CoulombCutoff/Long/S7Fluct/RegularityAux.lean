module

public import CoulombCutoff.Long.S7Fluct.ShearAux
public import CoulombCutoff.Long.S1Intro.VacuumAux

/-!
# Auxiliary lemmas for the regularity of the fluctuation fields (rev3 Theorem 4, §7)

Support for `Regularity.lean` (rev3 `theo:fluct`, L304-320; node B.1.5, G4, G5):
* `continuous_Lp_two_of_dominated`: dominated convergence in `L²` of a finite measure — a family
  `G x` of functions, uniformly bounded, a.e.-strongly measurable and continuous in `x` pointwise,
  gives a continuous `L²`-valued map (first countable parameter space);
* `continuous_integral_vlasovMeasure`: `t ↦ ∫ g f_t dz` is continuous for bounded continuous `g`
  (Scheffé's argument: `f_t → f_s` pointwise, `f ≥ 0`, `∫ f_t = 1`, so `f_t → f_s` in `L¹`);
* `phaseExp`, `norm_fluctFourier_le`, `continuous_fluctFourier_freq`, `memLp_fluctFourier_of_prob`:
  `|𝒵̂_N(t)(ξ)| ≤ 2 √N`, continuity in `ξ`, so `𝒵̂_N(t) ∈ L²((1+|ξ|²)^{-r} dξ)` for `r > 3`;
* `continuous_fluctElement_joint`: `(Z₀, t) ↦ 𝒵_N(t)` is jointly continuous into `H^{-r}` (the
  particle flow is jointly continuous, `continuous_flow`);
* `continuous_linFluctElement_config_of_family`: `Z₀ ↦ 𝒴_N(t)` is continuous into `H^{-r}` (the
  bound of `linFluctFourier_bounded_uniform`, uniform in `Z₀`).

Differs from the paper: continuity in time of `t ↦ ∫ e^{-i⟨ξ,z⟩} f_t dz` is obtained from mass
conservation and Scheffé's lemma rather than from Liouville along the characteristics (rev3 does not
spell this out).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- **Dominated convergence in `L²`** (B.1.5 helper): for a finite measure `μ` on `Phase`, a family
`G x` uniformly bounded by `B`, a.e.-strongly measurable and continuous in `x` at every frequency,
represented by `e x ∈ L²(μ)`, the map `x ↦ e x` is continuous. -/
theorem continuous_Lp_two_of_dominated {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {μ : Measure Phase} [IsFiniteMeasure μ] {G : X → Phase → ℂ} {e : X → Lp ℂ 2 μ}
    (he : ∀ x, (e x : Phase → ℂ) =ᵐ[μ] G x) (hmeas : ∀ x, AEStronglyMeasurable (G x) μ)
    {B : ℝ} (hB : ∀ x ξ, ‖G x ξ‖ ≤ B) (hc : ∀ ξ, Continuous (fun x => G x ξ)) :
    Continuous e := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  unfold ContinuousAt
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hform : ∀ x, eLpNorm (⇑(e x) - ⇑(e x₀)) 2 μ =
      (∫⁻ ξ, ‖G x ξ - G x₀ ξ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    intro x
    rw [eLpNorm_congr_ae ((he x).sub (he x₀)),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        ((hmeas x).sub (hmeas x₀))]
    simp only [ENNReal.toReal_ofNat, Pi.sub_apply]
  simp_rw [hform]
  have h0 : (0 : ENNReal) = (∫⁻ _ : Phase, (0 : ENNReal) ∂μ) ^ (1 / (2 : ℝ)) := by
    rw [lintegral_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [h0]
  refine ((ENNReal.continuous_rpow_const).tendsto _).comp ?_
  refine tendsto_lintegral_filter_of_dominated_convergence'
    (fun _ => ENNReal.ofReal (2 * B) ^ (2 : ℝ)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => ((hmeas x).sub (hmeas x₀)).eNorm.pow_const _
  · refine Eventually.of_forall fun x => ae_of_all _ fun ξ => ?_
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖G x ξ - G x₀ ξ‖ ≤ ‖G x ξ‖ + ‖G x₀ ξ‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hB x ξ) (hB x₀ ξ)
      _ = 2 * B := by ring
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (measure_ne_top μ _)
  · refine ae_of_all _ fun ξ => ?_
    have h1 : Tendsto (fun x => G x ξ - G x₀ ξ) (𝓝 x₀) (𝓝 0) := by
      have := ((hc ξ).tendsto x₀).sub_const (G x₀ ξ)
      simpa using this
    have h2 : Tendsto (fun x => ‖G x ξ - G x₀ ξ‖ₑ) (𝓝 x₀) (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : ℂ)).comp h1
    have h3 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp h2
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos] using h3

/-- `∫ g d(f_t dz) = ∫ f_t g dz` for `f_t ≥ 0` measurable (B.1.5 helper). -/
theorem integral_vlasovMeasure_eq {f : ℝ → Phase → ℝ} {t : ℝ} (hm : Measurable (f t))
    (hnn : ∀ z, 0 ≤ f t z) (g : Phase → ℂ) :
    ∫ z, g z ∂vlasovMeasure f t = ∫ z, f t z • g z := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hnn z)]

/-- **Scheffé's argument** (B.1.5 helper): if `f ≥ 0` is jointly continuous, `f_t` integrable with
`∫ f_t = 1` for all `t`, then `f_t → f_s` in `L¹` as `t → s`. -/
theorem tendsto_integral_abs_sub_of_mass {f : ℝ → Phase → ℝ}
    (hc : Continuous (fun p : ℝ × Phase => f p.1 p.2)) (hnn : ∀ t z, 0 ≤ f t z)
    (hint : ∀ t, Integrable (f t)) (hmass : ∀ t, ∫ z, f t z = 1) (s : ℝ) :
    Tendsto (fun t => ∫ z, |f t z - f s z|) (𝓝 s) (𝓝 0) := by
  have hpt : ∀ t z, |f t z - f s z| = (f t z - f s z) + 2 * max (f s z - f t z) 0 := by
    intro t z
    rcases le_total (f s z) (f t z) with h | h
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  have heq : ∀ t, ∫ z, |f t z - f s z| = 2 * ∫ z, max (f s z - f t z) 0 := by
    intro t
    have hi1 : Integrable (fun z => f t z - f s z) := (hint t).sub (hint s)
    have hi2 : Integrable (fun z => max (f s z - f t z) 0) := ((hint s).sub (hint t)).pos_part
    simp_rw [hpt t]
    rw [integral_add hi1 (hi2.const_mul 2), integral_sub (hint t) (hint s), hmass, hmass,
      integral_const_mul]
    ring
  simp_rw [heq]
  have hft : ∀ t, Continuous (f t) := fun t => hc.comp (continuous_const.prodMk continuous_id)
  have hlim : Tendsto (fun t => ∫ z, max (f s z - f t z) 0) (𝓝 s)
      (𝓝 (∫ z, max (f s z - f s z) 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => f s z) ?_ ?_ (hint s) ?_
    · exact Eventually.of_forall fun t =>
        (((hft s).sub (hft t)).max continuous_const).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hnn t z]) (hnn s z)
    · refine ae_of_all _ fun z => ?_
      have : Continuous fun t => max (f s z - f t z) 0 :=
        (continuous_const.sub (hc.comp (continuous_id.prodMk continuous_const))).max
          continuous_const
      exact this.tendsto s
  simp only [sub_self, max_self, integral_zero] at hlim
  simpa using hlim.const_mul 2

/-- **Continuity in time of `∫ g f_t dz`** (B.1.5 helper): `g` continuous with `|g| ≤ 1`, `f ≥ 0`
jointly continuous of constant mass `1` (Scheffé). -/
theorem continuous_integral_vlasovMeasure {f : ℝ → Phase → ℝ}
    (hc : Continuous (fun p : ℝ × Phase => f p.1 p.2)) (hnn : ∀ t z, 0 ≤ f t z)
    (hint : ∀ t, Integrable (f t)) (hmass : ∀ t, ∫ z, f t z = 1) {g : Phase → ℂ}
    (hg : Continuous g) (hgb : ∀ z, ‖g z‖ ≤ 1) :
    Continuous (fun t => ∫ z, g z ∂vlasovMeasure f t) := by
  have hft : ∀ t, Continuous (f t) := fun t => hc.comp (continuous_const.prodMk continuous_id)
  have hI : ∀ t, Integrable (fun z => f t z • g z) := fun t =>
    (hint t).mono' ((hft t).smul hg).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnn t z)]
      exact mul_le_of_le_one_right (hnn t z) (hgb z))
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_)
    (tendsto_integral_abs_sub_of_mass hc hnn hint hmass s)
  rw [integral_vlasovMeasure_eq (hft t).measurable (hnn t),
    integral_vlasovMeasure_eq (hft s).measurable (hnn s), ← integral_sub (hI t) (hI s)]
  refine norm_integral_le_of_norm_le ((hint t).sub (hint s)).abs (ae_of_all _ fun z => ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hgb z)

/-- The character `z ↦ e^{-i⟨ξ, z⟩}` of `fluctFourier` (B.1.5 helper). -/
noncomputable def phaseExp (ξ z : Phase) : ℂ :=
  Complex.exp (-(Complex.I * (inner ℝ ξ.1 z.1 + inner ℝ ξ.2 z.2 : ℝ)))

/-- `fluctFourier` through `phaseExp` (B.1.5 helper). -/
theorem fluctFourier_eq (f : ℝ → Phase → ℝ) {N : ℕ} (t : ℝ) (Z : Config N) (ξ : Phase) :
    fluctFourier f t Z ξ = ((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) *
      ∑ i, (phaseExp ξ (Z i) - ∫ z, phaseExp ξ z ∂vlasovMeasure f t) := rfl

/-- `|e^{-i⟨ξ,z⟩}| = 1` (B.1.5 helper). -/
theorem norm_phaseExp (ξ z : Phase) : ‖phaseExp ξ z‖ = 1 := by
  unfold phaseExp
  rw [Complex.norm_exp]
  simp

/-- `(ξ, z) ↦ e^{-i⟨ξ,z⟩}` is continuous (B.1.5 helper). -/
theorem continuous_phaseExp : Continuous (fun p : Phase × Phase => phaseExp p.1 p.2) := by
  unfold phaseExp
  fun_prop

/-- `|𝒵̂_N(t)(ξ)| ≤ N^{-1/2} · 2N = 2 √N` when `f_t dz` is a probability measure (B.1.5). -/
theorem norm_fluctFourier_le {f : ℝ → Phase → ℝ} {t : ℝ}
    (hμ : IsProbabilityMeasure (vlasovMeasure f t)) {N : ℕ} (Z : Config N) (ξ : Phase) :
    ‖fluctFourier f t Z ξ‖ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N * 2) := by
  rw [fluctFourier_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hI : ‖∫ z, phaseExp ξ z ∂vlasovMeasure f t‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := vlasovMeasure f t) (C := 1)
      (ae_of_all _ fun z => (norm_phaseExp ξ z).le)
    simpa using this
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ =>
    (norm_sub_le _ _).trans (add_le_add (norm_phaseExp ξ (Z i)).le hI)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- `ξ ↦ 𝒵̂_N(t)(ξ)` is continuous (B.1.5; dominated convergence for the mean-field term). -/
theorem continuous_fluctFourier_freq {f : ℝ → Phase → ℝ} {t : ℝ}
    (hμ : IsFiniteMeasure (vlasovMeasure f t)) {N : ℕ} (Z : Config N) :
    Continuous (fluctFourier f t Z) := by
  have hint : Continuous fun ξ => ∫ z, phaseExp ξ z ∂vlasovMeasure f t :=
    continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun ξ => (continuous_phaseExp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun ξ => ae_of_all _ fun z => (norm_phaseExp ξ z).le) (integrable_const 1)
      (ae_of_all _ fun z => continuous_phaseExp.comp (continuous_id.prodMk continuous_const))
  have e : fluctFourier f t Z = fun ξ => (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∑ i, (phaseExp ξ (Z i) - ∫ z, phaseExp ξ z ∂vlasovMeasure f t) :=
    funext fun ξ => fluctFourier_eq f t Z ξ
  rw [e]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (continuous_phaseExp.comp (continuous_id.prodMk continuous_const)).sub hint)

/-- `𝒵̂_N(t) ∈ L²((1+|ξ|²)^{-r} dξ)` for `r > 3` when `f_t dz` is a probability measure
(B.1.5, G4). -/
theorem memLp_fluctFourier_of_prob {r : ℝ} (hr : 3 < r) {f : ℝ → Phase → ℝ} {t : ℝ}
    (hμ : IsProbabilityMeasure (vlasovMeasure f t)) {N : ℕ} (Z : Config N) :
    MemLp (fluctFourier f t Z) 2 (hNegWeight r) :=
  memLp_hNegWeight_of_bounded hr (continuous_fluctFourier_freq inferInstance Z).aestronglyMeasurable
    _ (norm_fluctFourier_le hμ Z)

/-- `f_t dz` is a probability measure for the classical solution of a datum of `eq:data`
(mass conservation, `vp_mass_eq_one_of_isLongDatum`; B.1.5 helper). -/
theorem isProbabilityMeasure_vlasovMeasure_long {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) (t : ℝ) :
    IsProbabilityMeasure (vlasovMeasure f t) :=
  isProbabilityMeasure_vlasovMeasure_of_nonneg (hf.nonneg t) (hf.integrable t)
    (vp_mass_eq_one_of_isLongDatum (by simpa using hω) hfin hf hf0 t)

/-- `fluctElement` is a.e. its Fourier transform when the latter is in `L²` (B.1.5 helper). -/
theorem fluctElement_ae_eq {r : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} {N : ℕ} {Z : Config N}
    (h : MemLp (fluctFourier f t Z) 2 (hNegWeight r)) :
    (fluctElement r f t Z : Phase → ℂ) =ᵐ[hNegWeight r] fluctFourier f t Z := by
  unfold fluctElement
  rw [dite_eq_left h]
  exact MemLp.coeFn_toLp _

/-- The particle flow of a cutoff kernel is jointly continuous (`continuous_flow`; B.1.5 helper). -/
theorem IsParticleFlow.continuous_uncurry {ω ε C₀ : ℝ} {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) {N : ℕ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) : Continuous (Function.uncurry Φ) :=
  continuous_flow (hK.particleField_lipschitz N) ((isParticleFlow_iff_isFlow _ _).1 hΦ)

/-- **Joint continuity of `(Z₀, t) ↦ 𝒵_N(t)` into `H^{-r}`** (rev3 L319-320; B.1.5, G4, G5):
dominated convergence on the Fourier side with the bound `2 √N`; for fixed `ξ` the particle part is
continuous (joint continuity of the flow) and the mean-field part `t ↦ ∫ e^{-i⟨ξ,z⟩} f_t dz` is
continuous (Scheffé, mass conservation). -/
theorem continuous_fluctElement_joint {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {r : ℝ} (hr : 3 < r)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {N : ℕ}
    {ε C₀ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) :
    Continuous (fun p : Config N × ℝ => fluctElement r f p.2 (Φ p.2 p.1)) := by
  have hprob := isProbabilityMeasure_vlasovMeasure_long hω hfin hf hf0
  have hmass : ∀ t, ∫ z, f t z = 1 :=
    vp_mass_eq_one_of_isLongDatum (by simpa using hω) hfin hf hf0
  have hΦc := hΦ.continuous_uncurry hK
  have := isFiniteMeasure_hNegWeight hr
  refine continuous_Lp_two_of_dominated
    (G := fun p : Config N × ℝ => fluctFourier f p.2 (Φ p.2 p.1))
    (fun p => fluctElement_ae_eq (memLp_fluctFourier_of_prob hr (hprob p.2) _))
    (fun p => (continuous_fluctFourier_freq inferInstance _).aestronglyMeasurable)
    (fun p ξ => norm_fluctFourier_le (hprob p.2) _ ξ) (fun ξ => ?_)
  have hmean : Continuous fun t => ∫ z, phaseExp ξ z ∂vlasovMeasure f t :=
    continuous_integral_vlasovMeasure hf.contDiff.continuous hf.nonneg hf.integrable hmass
      (continuous_phaseExp.comp (continuous_const.prodMk continuous_id))
      (fun z => (norm_phaseExp ξ z).le)
  have hpath : Continuous fun p : Config N × ℝ => Φ p.2 p.1 :=
    hΦc.comp (continuous_snd.prodMk continuous_fst)
  have e : (fun p : Config N × ℝ => fluctFourier f p.2 (Φ p.2 p.1) ξ) =
      fun p => (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∑ i, (phaseExp ξ (Φ p.2 p.1 i) - ∫ z, phaseExp ξ z ∂vlasovMeasure f p.2) :=
    funext fun p => fluctFourier_eq f p.2 (Φ p.2 p.1) ξ
  rw [e]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (continuous_phaseExp.comp (continuous_const.prodMk ((continuous_apply i).comp hpath))).sub
      (hmean.comp continuous_snd))

/-- **Continuity of `Z₀ ↦ 𝒴_N(t)` into `H^{-r}`** (B.7.7; the statement of
`continuous_linFluctElement_config` in `Shear.lean`): dominated convergence on the Fourier side,
with the bound of `linFluctFourier_bounded_uniform` (uniform in `Z₀`, `ξ`) and pointwise continuity
`continuous_linFluctFourier_config`. -/
theorem continuous_linFluctElement_config_of_family {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (N : ℕ) :
    Continuous (fun Z₀ : Config N => linFluctElement r f b t Z₀) := by
  obtain ⟨B, hB⟩ := linFluctFourier_bounded_uniform hω hT hfin hf hf0 hb N
  have := isFiniteMeasure_hNegWeight hr
  refine continuous_Lp_two_of_dominated (G := fun Z₀ : Config N => linFluctFourier f b t Z₀)
    (fun Z₀ => ?_)
    (fun Z₀ => (continuous_linFluctFourier_freq hω hT hfin hf hf0 hb ht Z₀).aestronglyMeasurable)
    (hB t ht) (continuous_linFluctFourier_config hb ht N)
  have hm := memLp_linFluctFourier hr hω hT hfin hf hf0 hb ht Z₀
  unfold linFluctElement
  rw [dite_eq_left hm]
  exact MemLp.coeFn_toLp _

end CoulombCutoff
