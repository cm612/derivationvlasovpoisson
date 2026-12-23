module

public import CoulombCutoff.Long.Statement
public import CoulombCutoff.Short.S5Consequences.Adjoint
public import CoulombCutoff.Long.S7Fluct.Repeat
public import CoulombCutoff.Long.S7Fluct.OneParticle
public import CoulombCutoff.Long.S7Fluct.Adjoint
public import CoulombCutoff.Long.S7Fluct.PairingsAux
public import CoulombCutoff.Long.S1Intro.VacuumAux
public import CoulombCutoff.Long.S1Intro.Vacuum
public import CoulombCutoff.Long.S2Law.Deduction
public import CoulombCutoff.Long.S2Law.ReferenceDensity
public import CoulombCutoff.Infra.VP.Characteristics
public import CoulombCutoff.Infra.Probability.Entropy

/-!
# The bias estimate (rev3 `eq:bias`)

Realises `eq:bias` of rev3 (L330-337; node B.1.10, R3.1.6): for a single test function `φ ∈ C_b²`,
centring of the linearised fluctuations gives a better rate than `eq:tv`,
`sup_{t ≤ T} |∫ φ (F_N^{(1)}(t) - f_t) dz| ≲_ν N^{-1+α_β+ν} ‖φ‖_{C_b²}`.
Proved in §7 (L2250-2253): "by symmetry, centring of `𝒴_N` and the deterministic bound `O(√N)`
on the exception, we deduce `eq:bias` by taking expectations and dividing by `√N`" (from
`Zn_sub_Yn_bound`).

Lean form: `F_N^{(1)}(t)` is `marginalLaw Φ fin t 1 _` on `Config 1 = Fin 1 → Phase`, and
`∫ φ F_N^{(1)}` is `∫ Z, φ (Z 0) d(marginalLaw …)`; `∫ φ f_t dz` is the Bochner integral of
`φ f_t`.
`‖φ‖_{C_b²} ≤ Λ` is `IsC2Bounded Λ φ`, and `C` does not depend on `Λ`.

Reading: hypotheses of Theorem 1 as in `LongMainStatement` (extended range, D17); `C` depends on
`ω, T, β, c, C₀, ν` and the datum, chosen before `f`, `N`, `K_ε`, `Φ`, `φ`; `N ≥ 2` (D6). The
inequality is `≲_ν` for a fixed `ν > 0`.

Proof architecture: `bias_bound_of_zn` derives the bound from the statement `ZnSubYnBound` of
`Zn_sub_Yn_bound` (`Long/S7Fluct/Repeat.lean`, depending on the open leaf `fluct_correction`),
through `bias_unit` (the case `‖ζ‖_{C_b²} ≤ 1`) and scaling. `bias_bound` is `bias_bound_of_zn`
applied to `Zn_sub_Yn_bound`.

Main declarations: `bias_bound`, `bias_bound_of_zn`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The statement of `Zn_sub_Yn_bound` (rev3 L2245-2248; B.7.3), used as a hypothesis: the bound
`|⟨𝒵_N(t) - 𝒴_N(t), ζ⟩| ≲_D p/√N` outside a set of probability `O_D(N^{-D})`. -/
def ZnSubYnBound : Prop :=
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D : ℝ, 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ζ : Phase → ℝ, IsC2Bounded 1 ζ →
      initialLaw fin N {Z₀ |
        C * (pLong β κ N / Real.sqrt N) <
          |fluctPairing f ζ t (Φ t Z₀) - linFluctPairing f b t ζ Z₀|} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- A bounded measurable real function is integrable on a finite measure (B.1.10 helper). -/
theorem integrable_of_bdd_real {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable M
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)

/-- The integral of a measurable function bounded by `M` (on a probability space) is bounded by
`M` (B.1.10 helper). -/
theorem abs_integral_le_of_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    |∫ x, g x ∂μ| ≤ M := by
  have hn : Integrable (fun x => ‖g x‖) μ :=
    integrable_of_bdd_real μ hg.norm (M := M) (fun x => by
      simp only [Real.norm_eq_abs, abs_abs]; exact hM x)
  have h2 : ∫ x, ‖g x‖ ∂μ ≤ M := by
    have := integral_mono hn (integrable_const M) (fun x => by
      simp only [Real.norm_eq_abs]; exact hM x)
    simpa using this
  have h := norm_integral_le_integral_norm (μ := μ) g
  rw [Real.norm_eq_abs] at h
  exact h.trans h2

/-- The tail estimate for the integral of a function that is bounded by `M` everywhere and by `a`
off a set `B` of probability at most `q` (B.1.10 helper; the exceptional set is handled through
`toMeasurable`, so no measurability of `B` is needed). -/
theorem abs_integral_le_of_off_set {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {F : α → ℝ} (hF : Measurable F) {M a q : ℝ} (hM : 0 ≤ M)
    (ha : 0 ≤ a) (hbd : ∀ x, |F x| ≤ M) {B : Set α} (hoff : ∀ x, x ∉ B → |F x| ≤ a)
    (hB : μ.real B ≤ q) : |∫ x, F x ∂μ| ≤ a + M * q := by
  have hSm : MeasurableSet (toMeasurable μ B) := measurableSet_toMeasurable μ B
  have hreal : μ.real (toMeasurable μ B) = μ.real B := by
    rw [measureReal_def, measureReal_def, measure_toMeasurable]
  have hpt : ∀ x, |F x| ≤ a + M * (toMeasurable μ B).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ toMeasurable μ B
    · rw [Set.indicator_of_mem hx, mul_one]
      linarith [hbd x]
    · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
      exact hoff x fun h => hx (subset_toMeasurable μ B h)
  have hind : Integrable ((toMeasurable μ B).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hSm
  have hI1 : ∫ x, (toMeasurable μ B).indicator (fun _ => (1 : ℝ)) x ∂μ =
      μ.real (toMeasurable μ B) := by
    simp
  have hI : Integrable (fun x => a + M * (toMeasurable μ B).indicator (fun _ => (1 : ℝ)) x) μ :=
    (integrable_const a).add (hind.const_mul M)
  have habs : Integrable (fun x => |F x|) μ :=
    integrable_of_bdd_real μ (continuous_abs.measurable.comp hF) (M := M)
      (fun x => by rw [abs_abs]; exact hbd x)
  calc |∫ x, F x ∂μ| ≤ ∫ x, |F x| ∂μ := by
        have := norm_integral_le_integral_norm (μ := μ) F
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∫ x, (a + M * (toMeasurable μ B).indicator (fun _ => (1 : ℝ)) x) ∂μ :=
        integral_mono habs hI hpt
    _ = a + M * μ.real (toMeasurable μ B) := by
        rw [integral_add (integrable_const a) (hind.const_mul M), integral_const,
          integral_const_mul, hI1]
        simp
    _ ≤ a + M * q := by
        rw [hreal]
        linarith [mul_le_mul_of_nonneg_left hB hM]

/-- The integral against `f_t dz` (B.1.8 helper): `∫ g d(f_t dz) = ∫ g f_t dz` for `f_t ≥ 0`. -/
theorem integral_vlasov_real_eq {f : ℝ → Phase → ℝ} (t : ℝ) (hfm : Measurable (f t))
    (hnn : ∀ z, 0 ≤ f t z) (g : Phase → ℝ) :
    ∫ z, g z ∂(vlasovMeasure f t) = ∫ z, g z * f t z := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun z => ENNReal.ofReal (f t z))
    (ENNReal.measurable_ofReal.comp hfm).aemeasurable
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  simp only [ENNReal.toReal_ofReal (hnn z), smul_eq_mul]
  ring

/-- The one-coordinate sign-free identity `(N)^{-1/2} = (√N)⁻¹` (B.7.3 helper). -/
theorem rpow_neg_half_val {N : ℕ} : (N : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt N)⁻¹ := by
  rw [Real.rpow_neg (Nat.cast_nonneg N), Real.sqrt_eq_rpow]

/-- A sum of `N` terms bounded by `M`, scaled by `N^{-1/2}`, is bounded by `√N M` (B.7.3 helper). -/
theorem abs_fluct_sum_bd {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ} {M : ℝ} (ha : ∀ i, |a i| ≤ M) :
    |(N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i, a i| ≤ Real.sqrt N * M := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hsum : |∑ i, a i| ≤ N * M := by
    calc |∑ i, a i| ≤ ∑ i, |a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, M := Finset.sum_le_sum fun i _ => ha i
      _ = N * M := by simp
  have hk : (Real.sqrt N)⁻¹ * N = Real.sqrt N := by
    rw [inv_mul_eq_iff_eq_mul₀ hs.ne']
    exact (Real.mul_self_sqrt hN0.le).symm
  rw [rpow_neg_half_val, abs_mul, abs_of_pos (inv_pos.2 hs)]
  calc (Real.sqrt N)⁻¹ * |∑ i, a i| ≤ (Real.sqrt N)⁻¹ * (N * M) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hs.le)
    _ = Real.sqrt N * M := by rw [← mul_assoc, hk]

/-- The fluctuation pairing as an explicit sum (B.7.3 helper; unfolds the definition). -/
theorem fluctPairing_sum_eq {N : ℕ} (f : ℝ → Phase → ℝ) (ζ : Phase → ℝ) (s : ℝ) (Z : Config N) :
    fluctPairing f ζ s Z = (N : ℝ) ^ (-(1 / 2 : ℝ)) *
      ∑ i, (ζ (Z i) - ∫ z, ζ z ∂(vlasovMeasure f s)) := rfl

/-- The linearised pairing as an explicit sum at time `0` (B.1.13 helper; unfolds the
definition). -/
theorem linFluct_sum_eq {N : ℕ} (f : ℝ → Phase → ℝ) (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ)
    (t : ℝ) (ζ : Phase → ℝ) (Z : Config N) :
    linFluctPairing f b t ζ Z = (N : ℝ) ^ (-(1 / 2 : ℝ)) *
      ∑ i, (b t ζ 0 (Z i) - ∫ z, b t ζ 0 z ∂(vlasovMeasure f 0)) := rfl

/-- The product-law exchangeability (B.1.8 helper): the copy of `law_exchangeable` without the
measurability hypotheses on `fin`, which its proof does not use. -/
theorem initialLaw_map_perm {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    {N : ℕ} {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) (fin : Phase → ℝ)
    (σ : Equiv.Perm (Fin N)) (t : ℝ) :
    ((initialLaw fin N).map (Φ t)).map (fun Z i => Z (σ i)) = (initialLaw fin N).map (Φ t) := by
  have hσm : Measurable (fun (Z : Config N) i => Z (σ i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (σ i))
  have hΦm : Measurable (Φ t) :=
    ((continuous_flow (hK.particleField_lipschitz N) ((isParticleFlow_iff_isFlow _ Φ).1 hΦ)).comp
      (Continuous.prodMk_right t)).measurable
  have hsf : SigmaFinite (initialMeasure fin) := by
    unfold initialMeasure; infer_instance
  rw [Measure.map_map hσm hΦm]
  have : ((fun (Z : Config N) i => Z (σ i)) ∘ Φ t) = Φ t ∘ (fun (Z : Config N) i => Z (σ i)) := by
    funext Z
    exact (isParticleFlow_comp_perm hK hΦ σ t Z).symm
  rw [this, ← Measure.map_map hΦm hσm]
  congr 1
  exact pi_map_perm (initialMeasure fin) σ

/-- `pLong` is nonnegative (B.1.12 helper). -/
theorem pLong_nonneg (β κ : ℝ) (N : ℕ) : 0 ≤ pLong β κ N := by
  unfold pLong lScale
  exact Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) _

/-- The bias estimate for a test function with `‖ζ‖_{C_b²} ≤ 1` (B.1.10 core): the centred
pairing gives the rate `N^{-1+α+ν}` up to a constant `K` that is chosen before the solution, the
datum-dependent family, `N`, `K_ε`, `Φ`, `t`, `ζ` (conditional on `ZnSubYnBound`). -/
theorem bias_unit (hZ : ZnSubYnBound) (C₀ : ℝ) {ω T β c ν : ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hc : 0 < c) (hν : 0 < ν)
    (hfin : IsLongDatum W n fin) :
    ∃ K : ℝ, ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, ∀ hN : 2 ≤ N, ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ζ : Phase → ℝ, IsC2Bounded 1 ζ →
        |(∫ Z, ζ (Z 0) ∂(marginalLaw Φ fin t 1 (by omega))) - ∫ z, ζ z * f t z| ≤
          K * (N : ℝ) ^ (-1 + alphaBeta β + ν) := by
  have hωd : ω = 1 ∨ ω = -1 := by simpa using hω
  set κ : ℝ := min (1 / 200000) (ν / 2) with hκ
  have hκpos : 0 < κ := lt_min (by norm_num) (by linarith)
  have hκlt : κ < 1 / 100000 := (min_le_left _ _).trans_lt (by norm_num)
  have hκν : κ < ν := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨ϕ, hϕ⟩ := exists_isMollifier
  obtain ⟨Cg, hCg⟩ := exists_mollifierConstant hfin hϕ
  have hdata : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hω, hT, hβ, hc, ⟨hκpos, hκlt⟩, hfin, hϕ, hCg⟩
  obtain ⟨CZ, hCZ⟩ := hZ ω T β c κ W n fin ϕ Cg hdata C₀ 2 (by norm_num)
  obtain ⟨CA, hCApos, hCA⟩ := adjointFamily_abs_le_uniform hω hT hfin
  refine ⟨max CZ 0 * (3 + 2 * CA), ?_⟩
  intro f hf hf0 hdisp N hN Kε hK Φ hΦ t ht ζ hζ
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  obtain ⟨φc, hφc⟩ := exists_vlasovCharacteristic hωd hf
  have hsol : LongSolution ω T β c fin f φc := ⟨hf, hf0, hdisp, hφc⟩
  obtain ⟨b, hb⟩ := exists_adjointFamily ω hω T hT W n fin hfin f hf hf0
  have htail := hCZ f φc hsol b hb N hN Kε hK Φ hΦ t ht ζ hζ
  -- continuity, measurability and pointwise bounds
  have hζc : Continuous ζ := hζ.1.continuous
  have hζm : Measurable ζ := hζc.measurable
  have hζ1 : ∀ z, |ζ z| ≤ 1 := fun z => by
    have h0 := hζ.2 0 (by norm_num) z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    exact h0
  have hΦc : Continuous (Φ t) :=
    (continuous_flow (hK.particleField_lipschitz N) ((isParticleFlow_iff_isFlow _ Φ).1 hΦ)).comp
      (Continuous.prodMk_right t)
  have hΦm : Measurable (Φ t) := hΦc.measurable
  obtain ⟨Λb, hΛb⟩ := (hb t ht ζ ⟨1, hζ⟩).2
  have hg0c : Continuous (b t ζ 0) :=
    (hΛb.contDiff 0 ⟨by norm_num, by linarith⟩).continuous
  have hg0m : Measurable (b t ζ 0) := hg0c.measurable
  have hg0bd : ∀ z, |b t ζ 0 z| ≤ CA := fun z => by
    have h := hCA f hf hf0 b hb t ht ζ ⟨1, hζ⟩ 1 hζ1 z
    simpa using h
  -- probability measures
  have hmass_t : ∫ z, f t z = 1 := vp_mass_eq_one_of_isLongDatum hωd hfin hf hf0 t
  have hfm_t : Measurable (f t) :=
    (hf.contDiff.continuous.comp (Continuous.prodMk continuous_const continuous_id)).measurable
  have hprob_t : IsProbabilityMeasure (vlasovMeasure f t) :=
    isProbabilityMeasure_vlasovMeasure_of_nonneg (hf.nonneg t) (hf.integrable t) hmass_t
  have hv0 : vlasovMeasure f 0 = initialMeasure fin := by
    unfold vlasovMeasure initialMeasure; rw [hf0]
  have hIprob : IsProbabilityMeasure (initialMeasure fin) := by
    have h := isProbabilityMeasure_vlasovMeasure_of_nonneg (g := fun _ => fin) (t := 0)
      (fun z => hfin.nonneg z) hfin.integrable hfin.integral_eq_one
    exact h
  have hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := by rw [hv0]; exact hIprob
  have hprobL : IsProbabilityMeasure (initialLaw fin N) :=
    initialLaw_isProb_of_isLongDatum hfin N
  -- the constants `c_t` and `c_0`
  set ct : ℝ := ∫ z, ζ z ∂(vlasovMeasure f t) with hct
  have hctb : |ct| ≤ 1 := abs_integral_le_of_bdd _ hζm hζ1
  set c0 : ℝ := ∫ z, b t ζ 0 z ∂(vlasovMeasure f 0) with hc0
  have hc0b : |c0| ≤ CA := abs_integral_le_of_bdd _ hg0m hg0bd
  have hc0' : ∫ y, b t ζ 0 y ∂(initialMeasure fin) = c0 := by rw [hc0, hv0]
  -- the three random variables
  have hXe : (fun Z0 : Config N => fluctPairing f ζ t (Φ t Z0)) =
      fun Z0 => (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i, (ζ (Φ t Z0 i) - ct) := rfl
  have hYe : (fun Z0 : Config N => linFluctPairing f b t ζ Z0) =
      fun Z0 => (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i, (b t ζ 0 (Z0 i) - c0) := rfl
  have hXm : Measurable (fun Z0 : Config N => fluctPairing f ζ t (Φ t Z0)) := by
    rw [hXe]
    fun_prop
  have hYm : Measurable (fun Z0 : Config N => linFluctPairing f b t ζ Z0) := by
    rw [hYe]
    fun_prop
  have hXb : ∀ Z0 : Config N, |fluctPairing f ζ t (Φ t Z0)| ≤ Real.sqrt N * 2 := fun Z0 => by
    rw [fluctPairing_sum_eq, ← hct]
    refine abs_fluct_sum_bd hNpos (M := 2) fun i => ?_
    have h1 := hζ1 (Φ t Z0 i)
    have h2 := abs_sub (ζ (Φ t Z0 i)) ct
    linarith
  have hYb : ∀ Z0 : Config N, |linFluctPairing f b t ζ Z0| ≤ Real.sqrt N * (2 * CA) :=
    fun Z0 => by
    rw [linFluct_sum_eq, ← hc0]
    refine abs_fluct_sum_bd hNpos (M := 2 * CA) fun i => ?_
    have h1 := hg0bd (Z0 i)
    have h2 := abs_sub (b t ζ 0 (Z0 i)) c0
    linarith
  have hXYb : ∀ Z0 : Config N,
      |fluctPairing f ζ t (Φ t Z0) - linFluctPairing f b t ζ Z0| ≤
        Real.sqrt N * (2 + 2 * CA) := fun Z0 => by
    have h := abs_sub (fluctPairing f ζ t (Φ t Z0)) (linFluctPairing f b t ζ Z0)
    have h1 := hXb Z0
    have h2 := hYb Z0
    have : Real.sqrt N * (2 + 2 * CA) = Real.sqrt N * 2 + Real.sqrt N * (2 * CA) := by ring
    linarith
  have hk : (Real.sqrt N)⁻¹ * N = Real.sqrt N := by
    rw [inv_mul_eq_iff_eq_mul₀ hs.ne']
    exact hsq.symm
  -- integrability of the building blocks
  have hintZ : ∀ i : Fin N, Integrable (fun Z0 : Config N => ζ (Φ t Z0 i)) (initialLaw fin N) :=
    fun i => integrable_of_bdd_real _ (hζm.comp ((measurable_pi_apply i).comp hΦm)) (M := 1)
      (fun Z0 => hζ1 _)
  have hintX : ∀ i : Fin N, Integrable (fun Z0 : Config N => ζ (Φ t Z0 i) - ct)
      (initialLaw fin N) := fun i => (hintZ i).sub (integrable_const ct)
  have hgi : ∀ i : Fin N, Integrable (fun Z0 : Config N => b t ζ 0 (Z0 i)) (initialLaw fin N) :=
    fun i => integrable_of_bdd_real _ (hg0m.comp (measurable_pi_apply i)) (M := CA)
      (fun Z0 => hg0bd (Z0 i))
  have hintY : ∀ i : Fin N, Integrable (fun Z0 : Config N => b t ζ 0 (Z0 i) - c0)
      (initialLaw fin N) := fun i => (hgi i).sub (integrable_const c0)
  have hXint : Integrable (fun Z0 : Config N => fluctPairing f ζ t (Φ t Z0)) (initialLaw fin N) :=
    integrable_of_bdd_real _ hXm hXb
  have hYint : Integrable (fun Z0 : Config N => linFluctPairing f b t ζ Z0) (initialLaw fin N) :=
    integrable_of_bdd_real _ hYm hYb
  -- exchangeability of the one-particle marginal of `Φ_t Z₀`
  have hexch : ∀ i : Fin N, ∫ Z, ζ (Z i) ∂((initialLaw fin N).map (Φ t)) =
      ∫ Z, ζ (Z ⟨0, hNpos⟩) ∂((initialLaw fin N).map (Φ t)) := by
    intro i
    have hQ := initialLaw_map_perm hK hΦ fin (Equiv.swap (⟨0, hNpos⟩ : Fin N) i) t
    have hQm : Measurable (fun (Z : Config N) (k : Fin N) =>
        Z (Equiv.swap (⟨0, hNpos⟩ : Fin N) i k)) :=
      Measurable.of_eval fun k => measurable_pi_apply _
    calc ∫ Z, ζ (Z i) ∂((initialLaw fin N).map (Φ t))
        = ∫ Z, ζ (Z i) ∂(((initialLaw fin N).map (Φ t)).map
            (fun (Z : Config N) (k : Fin N) => Z (Equiv.swap (⟨0, hNpos⟩ : Fin N) i k))) := by
          rw [hQ]
      _ = ∫ Z, ζ ((fun (Z : Config N) (k : Fin N) => Z (Equiv.swap (⟨0, hNpos⟩ : Fin N) i k)) Z i)
            ∂((initialLaw fin N).map (Φ t)) :=
          integral_map hQm.aemeasurable
            (hζm.comp (measurable_pi_apply i)).aestronglyMeasurable
      _ = ∫ Z, ζ (Z ⟨0, hNpos⟩) ∂((initialLaw fin N).map (Φ t)) := by
          simp [Equiv.swap_apply_right]
  -- the marginal at `0` is the common one-particle mean
  have hmarg : ∫ Z, ζ (Z 0) ∂(marginalLaw Φ fin t 1 hN1) =
      ∫ Z, ζ (Z ⟨0, hNpos⟩) ∂((initialLaw fin N).map (Φ t)) := by
    have hz0 : Measurable (fun Z : Config 1 => ζ (Z 0)) := by fun_prop
    unfold marginalLaw
    rw [integral_map
      (Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE hN1 i)).aemeasurable
      hz0.aestronglyMeasurable]
    rfl
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∫ Z, ζ (Z ⟨0, hNpos⟩) ∂((initialLaw fin N).map (Φ t)) :=
    ⟨_, rfl⟩
  rw [← hm] at hexch
  rw [hmarg, ← hm]
  have hcoord : ∀ i : Fin N, ∫ Z0, ζ (Φ t Z0 i) ∂(initialLaw fin N) =
      ∫ Z, ζ (Z i) ∂((initialLaw fin N).map (Φ t)) := fun i =>
    (integral_map hΦm.aemeasurable (hζm.comp (measurable_pi_apply i)).aestronglyMeasurable).symm
  -- the mean of the linear term vanishes (centring)
  have hmarg_i : ∀ i : Fin N, ∫ Z0, b t ζ 0 (Z0 i) ∂(initialLaw fin N) = c0 := by
    intro i
    have h1 : (initialLaw fin N).map (Function.eval i) = initialMeasure fin := by
      unfold initialLaw
      rw [Measure.pi_map_eval]
      simp
    calc ∫ Z0, b t ζ 0 (Z0 i) ∂(initialLaw fin N)
        = ∫ y, b t ζ 0 y ∂((initialLaw fin N).map (Function.eval i)) :=
          (integral_map (measurable_pi_apply i).aemeasurable
            hg0m.aestronglyMeasurable).symm
      _ = c0 := by rw [h1, hc0']
  have hEY : ∫ Z0, linFluctPairing f b t ζ Z0 ∂(initialLaw fin N) = 0 := by
    rw [hYe, integral_const_mul, integral_finsetSum _ (fun i _ => hintY i)]
    have hterm : ∀ i : Fin N, ∫ Z0, (b t ζ 0 (Z0 i) - c0) ∂(initialLaw fin N) = 0 := by
      intro i
      rw [integral_sub (hgi i) (integrable_const c0), hmarg_i i, integral_const]
      simp
    simp [hterm]
  -- the mean of the quadratic-root pairing is `√N (m - c_t)`
  have hXmean : ∫ Z0, fluctPairing f ζ t (Φ t Z0) ∂(initialLaw fin N) =
      Real.sqrt N * (m - ct) := by
    rw [hXe, integral_const_mul, integral_finsetSum _ (fun i _ => hintX i)]
    have hsum : ∀ i : Fin N, ∫ Z0, (ζ (Φ t Z0 i) - ct) ∂(initialLaw fin N) = m - ct := by
      intro i
      rw [integral_sub (hintZ i) (integrable_const ct), hcoord i, hexch i, integral_const]
      simp
    simp only [hsum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rpow_neg_half_val,
      ← mul_assoc, hk]
  -- the tail bound
  have hp0 := pLong_nonneg β κ N
  have hpN : pLong β κ N ≤ (N : ℝ) ^ (alphaBeta β + ν) := pLong_le_rpow hκpos.le hκν hN1
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = (N : ℝ) ^ (-1 + alphaBeta β + ν) := ⟨_, rfl⟩
  have hE_eq : (N : ℝ) ^ (-1 + alphaBeta β + ν) = (N : ℝ) ^ (alphaBeta β + ν) / N := by
    rw [show -1 + alphaBeta β + ν = (alphaBeta β + ν) - 1 by ring,
      Real.rpow_sub_one hN0.ne']
  have hα : 1 / 11 ≤ alphaBeta β := by
    unfold alphaBeta
    exact le_max_of_le_left (by linarith [hβ.1])
  have hsE2 : (N : ℝ) ^ (-(2 : ℝ)) ≤ E := by
    rw [hEdef]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
  have hNE : (N : ℝ) * E = (N : ℝ) ^ (alphaBeta β + ν) := by
    rw [hEdef, hE_eq]
    field_simp
  have hpE : pLong β κ N / Real.sqrt N ≤ Real.sqrt N * E := by
    rw [div_le_iff₀ hs]
    have e : Real.sqrt N * E * Real.sqrt N = N * E := by
      rw [mul_assoc, mul_comm E, ← mul_assoc, hsq]
    rw [e, hNE]
    exact hpN
  obtain ⟨CZ', hCZ'⟩ : ∃ C' : ℝ, C' = max CZ 0 := ⟨_, rfl⟩
  have hCZ'0 : 0 ≤ CZ' := by rw [hCZ']; exact le_max_right _ _
  have hCZ'1 : CZ ≤ CZ' := by rw [hCZ']; exact le_max_left _ _
  have hB := htail
  obtain ⟨B, hBdef⟩ : ∃ B : Set (Config N), B = {Z₀ : Config N |
      CZ * (pLong β κ N / Real.sqrt N) <
        |fluctPairing f ζ t (Φ t Z₀) - linFluctPairing f b t ζ Z₀|} := ⟨_, rfl⟩
  rw [← hBdef] at hB
  have hoff : ∀ Z0, Z0 ∉ B →
      |fluctPairing f ζ t (Φ t Z0) - linFluctPairing f b t ζ Z0| ≤
        CZ' * (pLong β κ N / Real.sqrt N) := by
    intro Z0 hZ0
    have h1 : |fluctPairing f ζ t (Φ t Z0) - linFluctPairing f b t ζ Z0| ≤
        CZ * (pLong β κ N / Real.sqrt N) := by
      have h := hZ0
      simp only [hBdef, Set.mem_ofPred_eq, not_lt] at h
      exact h
    have hnn : 0 ≤ pLong β κ N / Real.sqrt N := div_nonneg hp0 hs.le
    have := mul_le_mul_of_nonneg_right hCZ'1 hnn
    linarith
  have hq0 : 0 ≤ CZ' * (N : ℝ) ^ (-(2 : ℝ)) :=
    mul_nonneg hCZ'0 (Real.rpow_nonneg hN0.le _)
  have hμB : (initialLaw fin N).real B ≤ CZ' * (N : ℝ) ^ (-(2 : ℝ)) := by
    have h1 : initialLaw fin N B ≤ ENNReal.ofReal (CZ' * (N : ℝ) ^ (-(2 : ℝ))) :=
      hB.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCZ'1 (Real.rpow_nonneg hN0.le _)))
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hq0 h1
  have hFm : Measurable (fun Z0 : Config N =>
      fluctPairing f ζ t (Φ t Z0) - linFluctPairing f b t ζ Z0) := hXm.sub hYm
  have hbig := abs_integral_le_of_off_set (initialLaw fin N) hFm
    (M := Real.sqrt N * (2 + 2 * CA)) (a := CZ' * (pLong β κ N / Real.sqrt N))
    (mul_nonneg hs.le (by linarith)) (mul_nonneg hCZ'0 (div_nonneg hp0 hs.le)) hXYb
    (B := B) hoff hμB
  have hdiff : ∫ Z0, (fluctPairing f ζ t (Φ t Z0) - linFluctPairing f b t ζ Z0)
      ∂(initialLaw fin N) = Real.sqrt N * (m - ct) := by
    rw [integral_sub hXint hYint, hXmean, hEY, sub_zero]
  rw [hdiff, abs_mul, abs_of_pos hs] at hbig
  -- algebra: divide by `√N`
  have hpos : 0 ≤ Real.sqrt N * (2 + 2 * CA) := mul_nonneg hs.le (by linarith)
  have e1 : CZ' * (pLong β κ N / Real.sqrt N) ≤ CZ' * (Real.sqrt N * E) :=
    mul_le_mul_of_nonneg_left hpE hCZ'0
  have e2 : Real.sqrt N * (2 + 2 * CA) * (CZ' * (N : ℝ) ^ (-(2 : ℝ))) ≤
      Real.sqrt N * (2 + 2 * CA) * (CZ' * E) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsE2 hCZ'0) hpos
  have hid : Real.sqrt N * (CZ' * (3 + 2 * CA) * E) =
      CZ' * (Real.sqrt N * E) + Real.sqrt N * (2 + 2 * CA) * (CZ' * E) := by ring
  have hsum : Real.sqrt N * |m - ct| ≤ Real.sqrt N * (CZ' * (3 + 2 * CA) * E) := by
    rw [hid]
    linarith
  have hfin' : |m - ct| ≤ CZ' * (3 + 2 * CA) * E := le_of_mul_le_mul_left hsum hs
  have hctf : ∫ z, ζ z * f t z = ct := (integral_vlasov_real_eq t hfm_t (hf.nonneg t) ζ).symm
  rw [hctf, ← hEdef, ← hCZ']
  exact hfin'

/-- **`eq:bias`** (rev3 L334-337, R3.1.6; B.1.10), conditional on the statement `ZnSubYnBound` of
`Zn_sub_Yn_bound` (the open leaf `fluct_correction` enters only through that hypothesis). -/
theorem bias_bound_of_zn (hZ : ZnSubYnBound) :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ ν : ℝ, 0 < ν →
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ C : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, ∀ hN : 2 ≤ N, ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (Λ : ℝ) (φ : Phase → ℝ), IsC2Bounded Λ φ →
        |(∫ Z, φ (Z 0) ∂(marginalLaw Φ fin t 1 (by omega))) - ∫ z, φ z * f t z| ≤
          C * (N : ℝ) ^ (-1 + alphaBeta β + ν) * Λ := by
  intro ω hω T hT β hβ c hc C₀ ν hν W n fin hfin
  obtain ⟨K, hK⟩ := bias_unit hZ C₀ hω hT hβ hc hν hfin
  refine ⟨K, fun f hf hf0 hdisp N hN Kε hKε Φ hΦ t ht Λ φ hφ => ?_⟩
  have hΛ0 : 0 ≤ Λ := by
    have h0 := hφ.2 0 (by norm_num) 0
    rw [norm_iteratedFDeriv_zero] at h0
    linarith [norm_nonneg (φ 0)]
  rcases hΛ0.eq_or_lt with hΛ | hΛ
  · have hφz : ∀ z, φ z = 0 := fun z => by
      have h0 := hφ.2 0 (by norm_num) z
      rw [norm_iteratedFDeriv_zero] at h0
      have h1 : ‖φ z‖ ≤ 0 := by linarith
      exact norm_le_zero_iff.1 h1
    simp [hφz, ← hΛ]
  · set ζ : Phase → ℝ := Λ⁻¹ • φ with hζdef
    have hζb : IsC2Bounded 1 ζ := by
      have h := PairingsAux.isC2Bounded_smul hφ Λ⁻¹
      rwa [abs_of_pos (inv_pos.2 hΛ), inv_mul_cancel₀ hΛ.ne'] at h
    have hφeq : ∀ z, φ z = Λ * ζ z := fun z => by
      simp only [hζdef, Pi.smul_apply, smul_eq_mul]
      field_simp
    have key := hK f hf hf0 hdisp N hN Kε hKε Φ hΦ t ht ζ hζb
    simp only [hφeq, mul_assoc, integral_const_mul]
    rw [← mul_sub, abs_mul, abs_of_pos hΛ]
    have := mul_le_mul_of_nonneg_left key hΛ.le
    linarith

/-- **`eq:bias`** (rev3 L334-337, R3.1.6; B.1.10): the open statement, from `Zn_sub_Yn_bound`. -/
theorem bias_bound :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ ν : ℝ, 0 < ν →
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ C : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, ∀ hN : 2 ≤ N, ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (Λ : ℝ) (φ : Phase → ℝ), IsC2Bounded Λ φ →
        |(∫ Z, φ (Z 0) ∂(marginalLaw Φ fin t 1 (by omega))) - ∫ z, φ z * f t z| ≤
          C * (N : ℝ) ^ (-1 + alphaBeta β + ν) * Λ :=
  bias_bound_of_zn Zn_sub_Yn_bound

end CoulombCutoff
