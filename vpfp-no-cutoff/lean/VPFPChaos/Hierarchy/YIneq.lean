module

public import VPFPChaos.Hierarchy.JointDensity
public import VPFPChaos.Hierarchy.WeightReg
public import VPFPChaos.Hierarchy.Energy
public import VPFPChaos.Hierarchy.Flux
public import VPFPChaos.Hierarchy.YnormLemmas
public import VPFPChaos.Hierarchy.InitialDens
public import VPFPChaos.Hierarchy.WeakHier
public import VPFPChaos.Hierarchy.WeakTop

/-!
# The differential inequality `Y_k' ≤ C k (Y_k + Y_{k+1})` (blueprint `Hierarchy/YIneq.lean`, P1)

* `Yr`: `Y_k(t)` as a real number, `0` outside `1 ≤ k ≤ N`.
* `Ynorm_muK_bdd`: `Y_k` is measurable in time and bounded on `[0, T]`, uniformly in `k ≤ N`.
-/

@[expose] public section

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Metric Set Function
open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace VPFPChaos.Hierarchy

/-- `Y_k(t)` as a real number, `0` outside `1 ≤ k ≤ N`. -/
noncomputable def Yr (I : Interaction) (N : ℕ) (l0 κ : ℝ)
    (μs : (k : ℕ) → k ≤ N → ℝ≥0 → Measure (Fin k → Phase)) (k : ℕ) (t : ℝ≥0) : ℝ :=
  if h : 0 < k ∧ k ≤ N then (Ynorm I N h.1 l0 κ t (μs k h.2 t)).toReal else 0

/-- Fixed-level version of `Ynorm_muK_bdd`. -/
theorem Ynorm_muK_bdd_k {ρ : ℝ} (I : Interaction) (N : ℕ) [NeZero N] (A0 A M Cs l0 κ : ℝ) (hCs : 0 ≤ Cs)
    {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} {ν : Measure (UH N)}
    (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    {Λ : ℝ} {μN : Measure (Config N)} {ρ0 : ℝ} (hμ : μN ≤ ENNReal.ofReal Λ • (volume : Measure (Config N)))
    (hν : ν = nuH I N μN ρ0) (hN : 2 ≤ N) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ N) (T : ℝ≥0) :
    ∃ CY : ℝ, 0 ≤ CY ∧
      (Measurable fun t : ℝ => Ynorm I N hk0 l0 κ (min t T).toNNReal
          (muK N I.ε A0 A M Cs I.geom ν W Zr hk (min t T).toNNReal)) ∧
      ∀ t : ℝ≥0, t ≤ T → Ynorm I N hk0 l0 κ t (muK N I.ε A0 A M Cs I.geom ν W Zr hk t) ≤ ENNReal.ofReal CY := by
  classical
  obtain ⟨g, hgm, hg0, ⟨Cg, 𝒦, h𝒦, hgb⟩, hgood, hdens⟩ :=
    exists_joint_density I N A0 A M Cs hCs hK hW hZ hμ hν hk T
  have hρ0 : (0 : ℝ) < rStarE N I.ε / 2 := by
    have := rStarE_pos N hN I.ε
    linarith
  obtain ⟨gt, hgt, hgt_eq⟩ := exists_regPot I hρ0
  have hwc : Continuous fun q : ℝ × (Fin k → Phase) => wReg I.geom gt N hk0 l0 κ q.1 q.2 :=
    (wReg_contDiff I.geom hgt N hk0 l0 κ).continuous
  obtain ⟨M', hM0, hM⟩ := bound_on_box (Φ := fun q : ℝ × (Fin k → Phase) =>
    wReg I.geom gt N hk0 l0 κ q.1 q.2) hwc 0 (T : ℝ) 𝒦 h𝒦
  -- on good configurations the weight `wk` is the regularised weight
  have hpt : ∀ (s : ℝ) (z : Fin k → Phase), ENNReal.ofReal (g s z) ^ (256 : ℝ) *
      ENNReal.ofReal (wk I N hk0 l0 κ s z)
      = ENNReal.ofReal (g s z) ^ (256 : ℝ) * ENNReal.ofReal (wReg I.geom gt N hk0 l0 κ s z) := by
    intro s z
    by_cases hz : GoodConf I A N z
    · have hρz : ∀ i j, i ≠ j → rStarE N I.ε / 2 ≤ rd I.geom (z i).1 (z j).1 := fun i j hij => by
        have h1 := hz.1 i j hij
        have h2 := rStarE_pos N hN I.ε
        linarith
      rw [← wReg_eq I hgt_eq N hk0 l0 κ s hρz]
    · rw [hgood s z hz, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul, zero_mul]
  -- the `Y_k` integral written with the regularised weight
  have hYd : ∀ s : ℝ≥0, s ≤ T → Ynorm I N hk0 l0 κ s (muK N I.ε A0 A M Cs I.geom ν W Zr hk s)
      = ∫⁻ z, ENNReal.ofReal (g s z) ^ (256 : ℝ) * ENNReal.ofReal (wReg I.geom gt N hk0 l0 κ s z) := by
    intro s hs
    have hgs : Measurable fun z : Fin k → Phase => ENNReal.ofReal (g s z) :=
      ENNReal.measurable_ofReal.comp (hgm.comp (measurable_const.prodMk measurable_id))
    unfold Ynorm
    rw [hdens s hs]
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_withDensity (volume : Measure (Fin k → Phase)) hgs] with z hz
    rw [hz, hpt (s : ℝ) z]
  have hH : Measurable fun q : ℝ × (Fin k → Phase) =>
      ENNReal.ofReal (g q.1 q.2) ^ (256 : ℝ) * ENNReal.ofReal (wReg I.geom gt N hk0 l0 κ q.1 q.2) :=
    ((ENNReal.measurable_ofReal.comp hgm).pow_const _).mul
      (ENNReal.measurable_ofReal.comp hwc.measurable)
  have hMeas : Measurable fun s : ℝ => ∫⁻ z, ENNReal.ofReal (g s z) ^ (256 : ℝ) *
      ENNReal.ofReal (wReg I.geom gt N hk0 l0 κ s z) :=
    hH.lintegral_prod_right'
  obtain ⟨C0, hC0⟩ : ∃ c : ℝ, c = max Cg 0 ^ (256 : ℝ) * M' := ⟨_, rfl⟩
  have hC0nn : 0 ≤ C0 := by
    rw [hC0]
    exact mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) hM0
  have hbdd : ∀ s : ℝ≥0, s ≤ T → ∫⁻ z, ENNReal.ofReal (g s z) ^ (256 : ℝ) *
      ENNReal.ofReal (wReg I.geom gt N hk0 l0 κ s z) ≤ ENNReal.ofReal (C0 * (volume 𝒦).toReal) := by
    intro s hs
    have hsT : (s : ℝ) ∈ Icc (0 : ℝ) T := ⟨s.coe_nonneg, by exact_mod_cast hs⟩
    calc ∫⁻ z, ENNReal.ofReal (g s z) ^ (256 : ℝ) * ENNReal.ofReal (wReg I.geom gt N hk0 l0 κ s z)
        ≤ ∫⁻ z, 𝒦.indicator (fun _ => ENNReal.ofReal C0) z := lintegral_mono fun z => by
          by_cases hz : z ∈ 𝒦
          · rw [indicator_of_mem hz]
            have h1 : ENNReal.ofReal (g s z) ^ (256 : ℝ) ≤ ENNReal.ofReal (max Cg 0) ^ (256 : ℝ) :=
              ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (((hgb s z).1).trans (le_max_left _ _)))
                (by norm_num)
            have h2 : ENNReal.ofReal (wReg I.geom gt N hk0 l0 κ s z) ≤ ENNReal.ofReal M' :=
              ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM (s : ℝ) hsT z hz))
            calc _ ≤ ENNReal.ofReal (max Cg 0) ^ (256 : ℝ) * ENNReal.ofReal M' := mul_le_mul' h1 h2
              _ = ENNReal.ofReal C0 := by
                rw [hC0, ENNReal.ofReal_mul (Real.rpow_nonneg (le_max_right _ _) _),
                  ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) (by norm_num)]
          · simp [indicator_of_notMem hz, (hgb s z).2 hz]
      _ = ENNReal.ofReal C0 * volume 𝒦 := lintegral_indicator_const h𝒦.measurableSet _
      _ = ENNReal.ofReal (C0 * (volume 𝒦).toReal) := by
          rw [ENNReal.ofReal_mul hC0nn, ENNReal.ofReal_toReal h𝒦.measure_lt_top.ne]
  have hle : ∀ t : ℝ, (min t (T : ℝ)).toNNReal ≤ T := fun t => by
    rw [Real.toNNReal_le_iff_le_coe]
    exact min_le_right _ _
  have hmeasY : Measurable fun t : ℝ => Ynorm I N hk0 l0 κ (min t T).toNNReal
      (muK N I.ε A0 A M Cs I.geom ν W Zr hk (min t T).toNNReal) := by
    have hfun : (fun t : ℝ => Ynorm I N hk0 l0 κ (min t T).toNNReal
        (muK N I.ε A0 A M Cs I.geom ν W Zr hk (min t T).toNNReal))
        = fun t : ℝ => ∫⁻ z, ENNReal.ofReal (g (max (min t (T : ℝ)) 0) z) ^ (256 : ℝ) *
            ENNReal.ofReal (wReg I.geom gt N hk0 l0 κ (max (min t (T : ℝ)) 0) z) := by
      funext t
      rw [hYd _ (hle t), Real.coe_toNNReal']
    rw [hfun]
    exact hMeas.comp ((measurable_id.min measurable_const).max measurable_const)
  refine ⟨C0 * (volume 𝒦).toReal, mul_nonneg hC0nn ENNReal.toReal_nonneg, hmeasY, fun t ht => ?_⟩
  rw [hYd t ht]
  exact hbdd t ht

/-- **`Y_k` is finite, measurable and bounded on `[0, T]`**, uniformly in `1 ≤ k ≤ N`. -/
theorem Ynorm_muK_bdd {ρ : ℝ} (I : Interaction) (N : ℕ) [NeZero N] (A0 A M Cs l0 κ : ℝ) (hCs : 0 ≤ Cs)
    {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} {ν : Measure (UH N)}
    (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    {Λ : ℝ} {μN : Measure (Config N)} {ρ0 : ℝ} (hμ : μN ≤ ENNReal.ofReal Λ • (volume : Measure (Config N)))
    (hν : ν = nuH I N μN ρ0) (hρ : ρ = rStarE N I.ε / 2) (hN : 2 ≤ N) (T : ℝ≥0) :
    ∃ CY : ℝ, 0 ≤ CY ∧ ∀ (k : ℕ) (hk0 : 0 < k) (hk : k ≤ N),
      (Measurable fun t : ℝ => Ynorm I N hk0 l0 κ (min t T).toNNReal
          (muK N I.ε A0 A M Cs I.geom ν W Zr hk (min t T).toNNReal)) ∧
      ∀ t : ℝ≥0, t ≤ T → Ynorm I N hk0 l0 κ t (muK N I.ε A0 A M Cs I.geom ν W Zr hk t) ≤ ENNReal.ofReal CY := by
  classical
  have hk_all : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (hk0 : 0 < k) (hk : k ≤ N),
      (Measurable fun t : ℝ => Ynorm I N hk0 l0 κ (min t T).toNNReal
          (muK N I.ε A0 A M Cs I.geom ν W Zr hk (min t T).toNNReal)) ∧
      ∀ t : ℝ≥0, t ≤ T → Ynorm I N hk0 l0 κ t (muK N I.ε A0 A M Cs I.geom ν W Zr hk t) ≤ ENNReal.ofReal B := by
    intro k
    by_cases hk : 0 < k ∧ k ≤ N
    · obtain ⟨CY, hCY, hm, hb⟩ :=
        Ynorm_muK_bdd_k I N A0 A M Cs l0 κ hCs hK hW hZ hμ hν hN hk.1 hk.2 T
      exact ⟨CY, hCY, fun _ _ => ⟨hm, hb⟩⟩
    · exact ⟨0, le_rfl, fun hk0 hkN => absurd ⟨hk0, hkN⟩ hk⟩
  choose B hB0 hB using hk_all
  have hsum : ∀ k, k ≤ N → B k ≤ ∑ j ∈ Finset.range (N + 1), B j := fun k hk =>
    Finset.single_le_sum (f := B) (fun j _ => hB0 j) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  refine ⟨∑ j ∈ Finset.range (N + 1), B j, Finset.sum_nonneg (fun j _ => hB0 j),
    fun k hk0 hk => ⟨(hB k hk0 hk).1, fun t ht => ((hB k hk0 hk).2 t ht).trans
      (ENNReal.ofReal_le_ofReal (hsum k hk))⟩⟩

/-- Pointwise bound behind the flux term: `a^254 x^2 ≤ a^256 + x^256` for `a, x ≥ 0`. -/
theorem flux_pointwise (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a ^ (254 : ℕ) * x ^ (2 : ℕ) ≤ a ^ (256 : ℕ) + x ^ (256 : ℕ) := by
  rcases le_total a x with h | h
  · have h1 : a ^ (254 : ℕ) ≤ x ^ (254 : ℕ) := pow_le_pow_left₀ ha h 254
    have h2 : a ^ (254 : ℕ) * x ^ (2 : ℕ) ≤ x ^ (254 : ℕ) * x ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have h3 : x ^ (254 : ℕ) * x ^ (2 : ℕ) = x ^ (256 : ℕ) := by ring
    have h4 : 0 ≤ a ^ (256 : ℕ) := pow_nonneg ha _
    linarith
  · have h1 : x ^ (2 : ℕ) ≤ a ^ (2 : ℕ) := pow_le_pow_left₀ hx h 2
    have h2 : a ^ (254 : ℕ) * x ^ (2 : ℕ) ≤ a ^ (254 : ℕ) * a ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg ha _)
    have h3 : a ^ (254 : ℕ) * a ^ (2 : ℕ) = a ^ (256 : ℕ) := by ring
    have h4 : 0 ≤ x ^ (256 : ℕ) := pow_nonneg hx _
    linarith

/-- The first `k` marginal of the level `k+1` survival measure is the level `k` survival measure. -/
theorem muK_marginal (I : Interaction) (N : ℕ) [NeZero N] (A0 A M Cs : ℝ) {ν : Measure (UH N)}
    {W : Measure C(ℝ≥0, Pos)} {Zr : ℝ≥0 → Samp (UH N) N → Config N}
    (hZc : ∀ p, Continuous fun t => Zr t p) (hZa : ∀ t, Measurable[filt t] (Zr t))
    {k : ℕ} (hk : k + 1 ≤ N) (t : ℝ≥0) :
    (muK N I.ε A0 A M Cs I.geom ν W Zr hk t).map
        (fun z : Fin (k + 1) → Phase => fun i : Fin k => z (Fin.castSucc i))
      = muK N I.ε A0 A M Cs I.geom ν W Zr (Nat.le_of_succ_le hk) t := by
  have hproj : Measurable fun z : Fin (k + 1) → Phase => fun i : Fin k => z (Fin.castSucc i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  unfold muK survMeasure
  rw [Measure.map_map hproj (Zk_measurable N hZc hZa hk t)]
  rfl

/-- A Bochner integral of a nonnegative function is bounded by its lower Lebesgue integral. -/
theorem ofReal_integral_le_lint {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (f0 : ∀ z, 0 ≤ f z) :
    ENNReal.ofReal (∫ z, f z ∂μ) ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂μ := by
  by_cases hi : Integrable f μ
  · exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ f0))
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

/-- Pointwise flux bound with two weights, `wr` the smooth weight and `wk` the weight of `Ynorm`. -/
theorem flux_pointwise_two (a x wr wk : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hwk : 0 ≤ wk)
    (hG : 0 < a → wr = wk) :
    a ^ (254 : ℕ) * x ^ (2 : ℕ) * wr ≤ a ^ (256 : ℕ) * wr + x ^ (256 : ℕ) * wk := by
  rcases ha.eq_or_lt with h0 | hpos
  · have h := mul_nonneg (pow_nonneg hx (256 : ℕ)) hwk
    rw [← h0]
    simpa using h
  · rw [hG hpos]
    nlinarith [mul_le_mul_of_nonneg_right (flux_pointwise a x ha hx) hwk]

/-- The pointwise flux bound in ENNReal form. -/
theorem ofReal_flux_le (a x wr wk : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hwr : 0 ≤ wr) (hwk : 0 ≤ wk)
    (hG : 0 < a → wr = wk) :
    ENNReal.ofReal (a ^ (254 : ℕ) * x ^ (2 : ℕ) * wr)
      ≤ ENNReal.ofReal (a ^ (256 : ℕ) * wr) + ENNReal.ofReal (x ^ (256 : ℕ) * wk) := by
  rw [← ENNReal.ofReal_add (mul_nonneg (pow_nonneg ha _) hwr) (mul_nonneg (pow_nonneg hx _) hwk)]
  exact ENNReal.ofReal_le_ofReal (flux_pointwise_two a x wr wk ha hx hwk hG)

/-- One summand of the flux term, bounded by lower Lebesgue integrals. -/
theorem flux_term_lint {k : ℕ} (g : (Fin k → Phase) → ℝ) (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (J : (Fin k → Phase) → Pos) (wr wk : (Fin k → Phase) → ℝ) (hwrm : Measurable wr)
    (hwr0 : ∀ z, 0 ≤ wr z) (hwk0 : ∀ z, 0 ≤ wk z) (hwG : ∀ z, 0 < g z → wr z = wk z) :
    ENNReal.ofReal (∫ z, g z ^ (254 : ℕ) * ‖J z‖ ^ (2 : ℕ) * wr z)
      ≤ (∫⁻ z, ENNReal.ofReal (g z ^ (256 : ℕ) * wr z))
        + ∫⁻ z, ENNReal.ofReal (‖J z‖ ^ (256 : ℕ) * wk z) := by
  have hm : Measurable fun z => ENNReal.ofReal (g z ^ (256 : ℕ) * wr z) :=
    ENNReal.measurable_ofReal.comp ((hgm.pow_const _).mul hwrm)
  refine (ofReal_integral_le_lint (μ := volume) (fun z =>
    mul_nonneg (mul_nonneg (pow_nonneg (hg0 z) _) (sq_nonneg _)) (hwr0 z))).trans ?_
  refine (lintegral_mono fun z => ofReal_flux_le (g z) ‖J z‖ (wr z) (wk z) (hg0 z) (norm_nonneg _)
    (hwr0 z) (hwk0 z) (fun h => hwG z h)).trans ?_
  exact (lintegral_add_left hm _).le

/-- The norm conversion: `ofReal (‖v‖^256 w) = ‖v‖₊^(256:ℝ) * ofReal w`, the integrand of `LpW`. -/
theorem ofReal_norm_pow_mul_eq {V : Type*} [SeminormedAddCommGroup V] (v : V) (w : ℝ) :
    ENNReal.ofReal (‖v‖ ^ (256 : ℕ) * w) = (‖v‖₊ : ℝ≥0∞) ^ (256 : ℝ) * ENNReal.ofReal w := by
  have hn : ENNReal.ofReal ‖v‖ = (‖v‖₊ : ℝ≥0∞) := by
    rw [ENNReal.ofReal]
    congr 1
    exact NNReal.eq (by simp [Real.coe_toNNReal _ (norm_nonneg v)])
  rw [ENNReal.ofReal_mul (pow_nonneg (norm_nonneg v) _), ENNReal.ofReal_pow (norm_nonneg v), hn,
    show (256 : ℝ) = ((256 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]

/-- The Radon-Nikodym form of `Ynorm` for a density, in terms of `g`. -/
theorem Ynorm_withDensity {k : ℕ} (I : Interaction) (N : ℕ) (hk : 0 < k) (l0 κ t : ℝ)
    {g : (Fin k → Phase) → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) :
    Ynorm I N hk l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g z))
      = ∫⁻ z, ENNReal.ofReal (g z ^ (256 : ℕ) * wk I N hk l0 κ t z) := by
  unfold Ynorm
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity (volume : Measure (Fin k → Phase))
    (ENNReal.measurable_ofReal.comp hg)] with z hz
  have hz' : (volume.withDensity fun z => ENNReal.ofReal (g z)).rnDeriv volume z = ENNReal.ofReal (g z) := hz
  rw [hz', ENNReal.ofReal_mul (pow_nonneg (hg0 z) _), ENNReal.ofReal_pow (hg0 z),
    show (256 : ℝ) = ((256 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]

/-- The weight can be replaced by any other weight agreeing with it where `g > 0`. -/
theorem lint_weight_congr {k : ℕ} {g wr wk : (Fin k → Phase) → ℝ} (hg0 : ∀ z, 0 ≤ g z)
    (hwG : ∀ z, 0 < g z → wr z = wk z) :
    ∫⁻ z, ENNReal.ofReal (g z ^ (256 : ℕ) * wr z) = ∫⁻ z, ENNReal.ofReal (g z ^ (256 : ℕ) * wk z) := by
  refine lintegral_congr fun z => ?_
  rcases (hg0 z).eq_or_lt with h | h
  · rw [← h]
    simp
  · rw [hwG z h]

/-- **Flux term.** The energy-side flux integral at level `k` is bounded by
`k (Y_k + C_A (Y_k + Y_{k+1}))`, with `J` the regularised flux of the level `k+1` density. -/
theorem flux_term_density {k : ℕ} (I : Interaction) (N : ℕ) [NeZero N] (A l0 κ t : ℝ) (hk0 : 0 < k)
    {g : (Fin k → Phase) → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    {g' : (Fin (k + 1) → Phase) → ℝ} (hg' : Measurable g') (hg'0 : ∀ z, 0 ≤ g' z)
    (hfin' : IsFiniteMeasure (volume.withDensity fun z => ENNReal.ofReal (g' z)))
    {wr : (Fin k → Phase) → ℝ} (hwrm : Measurable wr) (hwr0 : ∀ z, 0 ≤ wr z)
    (hwG : ∀ z, 0 < g z → wr z = wk I N hk0 l0 κ t z)
    {CA : ℝ} (hCA : 0 ≤ CA)
    (hfl : ∀ i : Fin k, LpW I N hk0 l0 κ t (Jflux I N k i (volume.withDensity fun z => ENNReal.ofReal (g' z)))
      ≤ ENNReal.ofReal CA * (Ynorm I N hk0 l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g z))
        + Ynorm I N (Nat.succ_pos k) l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g' z))))
    (hY : Ynorm I N hk0 l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g z)) ≠ ⊤)
    (hY1 : Ynorm I N (Nat.succ_pos k) l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g' z)) ≠ ⊤) :
    ∑ i : Fin k, ∫ z, g z ^ (254 : ℕ) * ‖Jreg I N k i g' z‖ ^ (2 : ℕ) * wr z
      ≤ (k : ℝ) * ((Ynorm I N hk0 l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g z))).toReal
        + CA * ((Ynorm I N hk0 l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g z))).toReal
          + (Ynorm I N (Nat.succ_pos k) l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g' z))).toReal)) := by
  classical
  have hwk0 : ∀ z, 0 ≤ wk I N hk0 l0 κ t z := fun z => (wk_pos I N hk0 l0 κ t z).le
  have hYe : ∫⁻ z, ENNReal.ofReal (g z ^ (256 : ℕ) * wr z)
      = Ynorm I N hk0 l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g z)) := by
    rw [lint_weight_congr hg0 hwG, Ynorm_withDensity I N hk0 l0 κ t hg hg0]
  have hL : ∀ i : Fin k, ∫⁻ z, ENNReal.ofReal (‖Jreg I N k i g' z‖ ^ (256 : ℕ) * wk I N hk0 l0 κ t z)
      ≤ ENNReal.ofReal CA * (Ynorm I N hk0 l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g z))
        + Ynorm I N (Nat.succ_pos k) l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g' z))) := by
    intro i
    have hae := Jreg_ae_eq I N k i hg' hg'0 hfin'
    have hcongr : LpW I N hk0 l0 κ t (Jreg I N k i g')
        = LpW I N hk0 l0 κ t (Jflux I N k i (volume.withDensity fun z => ENNReal.ofReal (g' z))) := by
      unfold LpW
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with z hz
      simp only [hz]
    calc ∫⁻ z, ENNReal.ofReal (‖Jreg I N k i g' z‖ ^ (256 : ℕ) * wk I N hk0 l0 κ t z)
        = LpW I N hk0 l0 κ t (Jreg I N k i g') := by
          unfold LpW
          exact lintegral_congr fun z => ofReal_norm_pow_mul_eq _ _
      _ = LpW I N hk0 l0 κ t (Jflux I N k i (volume.withDensity fun z => ENNReal.ofReal (g' z))) := hcongr
      _ ≤ _ := hfl i
  have hterm_ne : Ynorm I N hk0 l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g z))
      + ENNReal.ofReal CA * (Ynorm I N hk0 l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g z))
        + Ynorm I N (Nat.succ_pos k) l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g' z))) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hY, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨hY, hY1⟩)⟩
  have hsum : ∑ i : Fin k, ENNReal.ofReal (∫ z, g z ^ (254 : ℕ) * ‖Jreg I N k i g' z‖ ^ (2 : ℕ) * wr z)
      ≤ ∑ _i : Fin k, (Ynorm I N hk0 l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g z))
        + ENNReal.ofReal CA * (Ynorm I N hk0 l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g z))
          + Ynorm I N (Nat.succ_pos k) l0 κ t (volume.withDensity fun z => ENNReal.ofReal (g' z)))) := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine (flux_term_lint g hg hg0 (Jreg I N k i g') wr (wk I N hk0 l0 κ t) hwrm hwr0 hwk0 hwG).trans ?_
    rw [hYe]
    exact add_le_add le_rfl (hL i)
  have hreal : ∑ i : Fin k, ∫ z, g z ^ (254 : ℕ) * ‖Jreg I N k i g' z‖ ^ (2 : ℕ) * wr z
      = (∑ i : Fin k, ENNReal.ofReal (∫ z, g z ^ (254 : ℕ) * ‖Jreg I N k i g' z‖ ^ (2 : ℕ) * wr z)).toReal := by
    rw [ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_ofReal]
    exact integral_nonneg fun z => mul_nonneg (mul_nonneg (pow_nonneg (hg0 z) _) (sq_nonneg _)) (hwr0 z)
  rw [hreal]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => hterm_ne) hsum).trans (le_of_eq ?_)
  rw [ENNReal.toReal_sum (fun i _ => hterm_ne), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ENNReal.toReal_add hY (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨hY, hY1⟩)), ENNReal.toReal_mul, ENNReal.toReal_ofReal hCA,
    ENNReal.toReal_add hY hY1]

/-- The regularised drift `b_i(z) = N⁻¹ ∑_{j ≠ i} Kt(x_i - x_j)`; it equals `intForce` where `Kt = I.K`. -/
noncomputable def bReg (N : ℕ) (Kt : Pos → Pos) {k : ℕ} (z : Fin k → Phase) : Fin k → Pos :=
  fun i => ((N : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, Kt ((z i).1 - (z j).1)

/-- The regularised drift is Lipschitz in the configuration. -/
theorem bReg_lipschitz (N : ℕ) (hN : 1 ≤ N) {Kt : Pos → Pos} {L : NNReal} (hL : LipschitzWith L Kt)
    (k : ℕ) : LipschitzWith (2 * L * k) (fun z : Fin k → Phase => bReg N Kt z) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  have hNi : ((N : ℝ)⁻¹) ≤ 1 := by
    rw [inv_le_one₀ (by exact_mod_cast (show 0 < N by omega))]
    exact_mod_cast hN
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have hd : ∀ j : Fin k, dist (z j) (z' j) ≤ dist z z' := fun j => dist_le_pi_dist z z' j
  have hd1 : ∀ j : Fin k, dist (z j).1 (z' j).1 ≤ dist z z' := fun j =>
    (by rw [Prod.dist_eq]; exact le_max_left _ _ : dist (z j).1 (z' j).1 ≤ dist (z j) (z' j)).trans (hd j)
  have hterm : ∀ j : Fin k, dist (Kt ((z i).1 - (z j).1)) (Kt ((z' i).1 - (z' j).1))
      ≤ (L : ℝ) * (2 * dist z z') := by
    intro j
    have h1 := hL.dist_le_mul ((z i).1 - (z j).1) ((z' i).1 - (z' j).1)
    have h2 : dist ((z i).1 - (z j).1) ((z' i).1 - (z' j).1) ≤ 2 * dist z z' := by
      rw [dist_eq_norm ((z i).1 - (z j).1) ((z' i).1 - (z' j).1)]
      have e : (z i).1 - (z j).1 - ((z' i).1 - (z' j).1) = ((z i).1 - (z' i).1) - ((z j).1 - (z' j).1) := by abel
      rw [e]
      have hp : ‖(z i).1 - (z' i).1‖ = dist (z i).1 (z' i).1 := (dist_eq_norm _ _).symm
      have hq : ‖(z j).1 - (z' j).1‖ = dist (z j).1 (z' j).1 := (dist_eq_norm _ _).symm
      linarith [norm_sub_le ((z i).1 - (z' i).1) ((z j).1 - (z' j).1), hd1 i, hd1 j]
    calc dist (Kt ((z i).1 - (z j).1)) (Kt ((z' i).1 - (z' j).1))
        ≤ (L : ℝ) * dist ((z i).1 - (z j).1) ((z' i).1 - (z' j).1) := h1
      _ ≤ (L : ℝ) * (2 * dist z z') := mul_le_mul_of_nonneg_left h2 L.2
  have hsum : dist (bReg N Kt z i) (bReg N Kt z' i)
      ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, dist (Kt ((z i).1 - (z j).1)) (Kt ((z' i).1 - (z' j).1)) := by
    rw [dist_eq_norm]
    simp only [bReg]
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← dist_eq_norm]
  have hcard : ∑ j ∈ Finset.univ.erase i, dist (Kt ((z i).1 - (z j).1)) (Kt ((z' i).1 - (z' j).1))
      ≤ (k : ℝ) * ((L : ℝ) * (2 * dist z z')) := by
    calc _ ≤ ∑ _j : Fin k, (L : ℝ) * (2 * dist z z') :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => dist_nonneg)).trans
            (Finset.sum_le_sum fun j _ => hterm j)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hnn : 0 ≤ ((L : ℝ) * (2 * dist z z')) := by positivity
  calc dist (bReg N Kt z i) (bReg N Kt z' i)
      ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, dist (Kt ((z i).1 - (z j).1)) (Kt ((z' i).1 - (z' j).1)) := hsum
    _ ≤ 1 * ((k : ℝ) * ((L : ℝ) * (2 * dist z z'))) :=
        mul_le_mul hNi hcard (Finset.sum_nonneg fun j _ => dist_nonneg) zero_le_one
    _ = ((2 * L * k : NNReal) : ℝ) * dist z z' := by push_cast; ring

/-- On a good configuration the Wk weight is bounded by a constant depending only on `N`, `k`, `Cs`. -/
theorem Wk_le_good_fin (I : Interaction) (A : ℝ) (N k : ℕ) (hN : 0 < N) (hrS : 0 < rStarE N I.ε)
    (Cs : ℝ) (hCs : 0 ≤ Cs) {z : Fin k → Phase} (hz : GoodConf I A N z) :
    Wk I.geom N k Cs z ≤ Cs * ((k : ℝ) * k) * ((N : ℝ) * rStarE N I.ε)⁻¹ := by
  have hNpos : (0 : ℝ) < (N : ℝ) * rStarE N I.ε := mul_pos (by exact_mod_cast hN) hrS
  have hc0 : 0 ≤ ((N : ℝ) * rStarE N I.ε)⁻¹ := inv_nonneg.2 hNpos.le
  have hterm : ∀ i j : Fin k,
      (if i < j ∧ rd I.geom (z i).1 (z j).1 ≤ Rr N then Uij I.geom N (z i).1 (z j).1 else 0)
        ≤ ((N : ℝ) * rStarE N I.ε)⁻¹ := by
    intro i j
    split_ifs with h
    · have hr : rStarE N I.ε < rd I.geom (z i).1 (z j).1 := hz.1 i j (ne_of_lt h.1)
      unfold Uij
      exact inv_anti₀ hNpos (mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg N))
    · exact hc0
  have hsum : ∑ i : Fin k, ∑ j : Fin k,
      (if i < j ∧ rd I.geom (z i).1 (z j).1 ≤ Rr N then Uij I.geom N (z i).1 (z j).1 else 0)
        ≤ ∑ _i : Fin k, ∑ _j : Fin k, ((N : ℝ) * rStarE N I.ε)⁻¹ :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold Wk
  refine (mul_le_mul_of_nonneg_left hsum hCs).trans (le_of_eq ?_)
  ring

/-- The product of `n` copies of `μ1 ≤ Λ • dz` is bounded by `Λ^n dz` (as a measure bound). -/
theorem pi_le_phase_smul (μ1 : Measure Phase) [IsProbabilityMeasure μ1] {Λ : ℝ}
    (hμ : μ1 ≤ ENNReal.ofReal Λ • (volume : Measure Phase)) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ1) ≤ (ENNReal.ofReal Λ ^ n) • (volume : Measure (Fin n → Phase)) := by
  refine Measure.le_iff.2 fun s hs => ?_
  have h := lintegral_pi_le_pow_phase μ1 (ENNReal.ofReal Λ) ENNReal.ofReal_ne_top hμ n
    (s.indicator 1) (measurable_const.indicator hs)
  rw [lintegral_indicator_one hs, lintegral_indicator_one hs] at h
  simpa [Measure.smul_apply, smul_eq_mul] using h

/-- The integral against a density `ofReal f` is `∫ ψ * f`, for measurable nonnegative `f`. -/
theorem integral_withDensity_ofReal_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ}
    (hf : Measurable f) (f0 : ∀ z, 0 ≤ f z) (ψ : α → ℝ) :
    ∫ z, ψ z ∂(μ.withDensity fun z => ENNReal.ofReal (f z)) = ∫ z, ψ z * f z ∂μ := by
  have hm : Measurable fun z => (f z).toNNReal := hf.real_toNNReal
  change ∫ z, ψ z ∂(μ.withDensity fun z => ((f z).toNNReal : ENNReal)) = _
  rw [integral_withDensity_eq_integral_smul hm ψ]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal _ (f0 z), mul_comm]

/-- On good configurations the regularised drift is the true interaction force. -/
theorem bReg_eq_intForce (I : Interaction) (A : ℝ) (N : ℕ) {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt)
    (hρ : ρ = rStarE N I.ε / 2) (hrS : 0 < rStarE N I.ε) {k : ℕ} {z : Fin k → Phase}
    (hz : GoodConf I A N z) : bReg N Kt z = intForce I N z := by
  funext i
  unfold bReg intForce
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hr : rStarE N I.ε < rd I.geom (z i).1 (z j).1 := hz.1 i j hij
  have hpos : ρ ≤ Metric.infDist ((z i).1 - (z j).1) I.geom.periods := by
    have hrd : rd I.geom (z i).1 (z j).1 = Metric.infDist ((z i).1 - (z j).1) I.geom.periods := rfl
    rw [hρ]
    rw [hrd] at hr
    linarith
  exact (K_eq_of_rd_le hK hpos).symm

/-- The level `k < N` energy HI hypothesis, from `hier_weak_ineq` and the Jreg pairing. -/
theorem hi_energy_lt {ρ : ℝ} (I : Interaction) (A0 A M Cs : ℝ) {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hM0 : 0 ≤ M) {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) (hρ : ρ = rStarE N I.ε / 2) (hCs : 0 ≤ Cs)
    {ν : Measure (UH N)} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    (hsym : ∀ π : Equiv.Perm (Fin N), (∀ i : Fin N, i.val = 0 → π i = i) →
      ν.map (fun u : UH N => ((fun i => u.1 (π i)), u.2)) = ν)
    {k : ℕ} (hk : k < N) (T : ℝ≥0)
    {g : ℝ → (Fin k → Phase) → ℝ} {g' : ℝ → (Fin (k + 1) → Phase) → ℝ}
    (hgm : ∀ t, Measurable (g t)) (hg0 : ∀ t z, 0 ≤ g t z)
    (hgood : ∀ t z, ¬ GoodConf I A N z → g t z = 0)
    (hdens : ∀ t : ℝ≥0, t ≤ T →
      muK N I.ε A0 A M Cs I.geom ν W Zr hk.le t = volume.withDensity fun z => ENNReal.ofReal (g t z))
    (hgm' : ∀ t, Measurable (g' t)) (hg0' : ∀ t z, 0 ≤ g' t z)
    (hgood' : ∀ t z, ¬ GoodConf I A N z → g' t z = 0)
    (hdens' : ∀ t : ℝ≥0, t ≤ T →
      muK N I.ε A0 A M Cs I.geom ν W Zr (Nat.succ_le_of_lt hk) t
        = volume.withDensity fun z => ENNReal.ofReal (g' t z))
    {Cg' : ℝ} {𝒦' : Set (Fin (k + 1) → Phase)} (h𝒦' : IsCompact 𝒦')
    (hgb' : ∀ t z, g' t z ≤ Cg' ∧ (z ∉ 𝒦' → g' t z = 0))
    {b : (Fin k → Phase) → Fin k → Pos} {Wf : (Fin k → Phase) → ℝ}
    (hb : ∀ z, GoodConf I A N z → b z = intForce I N z)
    (hWf : ∀ z, GoodConf I A N z → Wf z = Wk I.geom N k Cs z) :
    ∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ∫ z, ψ z * g t z ≤ (∫ z, ψ z * g s z) + ∫ u in s..t,
          ((∫ z, (genK I.σ ψ z (b z) - Wf z * ψ z) * g u z)
            + ∑ i : Fin k, ∫ z, inner ℝ (Jreg I N k i (g' u) z)
                (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)) := by
  intro ψ hψ hψc hψ0 s t hs hst htT
  have hTt : t ≤ (T : ℝ) := htT
  have hsT : s ≤ (T : ℝ) := hst.trans htT
  have hleN : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
  have htle : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 htT
  have hsle : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hsT
  have H := hier_weak_ineq (A0 := A0) (A := A) (M := M) (Cs := Cs) hN hM0 hK hρ hCs hZ hW hsym hk T hψ hψc hψ0
    hleN htle
  have hdR : ∀ r : ℝ, 0 ≤ r → r ≤ T → muK N I.ε A0 A M Cs I.geom ν W Zr hk.le r.toNNReal
      = volume.withDensity fun z => ENNReal.ofReal (g r z) := by
    intro r hr hrT
    have := hdens r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hrT)
    rwa [Real.coe_toNNReal r hr] at this
  have hdR' : ∀ r : ℝ, 0 ≤ r → r ≤ T →
      muK N I.ε A0 A M Cs I.geom ν W Zr (Nat.succ_le_of_lt hk) r.toNNReal
        = volume.withDensity fun z => ENNReal.ofReal (g' r z) := by
    intro r hr hrT
    have := hdens' r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hrT)
    rwa [Real.coe_toNNReal r hr] at this
  have hs0 : (0 : ℝ) ≤ s := hs
  rw [hdR t (hs.trans hst) htT, hdR s hs (hsT), integral_withDensity_ofReal_eq _ (hgm t) (hg0 t) ψ,
    integral_withDensity_ofReal_eq _ (hgm s) (hg0 s) ψ] at H
  rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (hs.trans hst)] at H
  refine H.trans (le_of_eq ?_)
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hst] at hu
  have hu0 : 0 ≤ u := hs.trans hu.1
  have huT : u ≤ T := hu.2.trans htT
  beta_reduce
  rw [hdR u hu0 huT, hdR' u hu0 huT, integral_withDensity_ofReal_eq _ (hgm u) (hg0 u) _,
    Jreg_pairing I A hN k h𝒦' (hgm' u) (hg0' u) (hgb' u) (hgood' u) hψ hψc]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  by_cases hz : GoodConf I A N z
  · rw [hb z hz, hWf z hz]
  · rw [hgood u z hz]
    simp

/-- The top level `k = N` energy HI hypothesis (no flux term), from `hier_weak_ineq_top`. -/
theorem hi_energy_top {ρ : ℝ} (I : Interaction) (A0 A M Cs : ℝ) {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hM0 : 0 ≤ M) {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) (hρ : ρ = rStarE N I.ε / 2) (hCs : 0 ≤ Cs)
    {ν : Measure (UH N)} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    (hsym : ∀ π : Equiv.Perm (Fin N), (∀ i : Fin N, i.val = 0 → π i = i) →
      ν.map (fun u : UH N => ((fun i => u.1 (π i)), u.2)) = ν)
    (T : ℝ≥0) {g : ℝ → (Fin N → Phase) → ℝ}
    (hgm : ∀ t, Measurable (g t)) (hg0 : ∀ t z, 0 ≤ g t z)
    (hgood : ∀ t z, ¬ GoodConf I A N z → g t z = 0)
    (hdens : ∀ t : ℝ≥0, t ≤ T →
      muK N I.ε A0 A M Cs I.geom ν W Zr (le_refl N) t = volume.withDensity fun z => ENNReal.ofReal (g t z))
    {b : (Fin N → Phase) → Fin N → Pos} {Wf : (Fin N → Phase) → ℝ}
    (hb : ∀ z, GoodConf I A N z → b z = intForce I N z)
    (hWf : ∀ z, GoodConf I A N z → Wf z = Wk I.geom N N Cs z) :
    ∀ ψ : (Fin N → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ∫ z, ψ z * g t z ≤ (∫ z, ψ z * g s z) + ∫ u in s..t,
          ((∫ z, (genK I.σ ψ z (b z) - Wf z * ψ z) * g u z)
            + ∑ _i : Fin N, ∫ z, inner ℝ (0 : Pos)
                (gradient (fun v => ψ (Function.update z _i ((z _i).1, v))) (z _i).2)) := by
  intro ψ hψ hψc hψ0 s t hs hst htT
  have hleN : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
  have htle : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 htT
  have hH := hier_weak_ineq_top (A0 := A0) (A := A) (M := M) (Cs := Cs) hN hM0 hK hρ hCs hZ hW T hψ hψc hψ0
    hleN htle
  have hdR : ∀ r : ℝ, 0 ≤ r → r ≤ T → muK N I.ε A0 A M Cs I.geom ν W Zr (le_refl N) r.toNNReal
      = volume.withDensity fun z => ENNReal.ofReal (g r z) := by
    intro r hr hrT
    have := hdens r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hrT)
    rwa [Real.coe_toNNReal r hr] at this
  rw [hdR t (hs.trans hst) htT, hdR s hs (hst.trans htT), integral_withDensity_ofReal_eq _ (hgm t) (hg0 t) ψ,
    integral_withDensity_ofReal_eq _ (hgm s) (hg0 s) ψ] at hH
  rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (hs.trans hst)] at hH
  refine hH.trans (le_of_eq ?_)
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hst] at hu
  have hu0 : 0 ≤ u := hs.trans hu.1
  have huT : u ≤ T := hu.2.trans htT
  beta_reduce
  rw [hdR u hu0 huT, integral_withDensity_ofReal_eq _ (hgm u) (hg0 u) _]
  simp only [inner_zero_left, integral_zero, Finset.sum_const_zero, add_zero]
  congr 1
  funext z
  beta_reduce
  by_cases hz : GoodConf I A N z
  · rw [hb z hz, hWf z hz]
  · rw [hgood u z hz]
    simp

/-- `Y_k(t)` as the Bochner integral `∫ g^256 wk` when the level `k` measure has density `g`. -/
theorem Yr_eq_of_density (I : Interaction) (N : ℕ) (l0 κ : ℝ) {k : ℕ} (hk0 : 0 < k) (hkN : k ≤ N)
    (μs : (k : ℕ) → k ≤ N → ℝ≥0 → Measure (Fin k → Phase)) (t : ℝ≥0) {g : (Fin k → Phase) → ℝ}
    (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hμ : μs k hkN t = volume.withDensity fun z => ENNReal.ofReal (g z)) :
    Yr I N l0 κ μs k t = ∫ z, g z ^ (256 : ℕ) * wk I N hk0 l0 κ (t : ℝ) z := by
  unfold Yr
  rw [dif_pos ⟨hk0, hkN⟩, hμ, Ynorm_withDensity I N hk0 l0 κ (t : ℝ) hg hg0]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z => mul_nonneg (pow_nonneg (hg0 z) _) (wk_pos I N hk0 l0 κ (t : ℝ) z).le)
    (((hg.pow_const _).mul (measurable_wk I N hk0 l0 κ (t : ℝ))).aestronglyMeasurable)).symm

/-- A density bounded by `Cg` and supported in a compact set gives a finite measure. -/
theorem isFiniteMeasure_withDensity_bdd {k : ℕ} {g : (Fin k → Phase) → ℝ} {Cg : ℝ}
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) (hgb : ∀ z, g z ≤ Cg ∧ (z ∉ 𝒦 → g z = 0)) :
    IsFiniteMeasure (volume.withDensity fun z => ENNReal.ofReal (g z)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ z, ENNReal.ofReal (g z) ∂(volume : Measure (Fin k → Phase))
      ≤ ∫⁻ z, 𝒦.indicator (fun _ => ENNReal.ofReal (max Cg 0)) z ∂(volume : Measure (Fin k → Phase)) :=
    lintegral_mono fun z => by
      by_cases hz : z ∈ 𝒦
      · rw [indicator_of_mem hz]
        exact ENNReal.ofReal_le_ofReal ((hgb z).1.trans (le_max_left _ _))
      · rw [indicator_of_notMem hz, (hgb z).2 hz]
        simp
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_indicator_const h𝒦.measurableSet]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h𝒦.measure_lt_top

/-- Comparison of an interval integral with a larger integrable one, without integrability of the
smaller integrand (if it is not integrable its integral is `0 ≤ ∫ G`). -/
theorem interval_le_of_le {F G : ℝ → ℝ} {X Y s t : ℝ} (hst : s ≤ t)
    (hG0 : ∀ u ∈ Icc s t, 0 ≤ G u) (hGi : IntervalIntegrable G volume s t)
    (hE : X ≤ Y + ∫ u in s..t, F u) (hFG : ∀ u ∈ Icc s t, F u ≤ G u) :
    X - Y ≤ ∫ u in s..t, G u := by
  by_cases hF : IntervalIntegrable F volume s t
  · have := intervalIntegral.integral_mono_on hst hF hGi hFG
    linarith
  · have h0 : ∫ u in s..t, F u = 0 := intervalIntegral.integral_undef hF
    have hGnn : 0 ≤ ∫ u in s..t, G u := intervalIntegral.integral_nonneg hst hG0
    linarith

/-- The real-arithmetic step: bracket bound plus flux bound give `C k (a + a1)`. -/
theorem flux_bracket_algebra {a a1 A Fl Cb c CA C k : ℝ} (ha : 0 ≤ a) (ha1 : 0 ≤ a1) (hk : 0 ≤ k)
    (hCb : 0 ≤ Cb) (hc : 0 ≤ c) (hCA : 0 ≤ CA) (hC : Cb + c * (1 + CA) ≤ C)
    (hA : A ≤ Cb * k * a) (hFl : Fl ≤ k * (a + CA * (a + a1))) :
    A + c * Fl ≤ C * k * (a + a1) := by
  have hcF : c * Fl ≤ c * (k * (a + CA * (a + a1))) := mul_le_mul_of_nonneg_left hFl hc
  have h1 : 0 ≤ (C - (Cb + c * (1 + CA))) * (k * a) :=
    mul_nonneg (sub_nonneg.2 hC) (mul_nonneg hk ha)
  have hCcA : 0 ≤ C - c * CA := by nlinarith [mul_nonneg hc hCA]
  have h2 : 0 ≤ (C - c * CA) * (k * a1) := mul_nonneg hCcA (mul_nonneg hk ha1)
  have h3 : 0 ≤ c * CA * (k * a1) := mul_nonneg (mul_nonneg hc hCA) (mul_nonneg hk ha1)
  nlinarith [h1, h2, h3, hA, hcF]

/-- `g^256 w` is integrable for a bounded density supported in a compact set and a continuous weight. -/
theorem gpow_w_integrable {k : ℕ} {g w : (Fin k → Phase) → ℝ} {Cg : ℝ} {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hgb : ∀ z, g z ≤ Cg ∧ (z ∉ 𝒦 → g z = 0)) (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) :
    Integrable (fun z => g z ^ (256 : ℕ) * w z) := by
  obtain ⟨M, hM⟩ := h𝒦.exists_bound_of_continuousOn hw.continuousOn
  have hI : Integrable (𝒦.indicator fun _ => (max Cg 0) ^ (256 : ℕ) * max M 0) :=
    (integrableOn_const h𝒦.measure_lt_top.ne).integrable_indicator h𝒦.measurableSet
  refine hI.mono' ((hg.pow_const _).mul hw.measurable).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ 𝒦
  · rw [indicator_of_mem hz, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hg0 z) _) (hw0 z))]
    have hwM : w z ≤ max M 0 := by
      have := hM z hz
      rw [Real.norm_of_nonneg (hw0 z)] at this
      exact this.trans (le_max_left _ _)
    exact mul_le_mul (pow_le_pow_left₀ (hg0 z) ((hgb z).1.trans (le_max_left _ _)) _) hwM (hw0 z)
      (by positivity)
  · rw [indicator_of_notMem hz, (hgb z).2 hz]
    simp

/-- Measurability in time of `∫ g_u^256 w_u`, from joint measurability. -/
theorem measurable_gpow_w_time {k : ℕ} {g : ℝ → (Fin k → Phase) → ℝ} {w : ℝ → (Fin k → Phase) → ℝ}
    (hg : Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2)
    (hw : Continuous fun q : ℝ × (Fin k → Phase) => w q.1 q.2) :
    Measurable fun u : ℝ => ∫ z, g u z ^ (256 : ℕ) * w u z := by
  have hF : Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2 ^ (256 : ℕ) * w q.1 q.2 :=
    (hg.pow_const _).mul hw.measurable
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Fin k → Phase)))).measurable

/-- Upper bound for `∫ g^256 w` in terms of the box bound `M` of `w` on the support. -/
theorem gpow_w_integral_le {k : ℕ} {g w : (Fin k → Phase) → ℝ} {Cg M : ℝ} {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hgb : ∀ z, g z ≤ Cg ∧ (z ∉ 𝒦 → g z = 0)) (hw0 : ∀ z, 0 ≤ w z) (hwM : ∀ z ∈ 𝒦, w z ≤ M) :
    ∫ z, g z ^ (256 : ℕ) * w z ≤ (max Cg 0) ^ (256 : ℕ) * max M 0 * (volume 𝒦).toReal := by
  have hI : Integrable (𝒦.indicator fun _ => (max Cg 0) ^ (256 : ℕ) * max M 0) :=
    (integrableOn_const h𝒦.measure_lt_top.ne).integrable_indicator h𝒦.measurableSet
  have hle : ∫ z, g z ^ (256 : ℕ) * w z ≤ ∫ z, 𝒦.indicator (fun _ => (max Cg 0) ^ (256 : ℕ) * max M 0) z := by
    refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (pow_nonneg (hg0 z) _) (hw0 z)) hI
      (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ 𝒦
    · rw [indicator_of_mem hz]
      exact mul_le_mul (pow_le_pow_left₀ (hg0 z) ((hgb z).1.trans (le_max_left _ _)) _)
        ((hwM z hz).trans (le_max_left _ _)) (hw0 z) (by positivity)
    · beta_reduce
      rw [indicator_of_notMem hz, (hgb z).2 hz]
      simp
  refine hle.trans (le_of_eq ?_)
  rw [integral_indicator h𝒦.measurableSet, setIntegral_const, smul_eq_mul]
  unfold Measure.real
  ring

/-- An integral of `f` bounded pointwise by `c * B` with `B ≥ 0` integrable: `∫ f ≤ c ∫ B`. -/
theorem integral_le_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f B : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hBi : Integrable B μ) (hB0 : ∀ z, 0 ≤ B z) (hfB : ∀ z, f z ≤ c * B z) :
    ∫ z, f z ∂μ ≤ c * ∫ z, B z ∂μ := by
  by_cases hf : Integrable f μ
  · rw [← integral_const_mul]
    exact integral_mono hf (hBi.const_mul c) hfB
  · rw [integral_undef hf]
    exact mul_nonneg hc (integral_nonneg hB0)

set_option maxHeartbeats 1000000 in
/-- **Level core.** Energy inequality for one level `k ≤ N`, with the bracket and flux bounds as
hypotheses. The conclusion is the differential inequality for `Ik(u) = ∫ g_u^256 w_u`. -/
theorem Yineq_core {N : ℕ} [NeZero N] (I : Interaction) (A Cs l0 κ : ℝ) (hl0 : 0 < l0) (hκ0 : 0 < κ)
    (hCs0 : 0 ≤ Cs) {k : ℕ} (hk0 : 0 < k) (hkN : k ≤ N) (T : ℝ≥0)
    {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt)
    {g : ℝ → (Fin k → Phase) → ℝ} (hg : Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2)
    (hg0 : ∀ t z, 0 ≤ g t z) {Cg : ℝ} {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦)
    (hgb : ∀ t z, g t z ≤ Cg ∧ (z ∉ 𝒦 → g t z = 0))
    (hgood : ∀ t z, ¬ GoodConf I A N z → g t z = 0)
    {gt : Pos → ℝ} (hgt : ContDiff ℝ (⊤ : ℕ∞) gt)
    (hgt_eq : ∀ x, rStarE N I.ε / 2 ≤ Metric.infDist x I.geom.periods → gt x = I.g x)
    {Cb : ℝ} (hCb0 : 0 ≤ Cb)
    (hCb : ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ z : Fin k → Phase, GoodConf I A N z →
      (fderiv ℝ (fun r : ℝ => wReg I.geom gt N hk0 l0 κ r z) t 1 + (∑ i : Fin k,
          (inner ℝ (z i).2 (gradient (fun x => wReg I.geom gt N hk0 l0 κ t (Function.update z i (x, (z i).2))) (z i).1)
          + inner ℝ (intForce I N z i) (gradient (fun v => wReg I.geom gt N hk0 l0 κ t (Function.update z i ((z i).1, v))) (z i).2)
          + I.σ * Laplacian.laplacian (fun v => wReg I.geom gt N hk0 l0 κ t (Function.update z i ((z i).1, v))) (z i).2)))
            / wReg I.geom gt N hk0 l0 κ t z
        + (256 / 2) * ∑ i : Fin k,
            ‖gradient (fun v => Real.log (wReg I.geom gt N hk0 l0 κ t (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
        - 256 * Wk I.geom N k Cs z ≤ Cb * k)
    {b : (Fin k → Phase) → Fin k → Pos} {Lb : NNReal} (hbL : LipschitzWith Lb b)
    (hbx : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b z = b z')
    (hb : ∀ z, GoodConf I A N z → b z = intForce I N z)
    {Wf : (Fin k → Phase) → ℝ} (hWm : Measurable Wf) (hW0 : ∀ z, 0 ≤ Wf z) {CW : ℝ} (hWb : ∀ z, Wf z ≤ CW)
    (hWf : ∀ z, GoodConf I A N z → Wf z = Wk I.geom N k Cs z)
    {J : ℝ → Fin k → (Fin k → Phase) → Pos} (hJ : ∀ i, Measurable fun q : ℝ × (Fin k → Phase) => J q.1 i q.2)
    (hJp : ∀ i, ∃ CJ : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∫⁻ z, (‖J t i z‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal CJ)
    (HI : ∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ∫ z, ψ z * g t z ≤ (∫ z, ψ z * g s z) + ∫ u in s..t,
          ((∫ z, (genK I.σ ψ z (b z) - Wf z * ψ z) * g u z)
            + ∑ i : Fin k, ∫ z, inner ℝ (J u i z)
                (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)))
    {Y1 : ℝ → ℝ} (hY1 : ∀ a c : ℝ, IntervalIntegrable Y1 volume a c) (hY1nn : ∀ u, 0 ≤ Y1 u)
    {CA : ℝ} (hCA : 0 ≤ CA)
    (hFl : ∀ u : ℝ, 0 ≤ u → u ≤ T →
      ∑ i : Fin k, ∫ z, g u z ^ (254 : ℕ) * ‖J u i z‖ ^ (2 : ℕ) * wReg I.geom gt N hk0 l0 κ u z
        ≤ (k : ℝ) * ((∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z)
          + CA * ((∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z) + Y1 u)))
    {C : ℝ} (hC : Cb + (256 * 255 / (2 * I.σ) + 256 / 2) * (1 + CA) ≤ C) (hσ : 0 < I.σ) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      (∫ z, g t z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ t z)
        - (∫ z, g s z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ s z)
        ≤ ∫ u in s..t, C * k * ((∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z) + Y1 u) := by
  intro s t hs hst htT
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
  have hwc : Continuous fun q : ℝ × (Fin k → Phase) => wReg I.geom gt N hk0 l0 κ q.1 q.2 :=
    (wReg_contDiff I.geom hgt N hk0 l0 κ).continuous
  have hw : ContDiff ℝ 2 fun q : ℝ × (Fin k → Phase) => wReg I.geom gt N hk0 l0 κ q.1 q.2 :=
    wReg_contDiff I.geom hgt N hk0 l0 κ
  have hw0 : ∀ t z, 0 < wReg I.geom gt N hk0 l0 κ t z := fun t z => wReg_pos I.geom gt N hk0 l0 κ t z
  have hgb' : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, g t z ≤ Cg := fun t _ z => (hgb t z).1
  have hgs' : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, z ∉ 𝒦 → g t z = 0 := fun t _ z hz => (hgb t z).2 hz
  have hE := energy_inequality I.σ hσ b hbL hbx Wf hWm hW0 hWb J hJ g hg hg0 hT0 𝒦 h𝒦 hgb' hgs'
    (fun t z => wReg I.geom gt N hk0 l0 κ t z) hw hw0 hJp HI s t hs hst htT
  beta_reduce at hE
  have hgu : ∀ u : ℝ, Measurable fun z => g u z := fun u => hg.comp measurable_prodMk_left
  have hpair : ∀ u : ℝ, Continuous fun z : Fin k → Phase => ((u, z) : ℝ × (Fin k → Phase)) :=
    fun u => Continuous.prodMk continuous_const continuous_id
  have hwz : ∀ u : ℝ, Continuous fun z => wReg I.geom gt N hk0 l0 κ u z := fun u => by
    have h := hwc.comp (hpair u)
    simp only [Function.comp_def] at h
    exact h
  have hIk0 : ∀ u z, 0 ≤ g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z :=
    fun u z => mul_nonneg (pow_nonneg (hg0 u z) _) (hw0 u z).le
  have hIkNN : ∀ u, 0 ≤ ∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z :=
    fun u => integral_nonneg fun z => hIk0 u z
  have hIkm : Measurable fun u : ℝ => ∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z :=
    measurable_gpow_w_time (w := fun t z => wReg I.geom gt N hk0 l0 κ t z) hg hwc
  obtain ⟨M, hM0, hM⟩ := bound_on_box
    (Φ := fun q : ℝ × (Fin k → Phase) => wReg I.geom gt N hk0 l0 κ q.1 q.2) hwc 0 (T : ℝ) 𝒦 h𝒦
  have hIkb : ∀ u ∈ Icc (0 : ℝ) T, ∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z
      ≤ (max Cg 0) ^ (256 : ℕ) * max M 0 * (volume 𝒦).toReal := fun u hu =>
    gpow_w_integral_le (w := fun z => wReg I.geom gt N hk0 l0 κ u z) h𝒦 (hgu u)
      (fun z => hg0 u z) (fun z => hgb u z) (fun z => (hw0 u z).le)
      (fun z hz => le_trans (le_abs_self _) (hM u hu z hz))
  have hIkint : IntervalIntegrable (fun u : ℝ => ∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z)
      volume s t := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => (max Cg 0) ^ (256 : ℕ) * max M 0 * (volume 𝒦).toReal)
      intervalIntegrable_const hIkm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc (fun u hu => ?_)
    rw [Set.uIoc_of_le hst] at hu
    have hu0 : 0 ≤ u := hs.trans hu.1.le
    beta_reduce
    rw [Real.norm_of_nonneg (hIkNN u)]
    exact hIkb u ⟨hu0, hu.2.trans htT⟩
  have hc0 : 0 ≤ 256 * 255 / (2 * I.σ) + 256 / 2 := by
    have := div_nonneg (by norm_num : (0 : ℝ) ≤ 256 * 255) (by linarith : (0 : ℝ) ≤ 2 * I.σ)
    linarith
  have hC0 : 0 ≤ C := by
    have := mul_nonneg hc0 (by linarith : (0 : ℝ) ≤ 1 + CA)
    linarith
  have hG0 : ∀ u ∈ Icc s t, 0 ≤ C * k * ((∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z) + Y1 u) :=
    fun u _ => mul_nonneg (mul_nonneg hC0 (Nat.cast_nonneg k)) (add_nonneg (hIkNN u) (hY1nn u))
  have hGi : IntervalIntegrable
      (fun u : ℝ => C * k * ((∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z) + Y1 u)) volume s t :=
    (hIkint.add (hY1 s t)).const_mul _
  refine interval_le_of_le hst hG0 hGi hE ?_
  intro u hu
  have hu0 : 0 ≤ u := hs.trans hu.1
  have huT : u ≤ (T : ℝ) := hu.2.trans htT
  have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hcb : (0 : ℝ) ≤ Cb * (k : ℝ) := mul_nonneg hCb0 hkn
  have hBi : Integrable (fun z => g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z) :=
    gpow_w_integrable h𝒦 (hgu u) (fun z => hg0 u z) (fun z => hgb u z) (hwz u) (fun z => (hw0 u z).le)
  refine le_trans (add_le_add (integral_le_const_mul hcb hBi (fun z => hIk0 u z) ?_)
    (mul_le_mul_of_nonneg_left (hFl u hu0 huT) hc0)) ?_
  · intro z
    beta_reduce
    by_cases hz : GoodConf I A N z
    · have hbr := hCb u hu0 huT z hz
      rw [hb z hz, hWf z hz]
      have hBnn := hIk0 u z
      calc _ ≤ g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z * ((Cb : ℝ) * k) :=
            mul_le_mul_of_nonneg_left (by linarith [hbr]) hBnn
        _ = _ := by ring
    · rw [hgood u z hz]
      simp
  · beta_reduce
    have hIku := hIkNN u
    have hY := hY1nn u
    have hcCA : 0 ≤ (256 * 255 / (2 * I.σ) + 256 / 2) * CA := mul_nonneg hc0 hCA
    have ecc : (256 * 255 / (2 * I.σ) + 256 / 2) * (1 + CA)
        = (256 * 255 / (2 * I.σ) + 256 / 2) + (256 * 255 / (2 * I.σ) + 256 / 2) * CA := by ring
    have hC1 : 0 ≤ C - (Cb + (256 * 255 / (2 * I.σ) + 256 / 2) * (1 + CA)) := sub_nonneg.2 hC
    have hC2 : 0 ≤ C - (256 * 255 / (2 * I.σ) + 256 / 2) * CA := by
      linarith [hC, ecc, hCb0, hc0, hcCA]
    have key : C * k * (((∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z)) + Y1 u)
        - (Cb * k * (∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z)
          + (256 * 255 / (2 * I.σ) + 256 / 2) * ((k : ℝ) * ((∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z)
            + CA * ((∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z) + Y1 u))))
        = (C - (Cb + (256 * 255 / (2 * I.σ) + 256 / 2) * (1 + CA)))
            * ((k : ℝ) * (∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z))
          + (C - (256 * 255 / (2 * I.σ) + 256 / 2) * CA) * ((k : ℝ) * Y1 u) := by ring
    have hP := mul_nonneg hC1 (mul_nonneg hkn hIku)
    have hQ := mul_nonneg hC2 (mul_nonneg hkn hY)
    linarith [key, hP, hQ]

/-- `Yr` at a level `1 ≤ k ≤ N` is the real part of the `Ynorm` of the level measure. -/
theorem Yr_eq_toReal (I : Interaction) (N : ℕ) (l0 κ : ℝ) {k : ℕ} (hk0 : 0 < k) (hkN : k ≤ N)
    (μs : (k : ℕ) → k ≤ N → ℝ≥0 → Measure (Fin k → Phase)) (t : ℝ≥0) :
    Yr I N l0 κ μs k t = (Ynorm I N hk0 l0 κ t (μs k hkN t)).toReal := by
  unfold Yr
  rw [dif_pos ⟨hk0, hkN⟩]

/-- `Yr` vanishes above level `N`. -/
theorem Yr_of_lt (I : Interaction) (N : ℕ) (l0 κ : ℝ) {k : ℕ} (hkN : N < k)
    (μs : (k : ℕ) → k ≤ N → ℝ≥0 → Measure (Fin k → Phase)) (t : ℝ≥0) :
    Yr I N l0 κ μs k t = 0 := by
  unfold Yr
  rw [dif_neg (fun h => absurd h.2 (not_le.2 hkN))]

/-- `Yr` is nonnegative. -/
theorem Yr_nonneg (I : Interaction) (N : ℕ) (l0 κ : ℝ) {k : ℕ}
    (μs : (k : ℕ) → k ≤ N → ℝ≥0 → Measure (Fin k → Phase)) (t : ℝ≥0) :
    0 ≤ Yr I N l0 κ μs k t := by
  unfold Yr
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- On a good configuration the regularised weight equals the true weight `wk`. -/
theorem wReg_eq_wk_of_good (I : Interaction) (A : ℝ) {N : ℕ} (hN : 2 ≤ N) {ρ : ℝ}
    (hρ : ρ = rStarE N I.ε / 2) {gt : Pos → ℝ}
    (hgt : ∀ x, ρ ≤ Metric.infDist x I.geom.periods → gt x = I.g x)
    {k : ℕ} (hk0 : 0 < k) (l0 κ t : ℝ) {z : Fin k → Phase} (hz : GoodConf I A N z) :
    wReg I.geom gt N hk0 l0 κ t z = wk I N hk0 l0 κ t z := by
  refine wReg_eq I hgt N hk0 l0 κ t ?_
  intro i j hij
  have h := hz.1 i j hij
  have hpos := rStarE_pos N hN I.ε
  rw [hρ]
  linarith

/-- Integral of `g^256 wReg` equals integral of `g^256 wk` for a density vanishing off good configurations. -/
theorem integral_wReg_eq_wk (I : Interaction) (A : ℝ) {N : ℕ} (hN : 2 ≤ N) {ρ : ℝ}
    (hρ : ρ = rStarE N I.ε / 2) {gt : Pos → ℝ}
    (hgt : ∀ x, ρ ≤ Metric.infDist x I.geom.periods → gt x = I.g x)
    {k : ℕ} (hk0 : 0 < k) (l0 κ t : ℝ) {g : (Fin k → Phase) → ℝ}
    (hgood : ∀ z, ¬ GoodConf I A N z → g z = 0) :
    ∫ z, g z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ t z
      = ∫ z, g z ^ (256 : ℕ) * wk I N hk0 l0 κ t z := by
  congr 1
  funext z
  by_cases hz : GoodConf I A N z
  · rw [wReg_eq_wk_of_good I A hN hρ hgt hk0 l0 κ t hz]
  · rw [hgood z hz]
    simp

/-- Lintegral of a bounded function supported in a compact set, raised to the power `256`. -/
theorem lint_pow_le_indicator {k : ℕ} {J : (Fin k → Phase) → Pos} {B : ℝ} {K : Set (Fin k → Phase)}
    (hK : IsCompact K) (hB : ∀ z, ‖J z‖ ≤ B) (hJ0 : ∀ z, z ∉ K → J z = 0) :
    ∫⁻ z, (‖J z‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal (B ^ (256 : ℕ) * (volume K).toReal) := by
  have hpt : ∀ z, (‖J z‖₊ : ℝ≥0∞) ^ (256 : ℝ)
      ≤ K.indicator (fun _ => ENNReal.ofReal (B ^ (256 : ℕ))) z := by
    intro z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
      have e := ofReal_norm_pow_mul_eq (J z) 1
      rw [mul_one, ENNReal.ofReal_one, mul_one] at e
      rw [← e]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hB z) 256)
    · rw [indicator_of_notMem hz, hJ0 z hz]
      simp
  calc ∫⁻ z, (‖J z‖₊ : ℝ≥0∞) ^ (256 : ℝ)
      ≤ ∫⁻ z, K.indicator (fun _ => ENNReal.ofReal (B ^ (256 : ℕ))) z := lintegral_mono hpt
    _ = ENNReal.ofReal (B ^ (256 : ℕ)) * volume K := lintegral_indicator_const hK.measurableSet _
    _ = ENNReal.ofReal (B ^ (256 : ℕ) * (volume K).toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK.measure_lt_top.ne]

set_option maxHeartbeats 1000000 in
/-- **Level `k < N`.** The differential inequality between times `s ≤ t ≤ T` for the level-`k`
quantity `Yr`, obtained from the energy inequality with the joint densities of levels `k` and `k+1`. -/
theorem Yineq_level_lt {ρ : ℝ} (I : Interaction) (A0 A M Cs l0 κ : ℝ) (hl0 : 0 < l0) (hκ0 : 0 < κ)
    (hCs0 : 0 ≤ Cs) (hM0 : 0 ≤ M) {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) (hρ : ρ = rStarE N I.ε / 2)
    {ν : Measure (UH N)} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    (hsym : ∀ π : Equiv.Perm (Fin N), (∀ i : Fin N, i.val = 0 → π i = i) →
      ν.map (fun u : UH N => ((fun i => u.1 (π i)), u.2)) = ν)
    {μN : Measure (Config N)} {Λ' ρ0 : ℝ} (hμN : μN ≤ ENNReal.ofReal Λ' • (volume : Measure (Config N)))
    (hν : ν = nuH I N μN ρ0)
    {T : ℝ≥0} (hT : (T : ℝ) ≤ Real.log 2 / κ)
    {k : ℕ} (hk0 : 0 < k) (hkN : k < N)
    {CY : ℝ} (hCY0 : 0 ≤ CY)
    (hYb : ∀ j : ℕ, ∀ (hj0 : 0 < j) (hjN : j ≤ N),
      (Measurable fun t : ℝ => Ynorm I N hj0 l0 κ (min t T).toNNReal
          (muK N I.ε A0 A M Cs I.geom ν W Zr hjN (min t T).toNNReal)) ∧
      ∀ t : ℝ≥0, t ≤ T → Ynorm I N hj0 l0 κ t (muK N I.ε A0 A M Cs I.geom ν W Zr hjN t) ≤ ENNReal.ofReal CY)
    {CA : ℝ} (hCA0 : 0 ≤ CA)
    (hfl : ∀ t : ℝ≥0, t ≤ T → ∀ i : Fin k,
      LpW I N hk0 l0 κ t (Jflux I N k i (muK N I.ε A0 A M Cs I.geom ν W Zr (Nat.succ_le_of_lt hkN) t))
        ≤ ENNReal.ofReal CA * (Ynorm I N hk0 l0 κ t (muK N I.ε A0 A M Cs I.geom ν W Zr hkN.le t)
          + Ynorm I N (Nat.succ_pos k) l0 κ t (muK N I.ε A0 A M Cs I.geom ν W Zr (Nat.succ_le_of_lt hkN) t)))
    {Cb : ℝ} (hCb0 : 0 ≤ Cb)
    (hBr : ∀ (gt : Pos → ℝ), ContDiff ℝ (⊤ : ℕ∞) gt →
      (∀ x, rStarE N I.ε / 2 ≤ Metric.infDist x I.geom.periods → gt x = I.g x) →
      ∀ (t : ℝ), 0 ≤ t → t ≤ T → ∀ z : Fin k → Phase, GoodConf I A N z →
        (fderiv ℝ (fun r : ℝ => wReg I.geom gt N hk0 l0 κ r z) t 1 + (∑ i : Fin k,
            (inner ℝ (z i).2 (gradient (fun x => wReg I.geom gt N hk0 l0 κ t (Function.update z i (x, (z i).2))) (z i).1)
            + inner ℝ (intForce I N z i) (gradient (fun v => wReg I.geom gt N hk0 l0 κ t (Function.update z i ((z i).1, v))) (z i).2)
            + I.σ * Laplacian.laplacian (fun v => wReg I.geom gt N hk0 l0 κ t (Function.update z i ((z i).1, v))) (z i).2)))
              / wReg I.geom gt N hk0 l0 κ t z
          + (256 / 2) * ∑ i : Fin k,
              ‖gradient (fun v => Real.log (wReg I.geom gt N hk0 l0 κ t (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
          - 256 * Wk I.geom N k Cs z ≤ Cb * k)
    {C : ℝ} (hC : Cb + (256 * 255 / (2 * I.σ) + 256 / 2) * (1 + CA) ≤ C)
    (s t : ℝ≥0) (hst : s ≤ t) (htT : t ≤ T) :
    Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) k t
      - Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) k s
      ≤ ∫ u in (s : ℝ)..(t : ℝ), C * k *
          (Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) k u.toNNReal
            + Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) (k + 1) u.toNNReal) := by
  have hN0 : 0 < N := by omega
  have hrS : 0 < rStarE N I.ε := rStarE_pos N hN I.ε
  have hρpos : 0 < ρ := by rw [hρ]; exact div_pos hrS two_pos
  have hk1N : k + 1 ≤ N := Nat.succ_le_of_lt hkN
  have hkN' : k ≤ N := hkN.le
  obtain ⟨g, hgm, hg0, ⟨Cg, 𝒦, h𝒦, hgb⟩, hgood, hdens⟩ :=
    exists_joint_density I N A0 A M Cs hCs0 hK hW hZ hμN hν hkN' T
  obtain ⟨g', hgm', hg0', ⟨Cg', 𝒦', h𝒦', hgb'⟩, hgood', hdens'⟩ :=
    exists_joint_density I N A0 A M Cs hCs0 hK hW hZ hμN hν hk1N T
  obtain ⟨gt, hgtc, hgt⟩ := exists_regPot I hρpos
  have hgtA : ∀ x, rStarE N I.ε / 2 ≤ Metric.infDist x I.geom.periods → gt x = I.g x := by
    rw [← hρ]; exact hgt
  have hgm_s : ∀ u : ℝ, Measurable (g u) := fun u => hgm.comp measurable_prodMk_left
  have hgm_s' : ∀ u : ℝ, Measurable (g' u) := fun u => hgm'.comp measurable_prodMk_left
  have hJm : ∀ i : Fin k, Measurable fun q : ℝ × (Fin k → Phase) => Jreg I N k i (g' q.1) q.2 :=
    fun i => Jreg_measurable I N k i hgm'
  have hwc : Continuous fun q : ℝ × (Fin k → Phase) => wReg I.geom gt N hk0 l0 κ q.1 q.2 :=
    (wReg_contDiff I.geom hgtc N hk0 l0 κ).continuous
  have hpair : ∀ u : ℝ, Continuous fun z : Fin k → Phase => ((u, z) : ℝ × (Fin k → Phase)) :=
    fun u => Continuous.prodMk continuous_const continuous_id
  have hwz : ∀ u : ℝ, Continuous fun z => wReg I.geom gt N hk0 l0 κ u z := fun u => by
    have h := hwc.comp (hpair u)
    simp only [Function.comp_def] at h
    exact h
  obtain ⟨L, hL⟩ := hK.lip
  obtain ⟨CW, hCW⟩ : ∃ CW : ℝ, CW = Cs * ((k : ℝ) * k) * ((N : ℝ) * rStarE N I.ε)⁻¹ := ⟨_, rfl⟩
  have hCW0 : 0 ≤ CW := by
    rw [hCW]
    exact mul_nonneg (mul_nonneg hCs0 (by positivity))
      (inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg N) hrS.le))
  have hWm : Measurable fun z : Fin k → Phase => min (Wk I.geom N k Cs z) CW :=
    (measurable_Wk_fin I.geom N k Cs).min measurable_const
  have hW0 : ∀ z : Fin k → Phase, 0 ≤ min (Wk I.geom N k Cs z) CW :=
    fun z => le_min (Wk_fin_nonneg I.geom N k hCs0 z) hCW0
  have hWb : ∀ z : Fin k → Phase, min (Wk I.geom N k Cs z) CW ≤ CW := fun z => min_le_right _ _
  have hWf : ∀ z : Fin k → Phase, GoodConf I A N z → min (Wk I.geom N k Cs z) CW = Wk I.geom N k Cs z := by
    intro z hz
    apply min_eq_left
    rw [hCW]
    exact Wk_le_good_fin I A N k hN0 hrS Cs hCs0 hz
  have hbx : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → bReg N Kt z = bReg N Kt z' := by
    intro z z' h
    funext i
    unfold bReg
    simp only [h]
  have hb : ∀ z : Fin k → Phase, GoodConf I A N z → bReg N Kt z = intForce I N z :=
    fun z hz => bReg_eq_intForce I A N hK hρ hrS hz
  have hbL := bReg_lipschitz N (by omega) hL k
  have HI := hi_energy_lt I A0 A M Cs hN hM0 hK hρ hCs0 hW hZ hsym hkN T hgm_s hg0 hgood hdens
    hgm_s' hg0' hgood' hdens' h𝒦' hgb' (b := bReg N Kt) (Wf := fun z => min (Wk I.geom N k Cs z) CW)
    hb hWf
  obtain ⟨B, 𝒦J, h𝒦J, hJB⟩ := Jreg_bdd I A hN k (Cg := Cg') h𝒦'
  have hJp : ∀ i : Fin k, ∃ CJ : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ z, (‖Jreg I N k i (g' t) z‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal CJ := by
    intro i
    refine ⟨B ^ (256 : ℕ) * (volume 𝒦J).toReal, fun t _ => ?_⟩
    exact lint_pow_le_indicator (J := fun z => Jreg I N k i (g' t) z) h𝒦J
      (fun z => (hJB (g' t) (hgm_s' t) (hg0' t) (hgb' t) (hgood' t) i z).1)
      (fun z hz => (hJB (g' t) (hgm_s' t) (hg0' t) (hgb' t) (hgood' t) i z).2 hz)
  have hwG : ∀ u : ℝ, ∀ z : Fin k → Phase, 0 < g u z → wReg I.geom gt N hk0 l0 κ u z = wk I N hk0 l0 κ u z := by
    intro u z hz
    apply wReg_eq_wk_of_good I A hN hρ hgt hk0 l0 κ u
    by_contra hc
    exact hz.ne' (hgood u z hc)
  -- identification of the level-k and level-(k+1) norms with the density integrals
  have hE1 : ∀ u : ℝ, 0 ≤ u → u ≤ T →
      (Ynorm I N hk0 l0 κ u (volume.withDensity fun z => ENNReal.ofReal (g u z))).toReal
        = ∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z := by
    intro u hu0 huT
    have hut : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu0
    have htT' : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 huT
    have h1 := Yr_eq_toReal I N l0 κ hk0 hkN' (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) u.toNNReal
    have h2 := Yr_eq_of_density I N l0 κ hk0 hkN' (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t)
      u.toNNReal (hgm_s _) (hg0 _) (hdens _ htT')
    beta_reduce at h1 h2
    rw [hdens _ htT', hut] at h1
    rw [hut] at h2
    rw [← h1, h2]
    exact (integral_wReg_eq_wk I A hN hρ hgt hk0 l0 κ u (hgood u)).symm
  have hE2 : ∀ u : ℝ, 0 ≤ u → u ≤ T →
      (Ynorm I N (Nat.succ_pos k) l0 κ u (volume.withDensity fun z => ENNReal.ofReal (g' u z))).toReal
        = Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) (k + 1) (min u T).toNNReal := by
    intro u hu0 huT
    have hut : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu0
    have htT' : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 huT
    have hmin : (min u (T : ℝ)).toNNReal = u.toNNReal := by rw [min_eq_left huT]
    rw [hmin, Yr_eq_toReal I N l0 κ (Nat.succ_pos k) hk1N (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t)]
    beta_reduce
    rw [hdens' _ htT', hut]
  -- bounds on the level-(k+1) quantity
  have hY1eq : ∀ u : ℝ, Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) (k + 1)
      (min u T).toNNReal = (Ynorm I N (Nat.succ_pos k) l0 κ (min u T).toNNReal
        (muK N I.ε A0 A M Cs I.geom ν W Zr hk1N (min u T).toNNReal)).toReal :=
    fun u => Yr_eq_toReal I N l0 κ (Nat.succ_pos k) hk1N _ _
  have hY1m : Measurable fun u : ℝ => Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t)
      (k + 1) (min u T).toNNReal := by
    simp only [hY1eq]
    exact (hYb (k + 1) (Nat.succ_pos k) hk1N).1.ennreal_toReal
  have hY1b : ∀ u : ℝ, |Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t)
      (k + 1) (min u T).toNNReal| ≤ CY := by
    intro u
    rw [abs_of_nonneg (Yr_nonneg I N l0 κ _ _), hY1eq]
    exact ENNReal.toReal_le_of_le_ofReal hCY0
      ((hYb (k + 1) (Nat.succ_pos k) hk1N).2 _ (Real.toNNReal_le_iff_le_coe.2 (min_le_right _ _)))
  have hY1nn : ∀ u : ℝ, 0 ≤ Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t)
      (k + 1) (min u T).toNNReal := fun u => Yr_nonneg I N l0 κ _ _
  -- the flux hypothesis of the core inequality
  have hFl : ∀ u : ℝ, 0 ≤ u → u ≤ T →
      ∑ i : Fin k, ∫ z, g u z ^ (254 : ℕ) * ‖Jreg I N k i (g' u) z‖ ^ (2 : ℕ) * wReg I.geom gt N hk0 l0 κ u z
        ≤ (k : ℝ) * ((∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z)
          + CA * ((∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z)
            + Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) (k + 1) (min u T).toNNReal)) := by
    intro u hu0 huT
    have hut : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu0
    have htT' : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 huT
    have hfl' : ∀ i : Fin k, LpW I N hk0 l0 κ u (Jflux I N k i (volume.withDensity fun z => ENNReal.ofReal (g' u z)))
        ≤ ENNReal.ofReal CA * (Ynorm I N hk0 l0 κ u (volume.withDensity fun z => ENNReal.ofReal (g u z))
          + Ynorm I N (Nat.succ_pos k) l0 κ u (volume.withDensity fun z => ENNReal.ofReal (g' u z))) := by
      intro i
      have h := hfl u.toNNReal htT' i
      rw [hdens' _ htT', hdens _ htT', hut] at h
      exact h
    have hY : Ynorm I N hk0 l0 κ u (volume.withDensity fun z => ENNReal.ofReal (g u z)) ≠ ⊤ := by
      have h := (hYb k hk0 hkN').2 u.toNNReal htT'
      rw [hdens _ htT', hut] at h
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    have hY1' : Ynorm I N (Nat.succ_pos k) l0 κ u (volume.withDensity fun z => ENNReal.ofReal (g' u z)) ≠ ⊤ := by
      have h := (hYb (k + 1) (Nat.succ_pos k) hk1N).2 u.toNNReal htT'
      rw [hdens' _ htT', hut] at h
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    have hFT := flux_term_density I N A l0 κ u hk0 (hgm_s u) (hg0 u) (hgm_s' u) (hg0' u)
      (isFiniteMeasure_withDensity_bdd h𝒦' (hgb' u))
      (wr := fun z => wReg I.geom gt N hk0 l0 κ u z) ((hwz u).measurable) (fun z => (wReg_pos I.geom gt N hk0 l0 κ u z).le)
      (fun z hz => hwG u z hz) hCA0 hfl' hY hY1'
    rw [hE1 u hu0 huT, hE2 u hu0 huT] at hFT
    beta_reduce at hFT
    exact hFT
  -- the core inequality
  have hcore := Yineq_core I A Cs l0 κ hl0 hκ0 hCs0 hk0 hkN' T hK hgm hg0 h𝒦 hgb hgood hgtc hgtA hCb0
    (hBr gt hgtc hgtA) hbL hbx hb hWm hW0 hWb hWf (J := fun u i z => Jreg I N k i (g' u) z) hJm hJp HI
    (Y1 := fun u => Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) (k + 1) (min u T).toNNReal)
    (fun a c => intervalIntegrable_of_bdd hY1m hY1b a c) hY1nn hCA0 hFl hC I.σ_pos
  -- conversion back to `Yr`
  have hYt := hE1 (t : ℝ) (by positivity) (by exact_mod_cast htT)
  have hYs := hE1 (s : ℝ) (by positivity) (by exact_mod_cast (hst.trans htT))
  have hYkt : ∀ u : ℝ, 0 ≤ u → u ≤ T →
      Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) k u.toNNReal
        = ∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z := by
    intro u hu0 huT
    have hut : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu0
    have htT' : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 huT
    have h2 := Yr_eq_of_density I N l0 κ hk0 hkN' (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t)
      u.toNNReal (hgm_s _) (hg0 _) (hdens _ htT')
    beta_reduce at h2
    rw [hut] at h2
    rw [h2]
    exact (integral_wReg_eq_wk I A hN hρ hgt hk0 l0 κ u (hgood u)).symm
  have hEq : Set.EqOn
      (fun u : ℝ => C * k * (Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) k u.toNNReal
          + Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) (k + 1) u.toNNReal))
      (fun u : ℝ => C * k * ((∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z)
          + Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) (k + 1) (min u T).toNNReal))
      (Set.uIcc (s : ℝ) (t : ℝ)) := by
    intro u hu
    rw [Set.uIcc_of_le (by exact_mod_cast hst)] at hu
    have hu0 : 0 ≤ u := le_trans s.2 hu.1
    have huT : u ≤ (T : ℝ) := le_trans hu.2 (by exact_mod_cast htT)
    beta_reduce
    rw [hYkt u hu0 huT, min_eq_left huT]
  have hfin := hcore (s : ℝ) (t : ℝ) s.2 (by exact_mod_cast hst) (by exact_mod_cast htT)
  have hYt2 := hYkt (t : ℝ) t.2 (by exact_mod_cast htT)
  have hYs2 := hYkt (s : ℝ) s.2 (by exact_mod_cast (hst.trans htT))
  rw [Real.toNNReal_coe] at hYt2 hYs2
  rw [intervalIntegral.integral_congr hEq, hYt2, hYs2]
  exact hfin

set_option maxHeartbeats 1000000 in
/-- **Level `k = N`.** The top level has no flux term: the drift energy identity applies with `J = 0`
and `Yr (N+1) = 0`. -/
theorem Yineq_level_top {ρ : ℝ} (I : Interaction) (A0 A M Cs l0 κ : ℝ) (hl0 : 0 < l0) (hκ0 : 0 < κ)
    (hCs0 : 0 ≤ Cs) (hM0 : 0 ≤ M) {N : ℕ} [NeZero N] (hN : 2 ≤ N) (hk0 : 0 < N)
    {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) (hρ : ρ = rStarE N I.ε / 2)
    {ν : Measure (UH N)} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    (hsym : ∀ π : Equiv.Perm (Fin N), (∀ i : Fin N, i.val = 0 → π i = i) →
      ν.map (fun u : UH N => ((fun i => u.1 (π i)), u.2)) = ν)
    {μN : Measure (Config N)} {Λ' ρ0 : ℝ} (hμN : μN ≤ ENNReal.ofReal Λ' • (volume : Measure (Config N)))
    (hν : ν = nuH I N μN ρ0)
    {T : ℝ≥0}
    {Cb : ℝ} (hCb0 : 0 ≤ Cb)
    (hBr : ∀ (gt : Pos → ℝ), ContDiff ℝ (⊤ : ℕ∞) gt →
      (∀ x, rStarE N I.ε / 2 ≤ Metric.infDist x I.geom.periods → gt x = I.g x) →
      ∀ (t : ℝ), 0 ≤ t → t ≤ T → ∀ z : Fin N → Phase, GoodConf I A N z →
        (fderiv ℝ (fun r : ℝ => wReg I.geom gt N hk0 l0 κ r z) t 1 + (∑ i : Fin N,
            (inner ℝ (z i).2 (gradient (fun x => wReg I.geom gt N hk0 l0 κ t (Function.update z i (x, (z i).2))) (z i).1)
            + inner ℝ (intForce I N z i) (gradient (fun v => wReg I.geom gt N hk0 l0 κ t (Function.update z i ((z i).1, v))) (z i).2)
            + I.σ * Laplacian.laplacian (fun v => wReg I.geom gt N hk0 l0 κ t (Function.update z i ((z i).1, v))) (z i).2)))
              / wReg I.geom gt N hk0 l0 κ t z
          + (256 / 2) * ∑ i : Fin N,
              ‖gradient (fun v => Real.log (wReg I.geom gt N hk0 l0 κ t (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
          - 256 * Wk I.geom N N Cs z ≤ Cb * N)
    {C : ℝ} (hC : Cb + (256 * 255 / (2 * I.σ) + 256 / 2) * (1 + 0) ≤ C)
    (s t : ℝ≥0) (hst : s ≤ t) (htT : t ≤ T) :
    Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) N t
      - Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) N s
      ≤ ∫ u in (s : ℝ)..(t : ℝ), C * N *
          (Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) N u.toNNReal
            + Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) (N + 1) u.toNNReal) := by
  have hrS : 0 < rStarE N I.ε := rStarE_pos N hN I.ε
  have hρpos : 0 < ρ := by rw [hρ]; exact div_pos hrS two_pos
  have hN0 : 0 < N := hk0
  obtain ⟨g, hgm, hg0, ⟨Cg, 𝒦, h𝒦, hgb⟩, hgood, hdens⟩ :=
    exists_joint_density I N A0 A M Cs hCs0 hK hW hZ hμN hν le_rfl T
  obtain ⟨gt, hgtc, hgt⟩ := exists_regPot I hρpos
  have hgtA : ∀ x, rStarE N I.ε / 2 ≤ Metric.infDist x I.geom.periods → gt x = I.g x := by
    rw [← hρ]; exact hgt
  have hgm_s : ∀ u : ℝ, Measurable (g u) := fun u => hgm.comp measurable_prodMk_left
  have hwc : Continuous fun q : ℝ × (Fin N → Phase) => wReg I.geom gt N hk0 l0 κ q.1 q.2 :=
    (wReg_contDiff I.geom hgtc N hk0 l0 κ).continuous
  have hpair : ∀ u : ℝ, Continuous fun z : Fin N → Phase => ((u, z) : ℝ × (Fin N → Phase)) :=
    fun u => Continuous.prodMk continuous_const continuous_id
  have hwz : ∀ u : ℝ, Continuous fun z => wReg I.geom gt N hk0 l0 κ u z := fun u => by
    have h := hwc.comp (hpair u)
    simp only [Function.comp_def] at h
    exact h
  obtain ⟨L, hL⟩ := hK.lip
  obtain ⟨CW, hCW⟩ : ∃ CW : ℝ, CW = Cs * ((N : ℝ) * N) * ((N : ℝ) * rStarE N I.ε)⁻¹ := ⟨_, rfl⟩
  have hCW0 : 0 ≤ CW := by
    rw [hCW]
    exact mul_nonneg (mul_nonneg hCs0 (by positivity))
      (inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg N) hrS.le))
  have hWm : Measurable fun z : Fin N → Phase => min (Wk I.geom N N Cs z) CW :=
    (measurable_Wk_fin I.geom N N Cs).min measurable_const
  have hW0 : ∀ z : Fin N → Phase, 0 ≤ min (Wk I.geom N N Cs z) CW :=
    fun z => le_min (Wk_fin_nonneg I.geom N N hCs0 z) hCW0
  have hWb : ∀ z : Fin N → Phase, min (Wk I.geom N N Cs z) CW ≤ CW := fun z => min_le_right _ _
  have hWf : ∀ z : Fin N → Phase, GoodConf I A N z → min (Wk I.geom N N Cs z) CW = Wk I.geom N N Cs z := by
    intro z hz
    apply min_eq_left
    rw [hCW]
    exact Wk_le_good_fin I A N N hN0 hrS Cs hCs0 hz
  have hbx : ∀ z z' : Fin N → Phase, (∀ i, (z i).1 = (z' i).1) → bReg N Kt z = bReg N Kt z' := by
    intro z z' h
    funext i
    unfold bReg
    simp only [h]
  have hb : ∀ z : Fin N → Phase, GoodConf I A N z → bReg N Kt z = intForce I N z :=
    fun z hz => bReg_eq_intForce I A N hK hρ hrS hz
  have hbL := bReg_lipschitz N (by omega) hL N
  have HI := hi_energy_top I A0 A M Cs hN hM0 hK hρ hCs0 hW hZ hsym T hgm_s hg0 hgood hdens
    (b := bReg N Kt) (Wf := fun z => min (Wk I.geom N N Cs z) CW) hb hWf
  have hwG : ∀ u : ℝ, ∀ z : Fin N → Phase, 0 < g u z → wReg I.geom gt N hk0 l0 κ u z = wk I N hk0 l0 κ u z := by
    intro u z hz
    apply wReg_eq_wk_of_good I A hN hρ hgt hk0 l0 κ u
    by_contra hc
    exact hz.ne' (hgood u z hc)
  have hYkt : ∀ u : ℝ, 0 ≤ u → u ≤ T →
      Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) N u.toNNReal
        = ∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z := by
    intro u hu0 huT
    have hut : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu0
    have htT' : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 huT
    have h2 := Yr_eq_of_density I N l0 κ hk0 le_rfl (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t)
      u.toNNReal (hgm_s _) (hg0 _) (hdens _ htT')
    beta_reduce at h2
    rw [hut] at h2
    rw [h2]
    exact (integral_wReg_eq_wk I A hN hρ hgt hk0 l0 κ u (hgood u)).symm
  have hFl : ∀ u : ℝ, 0 ≤ u → u ≤ T →
      ∑ i : Fin N, ∫ z, g u z ^ (254 : ℕ) * ‖(0 : Pos)‖ ^ (2 : ℕ) * wReg I.geom gt N hk0 l0 κ u z
        ≤ (N : ℝ) * ((∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z)
          + 0 * ((∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z) + 0)) := by
    intro u _ _
    have h0 : ∑ i : Fin N, ∫ z, g u z ^ (254 : ℕ) * ‖(0 : Pos)‖ ^ (2 : ℕ) * wReg I.geom gt N hk0 l0 κ u z = 0 := by
      simp
    rw [h0]
    have hIk : 0 ≤ ∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z :=
      integral_nonneg fun z => mul_nonneg (pow_nonneg (hg0 u z) _) (wReg_pos I.geom gt N hk0 l0 κ u z).le
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hcore := Yineq_core I A Cs l0 κ hl0 hκ0 hCs0 hk0 le_rfl T hK hgm hg0 h𝒦 hgb hgood hgtc hgtA hCb0
    (hBr gt hgtc hgtA) hbL hbx hb hWm hW0 hWb hWf (J := fun _ _ _ => (0 : Pos))
    (fun _ => measurable_const)
    (fun _ => ⟨0, fun t _ => by simp⟩) HI
    (Y1 := fun _ => 0) (fun a c => intervalIntegrable_const) (fun _ => le_rfl) (CA := 0) le_rfl hFl hC I.σ_pos
  have hEq : Set.EqOn
      (fun u : ℝ => C * N * (Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) N u.toNNReal
          + Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t) (N + 1) u.toNNReal))
      (fun u : ℝ => C * N * ((∫ z, g u z ^ (256 : ℕ) * wReg I.geom gt N hk0 l0 κ u z) + 0))
      (Set.uIcc (s : ℝ) (t : ℝ)) := by
    intro u hu
    rw [Set.uIcc_of_le (by exact_mod_cast hst)] at hu
    have hu0 : 0 ≤ u := le_trans s.2 hu.1
    have huT : u ≤ (T : ℝ) := le_trans hu.2 (by exact_mod_cast htT)
    beta_reduce
    rw [hYkt u hu0 huT, Yr_of_lt I N l0 κ (Nat.lt_succ_self N)]
  have hfin := hcore (s : ℝ) (t : ℝ) s.2 (by exact_mod_cast hst) (by exact_mod_cast htT)
  have hYt2 := hYkt (t : ℝ) t.2 (by exact_mod_cast htT)
  have hYs2 := hYkt (s : ℝ) s.2 (by exact_mod_cast (hst.trans htT))
  rw [Real.toNNReal_coe] at hYt2 hYs2
  rw [intervalIntegral.integral_congr hEq, hYt2, hYs2]
  exact hfin

/-- The uniform measure on the unit ball is finite. -/
theorem isFinite_unifBall : IsFiniteMeasure (unifBall : Measure Pos) := by
  constructor
  unfold unifBall
  rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (measure_ball_pos volume (0 : Pos) one_pos))
    measure_ball_lt_top

set_option maxHeartbeats 4000000 in
/-- **Differential inequality for the levels `Yr`** (blueprint `Y_ineq`). -/
theorem Y_ineq (I : Interaction) (A0 A M Cs l0 κ : ℝ) (hl0 : 0 < l0) (h2c : 2 * I.c * l0 ≤ 1)
    (hκ : (4 * I.σ + 2 * 256) * l0 + 1 ≤ κ) (hCs : 2 * I.c * κ * l0 ≤ 256 * Cs) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N ≥ N0, ∀ [NeZero N] (μ1 : Measure Phase) [IsProbabilityMeasure μ1]
      (Λ : ℝ) (_ : μ1 ≤ ENNReal.ofReal Λ • volume) (ρ0 : ℝ) {Kt : Pos → Pos}
      (_ : RegKernel I (rStarE N I.ε / 2) Kt) (W : Measure C(ℝ≥0, Pos)) (_ : IsWienerMeasure W)
      (Zr : ℝ≥0 → Samp (UH N) N → Config N),
      IsRegProcess Kt (fun u : UH N => u.1) I.σ (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr →
      ∀ (k : ℕ), 1 ≤ k → k ≤ N → ∀ s t : ℝ≥0, s ≤ t → (t : ℝ) ≤ Real.log 2 / κ →
        Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr hk t) k t
          - Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr hk t) k s
          ≤ ∫ u in (s : ℝ)..(t : ℝ), C * k *
              (Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr hk t) k u.toNNReal
                + Yr I N l0 κ (fun _ hk t => muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr hk t) (k + 1) u.toNNReal) := by
  have hκ0 : 0 < κ := by
    have : 0 ≤ (4 * I.σ + 2 * 256) * l0 := mul_nonneg (by linarith [I.σ_pos]) hl0.le
    linarith
  have hCs0 : 0 ≤ Cs := by
    have : 0 ≤ 2 * I.c * κ * l0 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) I.c_pos.le) hκ0.le) hl0.le
    linarith
  obtain ⟨Cb, hCb0, hBrAll⟩ := wReg_bracket_le I A Cs l0 κ hl0 h2c hκ hCs
  obtain ⟨CA, hCA0, N0f, hN0f⟩ := flux_bound I A l0 κ hl0 hκ0.le h2c
  have hc0 : 0 ≤ 256 * 255 / (2 * I.σ) + 256 / 2 := by
    have := div_nonneg (by norm_num : (0 : ℝ) ≤ 256 * 255) (by linarith [I.σ_pos] : (0 : ℝ) ≤ 2 * I.σ)
    linarith
  refine ⟨Cb + (256 * 255 / (2 * I.σ) + 256 / 2) * (1 + CA) + 1, ?_, max N0f 2, le_max_right _ _, ?_⟩
  · have := mul_nonneg hc0 (by linarith : (0 : ℝ) ≤ 1 + CA)
    linarith
  intro N hN _ μ1 hprob Λ hμ ρ0 Kt hK W hW Zr hZ k hk1 hkN s t hst ht
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNf : N0f ≤ N := le_trans (le_max_left _ _) hN
  have hk0 : 0 < k := hk1
  have hrS : 0 < rStarE N I.ε := rStarE_pos N hN2 I.ε
  have hμN : Measure.pi (fun _ : Fin N => μ1)
      ≤ ENNReal.ofReal ((max Λ 0) ^ N) • (volume : Measure (Config N)) := by
    have hle : ENNReal.ofReal Λ ^ N ≤ ENNReal.ofReal ((max Λ 0) ^ N) := by
      rw [ENNReal.ofReal_pow (le_max_right Λ 0) N]
      exact pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal (le_max_left Λ 0)) N
    refine (pi_le_phase_smul μ1 hμ N).trans (Measure.le_iff.2 fun s _ => ?_)
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hsym := fun (π : Equiv.Perm (Fin N)) (hπ : ∀ i : Fin N, i.val = 0 → π i = i) =>
    nuH_exchangeable I N μ1 ρ0 π hπ
  haveI : IsFiniteMeasure (unifBall : Measure Pos) := isFinite_unifBall
  haveI : IsFiniteMeasure (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) := by
    unfold nuH
    infer_instance
  obtain ⟨CY, hCY0, hYb⟩ := Ynorm_muK_bdd I N A0 A M Cs l0 κ hCs0 hK hW hZ hμN rfl rfl hN2
    (Real.toNNReal (Real.log 2 / κ))
  have hT' : ((Real.toNNReal (Real.log 2 / κ) : ℝ≥0) : ℝ) = Real.log 2 / κ :=
    Real.coe_toNNReal _ (div_nonneg (Real.log_nonneg one_le_two) hκ0.le)
  have htT : t ≤ Real.toNNReal (Real.log 2 / κ) := by
    rw [← NNReal.coe_le_coe, hT']
    exact ht
  have htop : ∀ (t' : ℝ≥0), t' ≤ Real.toNNReal (Real.log 2 / κ) → (t' : ℝ) ≤ Real.log 2 / κ := by
    intro t' ht'
    rw [← hT']
    exact NNReal.coe_le_coe.2 ht'
  rcases Nat.lt_or_eq_of_le hkN with hlt | heq
  · obtain ⟨g', -, -, ⟨Cg', 𝒦', h𝒦', hgb'⟩, -, hdens'⟩ :=
      exists_joint_density I N A0 A M Cs hCs0 hK hW hZ hμN rfl (Nat.succ_le_of_lt hlt)
        (Real.toNNReal (Real.log 2 / κ))
    have hfl : ∀ t' : ℝ≥0, t' ≤ Real.toNNReal (Real.log 2 / κ) → ∀ i : Fin k,
        LpW I N hk0 l0 κ t' (Jflux I N k i (muK N I.ε A0 A M Cs I.geom
            (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr (Nat.succ_le_of_lt hlt) t'))
          ≤ ENNReal.ofReal CA * (Ynorm I N hk0 l0 κ t' (muK N I.ε A0 A M Cs I.geom
              (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr hlt.le t')
            + Ynorm I N (Nat.succ_pos k) l0 κ t' (muK N I.ε A0 A M Cs I.geom
              (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr (Nat.succ_le_of_lt hlt) t')) := by
      intro t' ht' i
      haveI : IsFiniteMeasure (muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr
          (Nat.succ_le_of_lt hlt) t') := by
        rw [hdens' t' ht']
        exact isFiniteMeasure_withDensity_bdd h𝒦' (hgb' t')
      have hac : muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr
          (Nat.succ_le_of_lt hlt) t' ≪ volume := by
        rw [hdens' t' ht']
        exact withDensity_absolutelyContinuous _ _
      have hmarg := muK_marginal I N A0 A M Cs (ν := nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) (W := W)
        (Zr := Zr) hZ.cont hZ.adapted (Nat.succ_le_of_lt hlt) t'
      have hae := muK_ae_good I N A0 A M Cs (Nat.succ_le_of_lt hlt)
        (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) hW hZ.cont hZ.adapted t'
      have hlam : l0 / 2 ≤ lam l0 κ (t' : ℝ) := by
        have ht'' : (t' : ℝ) ≤ Real.log 2 / κ := htop t' ht'
        have h1 : κ * (t' : ℝ) ≤ Real.log 2 := by
          rwa [le_div_iff₀ hκ0, mul_comm] at ht''
        have h2 : (1 : ℝ) / 2 ≤ Real.exp (-κ * (t' : ℝ)) := by
          have h3 := Real.exp_le_exp.2 (show -Real.log 2 ≤ -κ * (t' : ℝ) by linarith)
          rw [Real.exp_neg, Real.exp_log two_pos] at h3
          norm_num at h3 ⊢
          linarith
        unfold lam
        linarith [mul_le_mul_of_nonneg_left h2 hl0.le]
      exact hN0f N hNf hk0 hlt (t' : ℝ) (by positivity) hlam
        (muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr hlt.le t')
        (muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr
          (Nat.succ_le_of_lt hlt) t')
        hmarg.symm hae hac i
    have hC : Cb + (256 * 255 / (2 * I.σ) + 256 / 2) * (1 + CA)
        ≤ Cb + (256 * 255 / (2 * I.σ) + 256 / 2) * (1 + CA) + 1 := by linarith
    exact Yineq_level_lt I A0 A M Cs l0 κ hl0 hκ0 hCs0 hM hN2 hK rfl hW hZ hsym hμN rfl
      hT'.le hk0 hlt hCY0 hYb hCA0 hfl hCb0
      (fun gt hgt hgtA t' ht0 ht' z hz => hBrAll N hN2 hk0 hlt.le gt hgt hgtA t' ht0 (ht'.trans hT'.le) z hz)
      hC s t hst htT
  · have hE : ∀ x y : ℝ, x * (1 + (0:ℝ)) = x := fun x _ => by ring
    have hc0' := mul_nonneg hc0 hCA0
    have hCtop : Cb + (256 * 255 / (2 * I.σ) + 256 / 2) * (1 + 0)
        ≤ Cb + (256 * 255 / (2 * I.σ) + 256 / 2) * (1 + CA) + 1 := by
      have e1 : (256 * 255 / (2 * I.σ) + 256 / 2) * (1 + (0:ℝ)) = 256 * 255 / (2 * I.σ) + 256 / 2 := by ring
      have e2 : (256 * 255 / (2 * I.σ) + 256 / 2) * (1 + CA)
          = (256 * 255 / (2 * I.σ) + 256 / 2) + (256 * 255 / (2 * I.σ) + 256 / 2) * CA := by ring
      rw [e1, e2]
      linarith
    rw [heq]
    exact Yineq_level_top I A0 A M Cs l0 κ hl0 hκ0 hCs0 hM hN2 (by omega) hK rfl hW hZ hsym hμN rfl
      hCb0
      (fun gt hgt hgtA t' ht0 ht' z hz => hBrAll N hN2 (by omega) le_rfl gt hgt hgtA t' ht0
        (ht'.trans hT'.le) z hz)
      hCtop s t hst htT

end VPFPChaos.Hierarchy
