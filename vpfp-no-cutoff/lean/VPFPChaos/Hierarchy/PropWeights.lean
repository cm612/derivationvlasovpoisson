module

public import VPFPChaos.Hierarchy.Comparison
public import VPFPChaos.Hierarchy.InitialBound
public import VPFPChaos.Hierarchy.InitialDens
public import VPFPChaos.Hierarchy.InitMarg
public import VPFPChaos.Hierarchy.JointDensity
public import VPFPChaos.Hierarchy.Density
public import VPFPChaos.Hierarchy.Flux
public import VPFPChaos.Hierarchy.YnormLemmas
public import VPFPChaos.Hierarchy.YIneq

/-! # Weights: `prop_weights` (paper `prop:weights`, `p = 256`)

Constant order, fixed in this order in the proof of `prop_weights`:

1. `l0 = min (α/8) (1/(2(|c|+1)))` depends on `(α, c)` only; it gives `4 l0 < α` and `2 c l0 ≤ 1`.
2. `C0 = 2 Cin`, where `Cin` is the constant of `initial_Y_bound I α Mα Λ hα A0`. It depends on
   `(I, α, Mα, Λ, A0)` only (that bound holds for every `l0`, `κ`), so `C0` is fixed before `A`, `M`.
   It does not depend on `A`, `M`, `T`, `N`, `fIn`, `ρ0`.
3. Given `A`, `M ≥ 1`: `κ = max ((4σ + 512) l0 + 1) 1`, `Cs = |2 c κ l0|/256 + 1`, the constant `C` and
   `N_Y` of `Y_ineq I A0 A M Cs l0 κ`, the constant `C_f` and `N_F` of `flux_bound I A l0 κ`, and `C_A = 2 C_f`.
4. `T = min (1, log 2 / κ, log (2(1+Cin)/(1+2Cin)) / C)`. It depends on `C`, hence on `A`, `M`, but not on
   `N`, `fIn`, `ρ0`. `N_0 = max N_Y N_F`.

The comparison `descending_comparison` with `y_0 = Cin ≥ 1` gives `Y_k(t) ≤ (2 Cin)^k = C0^k` on `[0, T]`.
The flux bound then gives `LpW ≤ C_f (C0^k + C0^(k+1)) ≤ 2 C_f C0^(k+1) = C_A C0^(k+1)`, with `C_A = 2 C_f`.
No STATEMENT_ISSUE: `C0` does not depend on `A`, `M`, `T`.
-/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory
open scoped NNReal ENNReal
open Filter Topology Metric Set

namespace VPFPChaos.Hierarchy

/-! Helper lemmas for `prop_weights`. -/

/-- A product of copies of `μ ≤ c • volume` is bounded by `c^n • volume`. -/
theorem pi_le_pow_smul (μ : Measure Phase) [SigmaFinite μ] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hμ : μ ≤ c • (volume : Measure Phase)) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ) ≤ c ^ n • (volume : Measure (Fin n → Phase)) := by
  refine Measure.le_iff.2 fun s hs => ?_
  calc Measure.pi (fun _ : Fin n => μ) s
      = ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) z ∂(Measure.pi fun _ : Fin n => μ) := by
        rw [lintegral_indicator_const hs, one_mul]
    _ ≤ c ^ n * ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) z ∂(volume : Measure (Fin n → Phase)) :=
        lintegral_pi_le_pow_phase μ c hc hμ n _ ((measurable_const).indicator hs)
    _ = (c ^ n • (volume : Measure (Fin n → Phase))) s := by
        rw [smul_apply, smul_eq_mul, lintegral_indicator_const hs, one_mul]

/-- The initial marginal is absolutely continuous with respect to Lebesgue measure. -/
theorem initMarg_ac (I : Interaction) (N : ℕ) [NeZero N] (A0 : ℝ) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ N)
    (μ1 : Measure Phase) [IsProbabilityMeasure μ1] (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hμ : μ1 ≤ ENNReal.ofReal Λ • (volume : Measure Phase)) (ρ0 : ℝ) :
    initMarg I N A0 hk (Measure.pi fun _ : Fin N => μ1) ρ0 ≪ volume := by
  haveI : NeZero k := ⟨hk0.ne'⟩
  obtain ⟨S, -, hlaw⟩ := theta_law_le I Λ hΛ
  exact Measure.absolutelyContinuous_of_le_smul ((initMarg_le I N A0 hk μ1 ρ0).trans (hlaw k μ1 hμ))

/-- A measure with an integrable density bounded on a compact set is finite. -/
theorem isFinite_of_density {k : ℕ} (μ : Measure (Fin k → Phase)) [SFinite μ] (hac : μ ≪ volume) {Cg : ℝ}
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦)
    (hb : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      μ.rnDeriv volume z ≤ ENNReal.ofReal Cg ∧ (z ∉ 𝒦 → μ.rnDeriv volume z = 0)) :
    IsFiniteMeasure μ := by
  constructor
  have hle : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      μ.rnDeriv volume z ≤ 𝒦.indicator (fun _ => ENNReal.ofReal Cg) z :=
    hb.mono fun z hz => by
      by_cases hzK : z ∈ 𝒦
      · simp [hzK, hz.1]
      · simp [hzK, hz.2 hzK]
  calc μ univ = (volume.withDensity (μ.rnDeriv volume)) univ := by
        rw [Measure.withDensity_rnDeriv_eq μ volume hac]
    _ = ∫⁻ z, μ.rnDeriv volume z := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    _ ≤ ∫⁻ z, 𝒦.indicator (fun _ => ENNReal.ofReal Cg) z := lintegral_mono_ae hle
    _ < ⊤ := by
        rw [lintegral_indicator_const h𝒦.measurableSet]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h𝒦.measure_lt_top

/-- The clamped real function `Y_k(min t T)` used in the comparison lemma. -/
noncomputable def Ycl (I : Interaction) (N : ℕ) (l0 κ : ℝ)
    (μs : (k : ℕ) → k ≤ N → ℝ≥0 → Measure (Fin k → Phase)) (T : ℝ≥0) (k : ℕ) (t : ℝ) : ℝ :=
  Yr I N l0 κ μs k (min t T).toNNReal

/-- On `[0, T]` the clamped function is `Yr` at the nonnegative time. -/
theorem Ycl_of_le (I : Interaction) (N : ℕ) (l0 κ : ℝ)
    (μs : (k : ℕ) → k ≤ N → ℝ≥0 → Measure (Fin k → Phase)) (T : ℝ≥0) (k : ℕ) (x : ℝ)
    (h0 : 0 ≤ x) (hx : x ≤ T) :
    Ycl I N l0 κ μs T k x = Yr I N l0 κ μs k x.toNNReal := by
  unfold Ycl
  rw [min_eq_left hx]

/-- The clamped function is bounded by the bound of `Ynorm_muK_bdd`. -/
theorem Ycl_abs_le (I : Interaction) (N : ℕ) (l0 κ : ℝ)
    (μs : (k : ℕ) → k ≤ N → ℝ≥0 → Measure (Fin k → Phase)) (T : ℝ≥0) {CY : ℝ} (hCY0 : 0 ≤ CY)
    (hb : ∀ (k : ℕ) (hk0 : 0 < k) (hk : k ≤ N), ∀ t : ℝ≥0, t ≤ T →
      Ynorm I N hk0 l0 κ t (μs k hk t) ≤ ENNReal.ofReal CY) (k : ℕ) (t : ℝ) :
    |Ycl I N l0 κ μs T k t| ≤ CY := by
  unfold Ycl Yr
  split_ifs with h
  · have hle := hb k h.1 h.2 (min t T).toNNReal (Real.toNNReal_le_iff_le_coe.2 (min_le_right _ _))
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal hCY0 hle
  · simp [hCY0]

/-- The clamped function is measurable. -/
theorem Ycl_measurable (I : Interaction) (N : ℕ) (l0 κ : ℝ)
    (μs : (k : ℕ) → k ≤ N → ℝ≥0 → Measure (Fin k → Phase)) (T : ℝ≥0)
    (hm : ∀ (k : ℕ) (hk0 : 0 < k) (hk : k ≤ N),
      Measurable fun t : ℝ => Ynorm I N hk0 l0 κ (min t T).toNNReal (μs k hk (min t T).toNNReal))
    (k : ℕ) : Measurable (Ycl I N l0 κ μs T k) := by
  unfold Ycl Yr
  by_cases h : 0 < k ∧ k ≤ N
  · simp only [dif_pos h]
    exact (hm k h.1 h.2).ennreal_toReal
  · simp only [dif_neg h]
    exact measurable_const

/-- **`prop:weights`** (paper L406-415, `p = 256`), for every finite `ρ_0`, with constants independent of `ρ_0` and `N`. -/
theorem prop_weights (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) (A0 : ℝ) :
    ∃ l0 : ℝ, 0 < l0 ∧ 4 * l0 < α ∧ 2 * I.c * l0 ≤ 1 ∧
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ A M : ℝ, 1 ≤ M → ∃ (κ Cs CA : ℝ) (T : ℝ≥0) (N0 : ℕ), 0 < κ ∧ 0 < Cs ∧ 0 ≤ CA ∧ 0 < T ∧
      2 ≤ N0 ∧ (T : ℝ) ≤ Real.log 2 / κ ∧
      ∀ N ≥ N0, ∀ [NeZero N] (fIn : Phase → ℝ), IsInitialDensity I.geom α Mα Λ fIn →
        ∀ (ρ0 : ℝ) {Kt : Pos → Pos} (_ : RegKernel I (rStarE N I.ε / 2) Kt) (W : Measure C(ℝ≥0, Pos)) (_ : IsWienerMeasure W)
          (Zr : ℝ≥0 → Samp (UH N) N → Config N),
          IsRegProcess Kt (fun u : UH N => u.1) I.σ
            (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr →
          ∀ t : ℝ≥0, t ≤ T → ∀ k (hk : 0 < k) (hkN : k ≤ N),
            Ynorm I N hk l0 κ t
              (muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr hkN t)
              ≤ ENNReal.ofReal (C0 ^ k) ∧
            (∀ (hlt : k < N) (i : Fin k),
              LpW I N hk l0 κ t (Jflux I N k i
                (muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr (Nat.succ_le_of_lt hlt) t))
              ≤ ENNReal.ofReal (CA * C0 ^ (k + 1))) := by
  haveI : IsProbabilityMeasure unifBall := unifBall_isProbabilityMeasure
  -- choice of `l0` (depends on `α`, `I.c` only)
  have hcpos : (0:ℝ) < 2 * (|I.c| + 1) := by positivity
  obtain ⟨l0, hl0def⟩ : ∃ l0 : ℝ, l0 = min (α / 8) (1 / (2 * (|I.c| + 1))) := ⟨_, rfl⟩
  have hl0pos : 0 < l0 := by rw [hl0def]; exact lt_min (by linarith) (by positivity)
  have hl0a : l0 ≤ α / 8 := by rw [hl0def]; exact min_le_left _ _
  have hl0b : l0 ≤ 1 / (2 * (|I.c| + 1)) := by rw [hl0def]; exact min_le_right _ _
  have h4 : 4 * l0 < α := by linarith
  have h2c : 2 * I.c * l0 ≤ 1 := by
    have h1 : l0 * (2 * (|I.c| + 1)) ≤ 1 := by
      calc l0 * (2 * (|I.c| + 1)) ≤ 1 / (2 * (|I.c| + 1)) * (2 * (|I.c| + 1)) :=
            mul_le_mul_of_nonneg_right hl0b hcpos.le
        _ = 1 := by field_simp
    have h2 : 2 * I.c ≤ 2 * |I.c| := by linarith [le_abs_self I.c]
    have h3 := mul_le_mul_of_nonneg_right h2 hl0pos.le
    nlinarith [abs_nonneg I.c]
  -- `C_0 = 2 C_in`, with `C_in` from the initial bound (independent of `l0`, `κ`, `A`, `M`)
  obtain ⟨Cin, hCin1, hCin⟩ := initial_Y_bound I α Mα Λ hα A0
  refine ⟨l0, hl0pos, h4, h2c, 2 * Cin, by linarith, fun A M hM => ?_⟩
  -- constants depending on `l0`, then `A`, `M`: `κ`, `C_s`, `C_A`, `T`, `N_0`
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = max ((4 * I.σ + 2 * 256) * l0 + 1) 1 := ⟨_, rfl⟩
  have hκ1 : (4 * I.σ + 2 * 256) * l0 + 1 ≤ κ := by rw [hκdef]; exact le_max_left _ _
  have hκpos : 0 < κ := by rw [hκdef]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨Cs, hCsdef⟩ : ∃ Cs : ℝ, Cs = |2 * I.c * κ * l0| / 256 + 1 := ⟨_, rfl⟩
  have hCspos : 0 < Cs := by rw [hCsdef]; positivity
  have hCs : 2 * I.c * κ * l0 ≤ 256 * Cs := by
    have h := le_abs_self (2 * I.c * κ * l0)
    have h2 : 256 * Cs = |2 * I.c * κ * l0| + 256 := by rw [hCsdef]; ring
    linarith
  obtain ⟨C, hC, N0Y, hN0Y, hYI⟩ := Y_ineq I A0 A M Cs l0 κ hl0pos h2c hκ1 hCs (by linarith)
  obtain ⟨CAf, hCAf0, N0F, hFlux⟩ := flux_bound I A l0 κ hl0pos hκpos.le h2c
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogpos : 0 < Real.log (2 * (1 + Cin) / (1 + 2 * Cin)) :=
    Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))
  obtain ⟨Tr, hTrdef⟩ : ∃ Tr : ℝ, Tr = min (min 1 (Real.log 2 / κ))
      (Real.log (2 * (1 + Cin) / (1 + 2 * Cin)) / C) := ⟨_, rfl⟩
  have hTr0 : 0 < Tr := by
    rw [hTrdef]; exact lt_min (lt_min one_pos (div_pos hlog2 hκpos)) (div_pos hlogpos hC)
  obtain ⟨T, hTcoe⟩ : ∃ T : ℝ≥0, (T : ℝ) = Tr := ⟨Tr.toNNReal, Real.coe_toNNReal _ hTr0.le⟩
  have hTpos : 0 < T := by rw [← NNReal.coe_pos, hTcoe]; exact hTr0
  have hTle1 : (T : ℝ) ≤ Real.log 2 / κ := by
    rw [hTcoe, hTrdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hTle2 : (T : ℝ) ≤ Real.log (2 * (1 + Cin) / (1 + 2 * Cin)) / C := by
    rw [hTcoe, hTrdef]; exact min_le_right _ _
  refine ⟨κ, Cs, 2 * CAf, T, max N0Y N0F, hκpos, hCspos, by linarith, hTpos,
    le_trans hN0Y (le_max_left _ _), hTle1, ?_⟩
  intro N hN hNZ fIn hfIn ρ0 Kt hK W hW Zr hZ
  haveI := hW.isProbabilityMeasure
  have hNY : N0Y ≤ N := le_trans (le_max_left _ _) hN
  have hNF : N0F ≤ N := le_trans (le_max_right _ _) hN
  have hN2 : 2 ≤ N := le_trans hN0Y hNY
  have hfIn' := hfIn
  obtain ⟨hfm, hnn, hfΛ, -, hnorm, -⟩ := hfIn
  haveI : IsProbabilityMeasure (initialMeasure fIn) := initialMeasure_isProb fIn hnorm
  have hΛ'0 : 0 ≤ max Λ 0 := le_max_right _ _
  have hμΛ : initialMeasure fIn ≤ ENNReal.ofReal (max Λ 0) • (volume : Measure Phase) :=
    initialMeasure_le_smul fIn hfm (max Λ 0) (fun z => (hfΛ z).trans (le_max_left _ _))
  have hμN : Measure.pi (fun _ : Fin N => initialMeasure fIn)
      ≤ ENNReal.ofReal (max Λ 0 ^ N) • (volume : Measure (Config N)) := by
    rw [ENNReal.ofReal_pow hΛ'0]
    exact pi_le_pow_smul _ _ ENNReal.ofReal_ne_top hμΛ N
  obtain ⟨CY, hCY0, hCY⟩ := Ynorm_muK_bdd I N A0 A M Cs l0 κ hCspos.le hK hW hZ hμN rfl rfl hN2 T
  set ν := nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0 with hνdef
  haveI hνS : SFinite ν := by rw [hνdef]; unfold nuH; infer_instance
  set μF : (k : ℕ) → k ≤ N → ℝ≥0 → Measure (Fin k → Phase) :=
    fun _ hk t => muK N I.ε A0 A M Cs I.geom ν W Zr hk t with hμF
  have hbdd : ∀ (k : ℕ) (hk0 : 0 < k) (hk : k ≤ N), ∀ t : ℝ≥0, t ≤ T →
      Ynorm I N hk0 l0 κ t (μF k hk t) ≤ ENNReal.ofReal CY :=
    fun k hk0 hk t ht => (hCY k hk0 hk).2 t ht
  have hmeas : ∀ (k : ℕ) (hk0 : 0 < k) (hk : k ≤ N),
      Measurable fun t : ℝ => Ynorm I N hk0 l0 κ (min t T).toNNReal (μF k hk (min t T).toNNReal) :=
    fun k hk0 hk => (hCY k hk0 hk).1
  have hYm : ∀ k, Measurable (Ycl I N l0 κ μF T k) := fun k => Ycl_measurable I N l0 κ μF T hmeas k
  have hYb : ∀ k t, |Ycl I N l0 κ μF T k t| ≤ CY := fun k t => Ycl_abs_le I N l0 κ μF T hCY0 hbdd k t
  have hYnn : ∀ k t, 0 ≤ Ycl I N l0 κ μF T k t := by
    intro k t
    unfold Ycl Yr
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hYN : ∀ t, Ycl I N l0 κ μF T (N + 1) t = 0 := by
    intro t
    unfold Ycl Yr
    rw [dif_neg (fun h => by omega)]
  have hmin0 : min (0:ℝ) (T:ℝ) = 0 := min_eq_left (NNReal.coe_nonneg _)
  have hY0k : ∀ k (hk0 : 0 < k) (hk : k ≤ N), Ycl I N l0 κ μF T k 0 ≤ Cin ^ k := by
    intro k hk0 hk
    have hz : Ycl I N l0 κ μF T k 0 = (Ynorm I N hk0 l0 κ 0 (muK N I.ε A0 A M Cs I.geom ν W Zr hk 0)).toReal := by
      unfold Ycl Yr
      rw [hmin0, Real.toNNReal_zero, dif_pos ⟨hk0, hk⟩]
      rfl
    rw [hz]
    haveI := muK_sfinite I N A0 A M Cs hk ν (W := W) (Zr := Zr) 0
    haveI : SFinite (initMarg I N A0 hk (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) := by
      unfold initMarg nuH; infer_instance
    have hmono := Ynorm_mono (I := I) (N := N) hk0 l0 κ 0
      (muK_zero_le I N (A0 := A0) (A := A) (M := M) (Cs := Cs) (μN := Measure.pi fun _ : Fin N => initialMeasure fIn) (ρ0 := ρ0) hZ hW rfl hk)
      (initMarg_ac I N A0 hk0 hk (initialMeasure fIn) (max Λ 0) hΛ'0 hμΛ ρ0)
    have hfin := hmono.trans (hCin fIn hfIn' l0 κ hl0pos h4 h2c ρ0 N hk0 hk)
    exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg (by linarith) k) hfin
  have hY0 : ∀ k, 1 ≤ k → k ≤ N → Ycl I N l0 κ μF T k 0 ≤ Cin ^ k :=
    fun k hk1 hkN => hY0k k (by omega) hkN
  -- the differential inequality on `[0, T]`
  have hY : ∀ k, 1 ≤ k → k ≤ N → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ (T : ℝ) →
      Ycl I N l0 κ μF T k t - Ycl I N l0 κ μF T k s
        ≤ ∫ u in s..t, C * k * (Ycl I N l0 κ μF T k u + Ycl I N l0 κ μF T (k + 1) u) := by
    intro k hk1 hkN s t hs hst htT
    have hsT : s ≤ (T : ℝ) := hst.trans htT
    have htR : (t : ℝ) ≤ Real.log 2 / κ := htT.trans hTle1
    rw [Ycl_of_le I N l0 κ μF T k s hs hsT, Ycl_of_le I N l0 κ μF T k t (hs.trans hst) htT]
    have hint : ∫ u in s..t, C * (k : ℝ) * (Ycl I N l0 κ μF T k u + Ycl I N l0 κ μF T (k + 1) u)
        = ∫ u in s..t, C * (k : ℝ) * (Yr I N l0 κ μF k u.toNNReal + Yr I N l0 κ μF (k + 1) u.toNNReal) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hst] at hu
      dsimp only
      rw [Ycl_of_le I N l0 κ μF T k u (hs.trans hu.1) (hu.2.trans htT),
        Ycl_of_le I N l0 κ μF T (k + 1) u (hs.trans hu.1) (hu.2.trans htT)]
    rw [hint]
    have key := hYI N hNY (initialMeasure fIn) (max Λ 0) hμΛ ρ0 hK W hW Zr hZ k hk1 hkN
      s.toNNReal t.toNNReal (Real.toNNReal_le_toNNReal hst)
      (by rw [Real.coe_toNNReal t (hs.trans hst)]; exact htR)
    rw [Real.coe_toNNReal s hs, Real.coe_toNNReal t (hs.trans hst)] at key
    exact key
  have hdesc := descending_comparison N C Cin hC hCin1 (Ycl I N l0 κ μF T) hYm hYb hY0 hYN hYnn hY hTle2
  -- the first bound at time `t ≤ T`
  have hbound : ∀ t : ℝ≥0, t ≤ T → ∀ k (hk : 0 < k) (hkN : k ≤ N),
      Ynorm I N hk l0 κ t (μF k hkN t) ≤ ENNReal.ofReal ((2 * Cin) ^ k) := by
    intro t ht k hk hkN
    have htR : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.2 ht
    have hcl := hdesc k (by omega) hkN (t : ℝ) (NNReal.coe_nonneg t) htR
    have hYr : Ycl I N l0 κ μF T k (t : ℝ) = (Ynorm I N hk l0 κ t (μF k hkN t)).toReal := by
      rw [Ycl_of_le I N l0 κ μF T k t (NNReal.coe_nonneg t) htR, Real.toNNReal_coe]
      unfold Yr
      rw [dif_pos ⟨hk, hkN⟩]
    have hfin : Ynorm I N hk l0 κ t (μF k hkN t) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hCY k hk hkN).2 t ht)
    rw [← ENNReal.ofReal_toReal hfin]
    apply ENNReal.ofReal_le_ofReal
    rw [← hYr]
    exact hcl
  intro t ht k hk hkN
  refine ⟨hbound t ht k hk hkN, fun hlt i => ?_⟩
  have hkN1 : k + 1 ≤ N := hlt
  obtain ⟨Cg, 𝒦, h𝒦, hd⟩ := muK_density N I A0 A M Cs hCspos.le hK hW hZ hμN rfl hkN1 T
  obtain ⟨hac, hae⟩ := hd t ht
  haveI := muK_sfinite I N A0 A M Cs hkN1 ν (W := W) (Zr := Zr) t
  haveI : IsFiniteMeasure (μF (k + 1) hkN1 t) := isFinite_of_density _ hac h𝒦 hae
  have hgood := muK_ae_good I N A0 A M Cs hkN1 ν hW hZ.cont hZ.adapted t
  have hmarg := muK_marginal I N A0 A M Cs (ν := ν) (W := W) (Zr := Zr) hZ.cont hZ.adapted hkN1 t
  have htl : (t : ℝ) ≤ Real.log 2 / κ := (NNReal.coe_le_coe.2 ht).trans hTle1
  have hκt : (t : ℝ) * κ ≤ Real.log 2 := (le_div_iff₀ hκpos).1 htl
  have hexp2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
  have hlam : l0 / 2 ≤ lam l0 κ (t : ℝ) := by
    unfold lam
    have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-κ * (t : ℝ)) := Real.exp_le_exp.2 (by linarith)
    rw [hexp2] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hl0pos.le
    linarith
  have hF := hFlux N hNF hk hlt (t : ℝ) (NNReal.coe_nonneg t) hlam _ _ hmarg.symm
    (hgood.mono fun z hz => hz) hac
  have h1 := hbound t ht k hk hkN
  have h2 := hbound t ht (k + 1) (Nat.succ_pos k) hkN1
  have hC0 : 1 ≤ 2 * Cin := by linarith
  have hpow : (2 * Cin) ^ k ≤ (2 * Cin) ^ (k + 1) := pow_le_pow_right₀ hC0 (Nat.le_succ k)
  have hsum : Ynorm I N hk l0 κ t (μF k hkN t) + Ynorm I N (Nat.succ_pos k) l0 κ t (μF (k + 1) hkN1 t)
      ≤ ENNReal.ofReal (2 * (2 * Cin) ^ (k + 1)) := by
    calc _ ≤ ENNReal.ofReal ((2 * Cin) ^ k) + ENNReal.ofReal ((2 * Cin) ^ (k + 1)) := add_le_add h1 h2
      _ = ENNReal.ofReal ((2 * Cin) ^ k + (2 * Cin) ^ (k + 1)) :=
          (ENNReal.ofReal_add (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)).symm
      _ ≤ ENNReal.ofReal (2 * (2 * Cin) ^ (k + 1)) := ENNReal.ofReal_le_ofReal (by linarith)
  refine le_trans (hF i) ?_
  refine le_trans (mul_le_mul_of_nonneg_left hsum zero_le) ?_
  rw [← ENNReal.ofReal_mul hCAf0]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  ring

end VPFPChaos.Hierarchy
