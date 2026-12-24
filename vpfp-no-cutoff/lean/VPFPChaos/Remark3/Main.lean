module

public import VPFPChaos.Remark3.ShortTime
public import VPFPChaos.Remark3.RateBound
public import VPFPChaos.Remark3.MomentIneq
public import VPFPChaos.Remark3.MomentRest
public import VPFPChaos.Remark3.Moment
public import VPFPChaos.Limit.EquationPart
public import VPFPChaos.Limit.Norms
public import VPFPChaos.Forward.Part
public import VPFPChaos.Endgame.Final
public import VPFPChaos.Endgame.EntropyCase

/-! # Remark 3: the prescribed smooth solution is the probability solution (R3.24-R3.25)

Proof of `remark3` and `remark3_forward` (R3.24-R3.25 of `harness/blueprint/REMARK3.md`). The bound
`h ≤ Λ'` for `Λ' ≤ Λ` uses the truncation-level monotonicity of `mR` and `mRate`: the rate
constant of `mR_rate_bound` at level `Λ` controls the Riccati comparison at level `Λ'`. -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open CoulombCutoff
open scoped NNReal ENNReal

namespace VPFPChaos.Remark3

/-- The class of initial densities forces `Λ > 0` (mass one and `f ≤ Λ`). -/
lemma class_pos {G : Geometry} {α Mα Λ : ℝ} {fIn : Phase → ℝ} (hfI : IsInitialDensity G α Mα Λ fIn) :
    0 < Λ := by
  by_contra hΛ
  have h0 : ∀ z, ENNReal.ofReal (fIn z) = 0 := fun z =>
    ENNReal.ofReal_eq_zero.2 ((hfI.2.2.1 z).trans (not_lt.1 hΛ))
  have hm := hfI.2.2.2.2.1
  simp only [h0, lintegral_zero] at hm
  exact absurd hm zero_ne_one

/-- Integrability of the tenth moment of an initial density. -/
lemma integrable_moment10 {G : Geometry} {α Mα Λ : ℝ} {fIn : Phase → ℝ} (hα : 0 < α)
    (hfI : IsInitialDensity G α Mα Λ fIn) :
    Integrable (fun z : Phase => ‖z.2‖ ^ 10 * fIn z) (volume.restrict G.domain) := by
  set e : Phase → ℝ := fun z => Real.exp (α * ‖z.2‖ ^ 2) * fIn z with he
  have he0 : ∀ z, 0 ≤ e z := fun z => mul_nonneg (Real.exp_pos _).le (hfI.2.1 z)
  have hc : Continuous fun z : Phase => Real.exp (α * ‖z.2‖ ^ 2) := by fun_prop
  have hem : Measurable e := hc.measurable.mul hfI.1
  have hL : ∫⁻ z, ENNReal.ofReal (e z) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfI.2.2.2.2.2
  have hint : Integrable e volume :=
    (integrable_toReal_of_lintegral_ne_top (ENNReal.measurable_ofReal.comp hem).aemeasurable hL).congr
      (ae_of_all _ fun z => ENNReal.toReal_ofReal (he0 z))
  have hpt : ∀ v : Pos, ‖v‖ ^ 10 ≤ 120 / α ^ 5 * Real.exp (α * ‖v‖ ^ 2) := by
    intro v
    have h := Real.pow_div_factorial_le_exp (α * ‖v‖ ^ 2) (by positivity) 5
    have hf : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hf] at h
    have hid : ‖v‖ ^ 10 = (α * ‖v‖ ^ 2) ^ 5 / α ^ 5 := by
      field_simp
    rw [hid, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    linarith
  refine Integrable.mono' ((hint.const_mul (120 / α ^ 5)).restrict) ?_ (ae_of_all _ fun z => ?_)
  · exact ((by fun_prop : Continuous fun z : Phase => ‖z.2‖ ^ 10).measurable.mul hfI.1).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hfI.2.1 z))]
    have h := mul_le_mul_of_nonneg_right (hpt z.2) (hfI.2.1 z)
    simp only [he]
    linarith [h, mul_assoc (120 / α ^ 5) (Real.exp (α * ‖z.2‖ ^ 2)) (fIn z)]

/-- The initial value of `m_R` is at most the tenth moment of the initial density. -/
lemma m0_le {G : Geometry} {α Mα Λ : ℝ} {fIn : Phase → ℝ} (hα : 0 < α)
    (hfI : IsInitialDensity G α Mα Λ fIn) (R : ℝ) :
    ∫ z in G.domain, min (R ^ 10) (‖z.2‖ ^ 10) * fIn z ≤ ∫ z in G.domain, ‖z.2‖ ^ 10 * fIn z :=
  integral_mono_of_nonneg
    (ae_of_all _ fun z => mul_nonneg (le_min (by positivity) (by positivity)) (hfI.2.1 z))
    (integrable_moment10 hα hfI)
    (ae_of_all _ fun z => mul_le_mul_of_nonneg_right (min_le_right _ _) (hfI.2.1 z))

/-- `phiR * min(h, Λ)` is integrable on the domain. -/
lemma integrable_phiR_min {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (R : ℝ) : Integrable (fun z => phiR R z * min (h t z) Λ) (volume.restrict I.geom.domain) := by
  have hi := (slice_integrable_meas hS ht).1
  refine Integrable.mono' (hi.const_mul (R ^ 10)) ?_ (ae_of_all _ fun z => ?_)
  · exact ((phiR_measurable R).mul ((slice_integrable_meas hS ht).2.min measurable_const)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (phiR_nonneg R z) (le_min (hS.nonneg t ht z) hΛ))]
    exact mul_le_mul (phiR_le R z) (min_le_left _ _) (le_min (hS.nonneg t ht z) hΛ) (by positivity)

/-- `m_R` is monotone decreasing in the truncation level: `m_R^{Λ} ≤ m_R^{Λ'}` for `Λ' ≤ Λ`. -/
lemma mR_mono_Λ {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) {Λ Λ' : ℝ}
    (hΛ' : 0 ≤ Λ') (hle : Λ' ≤ Λ) (R : ℝ) :
    mR I.geom Λ R h t ≤ mR I.geom Λ' R h t := by
  unfold mR
  have h1 := integrable_phiR_min hS ht (hΛ'.trans hle) R
  have h2 := integrable_phiR_min hS ht hΛ' R
  have hm : ∫ z in I.geom.domain, phiR R z * min (h t z) Λ' ≤
      ∫ z in I.geom.domain, phiR R z * min (h t z) Λ :=
    integral_mono h2 h1 fun z => mul_le_mul_of_nonneg_left (min_le_min_left _ hle) (phiR_nonneg R z)
  linarith

/-- Measurability of the truncation `q = u 1_{|v| < R}`. -/
lemma measurable_qTr {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (Λ R : ℝ) :
    Measurable (qTr Λ R h t) := by
  have hm := (slice_integrable_meas hS ht).2
  unfold qTr
  exact Measurable.ite (measurableSet_lt (measurable_snd.norm) measurable_const)
    (hm.min measurable_const) measurable_const

lemma qTr_nonneg {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (R : ℝ) (z : Phase) : 0 ≤ qTr Λ R h t z := by
  unfold qTr
  split_ifs
  · exact le_min (hS.nonneg t ht z) hΛ
  · exact le_rfl

lemma qTr_mono_Λ {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (_hS : IsSmoothProbSolution I T fIn h) {t : ℝ} (_ht : t ∈ Ioo (0 : ℝ) T) {Λ Λ' : ℝ}
    (hle : Λ' ≤ Λ) (R : ℝ) (z : Phase) : qTr Λ' R h t z ≤ qTr Λ R h t z := by
  unfold qTr
  split_ifs
  · exact min_le_min_left _ hle
  · exact le_rfl

/-- The `v`-integrability of `|v|^9 q(x, ·)`: the truncation is bounded and supported in `|v| < R`. -/
lemma integrable_jTr_fun {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (R : ℝ) (x : Pos) :
    Integrable (fun v : Pos => ‖v‖ ^ 9 * qTr Λ R h t (x, v)) := by
  have hq : Measurable fun v : Pos => qTr Λ R h t (x, v) :=
    (measurable_qTr hS ht Λ R).comp (measurable_const.prodMk measurable_id)
  have hI : IntegrableOn (fun _ : Pos => |R| ^ 9 * Λ) (Metric.ball (0 : Pos) |R|) :=
    integrableOn_const measure_ball_lt_top.ne
  have hind : Integrable ((Metric.ball (0 : Pos) |R|).indicator (fun _ : Pos => |R| ^ 9 * Λ)) :=
    hI.integrable_indicator measurableSet_ball
  refine Integrable.mono' hind ((by fun_prop : Continuous fun v : Pos => ‖v‖ ^ 9).measurable.mul hq
    ).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hq0 := qTr_nonneg hS ht hΛ R (x, v)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hq0)]
  by_cases hv : ‖v‖ < R
  · have hvR : v ∈ Metric.ball (0 : Pos) |R| := by
      rw [mem_ball_zero_iff]
      exact lt_of_lt_of_le hv (le_abs_self R)
    have hle : ‖v‖ ≤ |R| := hv.le.trans (le_abs_self R)
    have hqv : qTr Λ R h t (x, v) = min (h t (x, v)) Λ := by
      simp only [qTr, hv, ↓reduceIte]
    rw [Set.indicator_of_mem hvR, hqv]
    exact mul_le_mul (by gcongr) (min_le_right _ _) (le_min (hS.nonneg t ht _) hΛ) (by positivity)
  · have hqv : qTr Λ R h t (x, v) = 0 := by
      simp only [qTr, hv, ↓reduceIte]
    rw [hqv, mul_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) v

/-- Monotonicity of `j` in the truncation level. -/
lemma jTr_mono_Λ {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) {Λ Λ' : ℝ}
    (hΛ' : 0 ≤ Λ') (hle : Λ' ≤ Λ) (R : ℝ) (x : Pos) :
    jTr Λ' R h t x ≤ jTr Λ R h t x :=
  integral_mono_of_nonneg
    (ae_of_all _ fun v => mul_nonneg (by positivity) (qTr_nonneg hS ht hΛ' R (x, v)))
    (integrable_jTr_fun hS ht (hΛ'.trans hle) R x)
    (ae_of_all _ fun v => mul_le_mul_of_nonneg_left (qTr_mono_Λ hS ht hle R (x, v)) (by positivity))

/-- Monotonicity of the rate `mRate` in the truncation level: `mRate^{Λ'} ≤ mRate^{Λ}` for `Λ' ≤ Λ`. -/
lemma mRate_mono_Λ {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) {Λ Λ' : ℝ}
    (hΛ' : 0 ≤ Λ') (hle : Λ' ≤ Λ) (R : ℝ) :
    mRate I Λ' R h t ≤ mRate I Λ R h t := by
  unfold mRate
  refine add_le_add (mul_le_mul' le_rfl (lintegral_mono fun x => mul_le_mul' le_rfl
    (ENNReal.ofReal_le_ofReal (jTr_mono_Λ hS ht hΛ' hle R x)))) (mul_le_mul' le_rfl
    (lintegral_mono fun z => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (qTr_mono_Λ hS ht hle R z) (by positivity))))

/-- The integral form of the `m_R` inequality at level `Λ'`, with the rate constant of level `Λ`. -/
lemma mR_integral_Lambda_prime {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {Λ Λ' : ℝ} (hΛ : 0 < Λ) (hΛ' : 0 < Λ') (hle : Λ' ≤ Λ)
    {C : ℝ} (hC : 0 < C)
    (hrate : ∀ τ ∈ Ioo (0 : ℝ) T, ∀ R : ℝ, 2 ≤ R →
      mRate I Λ R h τ ≤ ENNReal.ofReal (C * (1 + mR I.geom Λ R h τ) ^ 2))
    {R : ℝ} (hR : 2 ≤ R) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) :
    mR I.geom Λ' R h t ≤ mR I.geom Λ' R h s + C * ∫ τ in s..t, (1 + mR I.geom Λ' R h τ) ^ 2 := by
  have hsT : t ∈ Ioo (0 : ℝ) T := ⟨lt_trans hs hst, ht⟩
  have hsub : Icc s t ⊆ Ioo (0 : ℝ) T := fun τ hτ => ⟨lt_of_lt_of_le hs hτ.1, lt_of_le_of_lt hτ.2 ht⟩
  have hnn : ∀ τ ∈ Ioo (0 : ℝ) T, 0 ≤ mR I.geom Λ' R h τ := fun τ hτ =>
    (mR_bounds hS hΛ' hR hτ).1
  have hcont : ContinuousOn (fun τ => C * (1 + mR I.geom Λ' R h τ) ^ 2) (Icc s t) :=
    continuousOn_const.mul ((continuousOn_const.add ((mR_continuousOn hS Λ' R).mono hsub)).pow 2)
  have hfi : IntegrableOn (fun τ => C * (1 + mR I.geom Λ' R h τ) ^ 2) (Ioc s t) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hpt : ∀ τ ∈ Ioc s t, mRate I Λ' R h τ ≤ ENNReal.ofReal (C * (1 + mR I.geom Λ' R h τ) ^ 2) := by
    intro τ hτ
    have hτT : τ ∈ Ioo (0 : ℝ) T := hsub (Ioc_subset_Icc_self hτ)
    refine (mRate_mono_Λ hS hτT hΛ'.le hle R).trans ((hrate τ hτT R hR).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have h1 := mR_mono_Λ hS hτT hΛ'.le hle R
    have h2 : 0 ≤ mR I.geom Λ R h τ := (mR_bounds hS hΛ hR hτT).1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hC.le
  have hIoc : ∫⁻ τ in Ioc s t, mRate I Λ' R h τ
      ≤ ENNReal.ofReal (C * ∫ τ in s..t, (1 + mR I.geom Λ' R h τ) ^ 2) := by
    calc ∫⁻ τ in Ioc s t, mRate I Λ' R h τ
        ≤ ∫⁻ τ in Ioc s t, ENNReal.ofReal (C * (1 + mR I.geom Λ' R h τ) ^ 2) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = ENNReal.ofReal (∫ τ in Ioc s t, C * (1 + mR I.geom Λ' R h τ) ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hfi
            (ae_restrict_of_ae (ae_of_all _ fun τ => mul_nonneg hC.le (by positivity)))).symm
      _ = ENNReal.ofReal (C * ∫ τ in s..t, (1 + mR I.geom Λ' R h τ) ^ 2) := by
          rw [integral_const_mul, intervalIntegral.integral_of_le hst.le]
  have hX0 : 0 ≤ C * ∫ τ in s..t, (1 + mR I.geom Λ' R h τ) ^ 2 :=
    mul_nonneg hC.le (intervalIntegral.integral_nonneg hst.le fun τ _ => by positivity)
  have hmain := mR_integral_ineq hS hΛ' hR hs hst ht
  have hsum := hmain.trans (add_le_add le_rfl hIoc)
  rw [← ENNReal.ofReal_add (hnn s ⟨hs, lt_trans hst ht⟩) hX0] at hsum
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hnn s ⟨hs, lt_trans hst ht⟩) hX0)).1 hsum

/-- The Riccati bound for `m_R` at level `Λ'`: `1 + m_R ≤ 2(1 + M0)` for `t ≤ 1/(4C(1+M0))`. -/
lemma mR_le_of_riccati {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {α Mα Λ Λ' : ℝ} (hΛ : 0 < Λ) (hΛ' : 0 < Λ') (hle : Λ' ≤ Λ)
    (hfI' : IsInitialDensity I.geom α Mα Λ' fIn) (hT : 0 < T) {C : ℝ} (hC : 0 < C)
    (hrate : ∀ τ ∈ Ioo (0 : ℝ) T, ∀ R : ℝ, 2 ≤ R →
      mRate I Λ R h τ ≤ ENNReal.ofReal (C * (1 + mR I.geom Λ R h τ) ^ 2))
    {M0 : ℝ} (hM0 : 0 ≤ M0) (hm0 : ∀ R : ℝ, ∫ z in I.geom.domain, min (R ^ 10) (‖z.2‖ ^ 10) * fIn z ≤ M0)
    {R : ℝ} (hR : 2 ≤ R) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (htτ : t ≤ 1 / (4 * C * (1 + M0))) :
    1 + mR I.geom Λ' R h t ≤ 2 * (1 + M0) := by
  have := riccati_bound (m := mR I.geom Λ' R h) (T := (T : ℝ)) (C := C) (M0 := M0)
    (m0 := ∫ z in I.geom.domain, min (R ^ 10) (‖z.2‖ ^ 10) * fIn z) hC hM0
    (mR_continuousOn hS Λ' R) (fun τ hτ => (mR_bounds hS hΛ' hR hτ).1)
    ⟨R ^ 10, fun τ hτ => (mR_bounds hS hΛ' hR hτ).2.1⟩
    (fun s t' hs hst ht' => mR_integral_Lambda_prime hS hΛ hΛ' hle hC hrate hR hs hst ht')
    (mR_initial hfI' hS hT R) (hm0 R)
  exact this t ht htτ

/-- **Remark 3** (L295-323). There are `T₁ > 0` and `C_E`, depending only on `(I, α, M_α, ‖f_in‖_∞ ≤ Λ)`, such that for
every initial density of the class and every prescribed smooth probability solution `h` (on `(0,T)`): on `(0, min(T,T₁))`,
`h ≤ Λ` (`h = u`), the tenth moment is bounded, `E[h]` is bounded; and `h = f` for the probability solution `f` of
Theorem 1(a) on every `[0,T']`, `T' < T`, `T' ≤ T₁` ("Reducing `T` accordingly, uniqueness gives `h = f`"). -/
theorem remark3 (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T₁ : ℝ≥0) (CE : ℝ), 0 < T₁ ∧ 0 ≤ CE ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ∀ (T : ℝ≥0) (h : ℝ → Phase → ℝ), IsSmoothProbSolution I T fIn h →
        (∀ t ∈ Ioo (0 : ℝ) T, t ≤ T₁ → (∀ Λ' : ℝ, 0 < Λ' → Λ' ≤ Λ → (∀ z, fIn z ≤ Λ') → ∀ z, h t z ≤ Λ') ∧
          ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * h t z) ≤ ENNReal.ofReal CE ∧
          ∀ x, ‖fieldOf I h t x‖ ≤ CE) ∧
        ∀ T' : ℝ≥0, (T' : ℝ) < T → T' ≤ T₁ → ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos),
          IsProbSolution I T' fIn f E → ∀ t ∈ Ioc (0 : ℝ) T', f t = hDens I.geom h t := by
  by_cases hΛ : 0 < Λ
  swap
  · exact ⟨1, 0, one_pos, le_rfl, fun fIn hfI => absurd (class_pos hfI) hΛ⟩
  obtain ⟨Ck, hCk0, hCk⟩ := mR_rate_bound I hΛ
  obtain ⟨Cα, hCα0, hCα⟩ := moment10_le hα
  obtain ⟨Cs, hCs0, hCs⟩ := field_sup_bound I
  obtain ⟨B0, hB0, hdata⟩ := data_normB_le I α Mα Λ hα
  set C : ℝ := Ck + 1 with hCdef
  have hC0 : 0 < C := by linarith
  set M0 : ℝ := max (Cα * Mα) 0 with hM0def
  have hM0 : 0 ≤ M0 := le_max_right _ _
  set T₁' : ℝ := min 1 (1 / (4 * C * (1 + M0))) with hT₁def
  have hT₁ : 0 < T₁' := lt_min one_pos (by positivity)
  obtain ⟨T1, hT1val⟩ : ∃ T1 : ℝ≥0, (T1 : ℝ) = T₁' := ⟨⟨T₁', hT₁.le⟩, rfl⟩
  have hT1pos : 0 < T1 := by rw [← NNReal.coe_pos, hT1val]; exact hT₁
  have hT1le1 : (T1 : ℝ) ≤ 1 := by rw [hT1val]; exact min_le_left _ _
  have hTr : (T1 : ℝ) ≤ 1 / (4 * C * (1 + M0)) := by rw [hT1val]; exact min_le_right _ _
  set CE : ℝ := (1 + 2 * M0) + Cs * (1 + Λ ^ (10 / 13 : ℝ) * (1 + 2 * M0) ^ (3 / 13 : ℝ)) with hCEdef
  have hCE0 : 0 ≤ CE := by
    have : 0 ≤ Cs * (1 + Λ ^ (10 / 13 : ℝ) * (1 + 2 * M0) ^ (3 / 13 : ℝ)) :=
      mul_nonneg hCs0 (by positivity)
    linarith
  refine ⟨T1, CE, hT1pos, hCE0, fun fIn hfI T h hS => ?_⟩
  have hmR0 : ∀ R : ℝ, ∫ z in I.geom.domain, min (R ^ 10) (‖z.2‖ ^ 10) * fIn z ≤ M0 := fun R =>
    (m0_le hα hfI R).trans ((hCα I.geom Mα Λ fIn hfI).trans (le_max_left _ _))
  have hfin : normB I.geom (perExt I.geom fIn) < ⊤ :=
    lt_of_le_of_lt (hdata fIn hfI) ENNReal.ofReal_lt_top
  -- the bounds at a fixed time `t ∈ (0, T) ∩ (0, T₁]`
  have hAt : ∀ t ∈ Ioo (0 : ℝ) T, t ≤ T1 →
      (∀ z, h t z ≤ Λ) ∧ ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * h t z) ≤ ENNReal.ofReal CE ∧
        ∀ x, ‖fieldOf I h t x‖ ≤ CE := by
    intro t ht htT1
    have hT0 : 0 < T := by exact_mod_cast lt_trans ht.1 ht.2
    have hrate : ∀ τ ∈ Ioo (0 : ℝ) T, ∀ R : ℝ, 2 ≤ R →
        mRate I Λ R h τ ≤ ENNReal.ofReal (C * (1 + mR I.geom Λ R h τ) ^ 2) := fun τ hτ R hR =>
      (hCk T fIn h hS R hR τ hτ).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    have htT : t ≤ 1 / (4 * C * (1 + M0)) := htT1.trans hTr
    have hB : ∀ R : ℝ, 2 ≤ R → mR I.geom Λ R h t ≤ 1 + 2 * M0 := fun R hR => by
      have := mR_le_of_riccati hS hΛ hΛ le_rfl hfI hT0 hC0 hrate hM0 hmR0 hR ht htT
      linarith
    have hlim := limit_R I T fIn h hS hΛ ht hB
    have hm : Measurable (h t) := (slice_integrable_meas hS ht).2
    have hpos : 0 ≤ Cs * (1 + Λ ^ (10 / 13 : ℝ) * (1 + 2 * M0) ^ (3 / 13 : ℝ)) :=
      mul_nonneg hCs0 (add_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg hΛ.le _)
        (Real.rpow_nonneg (by linarith) _)))
    refine ⟨hlim.1, hlim.2.trans (ENNReal.ofReal_le_ofReal (by linarith)), fun x => ?_⟩
    have hx := (hCs Λ hΛ (h t) hm (hS.nonneg t ht) hlim.1 (hS.mass t ht).le (1 + 2 * M0)
      (by linarith) hlim.2 x).2
    exact hx.trans (by linarith)
  refine ⟨fun t ht htT1 => ⟨fun Λ' hΛ'pos hle' hfin' z => ?_, (hAt t ht htT1).2⟩, fun T' hT'T hT'1 f E hs t ht => ?_⟩
  · have hT0 : 0 < T := by exact_mod_cast lt_trans ht.1 ht.2
    have hfI' : IsInitialDensity I.geom α Mα Λ' fIn :=
      ⟨hfI.1, hfI.2.1, hfin', hfI.2.2.2.1, hfI.2.2.2.2.1, hfI.2.2.2.2.2⟩
    have hrate : ∀ τ ∈ Ioo (0 : ℝ) T, ∀ R : ℝ, 2 ≤ R →
        mRate I Λ R h τ ≤ ENNReal.ofReal (C * (1 + mR I.geom Λ R h τ) ^ 2) := fun τ hτ R hR =>
      (hCk T fIn h hS R hR τ hτ).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    have htT : t ≤ 1 / (4 * C * (1 + M0)) := htT1.trans hTr
    have hB' : ∀ R : ℝ, 2 ≤ R → mR I.geom Λ' R h t ≤ 1 + 2 * M0 := fun R hR => by
      have := mR_le_of_riccati hS hΛ hΛ'pos hle' hfI' hT0 hC0 hrate hM0 hmR0 hR ht htT
      linarith
    exact (limit_R I T fIn h hS hΛ'pos ht hB').1 z
  · have hT'pos : (0 : ℝ) < T' := lt_of_lt_of_le ht.1 ht.2
    have hT'le : (T' : ℝ) ≤ T1 := NNReal.coe_le_coe.2 hT'1
    have hT'Tr : (T' : ℝ) ≤ 1 := hT'le.trans hT1le1
    have hsT : IsProbSolution I T' fIn (hFam I fIn h) (Efield I T h) :=
      smooth_isProbSolution I T fIn h hfI hS hT'T
        (fun s hs' z => (hAt s ⟨hs'.1, lt_of_le_of_lt hs'.2 hT'T⟩ (hs'.2.trans hT'le)).1 z)
        (fun s hs' x => (hAt s ⟨hs'.1, lt_of_le_of_lt hs'.2 hT'T⟩ (hs'.2.trans hT'le)).2.2 x)
    have hu := prob_solution_unique I ⟨hT'pos, hT'Tr⟩ hfI.1 hfI.2.1 hfin hs hsT
    rw [hu t ⟨ht.1.le, ht.2⟩]
    simp only [hFam, not_le.2 ht.1, ↓reduceIte]

/-- The first marginal of a product measure is the product of the marginals. -/
lemma firstMarginal_pi_eq {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {N k : ℕ} (hk : k ≤ N) :
    firstMarginal hk (Measure.pi fun _ : Fin N => P) = Measure.pi fun _ : Fin k => P := by
  unfold firstMarginal
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hmeas : Measurable (fun ω : Fin N → α => fun i : Fin k => ω (Fin.castLE hk i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  set s' : Fin N → Set α := fun j => ⋂ (i : Fin k) (_ : Fin.castLE hk i = j), s i with hs'
  have hpre : (fun ω : Fin N → α => fun i : Fin k => ω (Fin.castLE hk i)) ⁻¹' (Set.univ.pi s)
      = Set.univ.pi s' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, hs', Set.mem_iInter]
    constructor
    · intro hω j i hij
      rw [← hij]
      exact hω i
    · intro hω i
      exact hω _ i rfl
  have hcast : Function.Injective (Fin.castLE hk) := Fin.castLE_injective hk
  rw [hpre, Measure.pi_pi]
  have hs'eq : ∀ i : Fin k, s' (Fin.castLE hk i) = s i := by
    intro i
    ext x
    simp only [hs', Set.mem_iInter]
    constructor
    · intro hx
      exact hx i rfl
    · intro hx i' hi'
      rw [hcast hi']
      exact hx
  have hout : ∀ j : Fin N, j ∉ Set.range (Fin.castLE hk) → s' j = Set.univ := by
    intro j hj
    ext x
    simp only [hs', Set.mem_iInter, Set.mem_univ, iff_true]
    intro i hi
    exact absurd ⟨i, hi⟩ hj
  calc ∏ j : Fin N, P (s' j)
      = ∏ j ∈ Finset.univ.image (Fin.castLE hk), P (s' j) := by
        refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
        have hj' : j ∉ Set.range (Fin.castLE hk) := fun ⟨i, hi⟩ =>
          hj (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
        rw [hout j hj', measure_univ]
    _ = ∏ i : Fin k, P (s' (Fin.castLE hk i)) :=
        Finset.prod_image fun a _ b _ h => hcast h
    _ = ∏ i : Fin k, P (s i) := by
        simp only [hs'eq]

/-- **Time zero of Remark 3.** At `t = 0` the claim is the entropy chaos of `μ N` (uniform entropy bound,
`Endgame.entropy_limit_tv` with the product reference measure `f_in^{⊗N}`). -/
lemma forward_time_zero (G : Geometry) {α Mα Λ : ℝ} {fIn : Phase → ℝ} (hfI : IsInitialDensity G α Mα Λ fIn)
    (μ : ∀ N : ℕ, Measure (Config N)) (hprob : ∀ N : ℕ, IsProbabilityMeasure (μ N))
    (hsym : ∀ N : ℕ, IsSymmetric (μ N)) (hent : HasBoundedEntropy fIn μ) (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N)
    (hko : (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (8 / 25 : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, tvDist (firstMarginal (hk N) (μ N))
      (Measure.pi fun _ : Fin (k N) => initialMeasure fIn) ≤ ε := by
  haveI hP1 : IsProbabilityMeasure (initialMeasure fIn) :=
    ⟨by
      unfold initialMeasure
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hfI.2.2.2.2.1⟩
  haveI : ∀ N : ℕ, IsProbabilityMeasure (μ N) := hprob
  obtain ⟨H0, hH0⟩ := Endgame.entropy_bound fIn hent
  have htv : ∀ᶠ N in atTop, ∀ (k' : ℕ) (hk' : k' ≤ N), 1 ≤ k' →
      tvDist (firstMarginal hk' (Measure.pi fun _ : Fin N => initialMeasure fIn))
        (Measure.pi fun _ : Fin k' => initialMeasure fIn) ≤ (fun _ _ : ℕ => (0 : ℝ)) N k' :=
    Eventually.of_forall fun N k' hk' _ => by
      simp only [firstMarginal_pi_eq _ hk', tvDist_self]
      exact le_rfl
  have hlim := Endgame.entropy_limit_tv (initialMeasure fIn) (8 / 25 : ℝ) (by norm_num)
    (fun N : ℕ => Measure.pi fun _ : Fin N => initialMeasure fIn) (fun N => Endgame.exch_pi _ N)
    (fun _ _ : ℕ => (0 : ℝ)) htv (fun _ _ => tendsto_const_nhds) H0 μ (fun N => hsym N) hH0 k hk hko
  exact ((tendsto_order.1 hlim).2 ε hε).mono fun N hN => hN.le

/-- **Remark 3 forward** (R3.25): the forward solutions of Theorem 1(d) with `f = h` on `[0, T']`. -/
theorem remark3_forward (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ T₁ : ℝ≥0, 0 < T₁ ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ∀ (T : ℝ≥0) (h : ℝ → Phase → ℝ), IsSmoothProbSolution I T fIn h →
        ∀ T' : ℝ≥0, (T' : ℝ) < T → T' ≤ T₁ →
          ∀ μ : ∀ N : ℕ, Measure (Config N), (∀ N, IsProbabilityMeasure (μ N)) → (∀ N, IsSymmetric (μ N)) →
            HasBoundedEntropy fIn μ → ∀ ν : ∀ N : ℕ, ℝ → Measure (Config N),
              (∀ N, IsForwardSol I T' (μ N) (ν N)) →
              ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
                (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (8 / 25 : ℝ)) →
                ∀ ε > 0, ∀ᶠ N in atTop, ∀ t ∈ Icc (0 : ℝ) T',
                  tvDist (firstMarginal (hk N) (ν N t)) (Measure.pi fun _ : Fin (k N) => hFam I fIn h t) ≤ ε := by
  obtain ⟨T0, hT0, hfw⟩ := Endgame.forward_part_of I α Mα Λ hα
    (Endgame.entropy_case_part_of I α Mα Λ (Endgame.iid_bound_all I α Mα Λ hα))
  obtain ⟨T1, CE, hT1, hCE, hrem⟩ := remark3 I α Mα Λ hα
  refine ⟨min T1 T0, lt_min hT1 hT0, fun fIn hfI T h hS T' hT'T hT'le μ hμp hsym hent ν hν k hk hko ε hε => ?_⟩
  have hT'1 : T' ≤ T1 := le_trans hT'le (min_le_left _ _)
  have hT'0 : T' ≤ T0 := le_trans hT'le (min_le_right _ _)
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T') with h0 | hpos
  · subst h0
    filter_upwards [forward_time_zero I.geom hfI μ hμp hsym hent k hk hko hε] with N hN t ht
    have ht0 : t = 0 := by
      have := ht.2
      simp only [NNReal.coe_zero] at this
      exact le_antisymm this ht.1
    have hf0 : hFam I fIn h 0 = initialMeasure fIn := by simp [hFam]
    rw [ht0, (hν N).initial, hf0]
    exact hN
  · have hT'pos : (0 : ℝ) < T' := by exact_mod_cast hpos
    have hT'le' : (T' : ℝ) ≤ T1 := NNReal.coe_le_coe.2 hT'1
    have hAt : ∀ t ∈ Ioc (0 : ℝ) T', (∀ z, h t z ≤ Λ) ∧ ∀ x, ‖fieldOf I h t x‖ ≤ CE := by
      intro t ht
      have hA := (hrem fIn hfI T h hS).1 t ⟨ht.1, lt_of_le_of_lt ht.2 hT'T⟩ (ht.2.trans hT'le')
      exact ⟨hA.1 Λ (class_pos hfI) le_rfl hfI.2.2.1, hA.2.2⟩
    have hsT : IsProbSolution I T' fIn (hFam I fIn h) (Efield I T h) :=
      smooth_isProbSolution I T fIn h hfI hS hT'T (fun t ht z => (hAt t ht).1 z)
        (fun t ht x => (hAt t ht).2 x)
    exact (hfw T' hpos hT'0 fIn hfI) _ _ hsT μ hμp hsym hent ν hν k hk hko ε hε

end VPFPChaos.Remark3
