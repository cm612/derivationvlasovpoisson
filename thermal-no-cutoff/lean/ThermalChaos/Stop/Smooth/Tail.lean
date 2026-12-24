module
public import ThermalChaos.Stop.Smooth.Moments
public import ThermalChaos.Stop.Transfer
public import ThermalChaos.Stop.Shared.PairMeasurable
public import ThermalChaos.Stop.Shared.MarkPair
public import ThermalChaos.Partition.Marked

/-! Gate E2b, block A.  Tail of the smooth energy derivative (TeX L684-690): plan lemma `ltn_cauchy_schwarz`
(Cauchy-Schwarz with `RowEstimate (1)`, `k = 0`, and the Gaussian-type moment `L_gradient_moments (3)`), and
`Ldot_tail_noJump_proof` (frozen statement in `Stop/SmoothEnergy.lean`): `transfer_estimate` with `J = 0`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem tail_Pfun_nonneg (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) : 0 ≤ Pfun g s β a ρ X := by
  unfold Pfun
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem tail_nonempty (g : Geometry) (Cρ : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) :
    Nonempty (Position g) := by
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := measure_univ (μ := mu g ρ)
  rw [Set.univ_eq_empty_iff.2 h] at h1
  simp at h1

theorem tail_sign_abs (s : Sign) : |s.val| = 1 := by
  cases s <;> simp [Sign.val]

/-- `P²` is the row exponential with parameter `2 s β` on `{R ≤ 100}`. -/
theorem tail_Pfun_sq (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) :
    ENNReal.ofReal (Pfun g s β a ρ X ^ 2) =
      (if Rval g a X ≤ 100 then ENNReal.ofReal (Real.exp (2 * (s.val * β) * Dval g a ρ X)) else 0) := by
  unfold Pfun
  split_ifs
  · rw [← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · simp

/-- Real inequality behind the tail: `y² 1_{y > x} ≤ (8/c²) e^{-c x/2} e^{c y}` for `y ≥ 0`, `x ≥ 0`, `c > 0`
(with `w = e^{-cx/4}`). -/
theorem tail_sq_le (c x y : ℝ) (hc : 0 < c) (hx : 0 ≤ x) (hy : x < y) :
    y ^ 2 ≤ 8 / c ^ 2 * Real.exp (-(c / 4) * x) ^ 2 * Real.exp (c * y) := by
  have hy0 : 0 ≤ y := le_trans hx hy.le
  have hu : 0 ≤ c * y / 2 := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hu
  have h1 : (c * y / 2) ^ 2 / 2 ≤ Real.exp (c * y / 2) := by nlinarith
  have hsq : Real.exp (-(c / 4) * x) ^ 2 = Real.exp (-(c / 2) * x) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : Real.exp (c * y / 2) ≤ Real.exp (c * y) * Real.exp (-(c / 2) * x) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  have h3 : y ^ 2 ≤ 8 / c ^ 2 * Real.exp (c * y / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  calc y ^ 2 ≤ 8 / c ^ 2 * Real.exp (c * y / 2) := h3
    _ ≤ 8 / c ^ 2 * (Real.exp (c * y) * Real.exp (-(c / 2) * x)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 8 / c ^ 2 * Real.exp (-(c / 4) * x) ^ 2 * Real.exp (c * y) := by rw [hsq]; ring

/-- Plan lemma `ltn_cauchy_schwarz`: `∫ 1_{|L̇|>x} P |L̇| dQ ≤ C e^{-c x}` for `x ≥ 0`, `N` large. -/
theorem ltn_cauchy_schwarz (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ x : ℝ, 0 ≤ x →
        ∫⁻ Y, Set.indicator {Y : Config g N | x < |Ldot g a ρ Y|}
          (fun Y => ENNReal.ofReal (Pfun g s β a ρ (configPos Y) * |Ldot g a ρ Y|)) Y
          ∂initialLaw g β ρ N ≤ ENNReal.ofReal (C * Real.exp (-c * x)) := by
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  obtain ⟨cL, CL, hcL, hCL, NL, hLm⟩ := StopSmoothProofs.L_gradient_moments_proof g hg β Cρ a hβ hCρ ha ha'
  obtain ⟨C0, hC0, N0, hP1⟩ := hrow.2.2.1 0
  refine ⟨cL / 4, Real.sqrt C0 * Real.sqrt (8 / cL ^ 2 * CL), by positivity, by positivity,
    max NL N0, fun ρ hρ N hN hN2 x hx => ?_⟩
  have hNL : NL ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : N0 ≤ N := le_trans (le_max_right _ _) hN
  have hL3 := (hLm ρ hρ N hNL hN2).2.2.1
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set μ0 := initialLaw g β ρ N with hμ0
  have hX : Measurable (configPos : Config g N → Fin N → Position g) :=
    measurable_pi_iff.2 (fun i => measurable_fst.comp (measurable_pi_apply i))
  have hLd : Measurable (Ldot g a ρ : Config g N → ℝ) := StopSmoothProofs.ldot_measurable g hg Cρ a hCρ ha ρ hρ N
  have hK : Measurable (hKernel g a N) := (hKernel_meas_even g hg a ha ha' N).1
  have hPf : Measurable (fun Z : Config g N => Pfun g s β a ρ (configPos Z)) :=
    (Pfun_meas_of g s β Cρ a ρ hρ N hK).comp hX
  set f : Config g N → ℝ≥0∞ := fun Z => ENNReal.ofReal (Pfun g s β a ρ (configPos Z)) with hf
  set G : Config g N → ℝ≥0∞ := Set.indicator {Z : Config g N | x < |Ldot g a ρ Z|}
    (fun Z => ENNReal.ofReal |Ldot g a ρ Z|) with hG
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp hPf
  have hGm : Measurable G :=
    Measurable.indicator (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hLd))
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hLd))
  -- pointwise factorisation of the integrand
  have hsplit : ∀ Y : Config g N,
      Set.indicator {Y : Config g N | x < |Ldot g a ρ Y|}
        (fun Y => ENNReal.ofReal (Pfun g s β a ρ (configPos Y) * |Ldot g a ρ Y|)) Y = f Y * G Y := by
    intro Y
    by_cases h : x < |Ldot g a ρ Y|
    · rw [Set.indicator_of_mem (show Y ∈ {Y : Config g N | x < |Ldot g a ρ Y|} from h), hf, hG,
        Set.indicator_of_mem (show Y ∈ {Y : Config g N | x < |Ldot g a ρ Y|} from h),
        ENNReal.ofReal_mul (tail_Pfun_nonneg g s β a ρ _)]
    · rw [Set.indicator_of_notMem (show Y ∉ {Y : Config g N | x < |Ldot g a ρ Y|} from h), hG,
        Set.indicator_of_notMem (show Y ∉ {Y : Config g N | x < |Ldot g a ρ Y|} from h), mul_zero]
  simp_rw [hsplit]
  obtain ⟨x0⟩ := tail_nonempty g Cρ ρ hρ
  have hmap : μ0.map (configPos : Config g N → Fin N → Position g) = Measure.pi (fun _ : Fin N => mu g ρ) :=
    (markedLaw_facts g hg Cρ hCρ β hβ ρ hρ N 0 (fun _ => x0)).2.2
  have hK' : Measurable (hKernel g a N) := hK
  have hFm : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X ^ 2)) :=
    ((Pfun_meas_of g s β Cρ a ρ hρ N hK').pow_const 2).ennreal_ofReal
  have hlam : |2 * (s.val * β)| ≤ 8 * β := by
    have : |2 * (s.val * β)| = 2 * β := by
      rw [show (2:ℝ) * (s.val * β) = 2 * s.val * β by ring, abs_mul, abs_mul, tail_sign_abs s,
        abs_of_pos hβ]
      norm_num
    linarith
  have hf2 : ∫⁻ Z, f Z ^ (2:ℝ) ∂μ0 ≤ ENNReal.ofReal C0 := by
    calc ∫⁻ Z, f Z ^ (2:ℝ) ∂μ0
        = ∫⁻ Z, (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X ^ 2)) (configPos Z) ∂μ0 := by
          refine lintegral_congr fun Z => ?_
          show ENNReal.ofReal (Pfun g s β a ρ (configPos Z)) ^ (2:ℝ) =
            ENNReal.ofReal (Pfun g s β a ρ (configPos Z) ^ 2)
          rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast,
            ENNReal.ofReal_pow (tail_Pfun_nonneg g s β a ρ _)]
      _ = ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X ^ 2) ∂(μ0.map configPos) :=
          (lintegral_map hFm hX).symm
      _ = ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X ^ 2) ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
          rw [hmap]
      _ = ∫⁻ X, (if Rval g a X ≤ 100 then ENNReal.ofReal (Real.exp (2 * (s.val * β) * Dval g a ρ X)) else 0)
            ∂(Measure.pi fun _ : Fin N => mu g ρ) :=
          lintegral_congr fun X => tail_Pfun_sq g s β a ρ X
      _ = ∫⁻ X, (if Rval g a X ≤ 100 then ENNReal.ofReal (Real.exp (2 * (s.val * β) * Dval g a ρ X)) else 0)
            ∂markedLaw g ρ 0 (fun _ => x0) := by
          rw [(markedLaw_facts g hg Cρ hCρ β hβ ρ hρ N 0 (fun _ => x0)).2.1]
      _ ≤ ENNReal.ofReal C0 := hP1 ρ hρ N hN0 (Nat.zero_le N) (fun _ => x0) _ hlam
  have hG2 : ∫⁻ Z, G Z ^ (2:ℝ) ∂μ0 ≤
      ENNReal.ofReal (8 / cL ^ 2 * Real.exp (-(cL / 4) * x) ^ 2) * ENNReal.ofReal CL := by
    have hpt : ∀ Z : Config g N, G Z ^ (2:ℝ) ≤
        ENNReal.ofReal (8 / cL ^ 2 * Real.exp (-(cL / 4) * x) ^ 2) *
          ENNReal.ofReal (Real.exp (cL * |Ldot g a ρ Z|)) := by
      intro Z
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
      by_cases h : x < |Ldot g a ρ Z|
      · rw [hG, Set.indicator_of_mem (show Z ∈ {Z : Config g N | x < |Ldot g a ρ Z|} from h),
          ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have key := tail_sq_le cL x |Ldot g a ρ Z| hcL hx h
        calc |Ldot g a ρ Z| ^ 2 ≤ 8 / cL ^ 2 * Real.exp (-(cL / 4) * x) ^ 2 * Real.exp (cL * |Ldot g a ρ Z|) := key
          _ = _ := by ring
      · rw [hG, Set.indicator_of_notMem (show Z ∉ {Z : Config g N | x < |Ldot g a ρ Z|} from h)]
        simp
    calc ∫⁻ Z, G Z ^ (2:ℝ) ∂μ0
        ≤ ∫⁻ Z, ENNReal.ofReal (8 / cL ^ 2 * Real.exp (-(cL / 4) * x) ^ 2) *
            ENNReal.ofReal (Real.exp (cL * |Ldot g a ρ Z|)) ∂μ0 := lintegral_mono hpt
      _ = ENNReal.ofReal (8 / cL ^ 2 * Real.exp (-(cL / 4) * x) ^ 2) *
            ∫⁻ Z, ENNReal.ofReal (Real.exp (cL * |Ldot g a ρ Z|)) ∂μ0 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (8 / cL ^ 2 * Real.exp (-(cL / 4) * x) ^ 2) * ENNReal.ofReal CL :=
          mul_le_mul_of_nonneg_left hL3 (by positivity)
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ0 Real.HolderConjugate.two_two hfm.aemeasurable
    hGm.aemeasurable).trans ?_
  have hw : 0 ≤ Real.exp (-(cL / 4) * x) := (Real.exp_pos _).le
  calc (∫⁻ Z, f Z ^ (2:ℝ) ∂μ0) ^ (1 / (2:ℝ)) * (∫⁻ Z, G Z ^ (2:ℝ) ∂μ0) ^ (1 / (2:ℝ))
      ≤ ENNReal.ofReal C0 ^ (1 / (2:ℝ)) *
          (ENNReal.ofReal (8 / cL ^ 2 * Real.exp (-(cL / 4) * x) ^ 2) * ENNReal.ofReal CL) ^ (1 / (2:ℝ)) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hf2 (by norm_num)) (ENNReal.rpow_le_rpow hG2 (by norm_num))
    _ = ENNReal.ofReal (Real.sqrt C0) * ENNReal.ofReal ((8 / cL ^ 2 * Real.exp (-(cL / 4) * x) ^ 2 * CL) ^ (1 / (2:ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hC0.le (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        simp only [← Real.sqrt_eq_rpow]
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ = ENNReal.ofReal (Real.sqrt C0 * Real.sqrt (8 / cL ^ 2 * CL) * Real.exp (-(cL / 4) * x)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show 8 / cL ^ 2 * Real.exp (-(cL / 4) * x) ^ 2 * CL
            = (8 / cL ^ 2 * CL) * Real.exp (-(cL / 4) * x) ^ 2 by ring, ← Real.sqrt_eq_rpow,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hw]
        ring


/-- Frozen statement `Ldot_tail_noJump` (A10d, `Stop/SmoothEnergy.lean`): on `{J = 0}` the stopped expectation of
`|L̇| 1_{|L̇| > A K(t)}` is `≤ C e^{-K(t)}`.  Assembly: `transfer_estimate` (on `J = 0` the factor `e^{sβJ}` is
`1`; drop `InstRestr`), then `ltn_cauchy_schwarz` with `x = A K(t)`; `β(M+K) ≤ (3β/2) K` (since `M ≤ K/2`) and
`A₀ = (3β/2 + 1)/c`. -/
theorem Ldot_tail_noJump_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ A₀ C : ℝ, 0 ≤ A₀ ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ A : ℝ, A₀ ≤ A → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t
          (fun Y => Set.indicator {Y | Jlive g Y = 0 ∧ A * Kfun M A t < |Ldot g a ρ Y|}
            (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y) ≤
          ENNReal.ofReal (C * Real.exp (-Kfun M A t)) := by
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  obtain ⟨Ct, hCt, htr⟩ := transfer_estimate g hg s β Cρ hβ hCρ
  obtain ⟨c, Cl, hc, hCl, N0, hl⟩ := ltn_cauchy_schwarz g hg s β Cρ a hβ hCρ hrow
  have hA₀ : 0 ≤ (3 * β / 2 + 1) / c := by positivity
  refine ⟨(3 * β / 2 + 1) / c, Ct * Cl, hA₀, by positivity, N0, fun A hA ρ heq N hN hN2 M hM t ht => ?_⟩
  have hA0 : 0 ≤ A := le_trans hA₀ hA
  have hMe : 1 ≤ Real.exp (A * t) := Real.one_le_exp (mul_nonneg hA0 ht)
  have hK0 : 0 ≤ Kfun M A t := by unfold Kfun; have := Real.exp_pos (A * t); nlinarith
  have hMK : M ≤ Kfun M A t / 2 := by
    unfold Kfun
    nlinarith
  have hcA : 3 * β / 2 + 1 ≤ c * A := by
    have := (div_le_iff₀ hc).1 hA
    linarith [mul_comm A c]
  have hX : Measurable (configPos : Config g N → Fin N → Position g) :=
    measurable_pi_iff.2 (fun i => measurable_fst.comp (measurable_pi_apply i))
  have hJ : Measurable (fun Y : Config g N => Jlive g Y) := (pmz_Jval g N).comp hX
  have hLd : Measurable (Ldot g a ρ : Config g N → ℝ) :=
    StopSmoothProofs.ldot_measurable g hg Cρ a hCρ ha ρ heq.density N
  have hS : MeasurableSet {Y : Config g N | Jlive g Y = 0 ∧ A * Kfun M A t < |Ldot g a ρ Y|} :=
    (hJ (measurableSet_singleton 0)).inter (measurableSet_lt measurable_const (continuous_abs.measurable.comp hLd))
  have hΦ : Measurable (fun Y : Config g N => Set.indicator {Y : Config g N | Jlive g Y = 0 ∧ A * Kfun M A t < |Ldot g a ρ Y|}
      (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y) :=
    Measurable.indicator (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hLd)) hS
  have h1 := htr a ha ha' ρ heq N hN2 M A hM hA0 t ht _ hΦ
  have hpt2 : ∀ Y : Config g N,
      ENNReal.ofReal (Pfun g s β a ρ (configPos Y) * Real.exp (s.val * β * Jlive g Y)) *
        Set.indicator {Y : Config g N | Jlive g Y = 0 ∧ A * Kfun M A t < |Ldot g a ρ Y|}
          (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y ≤
      Set.indicator {Y : Config g N | A * Kfun M A t < |Ldot g a ρ Y|}
          (fun Y => ENNReal.ofReal (Pfun g s β a ρ (configPos Y) * |Ldot g a ρ Y|)) Y := by
    intro Y
    by_cases hJ0 : Jlive g Y = 0
    · by_cases hc : A * Kfun M A t < |Ldot g a ρ Y|
      · rw [Set.indicator_of_mem (show Y ∈ {Y : Config g N | Jlive g Y = 0 ∧ A * Kfun M A t < |Ldot g a ρ Y|}
            from ⟨hJ0, hc⟩),
          Set.indicator_of_mem (show Y ∈ {Y : Config g N | A * Kfun M A t < |Ldot g a ρ Y|} from hc), hJ0]
        simp only [mul_zero, Real.exp_zero, mul_one]
        rw [ENNReal.ofReal_mul (tail_Pfun_nonneg g s β a ρ _)]
      · rw [Set.indicator_of_notMem (show Y ∉ {Y : Config g N | Jlive g Y = 0 ∧ A * Kfun M A t < |Ldot g a ρ Y|}
            from fun h => hc h.2)]
        simp
    · rw [Set.indicator_of_notMem (show Y ∉ {Y : Config g N | Jlive g Y = 0 ∧ A * Kfun M A t < |Ldot g a ρ Y|}
          from fun h => hJ0 h.1)]
      simp only [mul_zero]
      simp
  have hint : ∫⁻ Y, Set.indicator {Y : Config g N | InstRestr g s Y}
      (fun Y => ENNReal.ofReal (Pfun g s β a ρ (configPos Y) * Real.exp (s.val * β * Jlive g Y)) *
        Set.indicator {Y : Config g N | Jlive g Y = 0 ∧ A * Kfun M A t < |Ldot g a ρ Y|}
          (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y) Y ∂initialLaw g β ρ N ≤
      ∫⁻ Y, Set.indicator {Y : Config g N | A * Kfun M A t < |Ldot g a ρ Y|}
          (fun Y => ENNReal.ofReal (Pfun g s β a ρ (configPos Y) * |Ldot g a ρ Y|)) Y
          ∂initialLaw g β ρ N := by
    refine lintegral_mono fun Y => ?_
    by_cases hR : Y ∈ {Y : Config g N | InstRestr g s Y}
    · rw [Set.indicator_of_mem hR]
      exact hpt2 Y
    · rw [Set.indicator_of_notMem hR]
      simp
  have hl' := hl ρ heq.density N hN hN2 (A * Kfun M A t) (mul_nonneg hA0 hK0)
  have hfin : stoppedExpect g s β a ρ M A N t
      (fun Y => Set.indicator {Y | Jlive g Y = 0 ∧ A * Kfun M A t < |Ldot g a ρ Y|}
        (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y) ≤
      ENNReal.ofReal (Ct * Real.exp (β * (M + Kfun M A t))) *
        ENNReal.ofReal (Cl * Real.exp (-c * (A * Kfun M A t))) := by
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (hint.trans hl') (by positivity)
  refine hfin.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hexp : Real.exp (β * (M + Kfun M A t)) * Real.exp (-c * (A * Kfun M A t)) ≤
      Real.exp (-Kfun M A t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hβM : β * M ≤ β * (Kfun M A t / 2) := mul_le_mul_of_nonneg_left hMK hβ.le
    have hcAK : (3 * β / 2 + 1) * Kfun M A t ≤ (c * A) * Kfun M A t :=
      mul_le_mul_of_nonneg_right hcA hK0
    nlinarith
  calc Ct * Real.exp (β * (M + Kfun M A t)) * (Cl * Real.exp (-c * (A * Kfun M A t)))
      = (Ct * Cl) * (Real.exp (β * (M + Kfun M A t)) * Real.exp (-c * (A * Kfun M A t))) := by ring
    _ ≤ (Ct * Cl) * Real.exp (-Kfun M A t) := mul_le_mul_of_nonneg_left hexp (by positivity)

end ThermalChaos.StopProofs
