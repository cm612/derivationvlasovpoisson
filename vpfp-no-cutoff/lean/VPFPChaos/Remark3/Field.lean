module

public import VPFPChaos.Remark3.Defs
public import VPFPChaos.Infra.Torus.Periodize

/-! # The field `E[h] = K * ρ_h` (Remark 3, R3.2-R3.6)

Near/far splitting of the kernel (`kernel_test_bound`, from `kernel_bounds` and
`integral_dper_rpow_near`), Tonelli for `K * ρ` (`field_tonelli`), and the `L^{13/3}` bound of the spatial density
by the tenth moment (`rho_L13_bound`). -/

@[expose] public section

namespace VPFPChaos.Remark3

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos
open scoped NNReal ENNReal

/-- `dper` is invariant under `z ↦ -z` (the periods are symmetric). -/
theorem dper_neg (G : Geometry) (z : Pos) : dper G (-z) = dper G z := by
  have hP : (fun w : Pos => -w) '' G.periods = G.periods := by
    cases G with
    | whole =>
      ext w
      simp [Geometry.periods]
    | torus =>
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩ i
        obtain ⟨n, hn⟩ := hu i
        exact ⟨-n, by simp [hn]⟩
      · intro hw
        refine ⟨-w, ?_, neg_neg w⟩
        intro i
        obtain ⟨n, hn⟩ := hw i
        exact ⟨-n, by simp [hn]⟩
  have := Metric.infDist_image isometry_neg (x := z) (t := G.periods)
  rw [hP] at this
  exact this

/-- For fixed `y`, almost every `x` satisfies `x - y ∉ periods`. -/
theorem ae_sub_notMem_periods (G : Geometry) (y : Pos) :
    ∀ᵐ x ∂(volume : Measure Pos), x - y ∉ G.periods := by
  rw [ae_iff]
  have hc : ((fun p : Pos => p + y) '' G.periods).Countable :=
    (periods_countable G).image _
  refine measure_mono_null (fun a ha => ?_) (hc.measure_zero volume)
  exact ⟨a - y, not_not.mp ha, by simp⟩

/-- The near part `u ↦ dper(u)^{-2} 1_{dper(u) < r}` of the kernel bound. -/
noncomputable def nearPow (G : Geometry) (r : ℝ) (u : Pos) : ℝ :=
  if dper G u < r then dper G u ^ (-2 : ℝ) else 0

theorem nearPow_nonneg (G : Geometry) (r : ℝ) (u : Pos) : 0 ≤ nearPow G r u := by
  unfold nearPow dper
  split_ifs
  · exact Real.rpow_nonneg Metric.infDist_nonneg _
  · exact le_rfl

theorem measurable_nearPow (G : Geometry) (r : ℝ) : Measurable (nearPow G r) := by
  unfold nearPow
  exact Measurable.ite (measurableSet_lt (continuous_dper G).measurable measurable_const)
    ((continuous_dper G).measurable.pow_const _) measurable_const

/-- `∫_cell nearPow(x - y) dx = 4π r` (the second-slot lemma, using the symmetry of `dper`). -/
theorem integral_nearPow (G : Geometry) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) (y : Pos) :
    ∫ x in G.cell, nearPow G r (x - y) = 4 * Real.pi * r := by
  have h := integral_dper_rpow_near G (s := 2) (by norm_num) hr hr2 y
  have e : (fun x => nearPow G r (x - y)) =
      fun x => if dper G (y - x) < r then dper G (y - x) ^ (-2 : ℝ) else 0 := by
    funext x
    rw [← neg_sub x y, dper_neg]
    rfl
  rw [e, h]
  norm_num

theorem integrable_nearPow (G : Geometry) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) (y : Pos) :
    Integrable (fun x => nearPow G r (x - y)) (volume.restrict G.cell) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_nearPow G hr hr2 y]
  positivity

theorem rpow_neg_two_eq (d : ℝ) (hd : 0 < d) : d ^ (-2 : ℝ) = (d⁻¹) ^ 2 := by
  rw [Real.rpow_neg hd.le, Real.rpow_two, inv_pow]

/-- **R3.4 (`kernel_test_bound`).** Near/far split: `|K| * j ≲ r ‖j‖_∞ + r^{-2} ‖j‖_1`, uniformly in `y`. -/
theorem kernel_test_bound (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
    ∀ j : Pos → ℝ≥0∞, Measurable j → ∀ J : ℝ, 0 ≤ J → (∀ x, j x ≤ ENNReal.ofReal J) → ∀ y : Pos,
      ∫⁻ x in I.geom.cell, ‖I.K (x - y)‖ₑ * j x ≤
        ENNReal.ofReal (C * r * J) + ENNReal.ofReal (C * (r⁻¹) ^ 2) * ∫⁻ x in I.geom.cell, j x := by
  obtain ⟨CK, hCK0, hCK⟩ := kernel_bounds I
  refine ⟨4 * Real.pi * CK + CK, by positivity, fun r hr hr2 j hj J hJ hjJ y => ?_⟩
  set N : Pos → ℝ := fun x => CK * nearPow I.geom r (x - y) with hN
  have hNm : Measurable N :=
    ((measurable_nearPow I.geom r).comp (measurable_id.sub_const y)).const_mul CK
  have hNint : Integrable N (volume.restrict I.geom.cell) :=
    (integrable_nearPow I.geom hr hr2 y).const_mul CK
  have hNnn : ∀ x, 0 ≤ N x := fun x => mul_nonneg hCK0 (nearPow_nonneg _ _ _)
  have hpt : ∀ᵐ x ∂(volume.restrict I.geom.cell),
      ‖I.K (x - y)‖ₑ ≤ ENNReal.ofReal (N x) + ENNReal.ofReal (CK * (r⁻¹) ^ 2) := by
    filter_upwards [ae_restrict_of_ae (ae_sub_notMem_periods I.geom y)] with x hx
    have hd : 0 < dper I.geom (x - y) := perDist_pos_of_notMem_periods I hx
    have hb : ‖I.K (x - y)‖ ≤ CK * dper I.geom (x - y) ^ (-2 : ℝ) := (hCK (x - y) hx).1
    rw [← ofReal_norm]
    by_cases hlt : dper I.geom (x - y) < r
    · have hNx : N x = CK * dper I.geom (x - y) ^ (-2 : ℝ) := by
        simp [hN, nearPow, hlt]
      have : ‖I.K (x - y)‖ ≤ N x := by rw [hNx]; exact hb
      exact (ENNReal.ofReal_le_ofReal this).trans le_self_add
    · have hNx : N x = 0 := by simp [hN, nearPow, hlt]
      have hle : r ≤ dper I.geom (x - y) := not_lt.mp hlt
      have hinv : (dper I.geom (x - y))⁻¹ ≤ r⁻¹ := inv_anti₀ hr hle
      have h2 : (dper I.geom (x - y) ^ (-2 : ℝ)) ≤ (r⁻¹) ^ 2 := by
        rw [rpow_neg_two_eq _ hd]
        exact pow_le_pow_left₀ (inv_nonneg.2 hd.le) hinv 2
      have : ‖I.K (x - y)‖ ≤ CK * (r⁻¹) ^ 2 := by
        calc ‖I.K (x - y)‖ ≤ CK * dper I.geom (x - y) ^ (-2 : ℝ) := hb
          _ ≤ CK * (r⁻¹) ^ 2 := mul_le_mul_of_nonneg_left h2 hCK0
      rw [hNx, ENNReal.ofReal_zero, zero_add]
      exact ENNReal.ofReal_le_ofReal this
  have hA : Measurable fun x => ENNReal.ofReal (N x) * j x :=
    (ENNReal.measurable_ofReal.comp hNm).mul hj
  have hint1 : ∫⁻ x in I.geom.cell, ENNReal.ofReal (N x) * j x
      ≤ ENNReal.ofReal (J * (CK * (4 * Real.pi * r))) := by
    have hI : ∫⁻ x in I.geom.cell, ENNReal.ofReal (N x) = ENNReal.ofReal (∫ x in I.geom.cell, N x) :=
      (ofReal_integral_eq_lintegral_ofReal hNint (ae_of_all _ hNnn)).symm
    have hval : ∫ x in I.geom.cell, N x = CK * (4 * Real.pi * r) := by
      simp only [hN]
      rw [integral_const_mul, integral_nearPow I.geom hr hr2 y]
    calc ∫⁻ x in I.geom.cell, ENNReal.ofReal (N x) * j x
        ≤ ∫⁻ x in I.geom.cell, ENNReal.ofReal (N x) * ENNReal.ofReal J :=
          lintegral_mono fun x => by gcongr; exact hjJ x
      _ = (∫⁻ x in I.geom.cell, ENNReal.ofReal (N x)) * ENNReal.ofReal J :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (J * (CK * (4 * Real.pi * r))) := by
          rw [hI, hval, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  calc ∫⁻ x in I.geom.cell, ‖I.K (x - y)‖ₑ * j x
      ≤ ∫⁻ x in I.geom.cell, (ENNReal.ofReal (N x) * j x + ENNReal.ofReal (CK * (r⁻¹) ^ 2) * j x) :=
        lintegral_mono_ae (hpt.mono fun x hx => by
          rw [← add_mul]
          gcongr)
    _ = (∫⁻ x in I.geom.cell, ENNReal.ofReal (N x) * j x)
          + ENNReal.ofReal (CK * (r⁻¹) ^ 2) * ∫⁻ x in I.geom.cell, j x := by
        rw [lintegral_add_left hA, lintegral_const_mul _ hj]
    _ ≤ ENNReal.ofReal (J * (CK * (4 * Real.pi * r)))
          + ENNReal.ofReal (CK * (r⁻¹) ^ 2) * ∫⁻ x in I.geom.cell, j x := add_le_add_left hint1 _
    _ ≤ ENNReal.ofReal ((4 * Real.pi * CK + CK) * r * J)
          + ENNReal.ofReal ((4 * Real.pi * CK + CK) * (r⁻¹) ^ 2) * ∫⁻ x in I.geom.cell, j x := by
        have hCJ : 0 ≤ CK * r * J := by positivity
        have hsq : 0 ≤ 4 * Real.pi * CK * (r⁻¹) ^ 2 := by positivity
        have h1 : ENNReal.ofReal (J * (CK * (4 * Real.pi * r)))
            ≤ ENNReal.ofReal ((4 * Real.pi * CK + CK) * r * J) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [hCJ])
        have h2 : ENNReal.ofReal (CK * (r⁻¹) ^ 2)
            ≤ ENNReal.ofReal ((4 * Real.pi * CK + CK) * (r⁻¹) ^ 2) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [hsq])
        exact add_le_add h1 (mul_le_mul_left h2 _)


/-- `ofReal (∫ f) ≤ ∫⁻ ofReal f` for nonnegative `f` (no integrability needed). -/
theorem ofReal_integral_le_lintegral_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)).le
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

/-- Fibrewise splitting at radius `R`: `∫ f ≤ Λ c R³ + R^{-10} ∫ |v|^{10} f` with `c = |B_1|`. -/
theorem fiber_split (Λ R : ℝ) (hΛ : 0 ≤ Λ) (hR : 0 < R) (f : Pos → ℝ) (hf0 : ∀ v, 0 ≤ f v)
    (hfΛ : ∀ v, f v ≤ Λ) :
    ∫⁻ v, ENNReal.ofReal (f v) ≤
      ENNReal.ofReal (Λ * (volume (Metric.ball (0 : Pos) 1)).toReal * R ^ 3)
        + ENNReal.ofReal ((R⁻¹) ^ 10) * ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 10 * f v) := by
  have hVfin : volume (Metric.ball (0 : Pos) 1) ≠ ⊤ := (measure_ball_lt_top).ne
  set V : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hVdef
  have hVe : volume (Metric.ball (0 : Pos) 1) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal hVfin).symm
  have hBall : volume (Metric.ball (0 : Pos) R)
      = ENNReal.ofReal (R ^ 3) * volume (Metric.ball (0 : Pos) 1) := by
    rw [Measure.addHaar_ball volume (0 : Pos) hR.le, finrank_euclideanSpace_fin]
  rw [← lintegral_add_compl _ measurableSet_ball]
  refine add_le_add ?_ ?_
  · calc ∫⁻ v in Metric.ball (0 : Pos) R, ENNReal.ofReal (f v)
        ≤ ∫⁻ v in Metric.ball (0 : Pos) R, ENNReal.ofReal Λ :=
          lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hfΛ v)
      _ = ENNReal.ofReal Λ * volume (Metric.ball (0 : Pos) R) := setLIntegral_const _ _
      _ = ENNReal.ofReal (Λ * V * R ^ 3) := by
          rw [hBall, hVe, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ R ^ 3),
            ← ENNReal.ofReal_mul hΛ]
          congr 1
          ring
  · calc ∫⁻ v in (Metric.ball (0 : Pos) R)ᶜ, ENNReal.ofReal (f v)
        ≤ ∫⁻ v in (Metric.ball (0 : Pos) R)ᶜ,
            ENNReal.ofReal ((R⁻¹) ^ 10) * ENNReal.ofReal (‖v‖ ^ 10 * f v) := by
          refine setLIntegral_mono' measurableSet_ball.compl fun v hv => ?_
          have hle : R ≤ ‖v‖ := by
            have : ¬ (‖v‖ < R) := fun h => hv (by simpa [Metric.mem_ball] using h)
            exact not_lt.mp this
          have h1 : 1 ≤ ‖v‖ ^ 10 * (R⁻¹) ^ 10 := by
            rw [← mul_pow]
            apply one_le_pow₀
            rw [← div_eq_mul_inv, one_le_div hR]
            exact hle
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (R⁻¹) ^ 10)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc f v = 1 * f v := (one_mul _).symm
            _ ≤ (‖v‖ ^ 10 * (R⁻¹) ^ 10) * f v := mul_le_mul_of_nonneg_right h1 (hf0 v)
            _ = (R⁻¹) ^ 10 * (‖v‖ ^ 10 * f v) := by ring
      _ = ENNReal.ofReal ((R⁻¹) ^ 10) * ∫⁻ v in (Metric.ball (0 : Pos) R)ᶜ,
            ENNReal.ofReal (‖v‖ ^ 10 * f v) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((R⁻¹) ^ 10) * ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 10 * f v) :=
          mul_le_mul_of_nonneg_left (lintegral_mono' Measure.restrict_le_self le_rfl) zero_le

/-- Optimisation in the radius: `ρ ≤ Λ c R³ + R^{-10} m` for all `R > 0` gives `ρ^{13/3} ≤ (c+1)^{13/3} Λ^{10/3} m`. -/
theorem real_opt (Λ c m ρ : ℝ) (hΛ : 0 < Λ) (hc : 0 ≤ c) (hm : 0 ≤ m) (hρ : 0 ≤ ρ)
    (h : ∀ R : ℝ, 0 < R → ρ ≤ Λ * c * R ^ 3 + (R⁻¹) ^ 10 * m) :
    ρ ^ (13 / 3 : ℝ) ≤ (c + 1) ^ (13 / 3 : ℝ) * Λ ^ (10 / 3 : ℝ) * m := by
  rcases hm.eq_or_lt with hm0 | hmpos
  · subst hm0
    have hρ0 : ρ = 0 := by
      by_contra hne
      have hpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hne)
      have ha : 0 ≤ Λ * c := by positivity
      set R : ℝ := min 1 (ρ / (2 * (Λ * c + 1))) with hR
      have hRpos : 0 < R := lt_min one_pos (div_pos hpos (by positivity))
      have hR1 : R ≤ 1 := min_le_left _ _
      have hR2 : R ≤ ρ / (2 * (Λ * c + 1)) := min_le_right _ _
      have h0 := h R hRpos
      rw [mul_zero, add_zero] at h0
      have hR3 : R ^ 3 ≤ R := pow_le_of_le_one hRpos.le hR1 (by norm_num)
      have hR2' : R * (2 * (Λ * c + 1)) ≤ ρ := (le_div_iff₀ (by positivity)).1 hR2
      nlinarith [mul_le_mul_of_nonneg_left hR3 ha, mul_nonneg ha hRpos.le, mul_nonneg ha hpos.le]
    rw [hρ0, Real.zero_rpow (by norm_num), mul_zero]
  · set R : ℝ := (m / Λ) ^ (1 / 13 : ℝ) with hRdef
    have hRpos : 0 < R := Real.rpow_pos_of_pos (div_pos hmpos hΛ) _
    have hR13 : R ^ (13 : ℕ) = m / Λ := by
      rw [hRdef, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hmpos hΛ).le]
      norm_num
    have hmR : m = Λ * R ^ 13 := by
      rw [hR13]
      field_simp
    have hb := h R hRpos
    have hkey : Λ * c * R ^ 3 + (R⁻¹) ^ 10 * m = (c + 1) * Λ * R ^ 3 := by
      rw [hmR]
      field_simp
    rw [hkey] at hb
    have hpow := Real.rpow_le_rpow hρ hb (by norm_num : (0 : ℝ) ≤ 13 / 3)
    have hR3 : (R ^ 3 : ℝ) ^ (13 / 3 : ℝ) = R ^ (13 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
      norm_num
    have hR13' : R ^ (13 : ℝ) = R ^ (13 : ℕ) := by
      rw [← Real.rpow_natCast]
      norm_num
    have hL : Λ ^ (13 / 3 : ℝ) = Λ ^ (10 / 3 : ℝ) * Λ := by
      rw [show (13 / 3 : ℝ) = 10 / 3 + 1 by norm_num, Real.rpow_add hΛ, Real.rpow_one]
    calc ρ ^ (13 / 3 : ℝ) ≤ ((c + 1) * Λ * R ^ 3) ^ (13 / 3 : ℝ) := hpow
      _ = (c + 1) ^ (13 / 3 : ℝ) * Λ ^ (13 / 3 : ℝ) * (R ^ 3) ^ (13 / 3 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
      _ = (c + 1) ^ (13 / 3 : ℝ) * (Λ ^ (10 / 3 : ℝ) * Λ) * R ^ (13 : ℕ) := by
          rw [hR3, hR13', hL]
      _ = (c + 1) ^ (13 / 3 : ℝ) * Λ ^ (10 / 3 : ℝ) * m := by
          rw [hmR]
          ring

/-- Pointwise bound on the `13/3`-power of the spatial density of a fibre `f ∈ [0, Λ]`. -/
theorem fiber_bound (Λ : ℝ) (hΛ : 0 < Λ) (f : Pos → ℝ) (hf0 : ∀ v, 0 ≤ f v) (hfΛ : ∀ v, f v ≤ Λ) :
    ENNReal.ofReal (∫ v, f v) ^ (13 / 3 : ℝ) ≤
      ENNReal.ofReal ((volume (Metric.ball (0 : Pos) 1)).toReal + 1) ^ (13 / 3 : ℝ)
        * ENNReal.ofReal (Λ ^ (10 / 3 : ℝ))
        * ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 10 * f v) := by
  set c : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hcdef
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hc1 : 0 ≤ c + 1 := by linarith
  have hΛq : 0 ≤ Λ ^ (10 / 3 : ℝ) := Real.rpow_nonneg hΛ.le _
  have hc1q : 0 ≤ (c + 1) ^ (13 / 3 : ℝ) := Real.rpow_nonneg hc1 _
  set M : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 10 * f v) with hMdef
  have hρ0 : 0 ≤ ∫ v, f v := integral_nonneg hf0
  rcases eq_or_ne M ⊤ with hMtop | hMfin
  · have hne : ENNReal.ofReal (c + 1) ^ (13 / 3 : ℝ) * ENNReal.ofReal (Λ ^ (10 / 3 : ℝ)) ≠ 0 := by
      rw [ENNReal.ofReal_rpow_of_nonneg hc1 (by norm_num), ← ENNReal.ofReal_mul hc1q]
      exact (ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_pos_of_pos hΛ _))).ne'
    rw [hMtop, ENNReal.mul_top hne]
    exact le_top
  · set m : ℝ := M.toReal with hmdef
    have hMm : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hMfin).symm
    have hm : 0 ≤ m := ENNReal.toReal_nonneg
    have hbound : ∀ R : ℝ, 0 < R → ∫ v, f v ≤ Λ * c * R ^ 3 + (R⁻¹) ^ 10 * m := by
      intro R hR
      have h1 := ofReal_integral_le_lintegral_nonneg (μ := volume) f hf0
      have h2 := fiber_split Λ R hΛ.le hR f hf0 hfΛ
      have hnn : 0 ≤ Λ * c * R ^ 3 + (R⁻¹) ^ 10 * m :=
        add_nonneg (mul_nonneg (mul_nonneg hΛ.le hc) (by positivity)) (mul_nonneg (by positivity) hm)
      have h3 : ENNReal.ofReal (∫ v, f v) ≤ ENNReal.ofReal (Λ * c * R ^ 3 + (R⁻¹) ^ 10 * m) := by
        refine h1.trans (h2.trans (le_of_eq ?_))
        rw [← hMdef, hMm, ENNReal.ofReal_add (mul_nonneg (mul_nonneg hΛ.le hc) (by positivity))
          (mul_nonneg (by positivity) hm), ENNReal.ofReal_mul (p := (R⁻¹) ^ 10) (by positivity)]
      exact (ENNReal.ofReal_le_ofReal_iff hnn).1 h3
    have key := real_opt Λ c m (∫ v, f v) hΛ hc hm hρ0 hbound
    calc ENNReal.ofReal (∫ v, f v) ^ (13 / 3 : ℝ) = ENNReal.ofReal ((∫ v, f v) ^ (13 / 3 : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg hρ0 (by norm_num)
      _ ≤ ENNReal.ofReal ((c + 1) ^ (13 / 3 : ℝ) * Λ ^ (10 / 3 : ℝ) * m) :=
          ENNReal.ofReal_le_ofReal key
      _ = ENNReal.ofReal (c + 1) ^ (13 / 3 : ℝ) * ENNReal.ofReal (Λ ^ (10 / 3 : ℝ)) * M := by
          rw [hMm, ENNReal.ofReal_mul (mul_nonneg hc1q hΛq), ENNReal.ofReal_mul hc1q,
            ENNReal.ofReal_rpow_of_nonneg hc1 (by norm_num)]

/-- **R3.5 (`rho_L13_bound`).** `‖ρ_q‖_{13/3}^{13/3} ≲ Λ^{10/3} ∫ |v|^{10} q` for `0 ≤ q ≤ Λ`. -/
theorem rho_L13_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : ℝ) (G : Geometry), 0 < Λ → ∀ q : Phase → ℝ, Measurable q →
    (∀ z, 0 ≤ q z) → (∀ z, q z ≤ Λ) →
      ∫⁻ x in G.cell, ENNReal.ofReal (rhoOf q x) ^ (13 / 3 : ℝ) ≤
        ENNReal.ofReal (C * Λ ^ (10 / 3 : ℝ)) * ∫⁻ z in G.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * q z) := by
  have hc : 0 ≤ (volume (Metric.ball (0 : Pos) 1)).toReal := ENNReal.toReal_nonneg
  have hc1 : 0 ≤ (volume (Metric.ball (0 : Pos) 1)).toReal + 1 := by linarith
  refine ⟨((volume (Metric.ball (0 : Pos) 1)).toReal + 1) ^ (13 / 3 : ℝ),
    Real.rpow_nonneg hc1 _, fun Λ G hΛ q hq hq0 hqΛ => ?_⟩
  have hg : Measurable fun z : Phase => ENNReal.ofReal (‖z.2‖ ^ 10 * q z) :=
    ENNReal.measurable_ofReal.comp ((measurable_snd.norm.pow_const 10).mul hq)
  have hK : ENNReal.ofReal (((volume (Metric.ball (0 : Pos) 1)).toReal + 1) ^ (13 / 3 : ℝ) * Λ ^ (10 / 3 : ℝ))
      = ENNReal.ofReal ((volume (Metric.ball (0 : Pos) 1)).toReal + 1) ^ (13 / 3 : ℝ)
        * ENNReal.ofReal (Λ ^ (10 / 3 : ℝ)) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc1 _), ENNReal.ofReal_rpow_of_nonneg hc1 (by norm_num)]
  have hpt : ∀ x : Pos, ENNReal.ofReal (rhoOf q x) ^ (13 / 3 : ℝ)
      ≤ ENNReal.ofReal (((volume (Metric.ball (0 : Pos) 1)).toReal + 1) ^ (13 / 3 : ℝ) * Λ ^ (10 / 3 : ℝ))
        * ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 10 * q (x, v)) := fun x =>
    (fiber_bound Λ hΛ (fun v => q (x, v)) (fun v => hq0 _) (fun v => hqΛ _)).trans
      (le_of_eq (by rw [hK]))
  calc ∫⁻ x in G.cell, ENNReal.ofReal (rhoOf q x) ^ (13 / 3 : ℝ)
      ≤ ∫⁻ x in G.cell, ENNReal.ofReal (((volume (Metric.ball (0 : Pos) 1)).toReal + 1) ^ (13 / 3 : ℝ) * Λ ^ (10 / 3 : ℝ))
          * ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 10 * q (x, v)) := lintegral_mono fun x => hpt x
    _ = ENNReal.ofReal (((volume (Metric.ball (0 : Pos) 1)).toReal + 1) ^ (13 / 3 : ℝ) * Λ ^ (10 / 3 : ℝ))
          * ∫⁻ x in G.cell, ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 10 * q (x, v)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (((volume (Metric.ball (0 : Pos) 1)).toReal + 1) ^ (13 / 3 : ℝ) * Λ ^ (10 / 3 : ℝ))
          * ∫⁻ z in G.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * q z) := by
        congr 1
        exact (lintegral_prod_cell G.cell _ hg).symm

/-- The `13/10` power of the near part is the truncated power of exponent `13/5`. -/
theorem nearPow_rpow_eq (G : Geometry) (r : ℝ) (u : Pos) :
    nearPow G r u ^ (13 / 10 : ℝ) = if dper G u < r then dper G u ^ (-(13 / 5 : ℝ)) else 0 := by
  have hd0 : 0 ≤ dper G u := by
    unfold dper
    exact Metric.infDist_nonneg
  unfold nearPow
  split_ifs with h
  · rw [← Real.rpow_mul hd0]
    norm_num
  · rw [Real.zero_rpow (by norm_num)]

/-- `∫_cell (nearPow(x - y))^{13/10} dy = 4π r^{2/5} / (2/5)`, uniformly in `x`. -/
theorem lintegral_nearPow_rpow (G : Geometry) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) (x : Pos) :
    ∫⁻ y in G.cell, ENNReal.ofReal (nearPow G r (x - y)) ^ (13 / 10 : ℝ)
      = ENNReal.ofReal (4 * Real.pi * r ^ (3 - 13 / 5 : ℝ) / (3 - 13 / 5)) := by
  have hI : ∫ y in G.cell, nearPow G r (x - y) ^ (13 / 10 : ℝ)
      = 4 * Real.pi * r ^ (3 - 13 / 5 : ℝ) / (3 - 13 / 5) := by
    have e : (fun y => nearPow G r (x - y) ^ (13 / 10 : ℝ)) =
        fun y => if dper G (x - y) < r then dper G (x - y) ^ (-(13 / 5 : ℝ)) else 0 :=
      funext fun y => nearPow_rpow_eq G r (x - y)
    rw [e]
    exact integral_dper_rpow_near G (by norm_num) hr hr2 x
  have hpos : 0 < 4 * Real.pi * r ^ (3 - 13 / 5 : ℝ) / (3 - 13 / 5) :=
    div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.rpow_pos_of_pos hr _)) (by norm_num)
  have hint : Integrable (fun y => nearPow G r (x - y) ^ (13 / 10 : ℝ)) (volume.restrict G.cell) :=
    Integrable.of_integral_ne_zero (by rw [hI]; exact hpos.ne')
  calc ∫⁻ y in G.cell, ENNReal.ofReal (nearPow G r (x - y)) ^ (13 / 10 : ℝ)
      = ∫⁻ y in G.cell, ENNReal.ofReal (nearPow G r (x - y) ^ (13 / 10 : ℝ)) :=
        lintegral_congr fun y => ENNReal.ofReal_rpow_of_nonneg (nearPow_nonneg _ _ _) (by norm_num)
    _ = ENNReal.ofReal (∫ y in G.cell, nearPow G r (x - y) ^ (13 / 10 : ℝ)) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun y => Real.rpow_nonneg (nearPow_nonneg _ _ _) _)).symm
    _ = _ := by rw [hI]

/-- Hölder (exponents `13/3`, `13/10`) for the near part of the field against the `13/3` norm of `ρ`. -/
theorem holder_near (G : Geometry) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) (x : Pos)
    (ρ : Pos → ℝ) (hρm : Measurable ρ) (Ψ : ℝ≥0∞)
    (hΨ : ∫⁻ y in G.cell, ENNReal.ofReal (ρ y) ^ (13 / 3 : ℝ) ≤ Ψ) :
    ∫⁻ y in G.cell, ENNReal.ofReal (ρ y) * ENNReal.ofReal (nearPow G r (x - y))
      ≤ Ψ ^ (1 / (13 / 3 : ℝ)) * (ENNReal.ofReal (4 * Real.pi * r ^ (3 - 13 / 5 : ℝ) / (3 - 13 / 5)))
          ^ (1 / (13 / 10 : ℝ)) := by
  have hH : (13 / 3 : ℝ).HolderConjugate (13 / 10 : ℝ) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hf : AEMeasurable (fun y => ENNReal.ofReal (ρ y)) (volume.restrict G.cell) :=
    (ENNReal.measurable_ofReal.comp hρm).aemeasurable
  have hg : AEMeasurable (fun y => ENNReal.ofReal (nearPow G r (x - y))) (volume.restrict G.cell) :=
    (ENNReal.measurable_ofReal.comp ((measurable_nearPow G r).comp (measurable_const.sub measurable_id))).aemeasurable
  have hH' := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict G.cell) hH hf hg
  rw [← lintegral_nearPow_rpow G hr hr2 x]
  refine le_trans hH' ?_
  gcongr

/-- The kernel bound at radius `1/2`: `‖K z‖ ≤ CK · nearPow(z) + 4 CK` off the periods. -/
theorem kernel_near_far (I : Interaction) {CK : ℝ} (hCK0 : 0 ≤ CK)
    (hCK : ∀ x ∉ I.geom.periods, ‖I.K x‖ ≤ CK * dper I.geom x ^ (-2 : ℝ)) (z : Pos)
    (hz : z ∉ I.geom.periods) :
    ‖I.K z‖ ≤ CK * nearPow I.geom (1 / 2) z + 4 * CK := by
  have hb := hCK z hz
  have hd : 0 < dper I.geom z := perDist_pos_of_notMem_periods I hz
  by_cases hlt : dper I.geom z < 1 / 2
  · have hnp : nearPow I.geom (1 / 2) z = dper I.geom z ^ (-2 : ℝ) := by
      unfold nearPow
      exact if_pos hlt
    rw [hnp]
    nlinarith
  · have hnp : nearPow I.geom (1 / 2) z = 0 := by
      unfold nearPow
      exact if_neg hlt
    have hle : 1 / 2 ≤ dper I.geom z := not_lt.mp hlt
    have hinv : (dper I.geom z)⁻¹ ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hle
      rwa [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at h
    have h2 : dper I.geom z ^ (-2 : ℝ) ≤ 4 := by
      rw [rpow_neg_two_eq _ hd]
      calc (dper I.geom z)⁻¹ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 hd.le) hinv 2
        _ = 4 := by norm_num
    rw [hnp, mul_zero, zero_add]
    calc ‖I.K z‖ ≤ CK * dper I.geom z ^ (-2 : ℝ) := hb
      _ ≤ CK * 4 := mul_le_mul_of_nonneg_left h2 hCK0
      _ = 4 * CK := by ring

/-- Real-power identity used in the Hölder step: `(C Λ^{10/3} J)^{1/(13/3)} = C^{3/13} Λ^{10/13} J^{3/13}`. -/
theorem rho_rpow_identity (C Λ J : ℝ) (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hJ : 0 ≤ J) :
    (C * Λ ^ (10 / 3 : ℝ) * J) ^ (1 / (13 / 3 : ℝ)) = C ^ (3 / 13 : ℝ) * Λ ^ (10 / 13 : ℝ) * J ^ (3 / 13 : ℝ) := by
  have h1 : 0 ≤ C * Λ ^ (10 / 3 : ℝ) := mul_nonneg hC (Real.rpow_nonneg hΛ _)
  rw [show (1 / (13 / 3 : ℝ)) = 3 / 13 by norm_num, Real.mul_rpow h1 hJ,
    Real.mul_rpow hC (Real.rpow_nonneg hΛ _), ← Real.rpow_mul hΛ]
  norm_num

/-- **R3.6 (`field_sup_bound`).** `‖E[q]‖_∞ ≲ 1 + Λ^{10/13} J^{3/13}` for `q ≤ Λ`, mass `≤ 1`, tenth moment `≤ J`. -/
theorem field_sup_bound (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : ℝ, 0 < Λ → ∀ q : Phase → ℝ, Measurable q →
    (∀ z, 0 ≤ q z) → (∀ z, q z ≤ Λ) → ∫⁻ z in I.geom.domain, ENNReal.ofReal (q z) ≤ 1 →
    ∀ J : ℝ, 0 ≤ J → ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * q z) ≤ ENNReal.ofReal J →
    ∀ x : Pos, Integrable (fun y => rhoOf q y • I.K (x - y)) (volume.restrict I.geom.cell) ∧
      ‖kconv I (rhoOf q) x‖ ≤ C * (1 + Λ ^ (10 / 13 : ℝ) * J ^ (3 / 13 : ℝ)) := by
  obtain ⟨CK, hCK0, hCK⟩ := kernel_bounds I
  obtain ⟨C13, hC130, hC13⟩ := rho_L13_bound
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 4 * Real.pi * (1 / 2 : ℝ) ^ (3 - 13 / 5 : ℝ) / (3 - 13 / 5) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact div_nonneg (by positivity) (by norm_num)
  have hA : 0 ≤ C13 ^ (3 / 13 : ℝ) * Q ^ (10 / 13 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hC130 _) (Real.rpow_nonneg hQ0 _)
  refine ⟨CK * (C13 ^ (3 / 13 : ℝ) * Q ^ (10 / 13 : ℝ) + 4),
    mul_nonneg hCK0 (by linarith), ?_⟩
  intro Λ hΛ q hq hq0 hqΛ hmass J hJ hJm x
  have hρm : Measurable (rhoOf q) := measurable_rhoOf hq
  have hρ0 : ∀ y, 0 ≤ rhoOf q y := fun y => integral_nonneg fun v => hq0 _
  have hM : ∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf q y) ≤ 1 := by
    calc ∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf q y)
        ≤ ∫⁻ y in I.geom.cell, ∫⁻ v, ENNReal.ofReal (q (y, v)) :=
          lintegral_mono fun y => ofReal_integral_le_lintegral_nonneg (fun v => q (y, v)) (fun v => hq0 _)
      _ = ∫⁻ z in I.geom.domain, ENNReal.ofReal (q z) :=
          (lintegral_prod_cell I.geom.cell _ (ENNReal.measurable_ofReal.comp hq)).symm
      _ ≤ 1 := hmass
  have hL : ∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf q y) ^ (13 / 3 : ℝ)
      ≤ ENNReal.ofReal (C13 * Λ ^ (10 / 3 : ℝ) * J) := by
    calc ∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf q y) ^ (13 / 3 : ℝ)
        ≤ ENNReal.ofReal (C13 * Λ ^ (10 / 3 : ℝ)) * ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * q z) :=
          hC13 Λ I.geom hΛ q hq hq0 hqΛ
      _ ≤ ENNReal.ofReal (C13 * Λ ^ (10 / 3 : ℝ)) * ENNReal.ofReal J := by gcongr
      _ = ENNReal.ofReal (C13 * Λ ^ (10 / 3 : ℝ) * J) :=
          (ENNReal.ofReal_mul (mul_nonneg hC130 (Real.rpow_nonneg hΛ.le _))).symm
  have hHol := holder_near I.geom (r := 1 / 2) (by norm_num) le_rfl x (rhoOf q) hρm _ hL
  rw [← hQ] at hHol
  have hm1 : Measurable fun y => ENNReal.ofReal CK * (ENNReal.ofReal (rhoOf q y)
      * ENNReal.ofReal (nearPow I.geom (1 / 2) (x - y))) :=
    measurable_const.mul ((ENNReal.measurable_ofReal.comp hρm).mul
      (ENNReal.measurable_ofReal.comp ((measurable_nearPow _ _).comp (measurable_const.sub measurable_id))))
  have hTpt : ∀ᵐ y ∂(volume.restrict I.geom.cell), ‖rhoOf q y • I.K (x - y)‖ₑ
      ≤ ENNReal.ofReal CK * (ENNReal.ofReal (rhoOf q y) * ENNReal.ofReal (nearPow I.geom (1 / 2) (x - y)))
        + ENNReal.ofReal (4 * CK) * ENNReal.ofReal (rhoOf q y) := by
    filter_upwards [ae_restrict_of_ae (ae_notMem_periods I.geom x)] with y hy
    rw [eNorm_smul, Real.eNorm_of_nonneg (hρ0 y), ← ofReal_norm (I.K (x - y))]
    have hk := kernel_near_far I hCK0 (fun z hz => (hCK z hz).1) (x - y) hy
    have hK2 : ENNReal.ofReal ‖I.K (x - y)‖ ≤
        ENNReal.ofReal CK * ENNReal.ofReal (nearPow I.geom (1 / 2) (x - y)) + ENNReal.ofReal (4 * CK) := by
      refine (ENNReal.ofReal_le_ofReal hk).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (mul_nonneg hCK0 (nearPow_nonneg _ _ _)) (by linarith),
        ENNReal.ofReal_mul hCK0]
    calc ENNReal.ofReal (rhoOf q y) * ENNReal.ofReal ‖I.K (x - y)‖
        ≤ ENNReal.ofReal (rhoOf q y) * (ENNReal.ofReal CK * ENNReal.ofReal (nearPow I.geom (1 / 2) (x - y))
            + ENNReal.ofReal (4 * CK)) := by gcongr
      _ = ENNReal.ofReal CK * (ENNReal.ofReal (rhoOf q y) * ENNReal.ofReal (nearPow I.geom (1 / 2) (x - y)))
            + ENNReal.ofReal (4 * CK) * ENNReal.ofReal (rhoOf q y) := by ring
  have e1 : ∫⁻ y in I.geom.cell, ENNReal.ofReal CK * (ENNReal.ofReal (rhoOf q y)
      * ENNReal.ofReal (nearPow I.geom (1 / 2) (x - y)))
      = ENNReal.ofReal CK * (∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf q y)
          * ENNReal.ofReal (nearPow I.geom (1 / 2) (x - y))) :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have e2 : ∫⁻ y in I.geom.cell, ENNReal.ofReal (4 * CK) * ENNReal.ofReal (rhoOf q y)
      = ENNReal.ofReal (4 * CK) * (∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf q y)) :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hTint : (∫⁻ y in I.geom.cell, ‖rhoOf q y • I.K (x - y)‖ₑ)
      ≤ ENNReal.ofReal CK * (∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf q y)
          * ENNReal.ofReal (nearPow I.geom (1 / 2) (x - y)))
        + ENNReal.ofReal (4 * CK) * (∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf q y)) := by
    have e3 := lintegral_add_left (μ := volume.restrict I.geom.cell) hm1
        (fun y => ENNReal.ofReal (4 * CK) * ENNReal.ofReal (rhoOf q y))
    refine (lintegral_mono_ae hTpt).trans (le_of_eq ?_)
    rw [e3, e1, e2]
  have hpow : ENNReal.ofReal (C13 * Λ ^ (10 / 3 : ℝ) * J) ^ (1 / (13 / 3 : ℝ))
      = ENNReal.ofReal (C13 ^ (3 / 13 : ℝ) * Λ ^ (10 / 13 : ℝ) * J ^ (3 / 13 : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg hC130 (Real.rpow_nonneg hΛ.le _)) hJ)
      (by norm_num), rho_rpow_identity C13 Λ J hC130 hΛ.le hJ]
  have hQp : ENNReal.ofReal Q ^ (1 / (13 / 10 : ℝ)) = ENNReal.ofReal (Q ^ (10 / 13 : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hQ0 (by norm_num)]
    congr 1
    norm_num
  have hs1 : 0 ≤ C13 ^ (3 / 13 : ℝ) * Λ ^ (10 / 13 : ℝ) * J ^ (3 / 13 : ℝ) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hC130 _) (Real.rpow_nonneg hΛ.le _)) (Real.rpow_nonneg hJ _)
  have hs2 : 0 ≤ Q ^ (10 / 13 : ℝ) := Real.rpow_nonneg hQ0 _
  have hX : 0 ≤ Λ ^ (10 / 13 : ℝ) * J ^ (3 / 13 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hΛ.le _) (Real.rpow_nonneg hJ _)
  have hB0 : 0 ≤ CK * (C13 ^ (3 / 13 : ℝ) * Q ^ (10 / 13 : ℝ) * (Λ ^ (10 / 13 : ℝ) * J ^ (3 / 13 : ℝ)))
      + 4 * CK := by
    nlinarith [mul_nonneg hCK0 hA, mul_nonneg hCK0 hX, mul_nonneg (mul_nonneg hCK0 hA) hX]
  have hBnd : (∫⁻ y in I.geom.cell, ‖rhoOf q y • I.K (x - y)‖ₑ)
      ≤ ENNReal.ofReal (CK * (C13 ^ (3 / 13 : ℝ) * Q ^ (10 / 13 : ℝ) * (Λ ^ (10 / 13 : ℝ) * J ^ (3 / 13 : ℝ)))
          + 4 * CK) := by
    calc (∫⁻ y in I.geom.cell, ‖rhoOf q y • I.K (x - y)‖ₑ)
        ≤ ENNReal.ofReal CK * (∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf q y)
            * ENNReal.ofReal (nearPow I.geom (1 / 2) (x - y)))
          + ENNReal.ofReal (4 * CK) * (∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf q y)) := hTint
      _ ≤ ENNReal.ofReal CK * (ENNReal.ofReal (C13 * Λ ^ (10 / 3 : ℝ) * J) ^ (1 / (13 / 3 : ℝ))
            * ENNReal.ofReal Q ^ (1 / (13 / 10 : ℝ))) + ENNReal.ofReal (4 * CK) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hHol zero_le) (mul_le_mul_of_nonneg_left hM zero_le)
      _ = ENNReal.ofReal (CK * (C13 ^ (3 / 13 : ℝ) * Q ^ (10 / 13 : ℝ) * (Λ ^ (10 / 13 : ℝ) * J ^ (3 / 13 : ℝ)))
          + 4 * CK) := by
          rw [hpow, hQp, mul_one, ← ENNReal.ofReal_mul hs1, ← ENNReal.ofReal_mul hCK0,
            ← ENNReal.ofReal_add (mul_nonneg hCK0 (mul_nonneg hs1 hs2)) (by linarith)]
          congr 1
          ring
  refine ⟨⟨(hρm.smul ((kernel_measurable I).comp (measurable_const.sub measurable_id))).aestronglyMeasurable,
    lt_of_le_of_lt hBnd ENNReal.ofReal_lt_top⟩, ?_⟩
  have hn : ‖kconv I (rhoOf q) x‖ₑ ≤ ENNReal.ofReal (CK * (C13 ^ (3 / 13 : ℝ) * Q ^ (10 / 13 : ℝ)
      * (Λ ^ (10 / 13 : ℝ) * J ^ (3 / 13 : ℝ))) + 4 * CK) :=
    (eNorm_integral_le_lintegral_eNorm _).trans hBnd
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hB0] at hn
  have hX : 0 ≤ Λ ^ (10 / 13 : ℝ) * J ^ (3 / 13 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hΛ.le _) (Real.rpow_nonneg hJ _)
  nlinarith [mul_nonneg hCK0 hA, mul_nonneg hCK0 hX]

/-- Pointwise bound of the convolution by the absolute convolution. -/
theorem enorm_kconv_le (I : Interaction) (ρ : Pos → ℝ) (hρ0 : ∀ y, 0 ≤ ρ y) (x : Pos) :
    ‖kconv I ρ x‖ₑ ≤ ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ := by
  unfold kconv
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
  rw [eNorm_smul, Real.eNorm_of_nonneg (hρ0 y)]

/-- Measurability of `(a, x) ↦ ∫_cell ρ(a, y) K(x - y) dy` for jointly measurable `ρ`. -/
theorem measurable_kconv_pair (I : Interaction) {α : Type*} [MeasurableSpace α] (ρ : α → Pos → ℝ)
    (hρ : Measurable fun p : α × Pos => ρ p.1 p.2) :
    Measurable fun p : α × Pos => kconv I (ρ p.1) p.2 := by
  have hF : StronglyMeasurable fun q : (α × Pos) × Pos => ρ q.1.1 q.2 • I.K (q.1.2 - q.2) := by
    refine Measurable.stronglyMeasurable ?_
    exact (hρ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).smul
      ((kernel_measurable I).comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
  exact (hF.integral_prod_right' (ν := volume.restrict I.geom.cell)).measurable

/-- Translation of the cell integral: `∫_{x - v ∈ cell} F = ∫_{cell} F(u + v)`. -/
theorem lintegral_translate_cell (F : Pos → ℝ≥0∞) (hF : Measurable F) (v : Pos) :
    ∫⁻ x in {x : Pos | x - v ∈ Geometry.cell Geometry.torus}, F x
      = ∫⁻ u in Geometry.cell Geometry.torus, F (u + v) := by
  have hm := (measurePreserving_sub_right (volume : Measure Pos) v)
  have h1 := hm.setLIntegral_comp_preimage (measurableSet_cell Geometry.torus)
    (f := fun u => F (u + v)) (hF.comp (measurable_id.add_const v))
  simp only [sub_add_cancel] at h1
  exact h1

/-- Finite covering of a ball by translates of the torus cell. -/
theorem cover_ball (x0 : Pos) (R : ℝ) :
    ∃ S : Finset Pos, Metric.closedBall x0 R ⊆ ⋃ v ∈ S, {x : Pos | x - v ∈ Geometry.cell Geometry.torus} := by
  set N : ℤ := ⌈‖x0‖ + R⌉ + 1 with hN
  refine ⟨(Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-N) N).image
    (fun n => (WithLp.toLp 2 (fun i => (n i : ℝ)) : Pos)), ?_⟩
  intro x hx
  have hxn : ‖x - x0‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hxnorm : ‖x‖ ≤ ‖x0‖ + R := by linarith [norm_sub_norm_le x x0]
  have hcoord : ∀ i, |x i| ≤ ‖x0‖ + R := fun i => by
    have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at h1
    linarith
  have hceil : (‖x0‖ + R) ≤ ((⌈‖x0‖ + R⌉ : ℤ) : ℝ) := Int.le_ceil _
  refine Set.mem_iUnion₂.2 ⟨(WithLp.toLp 2 (fun i => ((⌊x i⌋ : ℤ) : ℝ)) : Pos), ?_, ?_⟩
  · rw [Finset.mem_image]
    refine ⟨fun i => ⌊x i⌋, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hfl := Int.floor_le (x i)
    have hlt := Int.lt_floor_add_one (x i)
    have hbi := abs_le.1 (hcoord i)
    constructor
    · have key : ((-N : ℤ) : ℝ) < ((⌊x i⌋ : ℤ) : ℝ) := by
        push_cast [hN]
        linarith [hbi.1, hceil]
      exact_mod_cast key.le
    · have key : ((⌊x i⌋ : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
        push_cast [hN]
        linarith [hbi.2, hceil]
      exact_mod_cast key
  · intro i
    have hfl := Int.floor_le (x i)
    have hlt := Int.lt_floor_add_one (x i)
    simp only [Set.mem_setOf_eq, PiLp.sub_apply, WithLp.ofLp_toLp]
    constructor <;> linarith

/-- Uniform bound of `∫_{B} |K(x - y)| dx` over the unit ball `B`, uniformly in `y`. -/
theorem kernel_ball_bound (I : Interaction) (x0 : Pos) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ y : Pos, ∫⁻ x in Metric.closedBall x0 1, ‖I.K (x - y)‖ₑ ≤ M := by
  obtain ⟨C, hC0, hC⟩ := kernel_test_bound I
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  rcases (show I.geom = .whole ∨ I.geom = .torus by cases I.geom <;> simp) with hG | hG
  · refine ⟨ENNReal.ofReal (C * (1 / 2) * 1) + ENNReal.ofReal (C * ((1 / 2 : ℝ)⁻¹) ^ 2)
        * volume (Metric.closedBall x0 1), ?_, fun y => ?_⟩
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne⟩
    · have hj : Measurable ((Metric.closedBall x0 1).indicator (fun _ : Pos => (1 : ℝ≥0∞))) :=
        measurable_const.indicator measurableSet_closedBall
      have hb := hC (1 / 2) hr (by norm_num) _ hj 1 zero_le_one
        (fun x => by
          by_cases hx : x ∈ Metric.closedBall x0 1
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx]) y
      rw [hG] at hb
      have hcell : Geometry.cell Geometry.whole = Set.univ := rfl
      rw [hcell, Measure.restrict_univ] at hb
      have e1 : ∫⁻ x, ‖I.K (x - y)‖ₑ * (Metric.closedBall x0 1).indicator (fun _ : Pos => (1 : ℝ≥0∞)) x
          = ∫⁻ x in Metric.closedBall x0 1, ‖I.K (x - y)‖ₑ := by
        rw [← lintegral_indicator measurableSet_closedBall]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ Metric.closedBall x0 1
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx]
      have e2 : ∫⁻ x, (Metric.closedBall x0 1).indicator (fun _ : Pos => (1 : ℝ≥0∞)) x
          = volume (Metric.closedBall x0 1) := by
        rw [lintegral_indicator_const measurableSet_closedBall, one_mul]
      rw [e1] at hb
      rw [e2] at hb
      simpa [mul_one] using hb
  · obtain ⟨S, hS⟩ := cover_ball x0 1
    have hcov : Metric.closedBall x0 1 ⊆
        ⋃ v : S, {x : Pos | x - (v : Pos) ∈ Geometry.cell Geometry.torus} := by
      intro x hx
      obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.1 (hS hx)
      exact Set.mem_iUnion.2 ⟨⟨v, hv⟩, hxv⟩
    have hC' := hC
    rw [hG] at hC'
    refine ⟨(S.card : ℝ≥0∞) * (ENNReal.ofReal (C * (1 / 2) * 1) + ENNReal.ofReal (C * ((1 / 2 : ℝ)⁻¹) ^ 2)),
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩), fun y => ?_⟩
    have hF : Measurable fun x : Pos => ‖I.K (x - y)‖ₑ :=
      ((kernel_measurable I).comp (measurable_id.sub_const y)).eNorm
    have per : ∀ v : Pos, ∫⁻ x in {x : Pos | x - v ∈ Geometry.cell Geometry.torus}, ‖I.K (x - y)‖ₑ
        ≤ ENNReal.ofReal (C * (1 / 2) * 1) + ENNReal.ofReal (C * ((1 / 2 : ℝ)⁻¹) ^ 2) := by
      intro v
      rw [lintegral_translate_cell _ hF v]
      have hcellv : ∫⁻ u in Geometry.cell Geometry.torus, ‖I.K (u + v - y)‖ₑ
          = ∫⁻ u in Geometry.cell Geometry.torus, ‖I.K (u - (y - v))‖ₑ * (fun _ : Pos => (1 : ℝ≥0∞)) u :=
        lintegral_congr fun u => by
          rw [show u + v - y = u - (y - v) by abel]
          simp
      rw [hcellv]
      refine (hC' (1 / 2) hr (by norm_num) (fun _ => 1) measurable_const 1 zero_le_one
        (fun _ => by simp) (y - v)).trans (le_of_eq ?_)
      simp only [setLIntegral_const, VPFPChaos.Torus.unitCell_volume, mul_one]
    calc ∫⁻ x in Metric.closedBall x0 1, ‖I.K (x - y)‖ₑ
        ≤ ∫⁻ x in ⋃ v : S, {x : Pos | x - (v : Pos) ∈ Geometry.cell Geometry.torus}, ‖I.K (x - y)‖ₑ :=
          lintegral_mono_set hcov
      _ ≤ ∑' v : S, ∫⁻ x in {x : Pos | x - (v : Pos) ∈ Geometry.cell Geometry.torus}, ‖I.K (x - y)‖ₑ :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' _ : S, (ENNReal.ofReal (C * (1 / 2) * 1) + ENNReal.ofReal (C * ((1 / 2 : ℝ)⁻¹) ^ 2)) :=
          ENNReal.tsum_le_tsum fun v => per v
      _ = (S.card : ℝ≥0∞) * (ENNReal.ofReal (C * (1 / 2) * 1) + ENNReal.ofReal (C * ((1 / 2 : ℝ)⁻¹) ^ 2)) := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- Measurability of `x ↦ ∫_cell ρ(y) K(x - y) dy` for measurable `ρ`. -/
theorem measurable_kconv' (I : Interaction) (ρ : Pos → ℝ) (hρm : Measurable ρ) :
    Measurable (kconv I ρ) :=
  (measurable_kconv_pair I (fun _ : Unit => ρ) (hρm.comp measurable_snd)).comp
    ((measurable_const (a := ())).prodMk measurable_id)

/-- Local integrability of the convolution `K * ρ` on unit balls, from `ρ ≥ 0` with mass at most one. -/
theorem integrable_field_ball (I : Interaction) (ρ : Pos → ℝ) (hρm : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hmass : ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) ≤ 1) (x0 : Pos) :
    IntegrableOn (kconv I ρ) (Metric.closedBall x0 1) volume := by
  obtain ⟨M, hMtop, hM⟩ := kernel_ball_bound I x0
  have hF : Measurable fun p : Pos × Pos => ENNReal.ofReal (ρ p.2) * ‖I.K (p.1 - p.2)‖ₑ :=
    (ENNReal.measurable_ofReal.comp (hρm.comp measurable_snd)).mul
      (((kernel_measurable I).comp (measurable_fst.sub measurable_snd)).eNorm)
  have hfin : ∫⁻ x in Metric.closedBall x0 1, ‖kconv I ρ x‖ₑ < ⊤ := by
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 hMtop)
    calc ∫⁻ x in Metric.closedBall x0 1, ‖kconv I ρ x‖ₑ
        ≤ ∫⁻ x in Metric.closedBall x0 1, ∫⁻ y in I.geom.cell,
            ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ :=
          lintegral_mono fun x => enorm_kconv_le I ρ hρ0 x
      _ = ∫⁻ y in I.geom.cell, ∫⁻ x in Metric.closedBall x0 1,
            ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ :=
          lintegral_lintegral_swap hF.aemeasurable
      _ ≤ ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * M := by
          refine lintegral_mono fun y => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_of_nonneg_left (hM y) zero_le
      _ = (∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y)) * M := lintegral_mul_const' _ _ hMtop
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hmass zero_le
      _ = M := one_mul M
  exact ⟨(measurable_kconv' I ρ hρm).aestronglyMeasurable, hfin⟩

/-- **R3.2 Tonelli for the field.** `∫ |K * ρ| j ≤ ∫ ρ(y) (|K| * j)(y) dy` for `ρ ≥ 0`. -/
theorem field_tonelli (I : Interaction) (ρ : Pos → ℝ) (hρ : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (j : Pos → ℝ≥0∞) (hj : Measurable j) :
    ∫⁻ x in I.geom.cell, ‖kconv I ρ x‖ₑ * j x ≤
      ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ∫⁻ x in I.geom.cell, ‖I.K (x - y)‖ₑ * j x := by
  have hK := kernel_measurable I
  have hkey : ∀ x, ‖kconv I ρ x‖ₑ ≤ ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ := by
    intro x
    unfold kconv
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
    rw [eNorm_smul, Real.eNorm_of_nonneg (hρ0 y)]
  have hF : Measurable (fun p : Pos × Pos => ENNReal.ofReal (ρ p.2) * ‖I.K (p.1 - p.2)‖ₑ * j p.1) :=
    ((ENNReal.measurable_ofReal.comp (hρ.comp measurable_snd)).mul
      (hK.comp (measurable_fst.sub measurable_snd)).eNorm).mul (hj.comp measurable_fst)
  calc ∫⁻ x in I.geom.cell, ‖kconv I ρ x‖ₑ * j x
      ≤ ∫⁻ x in I.geom.cell, (∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ) * j x :=
        lintegral_mono fun x => by gcongr; exact hkey x
    _ = ∫⁻ x in I.geom.cell, ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ * j x := by
        refine lintegral_congr fun x => ?_
        have hfx : Measurable fun y => ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ :=
          (ENNReal.measurable_ofReal.comp hρ).mul ((hK.comp (measurable_const.sub measurable_id)).eNorm)
        exact (lintegral_mul_const (j x) hfx).symm
    _ = ∫⁻ y in I.geom.cell, ∫⁻ x in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ * j x :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ∫⁻ x in I.geom.cell, ‖I.K (x - y)‖ₑ * j x := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [mul_assoc]

variable {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}

/-- Auxiliary form of `field_basic`: `H` is a jointly measurable extension of the density `h` by zero
outside `(0, T)`. Gives local integrability of the field and measurability of `Efield`. -/
theorem field_basic_aux (hS : IsSmoothProbSolution I T fIn h) (H : ℝ × Phase → ℝ) (hH : Measurable H)
    (hH1 : ∀ t ∈ Ioo (0 : ℝ) T, ∀ z, H (t, z) = h t z)
    (hH0 : ∀ t, t ∉ Ioo (0 : ℝ) T → ∀ z, H (t, z) = 0) :
    (∀ t ∈ Ioo (0 : ℝ) T, LocallyIntegrable (fieldOf I h t) volume) ∧
      Measurable (fun p : ℝ × Pos => Efield I T h p.1 p.2) := by
  have hF : Measurable fun q : (ℝ × Pos) × Pos => H (q.1.1, (q.1.2, q.2)) :=
    hH.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hmeas : Measurable fun p : ℝ × Pos => ∫ v, H (p.1, (p.2, v)) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hEq : ∀ p : ℝ × Pos, Efield I T h p.1 p.2
      = kconv I (fun y => ∫ v, H (p.1, (y, v))) p.2 := by
    intro p
    by_cases ht : p.1 ∈ Ioo (0 : ℝ) T
    · have e : (fun y => ∫ v, H (p.1, (y, v))) = rhoOf (h p.1) := by
        funext y
        unfold rhoOf
        congr 1
        funext v
        exact hH1 p.1 ht (y, v)
      rw [Efield, if_pos ht, e]
      rfl
    · have e : (fun y => ∫ v, H (p.1, (y, v))) = fun _ => 0 := by
        funext y
        simp [hH0 p.1 ht]
      rw [Efield, if_neg ht, e]
      simp [kconv]
  have hEm : Measurable fun p : ℝ × Pos => Efield I T h p.1 p.2 := by
    have hfun : (fun p : ℝ × Pos => Efield I T h p.1 p.2)
        = fun p : ℝ × Pos => kconv I ((fun (t : ℝ) (y : Pos) => ∫ v, H (t, (y, v))) p.1) p.2 :=
      funext hEq
    rw [hfun]
    exact measurable_kconv_pair I (fun (t : ℝ) (y : Pos) => ∫ v, H (t, (y, v))) hmeas
  have hnn : ∀ t ∈ Ioo (0 : ℝ) T, ∀ y v, 0 ≤ H (t, (y, v)) := fun t ht y v => by
    rw [hH1 t ht]
    exact hS.nonneg t ht _
  have hmass : ∀ t ∈ Ioo (0 : ℝ) T, ∫⁻ y in I.geom.cell, ENNReal.ofReal (∫ v, H (t, (y, v))) ≤ 1 := by
    intro t ht
    have hg : Measurable (fun z : Phase => ENNReal.ofReal (H (t, z))) :=
      ENNReal.measurable_ofReal.comp (hH.comp (measurable_const.prodMk measurable_id))
    calc ∫⁻ y in I.geom.cell, ENNReal.ofReal (∫ v, H (t, (y, v)))
        ≤ ∫⁻ y in I.geom.cell, ∫⁻ v, ENNReal.ofReal (H (t, (y, v))) :=
          lintegral_mono fun y => ofReal_integral_le_lintegral_nonneg _ (fun v => hnn t ht y v)
      _ = ∫⁻ z in I.geom.cell ×ˢ (univ : Set Pos), ENNReal.ofReal (H (t, z)) :=
          (lintegral_prod_cell I.geom.cell (fun z : Phase => ENNReal.ofReal (H (t, z))) hg).symm
      _ = ∫⁻ z in I.geom.domain, ENNReal.ofReal (h t z) :=
          lintegral_congr fun z => by rw [hH1 t ht z]
      _ = 1 := hS.mass t ht
  have hloc : ∀ t ∈ Ioo (0 : ℝ) T, LocallyIntegrable (fieldOf I h t) volume := by
    intro t ht
    have e : rhoOf (h t) = fun y => ∫ v, H (t, (y, v)) := by
      funext y
      unfold rhoOf
      congr 1
      funext v
      exact (hH1 t ht (y, v)).symm
    have hρm : Measurable (fun y : Pos => ∫ v, H (t, (y, v))) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    have hρ0 : ∀ y, 0 ≤ ∫ v, H (t, (y, v)) := fun y => integral_nonneg fun v => hnn t ht y v
    have hf : fieldOf I h t = kconv I (fun y => ∫ v, H (t, (y, v))) := by
      funext x
      show kconv I (rhoOf (h t)) x = kconv I (fun y => ∫ v, H (t, (y, v))) x
      rw [e]
    rw [hf]
    intro x
    exact ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos,
      integrable_field_ball I _ hρm hρ0 (hmass t ht) x⟩
  exact ⟨hloc, hEm⟩

/-- **R3.3 Basic regularity of the field.** For a smooth probability solution, the field is locally
integrable on each time slice in `(0, T)`, and `(t, x) ↦ E(t, x)` is measurable. -/
theorem field_basic (hS : IsSmoothProbSolution I T fIn h) :
    (∀ t ∈ Ioo (0 : ℝ) T, LocallyIntegrable (fieldOf I h t) volume) ∧
      Measurable (fun p : ℝ × Pos => Efield I T h p.1 p.2) := by
  classical
  have hH : Measurable ((Ioo (0 : ℝ) T ×ˢ (univ : Set Phase)).piecewise
      (fun p : ℝ × Phase => h p.1 p.2) (fun _ => (0 : ℝ))) :=
    ContinuousOn.measurable_piecewise hS.smooth.continuousOn continuousOn_const
      (measurableSet_Ioo.prod MeasurableSet.univ)
  exact field_basic_aux hS _ hH
    (fun t ht z => Set.piecewise_eq_of_mem _ _ _ (Set.mk_mem_prod ht (Set.mem_univ z)))
    (fun t ht z => Set.piecewise_eq_of_notMem _ _ _ (fun hm => ht (Set.mem_prod.1 hm).1))

end VPFPChaos.Remark3
