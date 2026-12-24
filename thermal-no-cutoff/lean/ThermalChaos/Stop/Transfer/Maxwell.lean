module
public import ThermalChaos.Setting.Geometry
public import ThermalChaos.Stop.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Gate E2b, block A, velocity integral (A5a): proof file for `maxwell_integral_proof`
(plan `harness/blueprint/lean/StopProofs.lean`, statement `maxwell_integral` of `Stop/Maxwell.lean`).
Helpers are prefixed `mx_`.  Repulsive sign: the restriction is void and the prefactor is `≤ 1`.
Attractive sign: polar coordinates, `r₀ = 2√(S-1)`, `r = r₀ + t`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set Finset
open scoped ENNReal

/-- `∫_{t>0} exp(-c t) = 1/c` in `ℝ≥0∞`. -/
theorem mx_exp_int {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-c * t)) = ENNReal.ofReal (1 / c) := by
  have hI : ∫ t in Ioi (0:ℝ), Real.exp (-c * t) = 1 / c := by
    rw [integral_exp_mul_Ioi (a := -c) (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun t : ℝ => Real.exp (-c * t) :=
    ae_of_all _ fun t => (Real.exp_pos _).le
  have hm : AEStronglyMeasurable (fun t : ℝ => Real.exp (-c * t))
      (volume.restrict (Ioi (0:ℝ))) :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-c * t)).aestronglyMeasurable
  have h2 := integral_eq_lintegral_of_nonneg_ae hnn hm
  have hne : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-c * t))) ≠ ⊤ := by
    intro htop
    have h3 : (1 / c : ℝ) = 0 := by
      rw [← hI, h2, htop, ENNReal.toReal_top]
    have : 0 < 1 / c := by positivity
    linarith
  rw [← ENNReal.ofReal_toReal hne]
  congr 1
  rw [← h2, hI]

/-- Finite Gaussian moment on the half line. -/
theorem mx_gauss_fin {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ k * Real.exp (-β * t ^ 2 / 4)) ≠ ⊤ := by
  have hb : 0 < β / 4 := by positivity
  have hi := integrable_rpow_mul_exp_neg_mul_sq hb (s := (k:ℝ))
    (by have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith)
  have hI' : IntegrableOn (fun x : ℝ => x ^ (k:ℝ) * Real.exp (-(β / 4) * x ^ 2)) (Ioi (0:ℝ)) :=
    hi.integrableOn
  have h3 := hI'.lintegral_lt_top
  have e : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (k:ℝ) * Real.exp (-(β / 4) * t ^ 2))
      = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ k * Real.exp (-β * t ^ 2 / 4)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [Real.rpow_natCast]
    rw [show -(β / 4) * t ^ 2 = -β * t ^ 2 / 4 by ring]
  rw [← e]
  exact h3.ne

/-- Translation: `∫_{y>r} f(y-r) dy = ∫_{t>0} f(t)`. -/
theorem mx_transl (r : ℝ) (f : ℝ → ENNReal) :
    ∫⁻ y in Ioi r, f (y - r) = ∫⁻ t in Ioi (0:ℝ), f t := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have e : ∀ y : ℝ, (Ioi r).indicator (fun y => f (y - r)) y
      = (Ioi (0:ℝ)).indicator f (y + -r) := by
    intro y
    by_cases hy : r < y
    · have hy' : (0:ℝ) < y + -r := by linarith
      simp [Set.indicator, hy, hy', ← sub_eq_add_neg]
    · have hy' : ¬ (0:ℝ) < y + -r := by intro h; apply hy; linarith
      simp [Set.indicator, hy, hy', ← sub_eq_add_neg]
  simp_rw [e]
  exact lintegral_add_right_eq_self (μ := volume) ((Ioi (0:ℝ)).indicator f) (-r)

/-- `(r+t)^k ≤ 4 (r^k + t^k)` for `k ∈ {2,3}`, `r,t ≥ 0`. -/
theorem mx_pow_le {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (k : ℕ) (hk : k = 2 ∨ k = 3) :
    (r + t) ^ k ≤ 4 * (r ^ k + t ^ k) := by
  rcases hk with rfl | rfl
  · nlinarith [sq_nonneg (r - t), mul_nonneg hr ht]
  · nlinarith [mul_nonneg (add_nonneg hr ht) (sq_nonneg (r - t)), mul_nonneg hr ht,
      pow_nonneg hr 3, pow_nonneg ht 3]

/-- One-dimensional core: `∫_{y>r} y^{2+p} exp(-β(y²-r²)/4) dy ≤ A (1 + r^{1+p})`, `p ≤ 1`. -/
theorem mx_core {β : ℝ} (hβ : 0 < β) (p : ℕ) (hp : p ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 ≤ r →
      ∫⁻ y in Ioi r, ENNReal.ofReal (y ^ (2 + p) * Real.exp (-β * (y ^ 2 - r ^ 2) / 4))
        ≤ ENNReal.ofReal (A * (1 + r ^ (1 + p))) := by
  have hB : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (2 + p) * Real.exp (-β * t ^ 2 / 4))) ≠ ⊤ :=
    mx_gauss_fin hβ (2 + p)
  set B := ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (2 + p) * Real.exp (-β * t ^ 2 / 4)) with hBdef
  set Bt := B.toReal with hBt
  have hBt0 : 0 ≤ Bt := ENNReal.toReal_nonneg
  have hBof : ENNReal.ofReal Bt = B := ENNReal.ofReal_toReal hB
  have hk : 2 + p = 2 ∨ 2 + p = 3 := by
    rcases (show p = 0 ∨ p = 1 by omega) with h | h <;> simp [h]
  have h8 : 0 < 8 / β := by positivity
  refine ⟨8 / β + 4 * Bt + 1, by positivity, fun r hr => ?_⟩
  set g1 : ℝ → ENNReal := fun t =>
    ENNReal.ofReal (4 * r ^ (2 + p) * Real.exp (-(β * r / 2) * t)) with hg1
  set g2 : ℝ → ENNReal := fun t =>
    ENNReal.ofReal (4 * (t ^ (2 + p) * Real.exp (-β * t ^ 2 / 4))) with hg2
  have hpt : ∀ y ∈ Ioi r,
      ENNReal.ofReal (y ^ (2 + p) * Real.exp (-β * (y ^ 2 - r ^ 2) / 4))
        ≤ g1 (y - r) + g2 (y - r) := by
    intro y hy
    obtain ⟨t, rfl⟩ : ∃ t, y = r + t := ⟨y - r, by ring⟩
    have hy' : r < r + t := hy
    have ht0 : 0 ≤ t := by linarith
    simp only [add_sub_cancel_left]
    have hexp : -β * ((r + t) ^ 2 - r ^ 2) / 4 = -(β * r / 2) * t + -β * t ^ 2 / 4 := by ring
    have hX1 : Real.exp (-(β * r / 2) * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg (mul_nonneg hβ.le hr) ht0])
    have hY1 : Real.exp (-β * t ^ 2 / 4) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hβ.le (sq_nonneg t)])
    have hpow := mx_pow_le hr ht0 (2 + p) hk
    have key : (r + t) ^ (2 + p) * Real.exp (-β * ((r + t) ^ 2 - r ^ 2) / 4)
        ≤ 4 * r ^ (2 + p) * Real.exp (-(β * r / 2) * t)
          + 4 * (t ^ (2 + p) * Real.exp (-β * t ^ 2 / 4)) := by
      rw [hexp, Real.exp_add]
      have hXY1 : Real.exp (-(β * r / 2) * t) * Real.exp (-β * t ^ 2 / 4)
          ≤ Real.exp (-(β * r / 2) * t) :=
        mul_le_of_le_one_right (Real.exp_pos _).le hY1
      have hXY2 : Real.exp (-(β * r / 2) * t) * Real.exp (-β * t ^ 2 / 4)
          ≤ Real.exp (-β * t ^ 2 / 4) :=
        mul_le_of_le_one_left (Real.exp_pos _).le hX1
      have hr0 : 0 ≤ r ^ (2 + p) := pow_nonneg hr _
      have ht0' : 0 ≤ t ^ (2 + p) := pow_nonneg ht0 _
      have hE : 0 ≤ Real.exp (-(β * r / 2) * t) * Real.exp (-β * t ^ 2 / 4) :=
        (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
      nlinarith [mul_le_mul_of_nonneg_left hXY1 hr0, mul_le_mul_of_nonneg_left hXY2 ht0',
        mul_le_mul_of_nonneg_left hpow hE]
    have h1 : 0 ≤ 4 * r ^ (2 + p) * Real.exp (-(β * r / 2) * t) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hr _)) (Real.exp_pos _).le
    have h2 : 0 ≤ 4 * (t ^ (2 + p) * Real.exp (-β * t ^ 2 / 4)) :=
      mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg ht0 _) (Real.exp_pos _).le)
    show ENNReal.ofReal _ ≤ ENNReal.ofReal _ + ENNReal.ofReal _
    rw [← ENNReal.ofReal_add h1 h2]
    exact ENNReal.ofReal_le_ofReal key
  have hm1 : Measurable g1 := by
    rw [hg1]; exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hm2 : Measurable g2 := by
    rw [hg2]; exact ENNReal.measurable_ofReal.comp (by fun_prop)
  -- term 2
  have T2 : ∫⁻ t in Ioi (0:ℝ), g2 t = ENNReal.ofReal (4 * Bt) := by
    have e : ∀ t : ℝ, g2 t = ENNReal.ofReal 4 * ENNReal.ofReal (t ^ (2 + p) * Real.exp (-β * t ^ 2 / 4)) := by
      intro t
      rw [hg2]; dsimp only; rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ 4 by norm_num)]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hBdef, ← hBof,
      ENNReal.ofReal_mul (show (0:ℝ) ≤ 4 by norm_num)]
  -- term 1
  have T1 : ∫⁻ t in Ioi (0:ℝ), g1 t ≤ ENNReal.ofReal (8 / β * r ^ (1 + p)) := by
    rcases hr.eq_or_lt with h0 | hpos
    · subst h0
      have : ∀ t : ℝ, g1 t = 0 := by
        intro t
        rw [hg1]
        simp [zero_pow (show 2 + p ≠ 0 by omega)]
      simp [this]
    · have hc : 0 < β * r / 2 := div_pos (mul_pos hβ hpos) two_pos
      have e : ∀ t : ℝ, g1 t = ENNReal.ofReal (4 * r ^ (2 + p)) *
          ENNReal.ofReal (Real.exp (-(β * r / 2) * t)) := by
        intro t
        rw [hg1]; dsimp only; rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (pow_nonneg hr _))]
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mx_exp_int hc,
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (pow_nonneg hr _))]
      apply le_of_eq
      congr 1
      rw [show 2 + p = (1 + p) + 1 by ring, pow_succ]
      field_simp
      ring
  have hx : 0 ≤ r ^ (1 + p) := pow_nonneg hr _
  have hsum : ENNReal.ofReal (8 / β * r ^ (1 + p)) + ENNReal.ofReal (4 * Bt)
      = ENNReal.ofReal (8 / β * r ^ (1 + p) + 4 * Bt) :=
    (ENNReal.ofReal_add (by positivity) (by linarith)).symm
  calc ∫⁻ y in Ioi r, ENNReal.ofReal (y ^ (2 + p) * Real.exp (-β * (y ^ 2 - r ^ 2) / 4))
      ≤ ∫⁻ y in Ioi r, (g1 (y - r) + g2 (y - r)) :=
        setLIntegral_mono' measurableSet_Ioi (fun y hy => hpt y hy)
    _ = (∫⁻ y in Ioi r, g1 (y - r)) + ∫⁻ y in Ioi r, g2 (y - r) :=
        lintegral_add_left (hm1.comp (measurable_id.sub_const r)) _
    _ = (∫⁻ t in Ioi (0:ℝ), g1 t) + ∫⁻ t in Ioi (0:ℝ), g2 t := by
        rw [mx_transl r g1, mx_transl r g2]
    _ ≤ ENNReal.ofReal (8 / β * r ^ (1 + p)) + ENNReal.ofReal (4 * Bt) :=
        add_le_add T1 T2.le
    _ = ENNReal.ofReal (8 / β * r ^ (1 + p) + 4 * Bt) := hsum
    _ ≤ ENNReal.ofReal ((8 / β + 4 * Bt + 1) * (1 + r ^ (1 + p))) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_nonneg hBt0 hx, mul_nonneg h8.le hx, mul_nonneg hBt0 h8.le]

/-- Radial profile of the Maxwell integrand (indicator of `a < y²/4`, prefactor `E`). -/
noncomputable def mx_prof (β E c a : ℝ) (p : ℕ) (y : ℝ) : ℝ :=
  Set.indicator {y : ℝ | a < y ^ 2 / 4} (fun y => E * (y ^ p * c * Real.exp (-β * y ^ 2 / 4))) y

theorem mx_prof_meas (β E c a : ℝ) (p : ℕ) : Measurable (mx_prof β E c a p) := by
  unfold mx_prof
  exact Measurable.indicator (by fun_prop) (measurableSet_lt measurable_const (by fun_prop))

theorem mx_prof_nonneg {β E c a : ℝ} {p : ℕ} (hE : 0 ≤ E) (hc : 0 ≤ c) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ mx_prof β E c a p y := by
  unfold mx_prof
  simp only [Set.indicator_apply, Set.mem_setOf_eq]
  split_ifs
  · exact mul_nonneg hE (mul_nonneg (mul_nonneg (pow_nonneg hy _) hc) (Real.exp_pos _).le)
  · exact le_rfl

/-- `IntegrableOn` from a finite lower lintegral on `Ioi 0`. -/
theorem mx_integrableOn_of_lint (f : ℝ → ℝ) (hm : Measurable f)
    (hnn : ∀ y ∈ Ioi (0:ℝ), 0 ≤ f y)
    (hfin : ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (f y) ≠ ⊤) : IntegrableOn f (Ioi (0:ℝ)) := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have e : ∫⁻ y in Ioi (0:ℝ), ‖f y‖ₑ = ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (f y) :=
    setLIntegral_congr_fun measurableSet_Ioi (fun y hy => Real.enorm_eq_ofReal (hnn y hy))
  rw [HasFiniteIntegral, e]
  exact lt_top_iff_ne_top.2 hfin

/-- Polar coordinates on `ℝ³` (Mathlib `integral_fun_norm_addHaar`), as an upper bound. -/
theorem mx_polar (prof : ℝ → ℝ) (hm : Measurable prof) (hnn : ∀ y, 0 ≤ y → 0 ≤ prof y)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y ^ 2 * prof y) ≤ ENNReal.ofReal M) :
    ∫⁻ w : Pos, ENNReal.ofReal (prof ‖w‖)
      ≤ ENNReal.ofReal (3 * volume.real (Metric.ball (0:Pos) 1) * M) := by
  have hd : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  have hIfin : (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y ^ 2 * prof y)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM
  have hint1 : IntegrableOn (fun y : ℝ => y ^ 2 * prof y) (Ioi (0:ℝ)) :=
    mx_integrableOn_of_lint (fun y : ℝ => y ^ 2 * prof y)
      (measurable_id.pow_const 2 |>.mul hm)
      (fun y hy => mul_nonneg (sq_nonneg y) (hnn y (le_of_lt hy))) hIfin
  have hint2 : Integrable (fun w : Pos => prof ‖w‖) := by
    refine (integrable_fun_norm_addHaar (volume : Measure Pos) (f := prof)).2 ?_
    rw [hd]
    refine hint1.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp [smul_eq_mul]
  have hpolar := integral_fun_norm_addHaar (volume : Measure Pos) prof
  have hTeq : ∫ y in Ioi (0:ℝ), y ^ (Module.finrank ℝ Pos - 1) • prof y
      = (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y ^ 2 * prof y)).toReal := by
    rw [hd]
    have hnn' : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun y : ℝ => y ^ (3 - 1) • prof y :=
      (ae_restrict_mem measurableSet_Ioi).mono fun y hy => by
        simp only [smul_eq_mul]
        exact mul_nonneg (by norm_num; exact pow_nonneg (le_of_lt hy) _) (hnn y (le_of_lt hy))
    rw [integral_eq_lintegral_of_nonneg_ae hnn' (by
      exact ((measurable_id.pow_const _).smul hm).aestronglyMeasurable)]
    congr 2
  have hlhs : ∫⁻ w : Pos, ENNReal.ofReal (prof ‖w‖)
      = ENNReal.ofReal (∫ w : Pos, prof ‖w‖) :=
    (ofReal_integral_eq_lintegral_ofReal hint2
      (ae_of_all _ fun w => hnn _ (norm_nonneg w))).symm
  have hT : (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y ^ 2 * prof y)).toReal ≤ M :=
    ENNReal.toReal_le_of_le_ofReal hM0 hM
  rw [hlhs, hpolar, hTeq, hd]
  apply ENNReal.ofReal_le_ofReal
  simp only [nsmul_eq_mul, smul_eq_mul]
  have hv : 0 ≤ volume.real (Metric.ball (0:Pos) 1) := measureReal_nonneg
  have := mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hv)
  push_cast
  nlinarith [this]

/-- Elementary constant bound `K c A (1 + r₀^{1+p}) ≤ (K c A (1 + 2^{1+p}) + 1) S^{(1+p)/2}`
for `0 ≤ r₀ ≤ 2√S`, `S ≥ 1`. -/
theorem mx_const_bound (K c A : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) (hA : 0 ≤ A) (p : ℕ) (S r₀ : ℝ)
    (hS : 1 ≤ S) (hr0 : 0 ≤ r₀) (hr : r₀ ≤ 2 * Real.sqrt S) :
    K * (c * A * (1 + r₀ ^ (1 + p))) ≤ (K * c * A * (1 + 2 ^ (1 + p)) + 1) * S ^ (((1:ℝ) + p) / 2) := by
  have hS0 : 0 < S := by linarith
  have hx1 : 1 ≤ S ^ (((1:ℝ) + p) / 2) := Real.one_le_rpow hS (by positivity)
  have hx0 : 0 ≤ S ^ (((1:ℝ) + p) / 2) := by linarith
  have hsq : (Real.sqrt S) ^ (1 + p) = S ^ (((1:ℝ) + p) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hS0.le]
    congr 1
    push_cast
    ring
  have hpow : r₀ ^ (1 + p) ≤ 2 ^ (1 + p) * S ^ (((1:ℝ) + p) / 2) := by
    calc r₀ ^ (1 + p) ≤ (2 * Real.sqrt S) ^ (1 + p) := pow_le_pow_left₀ hr0 hr _
      _ = 2 ^ (1 + p) * S ^ (((1:ℝ) + p) / 2) := by rw [mul_pow, hsq]
  have h2n : (0:ℝ) ≤ 2 ^ (1 + p) := by positivity
  have h1 : 1 + r₀ ^ (1 + p) ≤ (1 + 2 ^ (1 + p)) * S ^ (((1:ℝ) + p) / 2) := by
    nlinarith [mul_nonneg h2n (sub_nonneg.2 hx1)]
  have h2 : c * A * (1 + r₀ ^ (1 + p)) ≤ c * A * ((1 + 2 ^ (1 + p)) * S ^ (((1:ℝ) + p) / 2)) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hA)
  have h3 : K * (c * A * (1 + r₀ ^ (1 + p))) ≤ K * (c * A * ((1 + 2 ^ (1 + p)) * S ^ (((1:ℝ) + p) / 2))) :=
    mul_le_mul_of_nonneg_left h2 hK
  have h4 : K * (c * A * ((1 + 2 ^ (1 + p)) * S ^ (((1:ℝ) + p) / 2)))
      = (K * c * A * (1 + 2 ^ (1 + p))) * S ^ (((1:ℝ) + p) / 2) := by ring
  have h5 : (K * c * A * (1 + 2 ^ (1 + p))) * S ^ (((1:ℝ) + p) / 2)
      ≤ (K * c * A * (1 + 2 ^ (1 + p)) + 1) * S ^ (((1:ℝ) + p) / 2) := by nlinarith
  linarith

/-- The sign-independent bound: radial reduction, one-dimensional core, polar coordinates. -/
theorem mx_general {β c : ℝ} (hc : 0 < c) (p : ℕ) (E a r₀ A : ℝ) (hA : 0 < A) (hE : 0 ≤ E)
    (hr0 : 0 ≤ r₀)
    (hcore : ∀ r : ℝ, 0 ≤ r → ∫⁻ y in Ioi r,
      ENNReal.ofReal (y ^ (2 + p) * Real.exp (-β * (y ^ 2 - r ^ 2) / 4))
        ≤ ENNReal.ofReal (A * (1 + r ^ (1 + p))))
    (hpt : ∀ y : ℝ, 0 < y → ENNReal.ofReal (y ^ 2 * mx_prof β E c a p y)
      ≤ (Ioi r₀).indicator
          (fun y => ENNReal.ofReal (c * (y ^ (2 + p) * Real.exp (-β * (y ^ 2 - r₀ ^ 2) / 4)))) y) :
    ENNReal.ofReal E * ∫⁻ w in {w : Pos | a < ‖w‖ ^ 2 / 4},
        ENNReal.ofReal (‖w‖ ^ p * c * Real.exp (-β * ‖w‖ ^ 2 / 4))
      ≤ ENNReal.ofReal (3 * volume.real (Metric.ball (0:Pos) 1) * (c * A * (1 + r₀ ^ (1 + p)))) := by
  have hS : MeasurableSet {w : Pos | a < ‖w‖ ^ 2 / 4} :=
    measurableSet_lt measurable_const (by fun_prop)
  set F : Pos → ENNReal := fun w => ENNReal.ofReal (‖w‖ ^ p * c * Real.exp (-β * ‖w‖ ^ 2 / 4))
    with hF
  have e1 : ∀ w : Pos, ENNReal.ofReal (mx_prof β E c a p ‖w‖)
      = ENNReal.ofReal E * {w : Pos | a < ‖w‖ ^ 2 / 4}.indicator F w := by
    intro w
    unfold mx_prof
    simp only [Set.indicator_apply, Set.mem_setOf_eq, hF]
    split_ifs with h
    · rw [← ENNReal.ofReal_mul hE]
    · simp
  have step : ENNReal.ofReal E * ∫⁻ w in {w : Pos | a < ‖w‖ ^ 2 / 4}, F w
      = ∫⁻ w : Pos, ENNReal.ofReal (mx_prof β E c a p ‖w‖) := by
    rw [← lintegral_indicator hS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun w => (e1 w).symm
  rw [step]
  have h1D : ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y ^ 2 * mx_prof β E c a p y)
      ≤ ENNReal.ofReal (c * A * (1 + r₀ ^ (1 + p))) := by
    calc ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y ^ 2 * mx_prof β E c a p y)
        ≤ ∫⁻ y in Ioi (0:ℝ), (Ioi r₀).indicator
            (fun y => ENNReal.ofReal (c * (y ^ (2 + p) * Real.exp (-β * (y ^ 2 - r₀ ^ 2) / 4)))) y :=
          setLIntegral_mono' measurableSet_Ioi (fun y hy => hpt y hy)
      _ = ∫⁻ y in Ioi r₀, ENNReal.ofReal (c * (y ^ (2 + p) * Real.exp (-β * (y ^ 2 - r₀ ^ 2) / 4))) := by
          rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
            Set.inter_eq_left.2 (Set.Ioi_subset_Ioi hr0)]
      _ = ∫⁻ y in Ioi r₀, ENNReal.ofReal c *
            ENNReal.ofReal (y ^ (2 + p) * Real.exp (-β * (y ^ 2 - r₀ ^ 2) / 4)) :=
          setLIntegral_congr_fun measurableSet_Ioi (fun y _ => by
            rw [ENNReal.ofReal_mul hc.le])
      _ = ENNReal.ofReal c * ∫⁻ y in Ioi r₀,
            ENNReal.ofReal (y ^ (2 + p) * Real.exp (-β * (y ^ 2 - r₀ ^ 2) / 4)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (A * (1 + r₀ ^ (1 + p))) :=
          mul_le_mul_of_nonneg_left (hcore r₀ hr0) zero_le
      _ = ENNReal.ofReal (c * A * (1 + r₀ ^ (1 + p))) := by
          rw [← ENNReal.ofReal_mul hc.le]
          congr 1
          ring
  have hM0 : 0 ≤ c * A * (1 + r₀ ^ (1 + p)) :=
    mul_nonneg (mul_nonneg hc.le hA.le) (by have := pow_nonneg hr0 (1 + p); linarith)
  exact mx_polar (mx_prof β E c a p) (mx_prof_meas β E c a p)
    (fun y hy => mx_prof_nonneg hE hc.le hy) _ hM0 h1D

/-- Fixed power `p ∈ {0,1}`: the velocity integral with the constant `C_p`. -/
theorem mx_fixed {β : ℝ} (hβ : 0 < β) (p : ℕ) (hp : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Sign) (S : ℝ), 1 ≤ S →
      ENNReal.ofReal (Real.exp (s.val * β * (S - 1))) *
        ∫⁻ w in {w : Pos | s.val * S - 1 < ‖w‖ ^ 2 / 4},
          ENNReal.ofReal (‖w‖ ^ p * (β / (4 * Real.pi)) ^ (3/2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))
        ≤ ENNReal.ofReal (C * S ^ (((1:ℝ) + p) / 2)) := by
  obtain ⟨A, hA, hcore⟩ := mx_core hβ p hp
  set c := (β / (4 * Real.pi)) ^ (3/2 : ℝ) with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  have hK : 0 ≤ 3 * volume.real (Metric.ball (0:Pos) 1) :=
    mul_nonneg (by norm_num) measureReal_nonneg
  refine ⟨3 * volume.real (Metric.ball (0:Pos) 1) * c * A * (1 + 2 ^ (1 + p)) + 1, ?_, ?_⟩
  · have := mul_nonneg (mul_nonneg (mul_nonneg hK hc.le) hA.le)
      (by positivity : (0:ℝ) ≤ 1 + 2 ^ (1 + p))
    linarith
  intro s S hS
  have hS1 : 0 ≤ S - 1 := by linarith
  cases s with
  | attract =>
    have hv : Sign.attract.val = 1 := rfl
    rw [hv]
    set r₀ := 2 * Real.sqrt (S - 1) with hr₀
    have hr0 : 0 ≤ r₀ := by rw [hr₀]; positivity
    have hr2 : r₀ ^ 2 = 4 * (S - 1) := by
      rw [hr₀, mul_pow, Real.sq_sqrt hS1]; ring
    have hrS : r₀ ≤ 2 * Real.sqrt S := by
      have := Real.sqrt_le_sqrt (show S - 1 ≤ S by linarith)
      rw [hr₀]; linarith
    have hpt : ∀ y : ℝ, 0 < y → ENNReal.ofReal (y ^ 2 * mx_prof β (Real.exp (1 * β * (S - 1))) c (1 * S - 1) p y)
        ≤ (Ioi r₀).indicator
            (fun y => ENNReal.ofReal (c * (y ^ (2 + p) * Real.exp (-β * (y ^ 2 - r₀ ^ 2) / 4)))) y := by
      intro y hy
      by_cases hyr : r₀ < y
      · have hmem : (1 * S - 1) < y ^ 2 / 4 := by
          nlinarith [mul_pos (sub_pos.2 hyr) (by linarith : (0:ℝ) < y + r₀)]
        unfold mx_prof
        rw [Set.indicator_of_mem (show y ∈ {y : ℝ | 1 * S - 1 < y ^ 2 / 4} from hmem),
          Set.indicator_of_mem (show y ∈ Ioi r₀ from hyr)]
        apply ENNReal.ofReal_le_ofReal
        have hEx : Real.exp (1 * β * (S - 1)) * Real.exp (-β * y ^ 2 / 4)
            = Real.exp (-β * (y ^ 2 - r₀ ^ 2) / 4) := by
          rw [← Real.exp_add, hr2]
          congr 1
          ring
        refine le_of_eq ?_
        calc y ^ 2 * (Real.exp (1 * β * (S - 1)) * (y ^ p * c * Real.exp (-β * y ^ 2 / 4)))
            = c * (y ^ (2 + p) * (Real.exp (1 * β * (S - 1)) * Real.exp (-β * y ^ 2 / 4))) := by
              rw [pow_add]; ring
          _ = c * (y ^ (2 + p) * Real.exp (-β * (y ^ 2 - r₀ ^ 2) / 4)) := by rw [hEx]
      · have hn : ¬ ((1 * S - 1) < y ^ 2 / 4) := by
          intro hm
          have hyy : y ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hy.le (le_of_not_gt hyr) 2
          linarith
        unfold mx_prof
        simp only [Set.indicator_apply, Set.mem_setOf_eq, if_neg hn, mul_zero, ENNReal.ofReal_zero]
        exact zero_le
    have key := mx_general hc p _ _ r₀ A hA (by positivity) hr0 hcore hpt
    exact key.trans (ENNReal.ofReal_le_ofReal
      (mx_const_bound _ c A hK hc.le hA.le p S r₀ hS hr0 hrS))
  | repel =>
    have hv : Sign.repel.val = -1 := rfl
    rw [hv]
    have hE1 : Real.exp (-1 * β * (S - 1)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hβ.le hS1])
    have hpt : ∀ y : ℝ, 0 < y → ENNReal.ofReal (y ^ 2 * mx_prof β (Real.exp (-1 * β * (S - 1))) c (-1 * S - 1) p y)
        ≤ (Ioi (0:ℝ)).indicator
            (fun y => ENNReal.ofReal (c * (y ^ (2 + p) * Real.exp (-β * (y ^ 2 - (0:ℝ) ^ 2) / 4)))) y := by
      intro y hy
      have hmem : -1 * S - 1 < y ^ 2 / 4 := by nlinarith [sq_nonneg y]
      unfold mx_prof
      rw [Set.indicator_of_mem (show y ∈ {y : ℝ | -1 * S - 1 < y ^ 2 / 4} from hmem),
        Set.indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy)]
      apply ENNReal.ofReal_le_ofReal
      have hX : 0 ≤ c * (y ^ 2 * y ^ p * Real.exp (-β * y ^ 2 / 4)) :=
        mul_nonneg hc.le (mul_nonneg (mul_nonneg (sq_nonneg y) (pow_nonneg hy.le _))
          (Real.exp_pos _).le)
      calc y ^ 2 * (Real.exp (-1 * β * (S - 1)) * (y ^ p * c * Real.exp (-β * y ^ 2 / 4)))
          = Real.exp (-1 * β * (S - 1)) * (c * (y ^ 2 * y ^ p * Real.exp (-β * y ^ 2 / 4))) := by
            ring
        _ ≤ 1 * (c * (y ^ 2 * y ^ p * Real.exp (-β * y ^ 2 / 4))) :=
            mul_le_mul_of_nonneg_right hE1 hX
        _ = c * (y ^ (2 + p) * Real.exp (-β * (y ^ 2 - (0:ℝ) ^ 2) / 4)) := by
            rw [one_mul, pow_add, show -β * (y ^ 2 - (0:ℝ) ^ 2) / 4 = -β * y ^ 2 / 4 by ring]
    have key := mx_general hc p _ _ 0 A hA (Real.exp_pos _).le le_rfl hcore hpt
    exact key.trans (ENNReal.ofReal_le_ofReal
      (mx_const_bound _ c A hK hc.le hA.le p S 0 hS le_rfl (by positivity)))

/-- A5a, `eq:maxwell`, proved: `p ∈ {0,1}`, both signs, uniform `C`. -/
theorem maxwell_integral_proof (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Sign) (S : ℝ), 1 ≤ S → ∀ p : ℕ, p ≤ 1 →
      ENNReal.ofReal (Real.exp (s.val * β * (S - 1))) *
        ∫⁻ w in {w : Pos | s.val * S - 1 < ‖w‖ ^ 2 / 4},
          ENNReal.ofReal (‖w‖ ^ p * (β / (4 * Real.pi)) ^ (3/2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))
        ≤ ENNReal.ofReal (C * S ^ (((1:ℝ) + p) / 2)) := by
  obtain ⟨C0, hC0, h0⟩ := mx_fixed hβ 0 (by norm_num)
  obtain ⟨C1, hC1, h1⟩ := mx_fixed hβ 1 le_rfl
  refine ⟨C0 + C1, by linarith, fun s S hS p hp => ?_⟩
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · exact (h0 s S hS).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)))
  · exact (h1 s S hS).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)))

end ThermalChaos.StopProofs

