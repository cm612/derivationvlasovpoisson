module

public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.A1.All
public import VPFPChaos.Tracking.A1.RadialTools
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# H3 at `q = 3`: divergence of the one-variable `L^{3/2}` norm of `A`

The fourth conjunct of `Interface.trkH3All` asks for
`trkH3_A_norm φ N q ≤ C * a ^ (1 - 3/q)` with a constant `C` chosen before `N` and
`q = ⌈log(e+N)⌉`.  At `q = 3` the right-hand side is the finite constant `C`, while
`A = K - K_a = (1 - θ(|x|)) K(x)` with `θ(r) → 0` as `r → 0`, so `|A(x)| ~ |x|⁻²`
near the origin and its `L^{3/2}` norm over `ℝ³` diverges logarithmically.  This
module proves that divergence (`trkH3_A_norm_q3_eq_top`) using the continuity of the
radial mass `θ` and the exact ball volumes in `ℝ³`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Continuity in the radius of the radial mass `θ` of the mollified density `φ_a * φ_a`. -/
lemma trkH3_theta_continuous (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    {a : ℝ} (ha : 0 < a) :
    Continuous fun r : ℝ => VPFPChaos.Tracking.A1.trkA1_theta
      (Interface.trkA1_phi2 φ a) r := by
  have hφA1 : Interface.trkA1_Mollifier φ :=
    ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩
  have hρ := VPFPChaos.Tracking.A1.trkA1_phi2_radialDensity hφA1 ha
  have hcont : Continuous fun s : ℝ =>
      s ^ 2 * VPFPChaos.Tracking.A1.trkA1_prof (Interface.trkA1_phi2 φ a) s :=
    (continuous_pow 2).mul hρ.prof_continuous
  have hint : ∀ x y : ℝ, IntervalIntegrable
      (fun s : ℝ => s ^ 2 * VPFPChaos.Tracking.A1.trkA1_prof
        (Interface.trkA1_phi2 φ a) s) volume x y :=
    fun x y => hcont.intervalIntegrable x y
  have hprim : Continuous fun r : ℝ => ∫ s in (0 : ℝ)..r,
      s ^ 2 * VPFPChaos.Tracking.A1.trkA1_prof (Interface.trkA1_phi2 φ a) s :=
    intervalIntegral.continuous_primitive hint 0
  have hfun : (fun r : ℝ => VPFPChaos.Tracking.A1.trkA1_theta
        (Interface.trkA1_phi2 φ a) r) =
      fun r : ℝ => 4 * Real.pi * ∫ s in (0 : ℝ)..r,
        s ^ 2 * VPFPChaos.Tracking.A1.trkA1_prof (Interface.trkA1_phi2 φ a) s := by
    funext r
    rfl
  rw [hfun]
  exact continuous_const.mul hprim

/-- For small radii, the radial mass `θ` is at most `1/2`. -/
lemma trkH3_exists_theta_le_half (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    {a : ℝ} (ha : 0 < a) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 ≤ r → r ≤ r0 →
      VPFPChaos.Tracking.A1.trkA1_theta
        (Interface.trkA1_phi2 φ a) r ≤ 1 / 2 := by
  have hcont := trkH3_theta_continuous φ hφ ha
  have hzero : VPFPChaos.Tracking.A1.trkA1_theta
      (Interface.trkA1_phi2 φ a) 0 = 0 := by
    unfold VPFPChaos.Tracking.A1.trkA1_theta
    simp
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (1 / 2) (by norm_num)
  refine ⟨δ / 2, by positivity, ?_⟩
  intro r hr0 hrle
  have hdist : dist r (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr0]
    linarith
  have hlt := hδ hdist
  rw [hzero, Real.dist_eq, sub_zero] at hlt
  have habs := abs_lt.mp hlt
  linarith

/-- Pointwise lower bound for `‖A(x)‖` inside the small ball where `θ ≤ 1/2`. -/
lemma trkH3_A_norm_lower (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    {a r0 : ℝ} (ha : 0 < a)
    (hr0 : ∀ r : ℝ, 0 ≤ r → r ≤ r0 →
      VPFPChaos.Tracking.A1.trkA1_theta
        (Interface.trkA1_phi2 φ a) r ≤ 1 / 2)
    {x : Pos} (hx0 : x ≠ 0) (hxr : ‖x‖ ≤ r0) :
    (1 / 2) * ‖x‖ ^ (-2 : ℝ) ≤ ‖Interface.trkH3_A φ a x‖ := by
  have hφA1 : Interface.trkA1_Mollifier φ :=
    ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hAeq : Interface.trkH3_A φ a x = Interface.trkA1_A φ a x := rfl
  have hAsmul := VPFPChaos.Tracking.A1.trkA1_A_eq_smul hφA1 ha hx0
  have hθle : VPFPChaos.Tracking.A1.trkA1_theta
      (Interface.trkA1_phi2 φ a) ‖x‖ ≤ 1 / 2 :=
    hr0 ‖x‖ hxpos.le hxr
  have hcoef : (1 / 2 : ℝ) ≤ 1 - VPFPChaos.Tracking.A1.trkA1_theta
      (Interface.trkA1_phi2 φ a) ‖x‖ := by linarith
  have hkc : ‖kC x‖ = ‖x‖ ^ (-2 : ℝ) := by
    unfold kC
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (‖x‖ ^ 3)⁻¹)]
    rw [show (‖x‖ ^ 3)⁻¹ * ‖x‖ = (‖x‖ ^ 2)⁻¹ by field_simp [hxpos.ne']]
    simp
  rw [hAeq, hAsmul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [hcoef] : 0 ≤ 1 - VPFPChaos.Tracking.A1.trkA1_theta
      (Interface.trkA1_phi2 φ a) ‖x‖), hkc]
  exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hxpos.le _)

/-- Radii of the dyadic shells `r / 2^k`. -/
noncomputable def trkH3_shellR (r : ℝ) (k : ℕ) : ℝ := r / (2 : ℝ) ^ k

/-- The open dyadic shell `r / 2^{k+1} < |y| < r / 2^k` in `Pos`. -/
def trkH3_shell (r : ℝ) (k : ℕ) : Set Pos :=
  {y : Pos | trkH3_shellR r (k + 1) < ‖y‖ ∧ ‖y‖ < trkH3_shellR r k}

/-- Every dyadic shell carries a fixed positive amount of the `|y|^{-3}` integral. -/
lemma trkH3_shell_lintegral_lower {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ENNReal.ofReal (1 / 100 : ℝ) ≤
      ∫⁻ y : Pos in trkH3_shell r k, ENNReal.ofReal (‖y‖ ^ (-3 : ℝ)) := by
  let R : ℝ := trkH3_shellR r k
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hRpos : 0 < R := by
    dsimp [R, trkH3_shellR]
    exact div_pos hr hpow_pos
  have hRnext : trkH3_shellR r (k + 1) = R / 2 := by
    dsimp [R, trkH3_shellR]
    rw [pow_succ]
    field_simp [hpow_pos.ne']
  let z : Pos := (3 * R / 4) • VPFPChaos.Tracking.A1.trkA1_e1
  let B : Set Pos := Metric.ball z (R / 4)
  have hz_norm : ‖z‖ = 3 * R / 4 := by
    dsimp [z]
    rw [norm_smul, VPFPChaos.Tracking.A1.trkA1_e1_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hB_sub : B ⊆ trkH3_shell r k := by
    intro y hy
    have hdist : ‖y - z‖ < R / 4 := by
      simpa [B, Metric.mem_ball, dist_eq_norm] using hy
    have hupper : ‖y‖ < R := by
      have hyz : y = z + (y - z) := by abel
      calc ‖y‖ = ‖z + (y - z)‖ := congrArg norm hyz
        _ ≤ ‖z‖ + ‖y - z‖ := norm_add_le _ _
        _ < 3 * R / 4 + R / 4 := by rw [hz_norm]; linarith
        _ = R := by ring
    have hlower : R / 2 < ‖y‖ := by
      have hz_le : ‖z‖ ≤ ‖y‖ + ‖y - z‖ := by
        have hzy : z = y + (z - y) := by abel
        calc ‖z‖ = ‖y + (z - y)‖ := congrArg norm hzy
          _ ≤ ‖y‖ + ‖z - y‖ := norm_add_le _ _
          _ = ‖y‖ + ‖y - z‖ := by rw [norm_sub_rev]
      rw [hz_norm] at hz_le
      linarith
    show trkH3_shellR r (k + 1) < ‖y‖ ∧ ‖y‖ < trkH3_shellR r k
    rw [hRnext]
    exact ⟨hlower, hupper⟩
  -- pointwise lower bound on the inscribed ball
  have hle1 : ∫⁻ y : Pos in B, ENNReal.ofReal (R ^ (-3 : ℝ)) ≤
      ∫⁻ y : Pos in B, ENNReal.ofReal (‖y‖ ^ (-3 : ℝ)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hy_shell := hB_sub hy
    have hy_low : R / 2 < ‖y‖ := by
      have h := hy_shell.1
      rwa [hRnext] at h
    have hypos : 0 < ‖y‖ := lt_trans (by positivity : 0 < R / 2) hy_low
    have hyR : ‖y‖ ≤ R := hy_shell.2.le
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hypos hyR (by norm_num : (-3 : ℝ) ≤ 0))
  have hle2 : ∫⁻ y : Pos in B, ENNReal.ofReal (‖y‖ ^ (-3 : ℝ)) ≤
      ∫⁻ y : Pos in trkH3_shell r k, ENNReal.ofReal (‖y‖ ^ (-3 : ℝ)) :=
    lintegral_mono_set hB_sub
  -- exact value of the constant integral on the ball
  have hconst : ∫⁻ y : Pos in B, ENNReal.ofReal (R ^ (-3 : ℝ)) =
      ENNReal.ofReal (R ^ (-3 : ℝ)) * volume B := setLIntegral_const B _
  have hvol : volume B = ENNReal.ofReal (R / 4) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    dsimp [B]
    exact EuclideanSpace.volume_ball_fin_three z (R / 4)
  have hprod : R ^ (-3 : ℝ) * ((R / 4) ^ 3 * (Real.pi * 4 / 3)) = Real.pi / 48 := by
    rw [Real.rpow_neg hRpos.le]
    norm_num [Real.rpow_natCast]
    field_simp [hRpos.ne']
    ring
  have hB0 : 0 ≤ (R / 4) ^ 3 := by positivity
  have hpi0 : 0 ≤ Real.pi * 4 / 3 := by positivity
  have hconst_ge : ENNReal.ofReal (1 / 100 : ℝ) ≤
      ENNReal.ofReal (R ^ (-3 : ℝ)) * volume B := by
    rw [hvol]
    calc ENNReal.ofReal (1 / 100 : ℝ)
        ≤ ENNReal.ofReal (Real.pi / 48) := by
          apply ENNReal.ofReal_le_ofReal
          linarith [Real.pi_gt_three]
      _ = ENNReal.ofReal (R ^ (-3 : ℝ) * ((R / 4) ^ 3 * (Real.pi * 4 / 3))) := by
          rw [hprod]
      _ = ENNReal.ofReal (R ^ (-3 : ℝ)) *
            ENNReal.ofReal ((R / 4) ^ 3 * (Real.pi * 4 / 3)) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hRpos.le _)]
      _ = ENNReal.ofReal (R ^ (-3 : ℝ)) *
            (ENNReal.ofReal ((R / 4) ^ 3) * ENNReal.ofReal (Real.pi * 4 / 3)) := by
          rw [ENNReal.ofReal_mul hB0]
      _ = ENNReal.ofReal (R ^ (-3 : ℝ)) *
            (ENNReal.ofReal (R / 4) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
          rw [ENNReal.ofReal_pow (by positivity : 0 ≤ R / 4)]
  rw [← hconst] at hconst_ge
  exact hconst_ge.trans (hle1.trans hle2)

/-- The `L^{3/2}` (i.e. `|x|^{-3}`) integral diverges on every ball around the origin. -/
lemma trkH3_lintegral_norm_rpow_neg_three_ball_top {r : ℝ} (hr : 0 < r) :
    (∫⁻ y : Pos in Metric.ball (0 : Pos) r, ENNReal.ofReal (‖y‖ ^ (-3 : ℝ))) = ⊤ := by
  let f : Pos → ℝ≥0∞ := fun y => ENNReal.ofReal (‖y‖ ^ (-3 : ℝ))
  have hS_meas : ∀ k : ℕ, MeasurableSet (trkH3_shell r k) := by
    intro k
    unfold trkH3_shell
    exact (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hdisj_lt : ∀ i j : ℕ, i < j → Disjoint (trkH3_shell r i) (trkH3_shell r j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := by
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : i + 1 ≤ j)
    have hRle : trkH3_shellR r j ≤ trkH3_shellR r (i + 1) := by
      unfold trkH3_shellR
      exact div_le_div_of_nonneg_left hr.le (by positivity) hpow
    have h1 : trkH3_shellR r (i + 1) < ‖y‖ := hyi.1
    have h2 : ‖y‖ < trkH3_shellR r j := hyj.2
    linarith
  have hS_disj : Pairwise (Function.onFun Disjoint (trkH3_shell r)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdisj_lt i j h
    · exact disjoint_comm.mpr (hdisj_lt j i h)
  have hUnion_sub : (⋃ k : ℕ, trkH3_shell r k) ⊆ Metric.ball (0 : Pos) r := by
    intro y hy
    rw [mem_iUnion] at hy
    obtain ⟨k, hk1, hk2⟩ := hy
    rw [Metric.mem_ball, dist_zero_right]
    have hle : trkH3_shellR r k ≤ r := by
      unfold trkH3_shellR
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith
    exact lt_of_lt_of_le hk2 hle
  have hShell : ∀ k : ℕ,
      ENNReal.ofReal (1 / 100 : ℝ) ≤ ∫⁻ y : Pos in trkH3_shell r k, f y :=
    fun k => trkH3_shell_lintegral_lower hr k
  have hc_ne : ENNReal.ofReal (1 / 100 : ℝ) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    norm_num
  have htsum_top : (∑' _ : ℕ, ENNReal.ofReal (1 / 100 : ℝ)) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero hc_ne
  have h1 : (∑' _ : ℕ, ENNReal.ofReal (1 / 100 : ℝ)) ≤
      ∑' k : ℕ, ∫⁻ y : Pos in trkH3_shell r k, f y :=
    tsum_le_tsum hShell
  rw [htsum_top] at h1
  have h2 : (∑' k : ℕ, ∫⁻ y : Pos in trkH3_shell r k, f y) =
      ∫⁻ y : Pos in (⋃ k : ℕ, trkH3_shell r k), f y :=
    (lintegral_iUnion hS_meas hS_disj f).symm
  rw [h2] at h1
  have h3 : (∫⁻ y : Pos in (⋃ k : ℕ, trkH3_shell r k), f y) ≤
      ∫⁻ y : Pos in Metric.ball (0 : Pos) r, f y :=
    lintegral_mono_set (μ := volume) (f := f) hUnion_sub
  exact le_antisymm le_top (h1.trans h3)

/-- **Failure of the H3 `A`-norm bound at `q = 3`.**  For every H3 mollifier and every
`N ≥ 1`, the `L^{q'}` norm of `A = K - K_a` with `q = 3` (so `q' = 3/2`) is infinite.
Thus the fourth conjunct of `Interface.trkH3All`, whose right-hand side at `q = 3` is
the finite number `C * a ^ 0 = C`, cannot hold. -/
theorem trkH3_A_norm_q3_eq_top (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    {N : ℕ} (hN : 1 ≤ N) :
    Interface.trkH3_A_norm φ N 3 = ⊤ := by
  set a : ℝ := Interface.trkH3_a N with hadef
  have hLpos : 0 < Interface.trkH3_L N := by
    unfold Interface.trkH3_L
    apply Real.log_pos
    have he : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.zero_le N
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 < a := by
    rw [hadef]
    unfold Interface.trkH3_a
    exact Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hLpos) hNpos) _
  obtain ⟨r0, hr0pos, hr0le⟩ := trkH3_exists_theta_le_half φ hφ ha
  let c : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ (3 / 2 : ℝ))
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _))
  let g : Pos → ℝ≥0∞ := fun y => ENNReal.ofReal (‖y‖ ^ (-3 : ℝ))
  have hpt : ∀ y : Pos, y ∈ Metric.ball (0 : Pos) r0 →
      c * g y ≤ ENNReal.ofReal (‖Interface.trkH3_A φ a y‖ ^ (3 / 2 : ℝ)) := by
    intro y hy
    have hynorm : ‖y‖ < r0 := by
      simpa [Metric.mem_ball, dist_zero_right] using hy
    by_cases hy0 : y = 0
    · subst hy0
      simp [g]
    have hAlow : (1 / 2) * ‖y‖ ^ (-2 : ℝ) ≤ ‖Interface.trkH3_A φ a y‖ :=
      trkH3_A_norm_lower φ hφ ha hr0le hy0 hynorm.le
    have hbase_nonneg : 0 ≤ (1 / 2) * ‖y‖ ^ (-2 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg y) _)
    have hpow := Real.rpow_le_rpow hbase_nonneg hAlow (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hmul : ((1 / 2) * ‖y‖ ^ (-2 : ℝ)) ^ (3 / 2 : ℝ) =
        (1 / 2 : ℝ) ^ (3 / 2 : ℝ) * ‖y‖ ^ (-3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (Real.rpow_nonneg (norm_nonneg y) (-2 : ℝ))]
      congr 1
      rw [← Real.rpow_mul (norm_nonneg y) (-2 : ℝ) (3 / 2 : ℝ)]
      norm_num
    have hreal : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) * ‖y‖ ^ (-3 : ℝ) ≤
        ‖Interface.trkH3_A φ a y‖ ^ (3 / 2 : ℝ) := by
      rw [← hmul]
      exact hpow
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)] at hof
    simpa [c, g] using hof
  have hJtop : (∫⁻ y : Pos in Metric.ball (0 : Pos) r0, g y) = ⊤ := by
    simpa [g] using trkH3_lintegral_norm_rpow_neg_three_ball_top hr0pos
  have hI_ge : c * (∫⁻ y : Pos in Metric.ball (0 : Pos) r0, g y) ≤
      ∫⁻ y : Pos, ENNReal.ofReal (‖Interface.trkH3_A φ a y‖ ^ (3 / 2 : ℝ)) := by
    have hconst : (∫⁻ y : Pos in Metric.ball (0 : Pos) r0, c * g y) =
        c * ∫⁻ y : Pos in Metric.ball (0 : Pos) r0, g y := by
      rw [lintegral_const_mul' c g (ENNReal.ofReal_lt_top.ne)]
    calc c * (∫⁻ y : Pos in Metric.ball (0 : Pos) r0, g y)
        = ∫⁻ y : Pos in Metric.ball (0 : Pos) r0, c * g y := hconst.symm
      _ ≤ ∫⁻ y : Pos in Metric.ball (0 : Pos) r0,
            ENNReal.ofReal (‖Interface.trkH3_A φ a y‖ ^ (3 / 2 : ℝ)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          exact hpt y hy
      _ ≤ ∫⁻ y : Pos, ENNReal.ofReal (‖Interface.trkH3_A φ a y‖ ^ (3 / 2 : ℝ)) := by
          simpa using lintegral_mono_set (μ := volume)
            (s := Metric.ball (0 : Pos) r0) (t := univ)
            (f := fun y : Pos =>
              ENNReal.ofReal (‖Interface.trkH3_A φ a y‖ ^ (3 / 2 : ℝ)))
            (subset_univ _)
  rw [hJtop, ENNReal.mul_top hc_ne] at hI_ge
  have hItop : (∫⁻ y : Pos,
      ENNReal.ofReal (‖Interface.trkH3_A φ a y‖ ^ (3 / 2 : ℝ))) = ⊤ :=
    le_antisymm le_top hI_ge
  unfold Interface.trkH3_A_norm
  rw [← hadef]
  have h_exp : ((3 : ℝ) / ((3 : ℝ) - 1)) = (3 / 2 : ℝ) := by norm_num
  change (∫⁻ y : Pos,
      ENNReal.ofReal (‖Interface.trkH3_A φ a y‖ ^ ((3 : ℝ) / ((3 : ℝ) - 1)))) ^
      (1 / ((3 : ℝ) / ((3 : ℝ) - 1))) = ⊤
  rw [h_exp, hItop, ENNReal.top_rpow_of_pos (by norm_num)]

/-- Literal failure of the H3 `A`-norm conjunct at `q = 3`: its right-hand side is the
finite number `C * a ^ (1 - 3/3) = C`, while the left-hand side is `⊤`. -/
lemma trkH3_A_norm_bound_q3_false (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    {N : ℕ} (hN : 1 ≤ N) (C : ℝ) :
    ¬ (Interface.trkH3_A_norm φ N 3 ≤
        ENNReal.ofReal (C * (Interface.trkH3_a N) ^ (1 - 3 / (3 : ℝ)))) := by
  rw [trkH3_A_norm_q3_eq_top φ hφ hN]
  have h_exp : (1 : ℝ) - 3 / (3 : ℝ) = 0 := by norm_num
  rw [h_exp, Real.rpow_zero, mul_one]
  exact not_le_of_gt ENNReal.ofReal_lt_top

end VPFPChaos.Tracking.H3
