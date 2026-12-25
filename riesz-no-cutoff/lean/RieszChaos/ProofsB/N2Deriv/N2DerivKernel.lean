module

public import RieszChaos.ProofsB.N2.N2RowAux
public import RieszChaos.ProofsB.N2.N2Shell
public import RieszChaos.ProofsB.N2.N2Scales
public import RieszChaos.Proofs.RegKernelFlow
public import RieszChaos.Proofs.BackwardErrorFlow
public import RieszChaos.ProofsB.RieszFlowAux
public import RieszChaos.ProofsB.KernelGeometry
public import RieszChaos.ProofsB.ShellVisits
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# N2: kernel derivatives in the initial velocity

Core lemmas for the row `L¹` bound of `∂_v A`.  This file establishes the
cutoff derivative bounds, the Fréchet derivative of the raw annular kernel in
its two arguments, and the time-linear bound for the velocity derivative of
the shifted characteristic.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-! ## Derivatives of the smooth cutoff -/

lemma smoothCutoff_differentiableAt_cut_norm {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {s : ℝ} (hs : 0 < s) (Y : Pos) :
    DifferentiableAt ℝ (fun Y : Pos => χ (‖Y‖ / s)) Y := by
  by_cases hY : Y = 0
  · subst hY
    have hev : (fun Y : Pos => χ (‖Y‖ / s)) =ᶠ[𝓝 (0 : Pos)] fun _ => (1 : ℝ) := by
      have hball : Metric.ball (0 : Pos) s ∈ 𝓝 (0 : Pos) := Metric.ball_mem_nhds _ hs
      filter_upwards [hball] with Z hZ
      have hZlt : ‖Z‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hZ
      have h0 : 0 ≤ ‖Z‖ / s := div_nonneg (norm_nonneg _) hs.le
      have h1 : ‖Z‖ / s ≤ 1 := by rw [div_le_one hs]; exact hZlt.le
      exact hχ.eq_one _ h0 h1
    exact (differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq hev
  · have hnorm : DifferentiableAt ℝ (fun Y : Pos => ‖Y‖) Y :=
      (contDiffAt_norm ℝ (n := 1) hY).differentiableAt (by norm_num)
    have hlin : DifferentiableAt ℝ (fun Y : Pos => ‖Y‖ / s) Y := by
      simpa [div_eq_mul_inv] using hnorm.mul_const (s⁻¹)
    have hr : 0 < ‖Y‖ / s := div_pos (norm_pos_iff.mpr hY) hs
    have hchi : DifferentiableAt ℝ χ (‖Y‖ / s) := by
      have hne : Ici (0 : ℝ) ∈ 𝓝 (‖Y‖ / s) :=
        mem_of_superset (Ioi_mem_nhds hr) (Set.Ioi_subset_Ici_self)
      exact (hχ.contDiffOn.contDiffAt hne).differentiableAt (by simp)
    exact hchi.comp Y hlin


lemma smoothCutoff_deriv_eq_zero_of_lt_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : deriv χ r = 0 := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝 r := Ioo_mem_nhds hr0 hr1
  have heq : χ =ᶠ[𝓝 r] fun _ : ℝ => (1 : ℝ) := by
    filter_upwards [hmem] with x hx
    exact hχ.eq_one x hx.1.le hx.2.le
  have hd : HasDerivAt χ 0 r :=
    (hasDerivAt_const (x := r) (c := (1 : ℝ))).congr_of_eventuallyEq heq
  exact hd.deriv

lemma smoothCutoff_deriv_eq_zero_of_eq_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    deriv χ 1 = 0 := by
  have hconst : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Icc 0 1) 1 :=
    hasDerivWithinAt_const (x := (1 : ℝ)) (s := Icc 0 1) (c := (1 : ℝ))
  have hd : HasDerivWithinAt χ 0 (Icc 0 1) 1 :=
    hconst.congr (fun x hx => hχ.eq_one x hx.1 hx.2)
      (by rw [hχ.eq_one 1 zero_le_one le_rfl])
  exact hd.deriv_eq_zero (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1
    ⟨by norm_num, le_rfl⟩)

lemma smoothCutoff_deriv_eq_zero_of_two_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r : ℝ} (hr : 2 ≤ r) : deriv χ r = 0 := by
  rcases lt_or_eq_of_le hr with hlt | heq
  · have hmem : Ioi (2 : ℝ) ∈ 𝓝 r := Ioi_mem_nhds hlt
    have heqfun : χ =ᶠ[𝓝 r] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [hmem] with x hx
      exact hχ.eq_zero x hx.le
    have hd : HasDerivAt χ 0 r :=
      (hasDerivAt_const (x := r) (c := (0 : ℝ))).congr_of_eventuallyEq heqfun
    exact hd.deriv
  · subst heq
    have hconst : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Ici 2) 2 :=
      hasDerivWithinAt_const (x := (2 : ℝ)) (s := Ici 2) (c := (0 : ℝ))
    have hd : HasDerivWithinAt χ 0 (Ici 2) 2 :=
      hconst.congr (fun x hx => hχ.eq_zero x hx)
        (by rw [hχ.eq_zero 2 le_rfl])
    exact hd.deriv_eq_zero (uniqueDiffWithinAt_Ici 2)

lemma smoothCutoff_exists_deriv_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → |deriv χ r| ≤ C := by
  have hχ' := hχ.contDiffOn.mono (Set.Ioi_subset_Ici_self :
    Ioi (0 : ℝ) ⊆ Ici (0 : ℝ))
  have hcont : ContinuousOn (fun r : ℝ => ‖deriv χ r‖) (Icc (1 : ℝ) 2) := by
    have h := hχ'.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)
    exact (h.mono (fun x hx => show (0 : ℝ) < x from by linarith [hx.1])).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (f := fun r : ℝ => ‖deriv χ r‖) (K := Icc (1 : ℝ) 2) hcont
  refine ⟨max C 0, le_max_right _ _, fun r hr => ?_⟩
  rcases lt_trichotomy r 1 with hr1 | hr1 | hr2
  · rw [smoothCutoff_deriv_eq_zero_of_lt_one hχ hr hr1, abs_zero]
    exact le_max_right _ _
  · subst hr1
    rw [smoothCutoff_deriv_eq_zero_of_eq_one hχ, abs_zero]
    exact le_max_right _ _
  · by_cases h2 : r ≤ 2
    · have hmem : r ∈ Icc (1 : ℝ) 2 := ⟨hr2.le, h2⟩
      have hle : ‖deriv χ r‖ ≤ C := hC ⟨r, hmem, rfl⟩
      exact hle.trans (le_max_left _ _)
    · have h2le : 2 ≤ r := le_of_not_ge h2
      rw [smoothCutoff_deriv_eq_zero_of_two_le hχ h2le, abs_zero]
      exact le_max_right _ _

lemma smoothCutoff_abs_sub_le_of_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ C) :
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |χ b - χ a| ≤ C * |b - a| := by
  have hdiff : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ χ x := by
    intro x hx
    have hne : Ici (0 : ℝ) ∈ 𝓝 x :=
      mem_of_superset (Ioi_mem_nhds hx) Set.Ioi_subset_Ici_self
    exact (hχ.contDiffOn.contDiffAt hne).differentiableAt (by simp)
  have hbnd : ∀ x ∈ Ioi (0 : ℝ), ‖deriv χ x‖ ≤ C := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact hC x hx
  have hpos : ∀ r1 r2 : ℝ, 0 < r1 → 0 < r2 →
      |χ r2 - χ r1| ≤ C * |r2 - r1| := by
    intro r1 r2 hr1 hr2
    have h := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      hdiff hbnd (show r1 ∈ Ioi (0 : ℝ) from hr1) (show r2 ∈ Ioi (0 : ℝ) from hr2)
    simpa [Real.norm_eq_abs] using h
  intro a b ha hb
  rcases ha.eq_or_lt with rfl | hapos
  · rcases hb.eq_or_lt with rfl | hbpos
    · simp
    · by_cases hb1 : b ≤ 1
      · rw [hχ.eq_one b hbpos.le hb1, hχ.eq_one 0 le_rfl zero_le_one,
          sub_self, abs_zero]
        positivity
      · have hb1' : 1 < b := lt_of_not_ge hb1
        have h := hpos 1 b zero_lt_one hbpos
        have h1 : χ 1 = 1 := hχ.eq_one 1 zero_le_one le_rfl
        have h0 : χ 0 = 1 := hχ.eq_one 0 le_rfl zero_le_one
        have h' : |χ b - 1| ≤ C * |b - 1| := by simpa [h1] using h
        calc |χ b - χ 0| = |χ b - 1| := by rw [h0]
          _ ≤ C * |b - 1| := h'
          _ ≤ C * |b - 0| := by
              refine mul_le_mul_of_nonneg_left ?_ hC0
              rw [sub_zero, abs_of_nonneg hbpos.le, abs_of_nonneg (by linarith)]
              linarith
  · rcases hb.eq_or_lt with rfl | hbpos
    · rw [abs_sub_comm]
      rcases ha.eq_or_lt with rfl | hapos'
      · simp [hχ.eq_one 0 le_rfl zero_le_one]
      · by_cases ha1 : a ≤ 1
        · rw [hχ.eq_one a hapos.le ha1, hχ.eq_one 0 le_rfl zero_le_one,
            sub_self, abs_zero]
          positivity
        · have ha1' : 1 < a := lt_of_not_ge ha1
          have h := hpos 1 a zero_lt_one hapos
          have h1 : χ 1 = 1 := hχ.eq_one 1 zero_le_one le_rfl
          have h0 : χ 0 = 1 := hχ.eq_one 0 le_rfl zero_le_one
          have h' : |χ a - 1| ≤ C * |a - 1| := by simpa [h1] using h
          calc |χ a - χ 0| = |χ a - 1| := by rw [h0]
            _ ≤ C * |a - 1| := h'
            _ ≤ C * |0 - a| := by
                refine mul_le_mul_of_nonneg_left ?_ hC0
                rw [zero_sub, abs_neg, abs_of_nonneg hapos.le,
                  abs_of_nonneg (by linarith)]
                linarith
    · exact hpos a b hapos hbpos

lemma smoothCutoff_norm_fderiv_cut_norm_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {s C : ℝ} (hs : 0 < s) (hC0 : 0 ≤ C)
    (hC : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ C) (Y : Pos) :
    ‖fderiv ℝ (fun Y : Pos => χ (‖Y‖ / s)) Y‖ ≤ C / s := by
  have hCs : 0 ≤ C / s := div_nonneg hC0 hs.le
  refine norm_fderiv_le_of_lip' (𝕜 := ℝ) hCs (Eventually.of_forall fun Y' => ?_)
  have hlip := smoothCutoff_abs_sub_le_of_bound hχ hC0 hC (‖Y‖ / s) (‖Y'‖ / s)
    (div_nonneg (norm_nonneg Y) hs.le) (div_nonneg (norm_nonneg Y') hs.le)
  have h1 : |‖Y'‖ / s - ‖Y‖ / s| ≤ ‖Y' - Y‖ / s := by
    rw [← sub_div, abs_div, abs_of_pos hs]
    gcongr
    exact abs_norm_sub_norm_le Y' Y
  have h2 : C * |‖Y'‖ / s - ‖Y‖ / s| ≤ (C / s) * ‖Y' - Y‖ := by
    calc C * |‖Y'‖ / s - ‖Y‖ / s| ≤ C * (‖Y' - Y‖ / s) :=
          mul_le_mul_of_nonneg_left h1 hC0
      _ = (C / s) * ‖Y' - Y‖ := by ring
  have h3 : ‖χ (‖Y'‖ / s) - χ (‖Y‖ / s)‖ ≤ C * |‖Y'‖ / s - ‖Y‖ / s| := by
    rw [Real.norm_eq_abs]
    exact hlip
  calc ‖χ (‖Y'‖ / s) - χ (‖Y‖ / s)‖
      ≤ C * |‖Y'‖ / s - ‖Y‖ / s| := h3
    _ ≤ (C / s) * ‖Y' - Y‖ := h2

/-! ## The dyadic derivative shell weights -/

/-- Shell amplitude for a derivative of the Riesz kernel: `(a_j / 2)^{-(3-d)}`. -/
noncomputable def shellM3 (B d : ℝ) (j : ℕ) : ℝ :=
  (shellA B j / 2) ^ (-(3 - d))

lemma shellM3_nonneg {B : ℝ} (hB : 0 < B) (d : ℝ) (j : ℕ) : 0 ≤ shellM3 B d j := by
  unfold shellM3
  exact Real.rpow_nonneg (by have := shellA_pos hB j; positivity) _

lemma shellM3_pos {B : ℝ} (hB : 0 < B) (d : ℝ) (j : ℕ) : 0 < shellM3 B d j := by
  unfold shellM3
  exact Real.rpow_pos_of_pos (by have := shellA_pos hB j; positivity) _

lemma shellM3_mul_cube_eq {B d : ℝ} (hB : 0 < B) (j : ℕ) :
    shellM3 B d j * (shellA B j) ^ (3 : ℕ) =
      (2 : ℝ) ^ (3 - d) * (shellA B j) ^ d := by
  unfold shellM3
  have hA : 0 < shellA B j := shellA_pos hB j
  have hhalf : shellA B j / 2 = shellA B j * (1 / 2) := by ring
  rw [hhalf, Real.mul_rpow hA.le (by norm_num)]
  have h2 : (1 / 2 : ℝ) ^ (-(3 - d)) = (2 : ℝ) ^ (3 - d) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    rw [Real.inv_rpow (x := (2 : ℝ)) (by norm_num) (-(3 - d))]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (3 - d)]
    simp
  rw [h2]
  have h3 : (shellA B j) ^ (3 : ℕ) = (shellA B j) ^ (3 : ℝ) :=
    (Real.rpow_natCast (shellA B j) 3).symm
  rw [h3]
  calc ((shellA B j) ^ (-(3 - d)) * (2 : ℝ) ^ (3 - d)) * (shellA B j) ^ (3 : ℝ)
      = (2 : ℝ) ^ (3 - d) * ((shellA B j) ^ (-(3 - d)) * (shellA B j) ^ (3 : ℝ)) := by ring
    _ = (2 : ℝ) ^ (3 - d) * (shellA B j) ^ (-(3 - d) + 3) := by rw [Real.rpow_add hA]
    _ = (2 : ℝ) ^ (3 - d) * (shellA B j) ^ d := by
        have hEq : -(3 - d) + 3 = d := by ring
        rw [hEq]
  -- final multiplication order

lemma sum_shellM3_cube_le {B d : ℝ} (hB : 0 < B) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (J : ℕ) :
    ∑ j ∈ Finset.range J, shellM3 B d j * (shellA B j) ^ (3 : ℕ) ≤
      16 * (J : ℝ) * B ^ d := by
  have hpow2d : (2 : ℝ) ^ (3 - d) ≤ 8 := by
    have hle : (3 - d : ℝ) ≤ 3 := by linarith
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    rwa [h8] at h
  have hterm : ∀ j ∈ Finset.range J, shellM3 B d j * (shellA B j) ^ (3 : ℕ) ≤
      16 * B ^ d := by
    intro j _
    rw [shellM3_mul_cube_eq hB j]
    have hA0 : 0 ≤ shellA B j := (shellA_pos hB j).le
    have hAle : shellA B j ≤ 2 * B := shellA_le_twoB hB j
    have h1 : (shellA B j) ^ d ≤ (2 * B) ^ d := Real.rpow_le_rpow hA0 hAle hd0
    have h2 : (2 * B) ^ d = (2 : ℝ) ^ d * B ^ d := Real.mul_rpow (by norm_num) hB.le
    have h2d : (2 : ℝ) ^ d ≤ 2 := by
      have hd1 : d ≤ 1 := by linarith
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hd1
      simpa using h
    have hB0 : 0 ≤ B ^ d := Real.rpow_nonneg hB.le d
    calc (2 : ℝ) ^ (3 - d) * (shellA B j) ^ d
        ≤ 8 * (shellA B j) ^ d := mul_le_mul_of_nonneg_right hpow2d (Real.rpow_nonneg hA0 _)
      _ ≤ 8 * (2 * B) ^ d := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 8 * ((2 : ℝ) ^ d * B ^ d) := by rw [h2]
      _ = (8 * (2 : ℝ) ^ d) * B ^ d := by ring
      _ ≤ 16 * B ^ d := by
          have : 8 * (2 : ℝ) ^ d ≤ 16 := by nlinarith
          exact mul_le_mul_of_nonneg_right this hB0
  calc ∑ j ∈ Finset.range J, shellM3 B d j * (shellA B j) ^ (3 : ℕ)
      ≤ ∑ _j ∈ Finset.range J, (16 * B ^ d) := Finset.sum_le_sum hterm
    _ = 16 * (J : ℝ) * B ^ d := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ## Derivative of the Riesz kernel for all positive exponents -/

lemma norm_fderiv_rieszKernel_le_of_pos {α : ℝ} (hα : 0 < α) {Y : Pos} (hY : Y ≠ 0) :
    ‖fderiv ℝ (rieszKernel α) Y‖ ≤ (2 + α) * ‖Y‖ ^ (-(1 + α)) := by
  set r : ℝ := ‖Y‖ with hrdef
  have hr : 0 < r := norm_pos_iff.mpr hY
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [RieszChaos.Geometry.apply_fderiv_rieszKernel hY v]
  simp only [← hrdef]
  have h1 : ‖r ^ (-(1 + α)) • v +
      (((-(1 + α)) * r ^ (-(1 + α) - 2) * ⟪Y, v⟫_ℝ) • Y)‖
      ≤ r ^ (-(1 + α)) * ‖v‖ +
        |(-(1 + α)) * r ^ (-(1 + α) - 2) * ⟪Y, v⟫_ℝ| * r := by
    calc _ ≤ ‖r ^ (-(1 + α)) • v‖ +
          ‖(((-(1 + α)) * r ^ (-(1 + α) - 2) * ⟪Y, v⟫_ℝ) • Y)‖ := norm_add_le _ _
      _ = r ^ (-(1 + α)) * ‖v‖ +
          |(-(1 + α)) * r ^ (-(1 + α) - 2) * ⟪Y, v⟫_ℝ| * ‖Y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (Real.rpow_pos_of_pos hr _)]
      _ = r ^ (-(1 + α)) * ‖v‖ +
          |(-(1 + α)) * r ^ (-(1 + α) - 2) * ⟪Y, v⟫_ℝ| * r := by rw [hrdef]
  have hinner : |⟪Y, v⟫_ℝ| ≤ r * ‖v‖ := by
    have := abs_real_inner_le_norm Y v
    simpa [hrdef] using this
  have hcoef : |(-(1 + α)) * r ^ (-(1 + α) - 2)|
      = (1 + α) * r ^ (-(1 + α) - 2) := by
    have hpos : 0 ≤ r ^ (-(1 + α) - 2) := Real.rpow_nonneg hr.le _
    rw [abs_mul, abs_neg, abs_of_pos (by linarith : 0 < 1 + α), abs_of_nonneg hpos]
  have hpow2 : r ^ (-(1 + α) - 2) * r ^ (2 : ℝ) = r ^ (-(1 + α)) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hpow : |(-(1 + α)) * r ^ (-(1 + α) - 2) * ⟪Y, v⟫_ℝ| * r
      ≤ (1 + α) * r ^ (-(1 + α)) * ‖v‖ := by
    calc |(-(1 + α)) * r ^ (-(1 + α) - 2) * ⟪Y, v⟫_ℝ| * r
        = |(-(1 + α)) * r ^ (-(1 + α) - 2)| * |⟪Y, v⟫_ℝ| * r := by
          rw [abs_mul]
      _ ≤ ((1 + α) * r ^ (-(1 + α) - 2)) * (r * ‖v‖) * r := by
          rw [hcoef]
          gcongr
      _ = (1 + α) * (r ^ (-(1 + α) - 2) * r ^ (2 : ℝ)) * ‖v‖ := by
          rw [Real.rpow_two]
          ring
      _ = (1 + α) * r ^ (-(1 + α)) * ‖v‖ := by rw [hpow2]
  have hsum : r ^ (-(1 + α)) * ‖v‖ +
        |(-(1 + α)) * r ^ (-(1 + α) - 2) * ⟪Y, v⟫_ℝ| * r
      ≤ (2 + α) * r ^ (-(1 + α)) * ‖v‖ := by
    calc _ ≤ r ^ (-(1 + α)) * ‖v‖ + (1 + α) * r ^ (-(1 + α)) * ‖v‖ := by
          linarith [hpow]
      _ = (2 + α) * r ^ (-(1 + α)) * ‖v‖ := by ring
  exact h1.trans hsum

/-! ## The raw annular kernel as a function on relative position and velocity -/

noncomputable def rawKernelFun (α : ℝ) (χ : ℝ → ℝ) (B c nu : ℝ) (p : Pos × Pos) : Pos :=
  cutFactor χ B c nu p.1 p.2 • rieszKernel α p.1

lemma rawKernel_eq_fun (α : ℝ) (χ : ℝ → ℝ) (B c nu : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (z z' : Phase) :
    rawKernel α χ B c nu Φ r s z z' =
      rawKernelFun α χ B c nu (relPos Φ r s z z', relVel Φ r s z z') := rfl

lemma rawKernelFun_eq_zero_of_norm_lt {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c nu : ℝ} (hB : 0 < B) (hc : 0 < c) (hcB : c ≤ B) {Y W : Pos}
    (hY : ‖Y‖ < c) : rawKernelFun α χ B c nu (Y, W) = 0 := by
  unfold rawKernelFun
  have hle : ‖Y‖ ≤ c := hY.le
  have h1 : χ (‖Y‖ / B) = 1 := by
    refine hχ.eq_one _ (by positivity) ?_
    rw [div_le_one hB]
    exact hle.trans hcB
  have h2 : χ (‖Y‖ / c) = 1 := by
    refine hχ.eq_one _ (by positivity) ?_
    rw [div_le_one hc]
    exact hle
  have h03 : χ (‖Y‖ / B) - χ (‖Y‖ / c) = 0 := by rw [h1, h2, sub_self]
  have hcf : cutFactor χ B c nu Y W = 0 := by
    unfold cutFactor
    rw [h03]
    simp
  rw [hcf]
  simp

lemma norm_fderiv_cutV_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ)
    (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ) {nu : ℝ} (hnu : 0 < nu) (W : Pos) :
    ‖fderiv ℝ (fun W : Pos => 1 - χ (‖W‖ / nu)) W‖ ≤
      if ‖W‖ ≤ 2 * nu then Cχ / nu else 0 := by
  by_cases hW : ‖W‖ ≤ 2 * nu
  · rw [if_pos hW]
    have hfun : (fun W : Pos => 1 - χ (‖W‖ / nu)) = fun W => (1 : ℝ) - χ (‖W‖ / nu) := rfl
    have hd : DifferentiableAt ℝ (fun W : Pos => χ (‖W‖ / nu)) W :=
      smoothCutoff_differentiableAt_cut_norm hχ hnu W
    have hfd : fderiv ℝ (fun W : Pos => 1 - χ (‖W‖ / nu)) W =
        - (fderiv ℝ (fun W : Pos => χ (‖W‖ / nu)) W) := by
      have hc : HasFDerivAt (fun _ : Pos => (1 : ℝ)) (0 : Pos →L[ℝ] ℝ) W :=
        hasFDerivAt_const (1 : ℝ) W
      have hd' : HasFDerivAt (fun W : Pos => χ (‖W‖ / nu))
          (fderiv ℝ (fun W : Pos => χ (‖W‖ / nu)) W) W := hd.hasFDerivAt
      have hsub : HasFDerivAt (fun W : Pos => (1 : ℝ) - χ (‖W‖ / nu))
          (0 - fderiv ℝ (fun W : Pos => χ (‖W‖ / nu)) W) W := hc.sub hd'
      simpa using hsub.fderiv
    rw [hfd, norm_neg]
    exact smoothCutoff_norm_fderiv_cut_norm_le hχ hnu hCχ0 hCχ W
  · rw [if_neg hW]
    have h2 : 2 < ‖W‖ / nu := by
      rw [lt_div_iff₀ hnu]
      exact lt_of_not_ge hW
    have hev : (fun W' : Pos => 1 - χ (‖W'‖ / nu)) =ᶠ[𝓝 W] fun _ => (1 : ℝ) := by
      have hball : Metric.ball W (‖W‖ - 2 * nu) ∈ 𝓝 W :=
        Metric.ball_mem_nhds _ (by linarith [lt_of_not_ge hW])
      filter_upwards [hball] with W' hW'
      have hdist : ‖W' - W‖ < ‖W‖ - 2 * nu := by
        simpa [Metric.mem_ball, dist_eq_norm] using hW'
      have hW'lt : 2 * nu < ‖W'‖ := by
        have habs := abs_norm_sub_norm_le W' W
        have hlow : ‖W‖ - ‖W'‖ ≤ ‖W' - W‖ := by
          linarith [(abs_le.mp habs).1]
        linarith
      have hr : 2 ≤ ‖W'‖ / nu := by
        rw [le_div_iff₀ hnu]
        linarith
      rw [hχ.eq_zero _ hr]
      simp
    have hconst : HasFDerivAt (fun _ : Pos => (1 : ℝ)) (0 : Pos →L[ℝ] ℝ) W :=
      hasFDerivAt_const (1 : ℝ) W
    have hd : HasFDerivAt (fun W' : Pos => 1 - χ (‖W'‖ / nu)) 0 W :=
      hconst.congr_of_eventuallyEq hev
    rw [hd.fderiv]
    simp


end RieszChaos.N2
