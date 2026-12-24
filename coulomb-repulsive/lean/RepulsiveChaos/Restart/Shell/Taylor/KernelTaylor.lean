module
public import RepulsiveChaos.Restart.Shell.Base

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology

/-- A kernel vanishing near `y` has zero first and second derivatives there and is smooth. -/
lemma kernel_zero_near {K : Pos → Pos} {ρ : ℝ} (hK : ∀ y, ‖y‖ < ρ → K y = 0) (y : Pos)
    (hy : ‖y‖ < ρ) :
    ContDiffAt ℝ 2 K y ∧ iteratedFDeriv ℝ 2 K y = 0 := by
  have hev : K =ᶠ[𝓝 y] fun _ => (0:Pos) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show y ∈ Metric.ball (0:Pos) ρ from by
      rw [Metric.mem_ball, dist_zero_right]; exact hy)] with z hz
    exact hK z (by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz)
  refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, ?_⟩
  have h2 := hev.iteratedFDeriv ℝ 2
  rw [h2.eq_of_nhds]
  simp

/-- The second derivative norm is bounded on a sphere by its values off the sphere (continuity). -/
lemma second_bound_on_sphere {K : Pos → Pos} (hK : ContDiff ℝ 2 K) {c L : ℝ}
    (hL : ∀ y : Pos, y ≠ 0 → ‖y‖ ≠ c → ‖iteratedFDeriv ℝ 2 K y‖ ≤ L) (y : Pos) (hy : y ≠ 0) :
    ‖iteratedFDeriv ℝ 2 K y‖ ≤ L := by
  by_cases hyc : ‖y‖ = c
  · have hcont : Continuous (fun z : Pos => ‖iteratedFDeriv ℝ 2 K z‖) :=
      (hK.continuous_iteratedFDeriv (by norm_num)).norm
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hg : Tendsto (fun k : ℕ => (1 + 1 / ((k:ℝ) + 1)) • y) atTop (𝓝 y) := by
      have h0 : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun k : ℕ => (1:ℝ) + 1 / ((k:ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        h0.const_add 1
      rw [add_zero] at h1
      simpa using h1.smul_const y
    have hev : ∀ k : ℕ, ‖iteratedFDeriv ℝ 2 K ((1 + 1 / ((k:ℝ) + 1)) • y)‖ ≤ L := by
      intro k
      have ha : 0 < 1 + 1 / ((k:ℝ) + 1) := by positivity
      apply hL _ (smul_ne_zero ha.ne' hy)
      rw [norm_smul, Real.norm_of_nonneg ha.le, hyc]
      intro heq
      have : 1 / ((k:ℝ) + 1) * c = 0 := by nlinarith
      have hk : 0 < 1 / ((k:ℝ) + 1) := by positivity
      have : 0 < 1 / ((k:ℝ) + 1) * c := mul_pos hk (hyc ▸ hpos)
      linarith
    exact le_of_tendsto ((hcont.tendsto y).comp hg) (Eventually.of_forall hev)
  · exact hL y hy hyc

/-- Taylor bound along a segment: if `K` is `C²` on `[x, x+h]` with second derivative `≤ L`,
then `‖K(x+h) - K x - DK(x) h‖ ≤ L ‖h‖²`. -/
lemma taylor_remainder_segment {K : Pos → Pos} {x h : Pos} {L : ℝ} (hL0 : 0 ≤ L)
    (hd : ∀ z ∈ segment ℝ x (x+h), ContDiffAt ℝ 2 K z)
    (hL : ∀ z ∈ segment ℝ x (x+h), ‖iteratedFDeriv ℝ 2 K z‖ ≤ L) :
    ‖K (x+h) - K x - fderiv ℝ K x h‖ ≤ L * ‖h‖ ^ 2 := by
  have hdiff : ∀ z ∈ segment ℝ x (x+h), DifferentiableAt ℝ K z :=
    fun z hz => (hd z hz).differentiableAt (by norm_num)
  have hfd : ∀ z ∈ segment ℝ x (x+h), DifferentiableAt ℝ (fderiv ℝ K) z :=
    fun z hz => ((hd z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hnorm : ∀ z, ‖fderiv ℝ (fderiv ℝ K) z‖ = ‖iteratedFDeriv ℝ 2 K z‖ := by
    intro z
    have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := K) (n := 1) (x := z)
    rw [norm_iteratedFDeriv_one] at this
    simpa using this
  have hseg : ∀ z ∈ segment ℝ x (x+h), ‖z - x‖ ≤ ‖h‖ := by
    intro z hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have e : a • x + b • (x + h) - x = b • h := by
      rw [show a = 1 - b by linarith]
      module
    rw [e, norm_smul, Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hLip : ∀ z ∈ segment ℝ x (x+h), ‖fderiv ℝ K z - fderiv ℝ K x‖ ≤ L * ‖z - x‖ :=
    fun z hz => Convex.norm_image_sub_le_of_norm_fderiv_le hfd
      (fun w hw => by rw [hnorm]; exact hL w hw) (convex_segment x (x+h))
      (left_mem_segment ℝ x (x+h)) hz
  have hTay := Convex.norm_image_sub_le_of_norm_fderiv_le' (f := K) (φ := fderiv ℝ K x)
    (C := L * ‖h‖) (s := segment ℝ x (x+h)) (x := x) (y := x+h) hdiff
    (fun z hz => (hLip z hz).trans (mul_le_mul_of_nonneg_left (hseg z hz) hL0))
    (convex_segment _ _) (left_mem_segment ℝ x (x+h)) (right_mem_segment ℝ x (x+h))
  rw [add_sub_cancel_left] at hTay
  calc ‖K (x+h) - K x - fderiv ℝ K x h‖ ≤ L * ‖h‖ * ‖h‖ := hTay
    _ = L * ‖h‖ ^ 2 := by ring


/-- Points of the segment `[x, x+h]` are within `‖h‖` of `x`. -/
lemma segment_sub_le {x h z : Pos} (hz : z ∈ segment ℝ x (x+h)) : ‖z - x‖ ≤ ‖h‖ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have e : a • x + b • (x + h) - x = b • h := by
    rw [show a = 1 - b by linarith]
    module
  rw [e, norm_smul, Real.norm_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

theorem shell_kernel_taylor (δ σ Csh : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) (sh : RestartShell), sh.Valid δ σ N Csh →
      ∀ x h : Pos, (sh.crossesCore = true → ‖x‖ ≠ sh.r) → ‖h‖ ≤ sh.r/4 →
        ‖sh.kernel (x+h) - sh.kernel x - fderiv ℝ sh.kernel x h‖ ≤
          B*(‖h‖^2/(sh.r^2*(max sh.r (coreRadius δ N))^2)*(if ‖x‖ ≤ 5*sh.r then 1 else 0) +
            (if sh.crossesCore = true ∧ |‖x‖-sh.r| ≤ ‖h‖ then 1 else 0)*‖h‖/
              (sh.r*(max sh.r (coreRadius δ N))^2)) := by
  refine ⟨2 * |Csh| + 1, by positivity, ?_⟩
  intro N sh hV x h hx hh
  obtain ⟨hr0, -, -, -, -, hsupp, hbd0, hcr, hsmall, hC2on, hC2glob, hderiv, hlip⟩ := hV
  have hM : 0 < max sh.r (coreRadius δ N) := lt_of_lt_of_le hr0 (le_max_left _ _)
  have hM2 : 0 < (max sh.r (coreRadius δ N)) ^ 2 := pow_pos hM 2
  have hrM : 0 < sh.r * (max sh.r (coreRadius δ N)) ^ 2 := mul_pos hr0 hM2
  have hr2M : 0 < sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2 := mul_pos (pow_pos hr0 2) hM2
  have hL2 : 0 ≤ |Csh| / (sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2) :=
    div_nonneg (abs_nonneg _) hr2M.le
  have hbd2 : ∀ y : Pos, y ≠ 0 → ‖y‖ ≠ coreRadius δ N →
      ‖iteratedFDeriv ℝ 2 sh.kernel y‖ ≤ |Csh| / (sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2) :=
    fun y hy hyc => (hderiv y hy hyc 2 (by norm_num)).trans
      (div_le_div_of_nonneg_right (le_abs_self _) hr2M.le)
  have hbd1 : ∀ y : Pos, y ≠ 0 → ‖y‖ ≠ coreRadius δ N →
      ‖fderiv ℝ sh.kernel y‖ ≤ |Csh| / (sh.r * (max sh.r (coreRadius δ N)) ^ 2) := by
    intro y hy hyc
    have := hderiv y hy hyc 1 (by norm_num)
    rw [norm_iteratedFDeriv_one, pow_one] at this
    exact this.trans (div_le_div_of_nonneg_right (le_abs_self _) hrM.le)
  have t0 : (0:ℝ) ≤ 2 * |Csh| + 1 := by positivity
  by_cases hI : 5 * sh.r < ‖x‖
  · -- far field: the kernel and its derivative vanish, so the left side is zero
    have hKx : sh.kernel x = 0 := hsupp x (by linarith)
    have h1 : ‖x‖ ≤ ‖x + h‖ + ‖h‖ := by
      have := norm_sub_le (x + h) h
      rwa [add_sub_cancel_right] at this
    have hKxh : sh.kernel (x + h) = 0 := hsupp _ (by linarith)
    have hD : fderiv ℝ sh.kernel x = 0 := by
      have hev : sh.kernel =ᶠ[𝓝 x] fun _ => (0 : Pos) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show 4 * sh.r < ‖x‖ by linarith)] with z hz
        exact hsupp z hz
      rw [hev.fderiv_eq]
      simp
    have hL : ‖sh.kernel (x + h) - sh.kernel x - fderiv ℝ sh.kernel x h‖ = 0 := by
      rw [hKxh, hKx, hD]; simp
    rw [hL]
    apply mul_nonneg t0
    apply add_nonneg
    · exact mul_nonneg (div_nonneg (sq_nonneg _) hr2M.le) (by split_ifs <;> norm_num)
    · exact div_nonneg (mul_nonneg (by split_ifs <;> norm_num) (norm_nonneg _)) hrM.le
  · push Not at hI
    by_cases hB : sh.crossesCore = true ∧ |‖x‖ - sh.r| ≤ ‖h‖
    · -- crossing field: use the global Lipschitz bound and the first derivative
      obtain ⟨hcT, hdist⟩ := hB
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [norm_zero, zero_sub, abs_neg, abs_of_pos hr0] at hdist
        linarith
      have hxc : ‖x‖ ≠ coreRadius δ N := fun e => hx hcT (e.trans (hcr.1 hcT).symm)
      have hlipx : ‖sh.kernel (x + h) - sh.kernel x‖ ≤
          |Csh| * ‖h‖ / (sh.r * (max sh.r (coreRadius δ N)) ^ 2) := by
        have := hlip (x + h) x
        rw [add_sub_cancel_left] at this
        exact this.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) hrM.le)
      have hdx : ‖fderiv ℝ sh.kernel x h‖ ≤
          |Csh| / (sh.r * (max sh.r (coreRadius δ N)) ^ 2) * ‖h‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hbd1 x hx0 hxc) (norm_nonneg _))
      have htri : ‖sh.kernel (x + h) - sh.kernel x - fderiv ℝ sh.kernel x h‖ ≤
          ‖sh.kernel (x + h) - sh.kernel x‖ + ‖fderiv ℝ sh.kernel x h‖ := norm_sub_le _ _
      have e1 : (if ‖x‖ ≤ 5 * sh.r then (1:ℝ) else 0) = 1 := by simp [hI]
      have e2 : (if sh.crossesCore = true ∧ |‖x‖ - sh.r| ≤ ‖h‖ then (1:ℝ) else 0) = 1 := by
        simp [hcT, hdist]
      rw [e1, e2]
      have t1 : 0 ≤ ‖h‖ ^ 2 / (sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2) :=
        div_nonneg (sq_nonneg _) hr2M.le
      have p : 0 ≤ ‖h‖ / (sh.r * (max sh.r (coreRadius δ N)) ^ 2) :=
        div_nonneg (norm_nonneg _) hrM.le
      have hq : |Csh| * ‖h‖ / (sh.r * (max sh.r (coreRadius δ N)) ^ 2) +
          |Csh| / (sh.r * (max sh.r (coreRadius δ N)) ^ 2) * ‖h‖ =
          2 * |Csh| * (‖h‖ / (sh.r * (max sh.r (coreRadius δ N)) ^ 2)) := by ring
      have hfinal : 2 * |Csh| * (‖h‖ / (sh.r * (max sh.r (coreRadius δ N)) ^ 2)) ≤
          (2 * |Csh| + 1) * (‖h‖ ^ 2 / (sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2) * 1 +
            1 * ‖h‖ / (sh.r * (max sh.r (coreRadius δ N)) ^ 2)) := by
        have hid : (2 * |Csh| + 1) * (‖h‖ ^ 2 / (sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2) * 1 +
            1 * ‖h‖ / (sh.r * (max sh.r (coreRadius δ N)) ^ 2)) =
            2 * |Csh| * (‖h‖ / (sh.r * (max sh.r (coreRadius δ N)) ^ 2)) +
            ((2 * |Csh| + 1) * (‖h‖ ^ 2 / (sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2)) +
              ‖h‖ / (sh.r * (max sh.r (coreRadius δ N)) ^ 2)) := by ring
        rw [hid]
        exact le_add_of_nonneg_right (add_nonneg (mul_nonneg t0 t1) p)
      exact htri.trans ((add_le_add hlipx hdx).trans (hq.le.trans hfinal))
    · -- segment field: Taylor bound on the segment, second derivative bounded along it
      have hsegs : ∀ z ∈ segment ℝ x (x + h),
          ContDiffAt ℝ 2 sh.kernel z ∧
          ‖iteratedFDeriv ℝ 2 sh.kernel z‖ ≤ |Csh| / (sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2) := by
        intro z hz
        by_cases hzs : ‖z‖ < sh.r / 4
        · obtain ⟨c1, c2⟩ := kernel_zero_near (fun y hy => hsmall y hy) z hzs
          exact ⟨c1, by rw [c2, norm_zero]; exact hL2⟩
        · push Not at hzs
          have hz0 : z ≠ 0 := by
            rintro rfl
            rw [norm_zero] at hzs
            linarith
          by_cases hzc : ‖z‖ = coreRadius δ N
          · have hcf : sh.crossesCore = false := by
              by_contra hct
              have hct' : sh.crossesCore = true := by simpa using hct
              have hrc : sh.r = coreRadius δ N := hcr.1 hct'
              apply hB
              refine ⟨hct', ?_⟩
              have h1 := abs_sub_abs_le_abs_sub (‖x‖ - sh.r) (‖z‖ - sh.r)
              have h2 : |‖x‖ - ‖z‖| ≤ ‖h‖ := by
                have := abs_norm_sub_norm_le x z
                rw [norm_sub_rev] at this
                exact this.trans (segment_sub_le hz)
              have h3 : |‖z‖ - sh.r| = 0 := by rw [hzc, ← hrc, sub_self, abs_zero]
              have e : (‖x‖ - sh.r) - (‖z‖ - sh.r) = ‖x‖ - ‖z‖ := by ring
              rw [e, h3] at h1
              linarith
            exact ⟨(hC2glob hcf).contDiffAt, second_bound_on_sphere (hC2glob hcf) hbd2 z hz0⟩
          · exact ⟨hC2on.contDiffAt ((isOpen_ne_fun continuous_norm continuous_const).mem_nhds hzc),
              hbd2 z hz0 hzc⟩
      have hT := taylor_remainder_segment hL2 (fun z hz => (hsegs z hz).1)
        (fun z hz => (hsegs z hz).2)
      have e1 : (if ‖x‖ ≤ 5 * sh.r then (1:ℝ) else 0) = 1 := by simp [hI]
      have e2 : (if sh.crossesCore = true ∧ |‖x‖ - sh.r| ≤ ‖h‖ then (1:ℝ) else 0) = 0 := by
        simp [hB]
      rw [e1, e2]
      have t1 : 0 ≤ ‖h‖ ^ 2 / (sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2) :=
        div_nonneg (sq_nonneg _) hr2M.le
      have hq : |Csh| / (sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2) * ‖h‖ ^ 2 =
          |Csh| * (‖h‖ ^ 2 / (sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2)) := by ring
      have hpos : |Csh| * (‖h‖ ^ 2 / (sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2)) ≤
          (2 * |Csh| + 1) * (‖h‖ ^ 2 / (sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Csh]) t1
      have hzero : (2 * |Csh| + 1) * (‖h‖ ^ 2 / (sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2) * 1 +
          0 * ‖h‖ / (sh.r * (max sh.r (coreRadius δ N)) ^ 2)) =
          (2 * |Csh| + 1) * (‖h‖ ^ 2 / (sh.r ^ 2 * (max sh.r (coreRadius δ N)) ^ 2)) := by ring
      exact hT.trans (hq.le.trans (hpos.trans hzero.ge))

end RepulsiveChaos
