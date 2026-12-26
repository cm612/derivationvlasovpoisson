module

public import RieszChaos.ProofsB.S5.Perturb.FreeReference

/-!
# Sharpened position component of the free-flow derivative comparison

The production lemma `norm_fderiv_independentPath_sub_freeFlow_le` bounds both
components of `fderiv Φ - D(free flow)` by `O(r |delta x| + r^2 |delta v|)`.
Since the position component is the integral of the velocity component, the
position error gains an extra factor `r`.  This is the input needed to sharpen
the initial time-translation defect estimate.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.S5Perturb

open RieszChaos

lemma norm_velocity_le_norm_phase (w : Phase) : ‖velocity w‖ ≤ ‖w‖ := by
  rw [Prod.norm_def]
  change ‖w.2‖ ≤ max ‖w.1‖ ‖w.2‖
  exact le_max_right _ _

lemma norm_position_le_norm_phase (w : Phase) : ‖position w‖ ≤ ‖w‖ := by
  rw [Prod.norm_def]
  change ‖w.1‖ ≤ max ‖w.1‖ ‖w.2‖
  exact le_max_left _ _

set_option maxHeartbeats 600000 in
lemma norm_fderiv_independentPath_sub_freeFlow_le_sharp
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : Phase) :
    let K : ℝ := vlasovFieldLipConst (α := α) (T := T) (f := f) hbase
    ∀ v : Phase,
      ‖position ((fderiv ℝ (fun w : Phase => independentPath Φ s r w) z) v -
          (position v + r • velocity v, velocity v))‖ ≤
        K * Real.exp (1 + K) *
          (r ^ 2 * ‖position v‖ + r ^ 3 * ‖velocity v‖) ∧
      ‖velocity ((fderiv ℝ (fun w : Phase => independentPath Φ s r w) z) v -
          (position v + r • velocity v, velocity v))‖ ≤
        K * Real.exp (1 + K) *
          (r * ‖position v‖ + r ^ 2 * ‖velocity v‖) := by
  intro K v
  let F : Phase → Phase := fun w => independentPath Φ s r w
  have hK1 : 1 ≤ K := vlasovFieldLipConst_one_le (α := α) (T := T) (f := f) hbase
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hKLip : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ K * ‖z - z'‖ :=
    vlasovFieldLipConst_lip (α := α) (T := T) (f := f) hbase
  rcases hr with ⟨hr0, hr1⟩
  have hs_profile : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hsr_profile : s + r ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hr0], by linarith [hs.2, hr1]⟩
  have hFcd : ContDiff ℝ 1 F := by
    have h := characteristic_shifted_contDiff hΦ hsr_profile hs_profile
    simpa [F, independentPath] using h
  have hFdiff : DifferentiableAt ℝ F z := hFcd.differentiable (by simp) z
  have hFderiv : HasFDerivAt F (fderiv ℝ F z) z := hFdiff.hasFDerivAt
  have hcont_on : ∀ w : Phase,
      ContinuousOn (fun q : ℝ => independentPath Φ s q w) (Set.Icc (0 : ℝ) r) := by
    intro w
    exact continuousOn_independentPath (Φ := Φ) hΦ hs hT hr1 w
  have hder_on : ∀ w : Phase, ∀ q ∈ Set.Ico (0 : ℝ) r,
      HasDerivWithinAt (fun q' : ℝ => independentPath Φ s q' w)
        (vlasovField α f (s + q) (independentPath Φ s q w)) (Set.Ici q) q :=
    fun w q hq => hasDerivWithinAt_independentPath_right hΦ hs hT hr0 hr1 w q hq
  by_cases hv : v = 0
  · subst hv
    simp [position, velocity]
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    simpa using h1.const_add z
  have hFline : HasDerivAt (fun t : ℝ => F (z + t • v))
      ((fderiv ℝ F z) v) 0 := by
    have hFderiv' : HasFDerivAt (fun w : Phase => independentPath Φ s r w)
        (fderiv ℝ F z) (z + (0 : ℝ) • v) := by
      simpa [F] using hFderiv
    exact hFderiv'.comp_hasDerivAt 0 hline
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • (F (z + t • v) - F z))
      (𝓝[>] (0 : ℝ)) (𝓝 ((fderiv ℝ F z) v)) := by
    have h := hFline.tendsto_slope_zero_right
    simpa [add_zero] using h
  have hbound_all : ∀ t : ℝ, 0 < t →
      ‖position (t⁻¹ • (F (z + t • v) - F z) -
        (position v + r • velocity v, velocity v))‖ ≤
        K * Real.exp (1 + K) *
          (r ^ 2 * ‖position v‖ + r ^ 3 * ‖velocity v‖) ∧
      ‖velocity (t⁻¹ • (F (z + t • v) - F z) -
        (position v + r • velocity v, velocity v))‖ ≤
        K * Real.exp (1 + K) *
          (r * ‖position v‖ + r ^ 2 * ‖velocity v‖) := by
    intro t ht
    let vx : Pos := position v
    let vv : Pos := velocity v
    let w1 : Phase := z + t • v
    let c : Phase := ((t : ℝ) • vv, (0 : Pos))
    let d : ℝ → Phase := fun q =>
      independentPath Φ s q w1 - independentPath Φ s q z -
        ((t : ℝ) • vx + q • ((t : ℝ) • vv), (t : ℝ) • vv)
    let d' : ℝ → Phase := fun q =>
      (velocity (d q),
        rieszField α f (s + q) (position (independentPath Φ s q w1)) -
          rieszField α f (s + q) (position (independentPath Φ s q z)))
    have hdcont : ContinuousOn d (Set.Icc (0 : ℝ) r) := by
      have h1 := (hcont_on w1).sub (hcont_on z)
      have h2 : ContinuousOn (fun q : ℝ =>
          ((t : ℝ) • vx + q • ((t : ℝ) • vv), (t : ℝ) • vv))
          (Set.Icc (0 : ℝ) r) :=
        (continuousOn_const.add (continuousOn_id.smul continuousOn_const)).prodMk
          continuousOn_const
      exact h1.sub h2
    have hdder : ∀ q ∈ Set.Ico (0 : ℝ) r, HasDerivWithinAt d (d' q) (Set.Ici q) q := by
      intro q hq
      have h1 := hder_on w1 q hq
      have h0 := hder_on z q hq
      have hsub := h1.sub h0
      have hlin : HasDerivAt (fun q' : ℝ => q' • c) c q := by
        simpa using (hasDerivAt_id q).smul_const c
      have haff : HasDerivAt (fun q' : ℝ =>
          ((t : ℝ) • vx, (t : ℝ) • vv) + q' • c) c q :=
        hlin.const_add _
      have h2 := hsub.sub haff.hasDerivWithinAt
      have hfun : (((fun q' : ℝ => independentPath Φ s q' w1) -
          (fun q' : ℝ => independentPath Φ s q' z)) -
          (fun q' : ℝ => ((t : ℝ) • vx, (t : ℝ) • vv) + q' • c)) = d := by
        funext q'
        ext i <;> simp [d, c, vx, vv]
      have hder_eq : vlasovField α f (s + q) (independentPath Φ s q w1) -
          vlasovField α f (s + q) (independentPath Φ s q z) - c = d' q := by
        apply Prod.ext
        · simp [d', d, c, vx, vv, vlasovField, velocity, position]
        · simp [d', c, vlasovField]
      rw [← hfun, ← hder_eq]
      exact h2
    have h0 : independentPath Φ s 0 w1 = w1 := by
      unfold independentPath
      simpa using hΦ.identity s hs_profile w1
    have h1 : independentPath Φ s 0 z = z := by
      unfold independentPath
      simpa using hΦ.identity s hs_profile z
    have hd0eq : d 0 = 0 := by
      apply Prod.ext
      · ext i
        simp [d, h0, h1, w1, vx, vv, position]
      · ext i
        simp [d, h0, h1, w1, vx, vv, velocity]
    have hd0 : ‖d 0‖ ≤ 0 := by
      rw [hd0eq]
      simp
    have hK'pos : 0 < 1 + K := by linarith
    let ε : ℝ := K * t * (‖vx‖ + r * ‖vv‖)
    have hε0 : 0 ≤ ε := by
      have hx0 : 0 ≤ ‖vx‖ := norm_nonneg _
      have hv0 : 0 ≤ ‖vv‖ := norm_nonneg _
      dsimp [ε]
      positivity
    have hdbound : ∀ q ∈ Set.Ico (0 : ℝ) r,
        ‖d' q‖ ≤ (1 + K) * ‖d q‖ + ε := by
      intro q hq
      have hq0 : 0 ≤ q := hq.1
      have hq1 : q < 1 := lt_of_lt_of_le hq.2 hr1
      have hsq_profile : s + q ∈ profileTimeInterval T :=
        ⟨by linarith [hs.1, hq0], by linarith [hs.2, hq1]⟩
      let P1 : Phase := (position (independentPath Φ s q w1), (0 : Pos))
      let P0 : Phase := (position (independentPath Φ s q z), (0 : Pos))
      have hfield := hKLip (s + q) hsq_profile P1 P0
      have hE_bound : ‖rieszField α f (s + q)
            (position (independentPath Φ s q w1)) -
          rieszField α f (s + q) (position (independentPath Φ s q z))‖ ≤
          K * ‖position (independentPath Φ s q w1) -
            position (independentPath Φ s q z)‖ := by
        have hdiff : vlasovField α f (s + q) P1 - vlasovField α f (s + q) P0 =
            ((0 : Pos), rieszField α f (s + q)
              (position (independentPath Φ s q w1)) -
              rieszField α f (s + q) (position (independentPath Φ s q z))) := by
          apply Prod.ext
          · simp [P1, P0, vlasovField, velocity]
          · simp [P1, P0, vlasovField, position]
        have hPdiff : P1 - P0 =
            (position (independentPath Φ s q w1) -
              position (independentPath Φ s q z), (0 : Pos)) := by
          simp [P1, P0]
        have htmp := hfield
        rw [hdiff, hPdiff] at htmp
        simpa [Prod.norm_def] using htmp
      have hposrel : position (independentPath Φ s q w1) -
          position (independentPath Φ s q z) =
          position (d q) + ((t : ℝ) • vx + q • ((t : ℝ) • vv)) := by
        ext i
        simp [d, position, vx, vv]
      have hposnorm : ‖position (independentPath Φ s q w1) -
            position (independentPath Φ s q z)‖ ≤
          ‖d q‖ + t * ‖vx‖ + q * t * ‖vv‖ := by
        rw [hposrel]
        calc ‖position (d q) + ((t : ℝ) • vx + q • ((t : ℝ) • vv))‖
            ≤ ‖position (d q)‖ + ‖(t : ℝ) • vx + q • ((t : ℝ) • vv)‖ := norm_add_le _ _
          _ ≤ ‖d q‖ + (‖(t : ℝ) • vx‖ + ‖q • ((t : ℝ) • vv)‖) := by
              have hposle : ‖position (d q)‖ ≤ ‖d q‖ := by
                rw [Prod.norm_def]; exact le_max_left _ _
              have h1 : ‖(t : ℝ) • vx + q • ((t : ℝ) • vv)‖ ≤
                  ‖(t : ℝ) • vx‖ + ‖q • ((t : ℝ) • vv)‖ := norm_add_le _ _
              linarith
          _ = ‖d q‖ + t * ‖vx‖ + q * t * ‖vv‖ := by
              rw [norm_smul, norm_smul, norm_smul]
              simp only [Real.norm_eq_abs, abs_of_pos ht, abs_of_nonneg hq0]
              ring
      have hpair : ‖d' q‖ ≤ ‖velocity (d q)‖ +
          ‖rieszField α f (s + q) (position (independentPath Φ s q w1)) -
            rieszField α f (s + q) (position (independentPath Φ s q z))‖ := by
        dsimp [d']
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))
      have hvel_le : ‖velocity (d q)‖ ≤ ‖d q‖ := by
        rw [Prod.norm_def]; exact le_max_right _ _
      have hqle_r : q ≤ r := hq.2.le
      have hnorm_vv : 0 ≤ ‖vv‖ := norm_nonneg _
      have hstep1 : ‖d' q‖ ≤ (1 + K) * ‖d q‖ +
          K * t * (‖vx‖ + q * ‖vv‖) := by
        have hE' : K * ‖position (independentPath Φ s q w1) -
              position (independentPath Φ s q z)‖ ≤
            K * (‖d q‖ + t * ‖vx‖ + q * t * ‖vv‖) :=
          mul_le_mul_of_nonneg_left hposnorm hKpos.le
        have hEabs := hE_bound.trans hE'
        nlinarith [hpair, hvel_le, hEabs]
      have hεbound : K * t * (‖vx‖ + q * ‖vv‖) ≤ ε := by
        dsimp [ε]
        have hqvv : q * ‖vv‖ ≤ r * ‖vv‖ :=
          mul_le_mul_of_nonneg_right hqle_r hnorm_vv
        have hsum : ‖vx‖ + q * ‖vv‖ ≤ ‖vx‖ + r * ‖vv‖ := by linarith
        have hcoef : 0 ≤ K * t := mul_nonneg hKpos.le ht.le
        calc K * t * (‖vx‖ + q * ‖vv‖) ≤ K * t * (‖vx‖ + r * ‖vv‖) :=
              mul_le_mul_of_nonneg_left hsum hcoef
          _ = ε := by dsimp [ε]
      linarith
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := d) (f' := d') (δ := 0) (K := 1 + K) (ε := ε)
      (a := 0) (b := r) hdcont hdder hd0 hdbound r ⟨hr0, le_rfl⟩
    have hgb : gronwallBound 0 (1 + K) ε r =
        ε / (1 + K) * (Real.exp ((1 + K) * r) - 1) := by
      rw [gronwallBound_of_K_ne_0 hK'pos.ne']
      field_simp [hK'pos.ne']
      ring
    rw [sub_zero, hgb] at hgron
    have hexp1 : Real.exp ((1 + K) * r) - 1 ≤
        ((1 + K) * r) * Real.exp ((1 + K) * r) :=
      exp_sub_one_le_mul_exp_self (mul_nonneg hK'pos.le hr0)
    have hexp2 : Real.exp ((1 + K) * r) ≤ Real.exp (1 + K) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [hK'pos, hr1]
    have hgbound : ε / (1 + K) * (Real.exp ((1 + K) * r) - 1) ≤
        ε * r * Real.exp (1 + K) := by
      have hcoef : 0 ≤ ε / (1 + K) := div_nonneg hε0 hK'pos.le
      calc ε / (1 + K) * (Real.exp ((1 + K) * r) - 1)
          ≤ ε / (1 + K) * (((1 + K) * r) * Real.exp ((1 + K) * r)) :=
            mul_le_mul_of_nonneg_left hexp1 hcoef
        _ = ε * r * Real.exp ((1 + K) * r) := by
            field_simp [hK'pos.ne']
        _ ≤ ε * r * Real.exp (1 + K) := by
            refine mul_le_mul_of_nonneg_left hexp2 ?_
            exact mul_nonneg hε0 hr0
    have hgr_final : ‖d r‖ ≤
        K * Real.exp (1 + K) * t *
          (r * ‖position v‖ + r ^ 2 * ‖velocity v‖) := by
      have hεval : ε * r * Real.exp (1 + K) =
          K * Real.exp (1 + K) * t *
            (r * ‖position v‖ + r ^ 2 * ‖velocity v‖) := by
        dsimp [ε, vx, vv]
        ring
      calc ‖d r‖ ≤ ε / (1 + K) * (Real.exp ((1 + K) * r) - 1) := hgron
        _ ≤ ε * r * Real.exp (1 + K) := hgbound
        _ = K * Real.exp (1 + K) * t *
            (r * ‖position v‖ + r ^ 2 * ‖velocity v‖) := hεval
    -- sharper position bound via the integral of the velocity component
    have hdq_bound : ∀ q ∈ Set.Icc (0 : ℝ) r,
        ‖d q‖ ≤ ε * q * Real.exp (1 + K) := by
      intro q hq
      have hq0 : 0 ≤ q := hq.1
      have hqle : q ≤ r := hq.2
      have hcont_q : ContinuousOn d (Set.Icc (0 : ℝ) q) :=
        hdcont.mono (fun x hx => ⟨hx.1, le_trans hx.2 hqle⟩)
      have hder_q : ∀ x ∈ Set.Ico (0 : ℝ) q,
          HasDerivWithinAt d (d' x) (Set.Ici x) x :=
        fun x hx => hdder x ⟨hx.1, lt_of_lt_of_le hx.2 hqle⟩
      have hbound_q : ∀ x ∈ Set.Ico (0 : ℝ) q,
          ‖d' x‖ ≤ (1 + K) * ‖d x‖ + ε :=
        fun x hx => hdbound x ⟨hx.1, lt_of_lt_of_le hx.2 hqle⟩
      have hg := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := d) (f' := d') (δ := 0) (K := 1 + K) (ε := ε)
        (a := 0) (b := q) hcont_q hder_q hd0 hbound_q q ⟨hq0, le_rfl⟩
      have hgbq : gronwallBound 0 (1 + K) ε q =
          ε / (1 + K) * (Real.exp ((1 + K) * q) - 1) := by
        rw [gronwallBound_of_K_ne_0 hK'pos.ne']
        field_simp [hK'pos.ne']
        ring
      rw [sub_zero, hgbq] at hg
      have hexp1q : Real.exp ((1 + K) * q) - 1 ≤
          ((1 + K) * q) * Real.exp ((1 + K) * q) :=
        exp_sub_one_le_mul_exp_self (mul_nonneg hK'pos.le hq0)
      have hexp2q : Real.exp ((1 + K) * q) ≤ Real.exp (1 + K) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [hK'pos, hqle]
      have h1q : ε / (1 + K) * (Real.exp ((1 + K) * q) - 1) ≤
          ε / (1 + K) * (((1 + K) * q) * Real.exp ((1 + K) * q)) :=
        mul_le_mul_of_nonneg_left hexp1q (div_nonneg hε0 hK'pos.le)
      have h2q : ε / (1 + K) * (((1 + K) * q) * Real.exp ((1 + K) * q)) =
          ε * q * Real.exp ((1 + K) * q) := by
        field_simp [hK'pos.ne']
      have h3q : ε * q * Real.exp ((1 + K) * q) ≤
          ε * q * Real.exp (1 + K) :=
        mul_le_mul_of_nonneg_left hexp2q (mul_nonneg hε0 hq0)
      exact hg.trans (h1q.trans (h2q.le.trans h3q))
    have hd0pos : position (d 0) = 0 := by
      rw [hd0eq]
      rfl
    have hpos_int : position (d r) = ∫ q in (0 : ℝ)..r, velocity (d q) := by
      have hcont_pos : ContinuousOn (fun q : ℝ => position (d q))
          (Set.Icc (0 : ℝ) r) := by
        have h := ((ContinuousLinearMap.fst ℝ Pos Pos).continuous).comp_continuousOn hdcont
        simpa [position, Function.comp_def] using h
      have hder_pos : ∀ q ∈ Set.Ioo (0 : ℝ) r,
          HasDerivWithinAt (fun q' : ℝ => position (d q'))
            (velocity (d q)) (Set.Ioi q) q := by
        intro q hq
        have hqIco : q ∈ Set.Ico (0 : ℝ) r := ⟨hq.1.le, hq.2⟩
        have hcomp := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt
          q (hdder q hqIco)
        have hval : position (d' q) = velocity (d q) := by
          simp [d', position]
        have hcomp' : HasDerivWithinAt (fun q' : ℝ => position (d q'))
            (velocity (d q)) (Set.Ici q) q := by
          have hfun : (fun q' : ℝ => position (d q')) =
              ((ContinuousLinearMap.fst ℝ Pos Pos) ∘ d) := by
            funext q'; rfl
          rw [hfun, ← hval]
          exact hcomp
        exact hcomp'.mono Set.Ioi_subset_Ici_self
      have hcont_vel : ContinuousOn (fun q : ℝ => velocity (d q))
          (Set.Icc (0 : ℝ) r) := by
        have h := ((ContinuousLinearMap.snd ℝ Pos Pos).continuous).comp_continuousOn hdcont
        simpa [velocity, Function.comp_def] using h
      have hcont_vel_u : ContinuousOn (fun q : ℝ => velocity (d q))
          (Set.uIcc (0 : ℝ) r) := by
        rwa [Set.uIcc_of_le hr0]
      have hint_vel : IntervalIntegrable (fun q : ℝ => velocity (d q))
          volume (0 : ℝ) r :=
        hcont_vel_u.intervalIntegrable
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
        (a := (0 : ℝ)) (b := r) hr0 hcont_pos hder_pos hint_vel
      rw [hd0pos, sub_zero] at hFTC
      exact hFTC.symm
    have hint_le : ‖∫ q in (0 : ℝ)..r, velocity (d q)‖ ≤
        ε * r * Real.exp (1 + K) * r := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := r) (C := ε * r * Real.exp (1 + K))
        (f := fun q : ℝ => velocity (d q))
        (fun q hq => by
          rw [Set.uIoc_of_le hr0] at hq
          have hq0 : 0 ≤ q := hq.1.le
          have hqr : q ≤ r := hq.2
          have hdq := hdq_bound q ⟨hq0, hqr⟩
          have hvel := norm_velocity_le_norm_phase (d q)
          have hqer : q * Real.exp (1 + K) ≤ r * Real.exp (1 + K) :=
            mul_le_mul_of_nonneg_right hqr (Real.exp_pos _).le
          calc ‖velocity (d q)‖ ≤ ‖d q‖ := hvel
            _ ≤ ε * q * Real.exp (1 + K) := hdq
            _ ≤ ε * r * Real.exp (1 + K) := by
                simpa [mul_assoc] using mul_le_mul_of_nonneg_left hqer hε0)
      rw [sub_zero, abs_of_nonneg hr0] at hle
      exact hle
    have hpos_final : ‖position (d r)‖ ≤
        K * Real.exp (1 + K) * t *
          (r ^ 2 * ‖position v‖ + r ^ 3 * ‖velocity v‖) := by
      rw [hpos_int]
      have hεval : ε * r * Real.exp (1 + K) * r =
          K * Real.exp (1 + K) * t *
            (r ^ 2 * ‖position v‖ + r ^ 3 * ‖velocity v‖) := by
        dsimp [ε, vx, vv]
        ring
      exact hint_le.trans hεval.le
    have hEq : t⁻¹ • (F (z + t • v) - F z) -
        (position v + r • velocity v, velocity v) = t⁻¹ • d r := by
      dsimp [F, d, w1, vx, vv]
      apply Prod.ext
      · ext i
        simp [position, velocity, smul_sub, smul_add, smul_smul,
          inv_mul_cancel₀ ht.ne']
        left
        field_simp [ht.ne']
      · ext i
        simp [position, velocity, smul_sub, smul_add, smul_smul,
          inv_mul_cancel₀ ht.ne']
    have hpos_t : ‖position (t⁻¹ • (F (z + t • v) - F z) -
        (position v + r • velocity v, velocity v))‖ ≤
        K * Real.exp (1 + K) *
          (r ^ 2 * ‖position v‖ + r ^ 3 * ‖velocity v‖) := by
      have hEqpos : position (t⁻¹ • (F (z + t • v) - F z) -
          (position v + r • velocity v, velocity v)) = t⁻¹ • position (d r) := by
        rw [hEq]
        simp [position]
      rw [hEqpos, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      have h1 : t⁻¹ * ‖position (d r)‖ ≤ t⁻¹ *
          (K * Real.exp (1 + K) * t *
            (r ^ 2 * ‖vx‖ + r ^ 3 * ‖vv‖)) :=
        mul_le_mul_of_nonneg_left (by simpa [vx, vv] using hpos_final)
          (inv_nonneg.mpr ht.le)
      have h2 : t⁻¹ * (K * Real.exp (1 + K) * t *
            (r ^ 2 * ‖vx‖ + r ^ 3 * ‖vv‖)) =
          K * Real.exp (1 + K) * (r ^ 2 * ‖vx‖ + r ^ 3 * ‖vv‖) := by
        field_simp [ht.ne']
      rw [← h2]
      exact h1
    have hvel_t : ‖velocity (t⁻¹ • (F (z + t • v) - F z) -
        (position v + r • velocity v, velocity v))‖ ≤
        K * Real.exp (1 + K) *
          (r * ‖position v‖ + r ^ 2 * ‖velocity v‖) := by
      have hEqvel : velocity (t⁻¹ • (F (z + t • v) - F z) -
          (position v + r • velocity v, velocity v)) = t⁻¹ • velocity (d r) := by
        rw [hEq]
        simp [velocity]
      rw [hEqvel, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      have hvel_norm : ‖velocity (d r)‖ ≤ ‖d r‖ :=
        norm_velocity_le_norm_phase (d r)
      have h1 : t⁻¹ * ‖velocity (d r)‖ ≤ t⁻¹ *
          (K * Real.exp (1 + K) * t *
            (r * ‖vx‖ + r ^ 2 * ‖vv‖)) :=
        mul_le_mul_of_nonneg_left
          (hvel_norm.trans (by simpa [vx, vv] using hgr_final))
          (inv_nonneg.mpr ht.le)
      have h2 : t⁻¹ * (K * Real.exp (1 + K) * t *
            (r * ‖vx‖ + r ^ 2 * ‖vv‖)) =
          K * Real.exp (1 + K) * (r * ‖vx‖ + r ^ 2 * ‖vv‖) := by
        field_simp [ht.ne']
      rw [← h2]
      exact h1
    exact ⟨hpos_t, hvel_t⟩
  have hlim_vec : Tendsto
      (fun t : ℝ => t⁻¹ • (F (z + t • v) - F z) -
        (position v + r • velocity v, velocity v))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((fderiv ℝ F z) v - (position v + r • velocity v, velocity v))) :=
    hslope.sub tendsto_const_nhds
  have hlim_pos : Tendsto
      (fun t : ℝ => ‖position (t⁻¹ • (F (z + t • v) - F z) -
        (position v + r • velocity v, velocity v))‖)
      (𝓝[>] (0 : ℝ))
      (𝓝 ‖position ((fderiv ℝ F z) v -
        (position v + r • velocity v, velocity v))‖) :=
    ((continuous_norm.comp continuous_fst).tendsto _).comp hlim_vec
  have hlim_vel : Tendsto
      (fun t : ℝ => ‖velocity (t⁻¹ • (F (z + t • v) - F z) -
        (position v + r • velocity v, velocity v))‖)
      (𝓝[>] (0 : ℝ))
      (𝓝 ‖velocity ((fderiv ℝ F z) v -
        (position v + r • velocity v, velocity v))‖) :=
    ((continuous_norm.comp continuous_snd).tendsto _).comp hlim_vec
  constructor
  · refine le_of_tendsto hlim_pos ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hbound_all t ht).1
  · refine le_of_tendsto hlim_vel ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hbound_all t ht).2




end RieszChaos.S5Perturb
