module

public import RieszChaos.ProofsB.S5.Local.S5IndependentDerivExplicit

/-!
# Free-reference comparison for the independent characteristic

The local order-two estimates only compare derivatives of two tested iterates.
To compare with **free transport** one needs the derivative of the independent
Vlasov characteristic itself against the linearised free transport
`v ↦ (v_x + r v_v, v_v)`.  We prove the explicit `O(h)` bound in scaled
coordinates,
`‖fderiv scaledPath_ind - freeScaledCLM‖ ≤ 2 K e^{1+K} h`
with `K = vlasovFieldLipConst`, and also the unscaled direction-wise `O(r^2)`
estimate that drives it.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.S5Perturb

open RieszChaos

lemma exp_sub_one_le_mul_exp_self {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h := exp_sub_one_le_mul_exp (x := x) (K := x) hx le_rfl
  simpa using h

set_option maxHeartbeats 600000 in
/-- Unscaled direction-wise comparison of the independent flow derivative with
the derivative of free transport. -/
lemma norm_fderiv_independentPath_sub_freeFlow_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : Phase) :
    let K : ℝ := vlasovFieldLipConst (α := α) (T := T) (f := f) hbase
    ∀ v : Phase,
      ‖(fderiv ℝ (fun w : Phase => independentPath Φ s r w) z) v -
        (position v + r • velocity v, velocity v)‖ ≤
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
  have hlim : Tendsto
      (fun t : ℝ => ‖t⁻¹ • (F (z + t • v) - F z) -
        (position v + r • velocity v, velocity v)‖)
      (𝓝[>] (0 : ℝ))
      (𝓝 ‖(fderiv ℝ F z) v -
        (position v + r • velocity v, velocity v)‖) :=
    (hslope.sub tendsto_const_nhds).norm
  have hbound_all : ∀ t : ℝ, 0 < t →
      ‖t⁻¹ • (F (z + t • v) - F z) -
        (position v + r • velocity v, velocity v)‖ ≤
      K * Real.exp (1 + K) * (r * ‖position v‖ + r ^ 2 * ‖velocity v‖) := by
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
    have hd0 : ‖d 0‖ ≤ 0 := by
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
    have hnorm_eq : ‖t⁻¹ • (F (z + t • v) - F z) -
        (position v + r • velocity v, velocity v)‖ = t⁻¹ * ‖d r‖ := by
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    have h1 : t⁻¹ * ‖d r‖ ≤ t⁻¹ * (K * Real.exp (1 + K) * t *
        (r * ‖vx‖ + r ^ 2 * ‖vv‖)) :=
      mul_le_mul_of_nonneg_left hgr_final (inv_nonneg.mpr ht.le)
    have h2 : t⁻¹ * (K * Real.exp (1 + K) * t *
        (r * ‖vx‖ + r ^ 2 * ‖vv‖)) =
        K * Real.exp (1 + K) * (r * ‖vx‖ + r ^ 2 * ‖vv‖) := by
      field_simp [ht.ne']
    calc ‖t⁻¹ • (F (z + t • v) - F z) -
          (position v + r • velocity v, velocity v)‖
        = t⁻¹ * ‖d r‖ := hnorm_eq
      _ ≤ t⁻¹ * (K * Real.exp (1 + K) * t *
          (r * ‖vx‖ + r ^ 2 * ‖vv‖)) := h1
      _ = K * Real.exp (1 + K) * (r * ‖vx‖ + r ^ 2 * ‖vv‖) := h2
      _ = K * Real.exp (1 + K) * (r * ‖position v‖ + r ^ 2 * ‖velocity v‖) := by
          rfl
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hbound_all t ht


end RieszChaos.S5Perturb
