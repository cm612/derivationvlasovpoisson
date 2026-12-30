module
public import RieszChaos.ProofsB.S5.Regularity.S5LocalPropagate
public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity
public import Mathlib.Analysis.ODE.Gronwall
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
namespace RieszChaos
lemma exp_sub_one_le_mul_exp {x K : ℝ} (hx0 : 0 ≤ x) (hxK : x ≤ K) :
    Real.exp x - 1 ≤ x * Real.exp K := by
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp
  · have hKpos : 0 < K := lt_of_lt_of_le hxpos hxK
    have hcont : ContinuousOn (fun y : ℝ => Real.exp y) (Set.Icc 0 x) :=
      Real.continuous_exp.continuousOn
    have hderiv : ∀ y ∈ Set.Ioo 0 x,
        HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp y) y :=
      fun y _ => Real.hasDerivAt_exp y
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (f := fun y : ℝ => Real.exp y)
      (f' := fun y : ℝ => Real.exp y) hxpos hcont hderiv
    have hc_le : Real.exp c ≤ Real.exp K :=
      Real.exp_le_exp.mpr (le_of_lt (lt_of_lt_of_le hc.2 hxK))
    have hdiff : Real.exp x - 1 = x * Real.exp c := by
      have h := hceq
      rw [sub_zero, Real.exp_zero] at h
      have hxne : x ≠ 0 := hxpos.ne'
      field_simp [hxne] at h
      linarith
    rw [hdiff]
    exact mul_le_mul_of_nonneg_left hc_le hxpos.le
lemma exists_vlasovField_lipschitz_base
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ K * ‖z - z'‖ := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  refine ⟨max 1 (2 * L), le_max_left _ _, ?_⟩
  intro t ht z z'
  exact Proofs.rk_vlasovField_lipschitz hL0 (fun a b => hL t ht a b) z z'

lemma hasDerivWithinAt_independentPath_right
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (_hT : 0 ≤ T)
    {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) (z : Phase) :
    ∀ q ∈ Set.Ico (0 : ℝ) r,
      HasDerivWithinAt (fun q' : ℝ => independentPath Φ s q' z)
        (vlasovField α f (s + q) (independentPath Φ s q z)) (Set.Ici q) q := by
  intro q hq
  have hsq0 : 0 ≤ s + q := by linarith [hs.1, hq.1]
  have hq1 : q < 1 := lt_of_lt_of_le hq.2 hr1
  have hsq1 : s + q < T + 1 := by linarith [hs.2, hq1]
  have hsq_profile : s + q ∈ profileTimeInterval T := ⟨hsq0, hsq1.le⟩
  have hs_profile : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hder0 : HasDerivWithinAt (fun t : ℝ => Φ t s z)
      (vlasovField α f (s + q) (Φ (s + q) s z)) (profileTimeInterval T) (s + q) :=
    hΦ.deriv (s + q) hsq_profile s hs_profile z
  have hnhds : profileTimeInterval T ∈ 𝓝[Set.Ici (s + q)] (s + q) := by
    have hIco : s + q ∈ Set.Ico (0 : ℝ) (T + 1) := ⟨hsq0, hsq1⟩
    exact Icc_mem_nhdsGE_of_mem hIco
  have hder : HasDerivWithinAt (fun t : ℝ => Φ t s z)
      (vlasovField α f (s + q) (Φ (s + q) s z)) (Set.Ici (s + q)) (s + q) :=
    hder0.mono_of_mem_nhdsWithin hnhds
  have hsft : HasDerivWithinAt (fun q' : ℝ => s + q') 1 (Set.Ici q) q := by
    have h : HasDerivAt (fun q' : ℝ => s + q') 1 q := by
      simpa [add_comm] using (hasDerivAt_id q).const_add s
    exact h.hasDerivWithinAt
  have hmaps : Set.MapsTo (fun q' : ℝ => s + q') (Set.Ici q) (Set.Ici (s + q)) := by
    intro q' hq'
    simpa [add_comm] using add_le_add_left hq' s
  have hcomp := HasDerivWithinAt.scomp q hder hsft hmaps
  have hfun : ((fun t : ℝ => Φ t s z) ∘ fun q' : ℝ => s + q') =
      fun q' : ℝ => independentPath Φ s q' z := rfl
  have hval : (1 : ℝ) • vlasovField α f (s + q) (Φ (s + q) s z) =
      vlasovField α f (s + q) (independentPath Φ s q z) := by
    simp [independentPath]
  rw [hfun, hval] at hcomp
  exact hcomp

set_option maxHeartbeats 400000 in
lemma norm_fderiv_independentPath_sub_id_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {h : ℝ} (_hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => independentPath Φ s r w) z -
        ContinuousLinearMap.id ℝ Phase‖ ≤ C * r := by
  obtain ⟨K, hK1, hKLip⟩ := exists_vlasovField_lipschitz_base (α := α) (T := T) hbase
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  refine ⟨K * Real.exp K, mul_nonneg hKpos.le (Real.exp_pos K).le, ?_⟩
  intro r hr z
  have hr0 : 0 ≤ r := hr.1
  have hr1 : r ≤ 1 := le_trans hr.2 hh1
  have hs_profile : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hsr_profile : s + r ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hr0], by linarith [hs.2, hr1]⟩
  let F : Phase → Phase := fun w => independentPath Φ s r w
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
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hKpos.le (Real.exp_pos K).le) hr0) ?_
  intro v
  have hvec : ‖(fderiv ℝ F z) v - v‖ ≤ K * Real.exp K * r * ‖v‖ := by
    by_cases hv : v = 0
    · subst hv
      simp
    have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have h2 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
        simpa using h1.const_add z
      exact h2
    have hFline : HasDerivAt (fun t : ℝ => F (z + t • v))
        ((fderiv ℝ F z) v) 0 := by
      have hFderiv' : HasFDerivAt (fun w : Phase => independentPath Φ s r w)
          (fderiv ℝ F z) (z + (0 : ℝ) • v) := by
        simpa [F] using hFderiv
      have h := hFderiv'.comp_hasDerivAt 0 hline
      exact h
    have hslope : Tendsto (fun t : ℝ => t⁻¹ • (F (z + t • v) - F z))
        (𝓝[>] (0 : ℝ)) (𝓝 ((fderiv ℝ F z) v)) := by
      have h := hFline.tendsto_slope_zero_right
      simpa [add_zero] using h
    have hlim : Tendsto (fun t : ℝ => ‖t⁻¹ • (F (z + t • v) - F z) - v‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖(fderiv ℝ F z) v - v‖) :=
      (hslope.sub tendsto_const_nhds).norm
    have hbound_all : ∀ t : ℝ, 0 < t →
        ‖t⁻¹ • (F (z + t • v) - F z) - v‖ ≤ K * Real.exp K * r * ‖v‖ := by
      intro t ht
      let w1 : Phase := z + t • v
      let d : ℝ → Phase := fun q =>
        independentPath Φ s q w1 - independentPath Φ s q z - t • v
      let d' : ℝ → Phase := fun q =>
        vlasovField α f (s + q) (independentPath Φ s q w1) -
          vlasovField α f (s + q) (independentPath Φ s q z)
      have hdcont : ContinuousOn d (Set.Icc (0 : ℝ) r) := by
        have h1 := (hcont_on w1).sub (hcont_on z)
        exact h1.sub continuousOn_const
      have hdder : ∀ q ∈ Set.Ico (0 : ℝ) r, HasDerivWithinAt d (d' q) (Set.Ici q) q := by
        intro q hq
        have h1 := hder_on w1 q hq
        have h0 := hder_on z q hq
        have hsub := h1.sub h0
        have hc : HasDerivWithinAt (fun _ : ℝ => t • v) (0 : Phase) (Set.Ici q) q :=
          hasDerivWithinAt_const q (Set.Ici q) (t • v)
        have h2 := hsub.sub hc
        have hfun : (((fun q' : ℝ => independentPath Φ s q' w1) -
            (fun q' : ℝ => independentPath Φ s q' z)) - (fun _ : ℝ => t • v)) = d := by
          funext q'
          simp [d]
        have hder_eq : vlasovField α f (s + q) (independentPath Φ s q w1) -
            vlasovField α f (s + q) (independentPath Φ s q z) - 0 = d' q := by
          simp [d']
        rw [hfun, hder_eq] at h2
        exact h2
      have hd0 : ‖d 0‖ ≤ 0 := by
        have h0 : independentPath Φ s 0 w1 = w1 := by
          unfold independentPath
          simpa using hΦ.identity s hs_profile w1
        have h1 : independentPath Φ s 0 z = z := by
          unfold independentPath
          simpa using hΦ.identity s hs_profile z
        rw [show d 0 = 0 from by simp [d, h0, h1, w1]]
        simp
      have hdbound : ∀ q ∈ Set.Ico (0 : ℝ) r,
          ‖d' q‖ ≤ K * ‖d q‖ + K * t * ‖v‖ := by
        intro q hq
        have hq1 : q < 1 := lt_of_lt_of_le hq.2 hr1
        have hs_q : s + q ∈ profileTimeInterval T :=
          ⟨by linarith [hs.1, hq.1], by linarith [hs.2, hq1]⟩
        have hlip := hKLip (s + q) hs_q
          (independentPath Φ s q w1) (independentPath Φ s q z)
        have hrel : independentPath Φ s q w1 - independentPath Φ s q z = d q + t • v := by
          simp [d]
        have hnorm_d' : ‖d' q‖ = ‖vlasovField α f (s + q) (independentPath Φ s q w1) -
            vlasovField α f (s + q) (independentPath Φ s q z)‖ := rfl
        rw [hnorm_d']
        calc ‖vlasovField α f (s + q) (independentPath Φ s q w1) -
              vlasovField α f (s + q) (independentPath Φ s q z)‖
            ≤ K * ‖independentPath Φ s q w1 - independentPath Φ s q z‖ := hlip
          _ = K * ‖d q + t • v‖ := by rw [hrel]
          _ ≤ K * (‖d q‖ + ‖t • v‖) := by
              exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hKpos.le
          _ = K * ‖d q‖ + K * t * ‖v‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
              ring
      have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := d) (f' := d') (δ := 0) (K := K) (ε := K * t * ‖v‖)
        (a := 0) (b := r) hdcont hdder hd0 hdbound r ⟨hr0, le_rfl⟩
      have hgb : gronwallBound 0 K (K * t * ‖v‖) r =
          t * ‖v‖ * (Real.exp (K * r) - 1) := by
        rw [gronwallBound_of_K_ne_0 hKpos.ne']
        field_simp [hKpos.ne']
        ring
      rw [sub_zero, hgb] at hgron
      have hexp : Real.exp (K * r) - 1 ≤ K * r * Real.exp K := by
        have hx0 : 0 ≤ K * r := mul_nonneg hKpos.le hr0
        have hxK : K * r ≤ K := by
          calc K * r ≤ K * 1 := mul_le_mul_of_nonneg_left hr1 hKpos.le
            _ = K := mul_one K
        exact exp_sub_one_le_mul_exp hx0 hxK
      have hnorm_eq : ‖t⁻¹ • (F (z + t • v) - F z) - v‖ = t⁻¹ * ‖d r‖ := by
        have hEq : t⁻¹ • (F (z + t • v) - F z) - v = t⁻¹ • d r := by
          dsimp [F, d, w1]
          have htv : (t⁻¹ : ℝ) • ((t : ℝ) • v) = v := by
            rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
          simp [smul_sub, htv]
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      have h1 : t⁻¹ * ‖d r‖ ≤ t⁻¹ * (t * ‖v‖ * (Real.exp (K * r) - 1)) :=
        mul_le_mul_of_nonneg_left hgron (inv_nonneg.mpr ht.le)
      have h2 : t⁻¹ * (t * ‖v‖ * (Real.exp (K * r) - 1)) =
          ‖v‖ * (Real.exp (K * r) - 1) := by
        field_simp [ht.ne']
      have h3 : ‖v‖ * (Real.exp (K * r) - 1) ≤ ‖v‖ * (K * r * Real.exp K) :=
        mul_le_mul_of_nonneg_left hexp (norm_nonneg v)
      calc ‖t⁻¹ • (F (z + t • v) - F z) - v‖
          = t⁻¹ * ‖d r‖ := hnorm_eq
        _ ≤ t⁻¹ * (t * ‖v‖ * (Real.exp (K * r) - 1)) := h1
        _ = ‖v‖ * (Real.exp (K * r) - 1) := h2
        _ ≤ ‖v‖ * (K * r * Real.exp K) := h3
        _ = K * Real.exp K * r * ‖v‖ := by ring
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hbound_all t ht
  simpa [sub_apply] using hvec

lemma scalePhaseCLM_comp_unscalePhaseCLM {b h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0) :
    (scalePhaseCLM b h).comp (unscalePhaseCLM b h) = ContinuousLinearMap.id ℝ Phase := by
  apply ContinuousLinearMap.ext
  intro z
  change scalePhase b h (unscalePhase b h z) = z
  exact scalePhase_unscalePhase hb hh z

lemma norm_scalePhaseCLM_le {b h : ℝ} (hb : 0 < b) (hhpos : 0 < h) (hh1 : h ≤ 1) :
    ‖scalePhaseCLM b h‖ ≤ 1 / b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro z
  rw [scalePhaseCLM_apply]
  rcases z with ⟨x, v⟩
  rw [Prod.norm_def]
  have hbne : b ≠ 0 := hb.ne'
  have hpos1 : 0 < 1 / b := by positivity
  have hmax : 0 ≤ max ‖x‖ ‖v‖ := le_trans (norm_nonneg x) (le_max_left _ _)
  apply max_le
  · calc ‖(b⁻¹ : ℝ) • x‖ = b⁻¹ * ‖x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
      _ ≤ (1 / b) * ‖x‖ := by
          rw [one_div]
      _ ≤ (1 / b) * max ‖x‖ ‖v‖ :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hpos1.le
  · calc ‖((h / b : ℝ)) • v‖ = (h / b) * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hhpos hb)]
      _ ≤ (1 / b) * ‖v‖ := by
          have hhdiv : h / b ≤ 1 / b := by
            rw [div_le_div_iff₀ hb hb]
            nlinarith [hh1, hb]
          exact mul_le_mul_of_nonneg_right hhdiv (norm_nonneg v)
      _ ≤ (1 / b) * max ‖x‖ ‖v‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hpos1.le

lemma norm_unscalePhaseCLM_le {b h : ℝ} (hb : 0 < b) (hhpos : 0 < h)
    (hh1 : h ≤ 1) :
    ‖unscalePhaseCLM b h‖ ≤ b / h := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro z
  rw [unscalePhaseCLM_apply]
  rcases z with ⟨x, v⟩
  rw [Prod.norm_def]
  have hcpos : 0 < b / h := div_pos hb hhpos
  have hble : b ≤ b / h := by
    rw [le_div_iff₀ hhpos]
    nlinarith [hb, hh1]
  apply max_le
  · calc ‖(b : ℝ) • x‖ = b * ‖x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
      _ ≤ (b / h) * ‖x‖ := mul_le_mul_of_nonneg_right hble (norm_nonneg x)
      _ ≤ (b / h) * max ‖x‖ ‖v‖ :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hcpos.le
  · calc ‖((b / h : ℝ)) • v‖ = (b / h) * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
      _ ≤ (b / h) * max ‖x‖ ‖v‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hcpos.le

set_option maxHeartbeats 400000 in
lemma norm_fderiv_scaledPath_independent_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {h b : ℝ} (hb : 0 < b) (hhpos : 0 < h) (hh1 : h ≤ 1) (_hbh : b ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      ‖fderiv ℝ (scaledPath b h (fun q w => independentPath Φ s q w) r) z‖ ≤ C := by
  obtain ⟨C0, hC0, hC0bound⟩ := norm_fderiv_independentPath_sub_id_le
    (α := α) (T := T) (f := f) (Φ := Φ) hbase hΦ hs hT hhpos.le hh1
  let S : Phase →L[ℝ] Phase := scalePhaseCLM b h
  let U : Phase →L[ℝ] Phase := unscalePhaseCLM b h
  have hSU : S.comp U = ContinuousLinearMap.id ℝ Phase :=
    scalePhaseCLM_comp_unscalePhaseCLM hb.ne' hhpos.ne'
  have hSnorm : ‖S‖ ≤ 1 / b := norm_scalePhaseCLM_le hb hhpos hh1
  have hUnorm : ‖U‖ ≤ b / h := norm_unscalePhaseCLM_le hb hhpos hh1
  refine ⟨C0 + 1, by linarith, ?_⟩
  intro r hr z
  have hsr_profile : s + r ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hr.1], by linarith [hs.2, le_trans hr.2 hh1]⟩
  have hs_profile : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let F : Phase → Phase := fun w => independentPath Φ s r w
  have hFcd : ContDiff ℝ 1 F := by
    have h := characteristic_shifted_contDiff hΦ hsr_profile hs_profile
    simpa [F, independentPath] using h
  have hFdiff : DifferentiableAt ℝ F (U z) := hFcd.differentiable (by simp) (U z)
  have hS : HasFDerivAt (fun x : Phase => S x) S (F (U z)) := S.hasFDerivAt
  have hU : HasFDerivAt (fun x : Phase => U x) U z := U.hasFDerivAt
  have hF : HasFDerivAt F (fderiv ℝ F (U z)) (U z) := hFdiff.hasFDerivAt
  have hcomp := hS.comp z (hF.comp z hU)
  have hfun : (fun x : Phase => S x) ∘ (F ∘ fun x : Phase => U x) =
      scaledPath b h (fun q w => independentPath Φ s q w) r := by
    funext x
    simp [S, U, F, scaledPath_eq_clm, Function.comp_def]
  have hfd : fderiv ℝ (scaledPath b h (fun q w => independentPath Φ s q w) r) z =
      S.comp ((fderiv ℝ F (U z)).comp U) := by
    have := hcomp.fderiv
    rw [hfun] at this
    exact this
  rw [hfd]
  let D : Phase →L[ℝ] Phase := fderiv ℝ F (U z)
  have hDsub : ‖D - ContinuousLinearMap.id ℝ Phase‖ ≤ C0 * r := hC0bound r hr (U z)
  have hsplit : S.comp (D.comp U) =
      S.comp ((D - ContinuousLinearMap.id ℝ Phase).comp U) +
        ContinuousLinearMap.id ℝ Phase := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : S (U x) = x := by
      have h := congrArg (fun L : Phase →L[ℝ] Phase => L x) hSU
      simpa using h
    change S (D (U x)) =
      S ((D - ContinuousLinearMap.id ℝ Phase) (U x)) + x
    rw [show (D - ContinuousLinearMap.id ℝ Phase) (U x) = D (U x) - U x from rfl]
    simp [hx]
  calc ‖S.comp (D.comp U)‖
      = ‖S.comp ((D - ContinuousLinearMap.id ℝ Phase).comp U) +
          ContinuousLinearMap.id ℝ Phase‖ := by rw [hsplit]
    _ ≤ ‖S.comp ((D - ContinuousLinearMap.id ℝ Phase).comp U)‖ +
          ‖ContinuousLinearMap.id ℝ Phase‖ := norm_add_le _ _
    _ ≤ ‖S‖ * ‖(D - ContinuousLinearMap.id ℝ Phase).comp U‖ + 1 := by
          have h1 := ContinuousLinearMap.opNorm_comp_le S
            ((D - ContinuousLinearMap.id ℝ Phase).comp U)
          have h2 : ‖ContinuousLinearMap.id ℝ Phase‖ ≤ 1 :=
            ContinuousLinearMap.norm_id_le
          exact add_le_add h1 h2
    _ ≤ ‖S‖ * (‖D - ContinuousLinearMap.id ℝ Phase‖ * ‖U‖) + 1 := by
          have hS0 : 0 ≤ ‖S‖ := norm_nonneg _
          have hcomp := ContinuousLinearMap.opNorm_comp_le
            (D - ContinuousLinearMap.id ℝ Phase) U
          have hmul := mul_le_mul_of_nonneg_left hcomp hS0
          linarith
    _ ≤ (1 / b) * ((C0 * r) * (b / h)) + 1 := by
          have hprod : ‖D - ContinuousLinearMap.id ℝ Phase‖ * ‖U‖ ≤
              (C0 * r) * (b / h) :=
            mul_le_mul hDsub hUnorm (norm_nonneg U) (mul_nonneg hC0 hr.1)
          have h1 : ‖S‖ * (‖D - ContinuousLinearMap.id ℝ Phase‖ * ‖U‖) ≤
              (1 / b) * ((C0 * r) * (b / h)) :=
            mul_le_mul hSnorm hprod (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (by positivity)
          linarith
    _ = (C0 * (r / h)) + 1 := by
          have hbne : b ≠ 0 := hb.ne'
          have hhne : h ≠ 0 := hhpos.ne'
          field_simp [hbne, hhne]
    _ ≤ C0 + 1 := by
          have hratio : r / h ≤ 1 := (div_le_one hhpos).mpr hr.2
          have hC : C0 * (r / h) ≤ C0 * 1 :=
            mul_le_mul_of_nonneg_left hratio hC0
          linarith

noncomputable def independentScaledDerivBound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {h b : ℝ} (hb : 0 < b) (hhpos : 0 < h) (hh1 : h ≤ 1) (hbh : b ≤ h) : ℝ :=
  Classical.choose (norm_fderiv_scaledPath_independent_le (α := α) (T := T)
    (f := f) (Φ := Φ) hbase hΦ hs hT hb hhpos hh1 hbh)

lemma independentScaledDerivBound_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {h b : ℝ} (hb : 0 < b) (hhpos : 0 < h) (hh1 : h ≤ 1) (hbh : b ≤ h) :
    0 ≤ independentScaledDerivBound hbase hΦ hs hT hb hhpos hh1 hbh :=
  (Classical.choose_spec (norm_fderiv_scaledPath_independent_le (α := α) (T := T)
    (f := f) (Φ := Φ) hbase hΦ hs hT hb hhpos hh1 hbh)).1

lemma independentScaledDerivBound_spec
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {h b : ℝ} (hb : 0 < b) (hhpos : 0 < h) (hh1 : h ≤ 1) (hbh : b ≤ h) :
    ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      ‖fderiv ℝ (scaledPath b h (fun q w => independentPath Φ s q w) r) z‖ ≤
        independentScaledDerivBound hbase hΦ hs hT hb hhpos hh1 hbh :=
  (Classical.choose_spec (norm_fderiv_scaledPath_independent_le (α := α) (T := T)
    (f := f) (Φ := Φ) hbase hΦ hs hT hb hhpos hh1 hbh)).2

noncomputable def independentScaledPathDerivInputUniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (_hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {b h lval : ℝ}
    (hb : 0 < b) (_hl : 0 < lval) (hhpos : 0 < h) (hh1 : h ≤ 1) (hbh : b ≤ h) :
    ScaledPathDerivInput b h lval (fun r z => independentPath Φ s r z) 1 := by
  let C : ℝ := Classical.choose (norm_fderiv_scaledPath_independent_le
    (α := α) (T := T) (f := f) (Φ := Φ) hf.toBaseProfile hΦ hs hf.hT.le
    (h := h) (b := b) hb hhpos hh1 hbh)
  have hCspec := Classical.choose_spec (norm_fderiv_scaledPath_independent_le
    (α := α) (T := T) (f := f) (Φ := Φ) hf.toBaseProfile hΦ hs hf.hT.le
    (h := h) (b := b) hb hhpos hh1 hbh)
  have hC0 : 0 ≤ C := hCspec.1
  have hCbound := hCspec.2
  have hbase := scaledPathDerivInput_independent_one (α := α) (T := T) (f := f)
    (Φ := Φ) hf hΦ hs (b := b) (h := h) (lval := lval) hh1
  let D : ℕ → ℝ := fun m => if m = 1 then C + 1 else 0
  refine ⟨D, ?_, ?_, ?_⟩
  · intro m
    dsimp [D]
    split_ifs
    · linarith
    · exact le_rfl
  · intro r hr
    exact hbase.contDiff r hr
  · intro r hr m hm1 hmj z
    have hm : m = 1 := by omega
    subst hm
    have hD1 : D 1 = C + 1 := by simp [D]
    rw [hD1]
    simp only [Nat.sub_self, pow_zero, mul_one, norm_iteratedFDeriv_one]
    exact (hCbound r hr z).trans (by linarith)

end RieszChaos
