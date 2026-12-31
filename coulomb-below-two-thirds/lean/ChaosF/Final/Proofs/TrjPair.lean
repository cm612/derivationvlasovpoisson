module

public import ChaosF.Final.Proofs.TrjDefs
public import ChaosF.Final.Proofs.TrjWeight
public import ChaosF.Section4.Proofs.PrcTwo
public import ChaosF.Final.Proofs.TbaA

/-! # Part F, `trj_small`: the pair probability (prefix `trj_`, brief item (2))

For a step `I` in time with `0 < h ≤ 1` and `0 < r ≤ h`, the product of two copies of the start law
gives the event "the reference paths of the two labels come within `2r` on `I`" probability at most
`C h r²`, with `C` depending only on `T, pad, Cf, cf`.

Proof (the analytic sub-lemmas are proved: `trj_pair_indicator` and `trj_pair_weight` in this file, and
`coarse_reference_transport` in `ChaosF/Section6/Proofs/CoarseLawTransport.lean`):
* pointwise time-union bound: if `‖Δ u‖ ≤ 2r` for some `u ∈ [a,b]`, then `‖Δ a‖ ≤ 3r` or
  `r ≤ ∫_{[a,b]} ‖Δ'‖ 1{‖Δ‖ ≤ 3r}` (`trj_pair_indicator`; last exit time from `3r`, then FTC);
* transport of the product law by the reference flow to each time `τ` (`coarse_reference_transport`,
  `measurePreserving_piFinTwo`, `pi_map_pi`), so the law at `τ` is `markLaw f τ ⊗ markLaw f τ`;
* density bound: `∫⁻ (1 + |v₀| + |v₁|) 1{|x₀ - x₁| ≤ 3r} d(μ_τ ⊗ μ_τ) ≤ C r³` (`trj_pair_weight`);
* Markov and Tonelli then give `P ≤ C r³ + (1/r) · h · C r³ ≤ 2C h r²` (since `r ≤ h`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- Pointwise time-union bound for a path difference `Δ` with derivative `dΔ` on `[a,b]`. -/
theorem trj_pair_indicator (a b r : ℝ) (Δ dΔ : ℝ → Pos) (hab : a ≤ b) (hr : 0 < r)
    (hΔ : ContinuousOn Δ (Icc a b)) (hd : ∀ τ ∈ Icc a b, HasDerivAt Δ (dΔ τ) τ)
    (hdc : ContinuousOn dΔ (Icc a b)) (u : ℝ) (hu : u ∈ Icc a b) (hΔu : ‖Δ u‖ ≤ 2 * r) :
    ‖Δ a‖ ≤ 3 * r ∨
      r ≤ ∫ τ in Icc a b, (Icc a b ∩ (fun τ => ‖Δ τ‖) ⁻¹' Iic (3 * r)).indicator (fun τ => ‖dΔ τ‖) τ := by
  by_cases ha : ‖Δ a‖ ≤ 3 * r
  · exact Or.inl ha
  right
  have ha' : 3 * r < ‖Δ a‖ := not_le.mp ha
  have hua : a ≤ u := hu.1
  have hub : u ≤ b := hu.2
  have hg : ContinuousOn (fun τ => ‖Δ τ‖) (Icc a b) := hΔ.norm
  -- the closed set where `‖Δ‖ ≥ 3r` on `[a,u]`, compact, with `a` in it
  set K : Set ℝ := Icc a u ∩ (fun τ => ‖Δ τ‖) ⁻¹' Ici (3 * r) with hKdef
  have hKcl : IsClosed K :=
    (hg.mono (Icc_subset_Icc le_rfl hub)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset hKcl inter_subset_left
  have haK : a ∈ K := ⟨⟨le_rfl, hua⟩, le_of_lt ha'⟩
  have hKne : K.Nonempty := ⟨a, haK⟩
  set s₁ : ℝ := sSup K with hs₁def
  have hs₁K : s₁ ∈ K := hKc.sSup_mem hKne
  have hs₁a : a ≤ s₁ := hs₁K.1.1
  have hs₁u : s₁ ≤ u := hs₁K.1.2
  have h3s₁ : 3 * r ≤ ‖Δ s₁‖ := hs₁K.2
  have hs₁lt : s₁ < u := by
    refine lt_of_le_of_ne hs₁u (fun h => ?_)
    rw [h] at h3s₁
    linarith
  -- strictly below `3r` after `s₁`
  have hbelow : ∀ τ ∈ Ioc s₁ u, ‖Δ τ‖ < 3 * r := by
    intro τ hτ
    by_contra hc
    have hτK : τ ∈ K := ⟨⟨by linarith [hτ.1, hs₁a], hτ.2⟩, not_lt.mp hc⟩
    have := le_csSup hKc.bddAbove hτK
    linarith [hτ.1]
  -- the integrand and the indicator set
  set E : Set ℝ := Icc a b ∩ (fun τ => ‖Δ τ‖) ⁻¹' Iic (3 * r) with hEdef
  have hEcl : IsClosed E := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hdint : IntegrableOn (fun τ => ‖dΔ τ‖) (Icc a b) :=
    (hdc.norm).integrableOn_compact isCompact_Icc
  have hint : IntegrableOn (E.indicator fun τ => ‖dΔ τ‖) (Icc a b) :=
    hdint.indicator hEcl.measurableSet
  -- fundamental theorem on `[s₁, u]`
  have hsub : Icc s₁ u ⊆ Icc a b := Icc_subset_Icc hs₁a hub
  have hFTC : Δ u - Δ s₁ = ∫ τ in s₁..u, dΔ τ := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_).symm
    · intro τ hτ
      rw [Set.uIcc_of_le hs₁u] at hτ
      exact hd τ (hsub hτ)
    · exact (hdc.mono (by rw [Set.uIcc_of_le hs₁u]; exact hsub)).intervalIntegrable
  have hnorm1 : ‖Δ s₁‖ - ‖Δ u‖ ≤ ∫ τ in s₁..u, ‖dΔ τ‖ := by
    have h1 : ‖Δ s₁‖ - ‖Δ u‖ ≤ ‖Δ s₁ - Δ u‖ := norm_sub_norm_le _ _
    have h2 : ‖Δ s₁ - Δ u‖ = ‖∫ τ in s₁..u, dΔ τ‖ := by rw [← hFTC, norm_sub_rev]
    have h3 := intervalIntegral.norm_integral_le_integral_norm hs₁u (f := dΔ) (μ := volume)
    linarith
  rw [intervalIntegral.integral_of_le hs₁u] at hnorm1
  -- on `(s₁, u]` the integrand is the indicator
  have hcongr : ∫ τ in Ioc s₁ u, ‖dΔ τ‖ = ∫ τ in Ioc s₁ u, E.indicator (fun τ => ‖dΔ τ‖) τ := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun τ hτ => ?_)
    have hτE : τ ∈ E := ⟨⟨by linarith [hτ.1, hs₁a], by linarith [hτ.2, hub]⟩, le_of_lt (hbelow τ hτ)⟩
    simp only [Set.indicator_of_mem hτE]
  have hmono : ∫ τ in Ioc s₁ u, E.indicator (fun τ => ‖dΔ τ‖) τ ≤
      ∫ τ in Icc a b, E.indicator (fun τ => ‖dΔ τ‖) τ := by
    refine setIntegral_mono_set hint ?_ ?_
    · exact Filter.Eventually.of_forall fun τ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) τ
    · exact Filter.Eventually.of_forall fun τ hτ => ⟨by linarith [hτ.1, hs₁a], by linarith [hτ.2, hub]⟩
  have hpos : ‖Δ s₁‖ - ‖Δ u‖ ≥ r := by linarith [norm_nonneg (Δ u)]
  linarith

/-- Density bound for the weighted pair mass at one time: `∫⁻ (1+|v₀|+|v₁|) 1{|x₀-x₁| ≤ 3r}` against
`markLaw f τ ⊗ markLaw f τ` is at most `C r³`, for `τ` in the padded window. -/
theorem trj_pair_weight (T pad Cf cf : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
    ∀ τ ∈ paddedWindow T pad, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∫⁻ p, ENNReal.ofReal ((1 + ‖p.1.2‖ + ‖p.2.2‖) * (if ‖p.1.1 - p.2.1‖ ≤ 3 * r then 1 else 0))
        ∂((RepulsiveChaos.markLaw f τ).prod (RepulsiveChaos.markLaw f τ)) ≤ ENNReal.ofReal (C * r ^ 3) := by
  obtain ⟨M, hM, hbd⟩ := tw_weight T pad Cf cf
  have hMle : M ≤ ENNReal.ofReal (max M.toReal 0) :=
    calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  refine ⟨max M.toReal 0 + 1, by linarith [le_max_right M.toReal 0],
    fun f hf τ hτ r hr _ => ?_⟩
  refine (hbd f hf τ hτ r hr.le).trans ?_
  have h3 : 0 ≤ r ^ 3 := by positivity
  calc ENNReal.ofReal (r ^ 3) * M ≤ ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (max M.toReal 0) :=
        by gcongr
    _ = ENNReal.ofReal (r ^ 3 * max M.toReal 0) := (ENNReal.ofReal_mul h3).symm
    _ ≤ ENNReal.ofReal ((max M.toReal 0 + 1) * r ^ 3) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [le_max_right M.toReal 0])

/-- The position difference of the reference paths of two marks. -/
noncomputable def trjPosDiff (E : Env) {N : ℕ} (I : Step N) (back : Bool) (p : Phase × Phase)
    (τ : ℝ) : Pos :=
  (I.path E back τ p.1).1 - (I.path E back τ p.2).1

/-- The velocity difference of the reference paths of two marks. -/
noncomputable def trjVelDiff (E : Env) {N : ℕ} (I : Step N) (back : Bool) (p : Phase × Phase)
    (τ : ℝ) : Pos :=
  (I.path E back τ p.1).2 - (I.path E back τ p.2).2

/-- The time integral of the visit weight `‖dΔ‖ 1{‖Δ‖ ≤ 3r}` over the step. -/
noncomputable def trjG2 (E : Env) {N : ℕ} (I : Step N) (back : Bool) (r : ℝ) (p : Phase × Phase) :
    ℝ≥0∞ :=
  ∫⁻ τ in Icc I.a I.b, ENNReal.ofReal
    ((Icc I.a I.b ∩ (fun τ => ‖trjPosDiff E I back p τ‖) ⁻¹' Iic (3 * r)).indicator
      (fun τ => ‖trjVelDiff E I back p τ‖) τ)

lemma trj_flow_contOn {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ} {I : Step N}
    (hI : I.InTime E.T) (back : Bool) {c : Phase × Phase → Phase} (hc : Continuous c) :
    ContinuousOn (fun q : (Phase × Phase) × ℝ => I.path E back q.2 (c q.1))
      (univ ×ˢ Icc I.a I.b) := by
  have hW : I.from' back ∈ paddedWindow E.T pad := prc_Icc_sub_window hE hI (prc_from'_mem hI back)
  have hmap : Continuous fun q : (Phase × Phase) × ℝ => ((q.2 : ℝ), I.from' back, c q.1) := by
    fun_prop
  refine ContinuousOn.comp (g := fun p : ℝ × ℝ × Phase => E.φ p.1 p.2.1 p.2.2)
    hE.flow.joint_continuous hmap.continuousOn ?_
  intro q hq
  exact ⟨prc_Icc_sub_window hE hI hq.2, hW, mem_univ _⟩

lemma trj_posDiff_contOn {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ} {I : Step N}
    (hI : I.InTime E.T) (back : Bool) :
    ContinuousOn (fun q : (Phase × Phase) × ℝ => trjPosDiff E I back q.1 q.2)
      (univ ×ˢ Icc I.a I.b) :=
  ((trj_flow_contOn hE hI back (c := Prod.fst) continuous_fst).fst).sub
    ((trj_flow_contOn hE hI back (c := Prod.snd) continuous_snd).fst)

lemma trj_velDiff_contOn {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ} {I : Step N}
    (hI : I.InTime E.T) (back : Bool) :
    ContinuousOn (fun q : (Phase × Phase) × ℝ => trjVelDiff E I back q.1 q.2)
      (univ ×ˢ Icc I.a I.b) :=
  ((trj_flow_contOn hE hI back (c := Prod.fst) continuous_fst).snd).sub
    ((trj_flow_contOn hE hI back (c := Prod.snd) continuous_snd).snd)

lemma trj_posDiff_slice {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ} {I : Step N}
    (hI : I.InTime E.T) (back : Bool) (p : Phase × Phase) :
    ContinuousOn (trjPosDiff E I back p) (Icc I.a I.b) :=
  (trj_posDiff_contOn hE hI back).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun τ hτ => ⟨mem_univ _, hτ⟩)

lemma trj_velDiff_slice {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ} {I : Step N}
    (hI : I.InTime E.T) (back : Bool) (p : Phase × Phase) :
    ContinuousOn (trjVelDiff E I back p) (Icc I.a I.b) :=
  (trj_velDiff_contOn hE hI back).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun τ hτ => ⟨mem_univ _, hτ⟩)

lemma trj_posDiff_fix {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ} {I : Step N}
    (hI : I.InTime E.T) (back : Bool) {τ : ℝ} (hτ : τ ∈ Icc I.a I.b) :
    Continuous fun p : Phase × Phase => trjPosDiff E I back p τ :=
  continuousOn_univ.mp ((trj_posDiff_contOn hE hI back).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun p _ => ⟨mem_univ _, hτ⟩))

lemma trj_path_hasDeriv {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ} {I : Step N}
    (hI : I.InTime E.T) (back : Bool) (p : Phase × Phase) {τ : ℝ} (hτ : τ ∈ Icc I.a I.b) :
    HasDerivAt (trjPosDiff E I back p) (trjVelDiff E I back p τ) τ := by
  have hW : I.from' back ∈ paddedWindow E.T pad := prc_Icc_sub_window hE hI (prc_from'_mem hI back)
  have hτW : τ ∈ paddedWindow E.T pad := prc_Icc_sub_window hE hI hτ
  have hd : ∀ w : Phase, HasDerivAt (fun u => I.path E back u w)
      ((I.path E back τ w).2, RepulsiveChaos.E E.f τ (I.path E back τ w).1) τ :=
    fun w => hE.flow.deriv _ hW τ hτW w
  have hfst : ∀ w : Phase, HasDerivAt (fun u => (I.path E back u w).1) (I.path E back τ w).2 τ :=
    fun w => (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt τ (hd w)
  exact (hfst p.1).sub (hfst p.2)

/-- Transport of the weight integral to time `τ` by the reference flow. -/
lemma trj_transport {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ} {I : Step N}
    (hI : I.InTime E.T) (back : Bool) {K r : ℝ}
    (hw : ∀ τ ∈ paddedWindow E.T pad, ∫⁻ q, ENNReal.ofReal ((1 + ‖q.1.2‖ + ‖q.2.2‖) *
        (if ‖q.1.1 - q.2.1‖ ≤ 3 * r then 1 else 0))
        ∂((RepulsiveChaos.markLaw E.f τ).prod (RepulsiveChaos.markLaw E.f τ))
          ≤ ENNReal.ofReal (K * r ^ 3))
    {τ : ℝ} (hτ : τ ∈ Icc I.a I.b) :
    ∫⁻ p, ENNReal.ofReal ((1 + ‖(I.path E back τ p.1).2‖ + ‖(I.path E back τ p.2).2‖) *
        (if ‖(I.path E back τ p.1).1 - (I.path E back τ p.2).1‖ ≤ 3 * r then 1 else 0))
      ∂((RepulsiveChaos.markLaw E.f (I.from' back)).prod
        (RepulsiveChaos.markLaw E.f (I.from' back)))
      ≤ ENNReal.ofReal (K * r ^ 3) := by
  have hW : I.from' back ∈ paddedWindow E.T pad := prc_Icc_sub_window hE hI (prc_from'_mem hI back)
  have hτW : τ ∈ paddedWindow E.T pad := prc_Icc_sub_window hE hI hτ
  obtain ⟨hcont, hmap⟩ := coarse_reference_transport hE.data hE.flow hW hτW
  have hmeas : Measurable (E.φ τ (I.from' back)) := hcont.measurable
  haveI := prc_prob_one hE I hI back
  have hg : Measurable fun q : Phase × Phase => ENNReal.ofReal ((1 + ‖q.1.2‖ + ‖q.2.2‖) *
      (if ‖q.1.1 - q.2.1‖ ≤ 3 * r then 1 else 0)) :=
    Measurable.ennreal_ofReal (Measurable.mul (by fun_prop)
      (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const measurable_const))
  have hΦ : Measurable (Prod.map (E.φ τ (I.from' back)) (E.φ τ (I.from' back))) :=
    hmeas.prodMap hmeas
  have e2 : Measure.map (Prod.map (E.φ τ (I.from' back)) (E.φ τ (I.from' back)))
      ((RepulsiveChaos.markLaw E.f (I.from' back)).prod
        (RepulsiveChaos.markLaw E.f (I.from' back)))
      = (RepulsiveChaos.markLaw E.f τ).prod (RepulsiveChaos.markLaw E.f τ) := by
    rw [← Measure.map_prod_map _ _ hmeas hmeas, hmap]
  calc _ = ∫⁻ q, ENNReal.ofReal ((1 + ‖q.1.2‖ + ‖q.2.2‖) *
        (if ‖q.1.1 - q.2.1‖ ≤ 3 * r then 1 else 0))
          ∂(Measure.map (Prod.map (E.φ τ (I.from' back)) (E.φ τ (I.from' back)))
            ((RepulsiveChaos.markLaw E.f (I.from' back)).prod
              (RepulsiveChaos.markLaw E.f (I.from' back)))) :=
        (lintegral_map hg hΦ).symm
    _ = ∫⁻ q, ENNReal.ofReal ((1 + ‖q.1.2‖ + ‖q.2.2‖) *
        (if ‖q.1.1 - q.2.1‖ ≤ 3 * r then 1 else 0))
          ∂((RepulsiveChaos.markLaw E.f τ).prod (RepulsiveChaos.markLaw E.f τ)) := by
        rw [e2]
    _ ≤ ENNReal.ofReal (K * r ^ 3) := hw τ hτW

lemma trj_ofReal_integral_le {s : Set ℝ} (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ τ in s, g τ) ≤ ∫⁻ τ in s, ENNReal.ofReal (g τ) := by
  by_cases hi : Integrable g (volume.restrict s)
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hg)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

lemma trj_F_le (E : Env) {N : ℕ} (I : Step N) (back : Bool) (r : ℝ) (p : Phase × Phase) {τ : ℝ}
    (hτ : τ ∈ Icc I.a I.b) :
    ENNReal.ofReal ((Icc I.a I.b ∩ (fun τ => ‖trjPosDiff E I back p τ‖) ⁻¹' Iic (3 * r)).indicator
      (fun τ => ‖trjVelDiff E I back p τ‖) τ) ≤
    ENNReal.ofReal ((1 + ‖(I.path E back τ p.1).2‖ + ‖(I.path E back τ p.2).2‖) *
      (if ‖(I.path E back τ p.1).1 - (I.path E back τ p.2).1‖ ≤ 3 * r then 1 else 0)) := by
  by_cases hS : ‖trjPosDiff E I back p τ‖ ≤ 3 * r
  · have hm : τ ∈ Icc I.a I.b ∩ (fun τ => ‖trjPosDiff E I back p τ‖) ⁻¹' Iic (3 * r) := ⟨hτ, hS⟩
    have hS' : ‖(I.path E back τ p.1).1 - (I.path E back τ p.2).1‖ ≤ 3 * r := hS
    rw [Set.indicator_of_mem hm, if_pos hS', mul_one]
    apply ENNReal.ofReal_le_ofReal
    have h1 : ‖trjVelDiff E I back p τ‖ ≤ ‖(I.path E back τ p.1).2‖ + ‖(I.path E back τ p.2).2‖ :=
      norm_sub_le _ _
    have h2 := norm_nonneg (I.path E back τ p.1).2
    have h3 := norm_nonneg (I.path E back τ p.2).2
    linarith
  · have hm : τ ∉ Icc I.a I.b ∩ (fun τ => ‖trjPosDiff E I back p τ‖) ⁻¹' Iic (3 * r) :=
      fun h => hS h.2
    rw [Set.indicator_of_notMem hm, ENNReal.ofReal_zero]
    exact bot_le


lemma trj_visit_meas {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ} {I : Step N}
    (hI : I.InTime E.T) (back : Bool) (r : ℝ) :
    MeasurableSet {p : Phase × Phase | ∃ u ∈ Icc I.a I.b, ‖trjPosDiff E I back p u‖ ≤ 2 * r} := by
  haveI : CompactSpace (Icc I.a I.b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hC : Continuous fun x : (Phase × Phase) × Icc I.a I.b => ‖trjPosDiff E I back x.1 x.2.1‖ :=
    ((trj_posDiff_contOn hE hI back).norm).comp_continuous
      (f := fun x : (Phase × Phase) × Icc I.a I.b => (x.1, (x.2 : ℝ)))
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      (fun x => ⟨mem_univ _, x.2.2⟩)
  have himg : {p : Phase × Phase | ∃ u ∈ Icc I.a I.b, ‖trjPosDiff E I back p u‖ ≤ 2 * r} =
      Prod.fst '' {x : (Phase × Phase) × Icc I.a I.b | ‖trjPosDiff E I back x.1 x.2.1‖ ≤ 2 * r} := by
    ext p
    constructor
    · rintro ⟨u, hu, h⟩
      exact ⟨(p, ⟨u, hu⟩), h, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2.1, x.2.2, hx⟩
  rw [himg]
  exact (isClosedMap_fst_of_compactSpace _ (isClosed_le hC continuous_const)).measurableSet

lemma trj_G2_bound {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ} {I : Step N}
    (hI : I.InTime E.T) (back : Bool) {K r : ℝ}
    (hw : ∀ τ ∈ paddedWindow E.T pad, ∫⁻ q, ENNReal.ofReal ((1 + ‖q.1.2‖ + ‖q.2.2‖) *
        (if ‖q.1.1 - q.2.1‖ ≤ 3 * r then 1 else 0))
        ∂((RepulsiveChaos.markLaw E.f τ).prod (RepulsiveChaos.markLaw E.f τ))
          ≤ ENNReal.ofReal (K * r ^ 3)) :
    ∫⁻ p, trjG2 E I back r p
      ∂((RepulsiveChaos.markLaw E.f (I.from' back)).prod (RepulsiveChaos.markLaw E.f (I.from' back)))
      ≤ ENNReal.ofReal (K * r ^ 3) * ENNReal.ofReal I.h := by
  haveI := prc_prob_one hE I hI back
  have hSm : MeasurableSet ((univ ×ˢ Icc I.a I.b) ∩
      (fun q : (Phase × Phase) × ℝ => ‖trjPosDiff E I back q.1 q.2‖) ⁻¹' Iic (3 * r)) :=
    ((trj_posDiff_contOn hE hI back).norm.preimage_isClosed_of_isClosed
      (isClosed_univ.prod isClosed_Icc) isClosed_Iic).measurableSet
  have hsplit : ((RepulsiveChaos.markLaw E.f (I.from' back)).prod
      (RepulsiveChaos.markLaw E.f (I.from' back))).prod (volume.restrict (Icc I.a I.b))
      = (((RepulsiveChaos.markLaw E.f (I.from' back)).prod
          (RepulsiveChaos.markLaw E.f (I.from' back))).prod volume).restrict (univ ×ˢ Icc I.a I.b) := by
    have hp : (((RepulsiveChaos.markLaw E.f (I.from' back)).prod
        (RepulsiveChaos.markLaw E.f (I.from' back))).restrict univ).prod (volume.restrict (Icc I.a I.b))
        = ((((RepulsiveChaos.markLaw E.f (I.from' back)).prod
          (RepulsiveChaos.markLaw E.f (I.from' back))).prod volume)).restrict (univ ×ˢ Icc I.a I.b) :=
      Measure.prod_restrict _ _
    rw [Measure.restrict_univ] at hp
    exact hp
  have hfeq : Function.uncurry (fun (p : Phase × Phase) (τ : ℝ) => ENNReal.ofReal
      ((Icc I.a I.b ∩ (fun τ => ‖trjPosDiff E I back p τ‖) ⁻¹' Iic (3 * r)).indicator
        (fun τ => ‖trjVelDiff E I back p τ‖) τ)) =
      ((univ ×ˢ Icc I.a I.b) ∩ (fun q : (Phase × Phase) × ℝ => ‖trjPosDiff E I back q.1 q.2‖) ⁻¹'
        Iic (3 * r)).indicator (fun q : (Phase × Phase) × ℝ => ENNReal.ofReal ‖trjVelDiff E I back q.1 q.2‖) := by
    funext q
    obtain ⟨p, τ⟩ := q
    by_cases hm : τ ∈ Icc I.a I.b ∧ ‖trjPosDiff E I back p τ‖ ≤ 3 * r
    · have hm1 : (p, τ) ∈ (univ ×ˢ Icc I.a I.b) ∩
          (fun q : (Phase × Phase) × ℝ => ‖trjPosDiff E I back q.1 q.2‖) ⁻¹' Iic (3 * r) :=
        ⟨⟨mem_univ _, hm.1⟩, hm.2⟩
      have hm2 : τ ∈ Icc I.a I.b ∩ (fun τ => ‖trjPosDiff E I back p τ‖) ⁻¹' Iic (3 * r) :=
        ⟨hm.1, hm.2⟩
      simp only [Function.uncurry_apply_pair, Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
    · have hm1 : (p, τ) ∉ (univ ×ˢ Icc I.a I.b) ∩
          (fun q : (Phase × Phase) × ℝ => ‖trjPosDiff E I back q.1 q.2‖) ⁻¹' Iic (3 * r) :=
        fun h => hm ⟨h.1.2, h.2⟩
      have hm2 : τ ∉ Icc I.a I.b ∩ (fun τ => ‖trjPosDiff E I back p τ‖) ⁻¹' Iic (3 * r) :=
        fun h => hm ⟨h.1, h.2⟩
      simp only [Function.uncurry_apply_pair, Set.indicator_of_notMem hm1,
        Set.indicator_of_notMem hm2, ENNReal.ofReal_zero]
  have hVc : ContinuousOn (fun q : (Phase × Phase) × ℝ => ‖trjVelDiff E I back q.1 q.2‖)
      (univ ×ˢ Icc I.a I.b) := (trj_velDiff_contOn hE hI back).norm
  have hAE : AEMeasurable (Function.uncurry fun (p : Phase × Phase) (τ : ℝ) => ENNReal.ofReal
      ((Icc I.a I.b ∩ (fun τ => ‖trjPosDiff E I back p τ‖) ⁻¹' Iic (3 * r)).indicator
        (fun τ => ‖trjVelDiff E I back p τ‖) τ))
      (((RepulsiveChaos.markLaw E.f (I.from' back)).prod
        (RepulsiveChaos.markLaw E.f (I.from' back))).prod (volume.restrict (Icc I.a I.b))) := by
    rw [hsplit, hfeq]
    have hreal : AEMeasurable (fun q : (Phase × Phase) × ℝ => ‖trjVelDiff E I back q.1 q.2‖)
        ((((RepulsiveChaos.markLaw E.f (I.from' back)).prod
          (RepulsiveChaos.markLaw E.f (I.from' back))).prod volume).restrict
            (univ ×ˢ Icc I.a I.b)) :=
      hVc.aemeasurable (isClosed_univ.prod isClosed_Icc).measurableSet
    exact (hreal.ennreal_ofReal).indicator hSm
  calc ∫⁻ p, trjG2 E I back r p
        ∂((RepulsiveChaos.markLaw E.f (I.from' back)).prod
          (RepulsiveChaos.markLaw E.f (I.from' back)))
      = ∫⁻ p, (∫⁻ τ in Icc I.a I.b, ENNReal.ofReal
          ((Icc I.a I.b ∩ (fun τ => ‖trjPosDiff E I back p τ‖) ⁻¹' Iic (3 * r)).indicator
            (fun τ => ‖trjVelDiff E I back p τ‖) τ))
        ∂((RepulsiveChaos.markLaw E.f (I.from' back)).prod
          (RepulsiveChaos.markLaw E.f (I.from' back))) := rfl
    _ = ∫⁻ τ in Icc I.a I.b, ∫⁻ p, ENNReal.ofReal
          ((Icc I.a I.b ∩ (fun τ => ‖trjPosDiff E I back p τ‖) ⁻¹' Iic (3 * r)).indicator
            (fun τ => ‖trjVelDiff E I back p τ‖) τ)
        ∂((RepulsiveChaos.markLaw E.f (I.from' back)).prod
          (RepulsiveChaos.markLaw E.f (I.from' back))) :=
        lintegral_lintegral_swap hAE
    _ ≤ ∫⁻ τ in Icc I.a I.b, ENNReal.ofReal (K * r ^ 3) := by
        refine setLIntegral_mono' measurableSet_Icc (fun τ hτ => ?_)
        exact (lintegral_mono (fun p => trj_F_le E I back r p hτ)).trans
          (trj_transport hE hI back hw hτ)
    _ = ENNReal.ofReal (K * r ^ 3) * volume (Icc I.a I.b) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (K * r ^ 3) * ENNReal.ofReal I.h :=
        by gcongr; rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal hI.length

/-- **Pair probability** (brief item (2)): for a good environment and a step `I` in time with
`0 < h ≤ 1` and `0 < r ≤ h`, the two-copy start law gives the event that the reference paths come
within `2r` on `[I.a, I.b]` probability at most `C h r²`. -/
theorem trj_pair (T pad Cf cf : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T →
    ∀ N : ℕ, 2 ≤ N → ∀ I : Step N, I.InTime T → 0 < I.h → I.h ≤ 1 → ∀ back : Bool, ∀ r : ℝ, 0 < r → r ≤ I.h →
      (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw E.f (I.from' back))
        {w : Fin 2 → Phase | ∃ u ∈ Icc I.a I.b, ‖(I.path E back u (w 0)).1 - (I.path E back u (w 1)).1‖ ≤ 2 * r}
        ≤ ENNReal.ofReal (C * I.h * r ^ 2) := by
  obtain ⟨K, hK, hw⟩ := trj_pair_weight T pad Cf cf
  refine ⟨2 * K, by linarith, fun E hE hT N _hN2 I hI hh hh1 back r hr hrh => ?_⟩
  subst hT
  have hw' := fun τ (hτ : τ ∈ paddedWindow E.T pad) => hw E.f hE.data.toBaseData τ hτ r hr (hrh.trans hh1)
  have hab : I.a ≤ I.b := hI.order
  have hIa : I.a ∈ Icc I.a I.b := left_mem_Icc.2 hab
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) :=
    prc_prob_one hE I hI back
  set μ := RepulsiveChaos.markLaw E.f (I.from' back) with hμ
  have hA2 := trj_visit_meas hE hI back r
  have hpre : (Measure.pi fun _ : Fin 2 => μ) {w : Fin 2 → Phase |
      ∃ u ∈ Icc I.a I.b, ‖(I.path E back u (w 0)).1 - (I.path E back u (w 1)).1‖ ≤ 2 * r}
      = (μ.prod μ) {p : Phase × Phase | ∃ u ∈ Icc I.a I.b, ‖trjPosDiff E I back p u‖ ≤ 2 * r} :=
    (measurePreserving_finTwoArrow μ).measure_preimage hA2.nullMeasurableSet
  refine hpre.trans_le ?_
  rw [← lintegral_indicator_one hA2]
  have hpt : ∀ p : Phase × Phase,
      ({p : Phase × Phase | ∃ u ∈ Icc I.a I.b, ‖trjPosDiff E I back p u‖ ≤ 2 * r}).indicator 1 p ≤
        (if ‖trjPosDiff E I back p I.a‖ ≤ 3 * r then (1 : ℝ≥0∞) else 0) +
          ENNReal.ofReal r⁻¹ * trjG2 E I back r p := by
    intro p
    by_cases hp : p ∈ ({p : Phase × Phase | ∃ u ∈ Icc I.a I.b, ‖trjPosDiff E I back p u‖ ≤ 2 * r})
    · obtain ⟨u, hu, hΔu⟩ := hp
      rw [Set.indicator_of_mem (show p ∈ ({p : Phase × Phase | ∃ u ∈ Icc I.a I.b,
        ‖trjPosDiff E I back p u‖ ≤ 2 * r}) from ⟨u, hu, hΔu⟩), Pi.one_apply]
      rcases trj_pair_indicator I.a I.b r (trjPosDiff E I back p) (trjVelDiff E I back p) hab hr
        (trj_posDiff_slice hE hI back p) (fun τ hτ => trj_path_hasDeriv hE hI back p hτ)
        (trj_velDiff_slice hE hI back p) u hu hΔu with h1 | h1
      · rw [if_pos h1]
        exact le_add_right le_rfl
      · have hJ' : ENNReal.ofReal r ≤ trjG2 E I back r p := by
          unfold trjG2
          exact (ENNReal.ofReal_le_ofReal h1).trans
            (trj_ofReal_integral_le (s := Icc I.a I.b)
              (fun τ => (Icc I.a I.b ∩ (fun τ => ‖trjPosDiff E I back p τ‖) ⁻¹' Iic (3 * r)).indicator
                (fun τ => ‖trjVelDiff E I back p τ‖) τ)
              (fun x => Set.indicator_nonneg (fun _ _ => norm_nonneg _) x))
        have hinv : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
        calc (1 : ℝ≥0∞) = ENNReal.ofReal r⁻¹ * ENNReal.ofReal r := hinv.symm
          _ ≤ ENNReal.ofReal r⁻¹ * trjG2 E I back r p := by gcongr
          _ ≤ _ := le_add_left le_rfl
    · rw [Set.indicator_of_notMem hp]
      exact bot_le
  have hG1 : Measurable fun p : Phase × Phase =>
      (if ‖trjPosDiff E I back p I.a‖ ≤ 3 * r then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (measurableSet_le (trj_posDiff_fix hE hI back hIa).norm.measurable measurable_const)
      measurable_const measurable_const
  have hG1b : ∫⁻ p, (if ‖trjPosDiff E I back p I.a‖ ≤ 3 * r then (1 : ℝ≥0∞) else 0) ∂(μ.prod μ)
      ≤ ENNReal.ofReal (K * r ^ 3) := by
    refine (lintegral_mono (fun p => ?_)).trans (trj_transport hE hI back hw' hIa)
    by_cases h : ‖trjPosDiff E I back p I.a‖ ≤ 3 * r
    · have hS' : ‖(I.path E back I.a p.1).1 - (I.path E back I.a p.2).1‖ ≤ 3 * r := h
      rw [if_pos h, if_pos hS', mul_one]
      apply ENNReal.one_le_ofReal.mpr
      linarith [norm_nonneg (I.path E back I.a p.1).2, norm_nonneg (I.path E back I.a p.2).2]
    · rw [if_neg h]
      exact bot_le
  have hG2b := trj_G2_bound hE hI back hw'
  have hK3 : 0 ≤ K * r ^ 3 := mul_nonneg hK.le (pow_nonneg hr.le 3)
  have hinv0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have hr0 : r ≠ 0 := hr.ne'
  have hB : 0 ≤ r⁻¹ * (K * r ^ 3 * I.h) := mul_nonneg hinv0 (mul_nonneg hK3 hh.le)
  calc ∫⁻ p, ({p : Phase × Phase | ∃ u ∈ Icc I.a I.b, ‖trjPosDiff E I back p u‖ ≤ 2 * r}).indicator 1 p
        ∂(μ.prod μ)
      ≤ ∫⁻ p, ((if ‖trjPosDiff E I back p I.a‖ ≤ 3 * r then (1 : ℝ≥0∞) else 0) +
          ENNReal.ofReal r⁻¹ * trjG2 E I back r p) ∂(μ.prod μ) := lintegral_mono hpt
    _ = ∫⁻ p, (if ‖trjPosDiff E I back p I.a‖ ≤ 3 * r then (1 : ℝ≥0∞) else 0) ∂(μ.prod μ) +
          ENNReal.ofReal r⁻¹ * ∫⁻ p, trjG2 E I back r p ∂(μ.prod μ) := by
        rw [lintegral_add_left hG1, lintegral_const_mul' (ENNReal.ofReal r⁻¹)
          (fun p => trjG2 E I back r p) ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (K * r ^ 3) + ENNReal.ofReal r⁻¹ * (ENNReal.ofReal (K * r ^ 3) * ENNReal.ofReal I.h) :=
        add_le_add hG1b (by gcongr)
    _ = ENNReal.ofReal (K * r ^ 3 + r⁻¹ * (K * r ^ 3 * I.h)) := by
        rw [ENNReal.ofReal_add hK3 hB, ENNReal.ofReal_mul hinv0, ENNReal.ofReal_mul hK3]
    _ ≤ ENNReal.ofReal (2 * K * I.h * r ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : r⁻¹ * (K * r ^ 3 * I.h) = K * r ^ 2 * I.h := by
          field_simp
        rw [e]
        have h2 : K * r ^ 2 * r ≤ K * r ^ 2 * I.h :=
          mul_le_mul_of_nonneg_left hrh (mul_nonneg hK.le (sq_nonneg r))
        nlinarith [h2]

end ChaosF.Proofs
