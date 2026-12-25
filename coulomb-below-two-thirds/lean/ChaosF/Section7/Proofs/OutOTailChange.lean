module

public import ChaosF.Section7.Proofs.OutOTailMeas
public import ChaosF.Section2.Proofs.ImpNorms

/-! # Averaged replacement bound for the difference of two exterior cutoffs -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set Finset S7

noncomputable def out_o_diff {N : ℕ} (E : Env) (I : Step N) (b : Bool) (χ : ℝ → ℝ)
    (r d : ℝ) (w : ℝ → ℝ) (J : Finset (Fin N)) (Z : Config N) (x : Phase) : Pos :=
  out_o_tail_Z E I b χ r w J Z x - out_o_tail_Z E I b χ d w J Z x

private lemma out_o_diff_mass {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε r d : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hrd : r ≤ d) (x : Pos) :
    (∫ w : Phase, ‖outForce χ ζ ε r (x-w.1) - outForce χ ζ ε d (x-w.1)‖
      ∂RepulsiveChaos.markLaw f t) ≤
        RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) * d := by
  have hd := hr.trans_le hrd
  let g (v : Pos) := ‖outForce χ ζ ε r v - outForce χ ζ ε d v‖
  have hg : Measurable g := ((xt_out_meas hχ hζ hε r).sub (xt_out_meas hχ hζ hε d)).norm
  have hb (v : Pos) : ‖g v‖ ≤ 16/r^2+16/d^2 := by
    simp only [g, norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (xt_out_le hχ hζ hε hr v).2 (xt_out_le hχ hζ hε hd v).2)
  let ρ := CoulombCutoff.spatialDensity f t
  let B := RepulsiveChaos.rhoBound Cf cf
  have hB : 0 ≤ B := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hρ y : 0 ≤ ρ y ∧ ρ y ≤ B :=
    ⟨RepulsiveChaos.spatial_nonneg hf.toRepulsive ht y, RepulsiveChaos.spatial_le hf.toRepulsive ht y⟩
  let H (v : Pos) := if ‖v‖ ≤ d/2 then (‖v‖ ^ 2)⁻¹ else 0
  have hpoint (v : Pos) : g v ≤ H v := by
    unfold g H
    rw [xt_out_factor, xt_out_factor, ← sub_smul, norm_smul, Real.norm_eq_abs]
    by_cases hv : ‖v‖ ≤ d/2
    · rw [ite_eq_left hv]
      have h₁ := hχ.range (‖v‖/(r/4))
      have h₂ := hχ.range (‖v‖/(d/4))
      have hh : |1 - χ (‖v‖/(r/4)) - (1 - χ (‖v‖/(d/4)))| ≤ 1 :=
        abs_le.mpr ⟨by linarith [h₁.2,h₂.1],by linarith [h₁.1,h₂.2]⟩
      exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (xt_coreForce_norm hζ hε v)
    · have hvd : 2 ≤ ‖v‖/(d/4) := (le_div_iff₀ (by positivity)).2 (by linarith [lt_of_not_ge hv])
      have hvr : 2 ≤ ‖v‖/(r/4) := (le_div_iff₀ (by positivity)).2 (by linarith [lt_of_not_ge hv])
      rw [ite_eq_right hv, hχ.outer _ hvd, hχ.outer _ hvr]
      simp
  have hi : Integrable (fun y : Pos => B * H (x-y)) :=
    ((RepulsiveChaos.integrable_inv_sq_ball (d/2)).comp_sub_left x).const_mul B
  change (∫ w : Phase, g (x-w.1) ∂RepulsiveChaos.markLaw f t) ≤ _
  rw [xt_marg hf ht x hg hb]
  calc
    _ ≤ ∫ y : Pos, B * H (x-y) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
        mul_nonneg (hρ y).1 (norm_nonneg _)) hi (Filter.Eventually.of_forall fun y => ?_)
      exact mul_le_mul (hρ y).2 (hpoint _) (norm_nonneg _) hB
    _ = B * (3 * RepulsiveChaos.ballVol * (d/2)) := by
      rw [integral_const_mul, integral_sub_left_eq_self (μ := volume) H x]
      exact congrArg (B * ·) (RepulsiveChaos.integral_inv_sq_ball (show 0 ≤ d/2 by positivity))
    _ ≤ _ := by
      have hVol : 0 ≤ RepulsiveChaos.ballVol := ENNReal.toReal_nonneg
      have hprod : 0 ≤ B * (3 * RepulsiveChaos.ballVol) * d := by positivity
      linarith only [hprod]

private lemma out_o_diff_mean (μ : Measure Phase) [IsProbabilityMeasure μ]
    (g : ℝ → Phase → Pos) (hg : Measurable (Function.uncurry g)) {a b M H : ℝ}
    (hab : a ≤ b) (_hM : 0 ≤ M) (hb : ∀ t x, ‖g t x‖ ≤ M)
    (hrow : ∀ t ∈ Ioc a b, (∫ x, ‖g t x‖ ∂μ) ≤ H) :
    Integrable (fun x => ‖arr_weighted_ui g a b x‖) μ ∧
      (∫ x, ‖arr_weighted_ui g a b x‖ ∂μ) ≤ H*(b-a) := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  have : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  let G (p : ℝ × Phase) := ‖g p.1 p.2‖
  have hGi : Integrable G (ν.prod μ) :=
    Integrable.mono' (integrable_const M) hg.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hb p.1 p.2)
  have hUi : Integrable (fun x => ‖arr_weighted_ui g a b x‖) μ :=
    Integrable.mono' (integrable_const ((b-a)*M))
      (arr_weighted_ui_meas g hg hab).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact arr_weighted_ui_bound g hab (fun t _ => hb t) x)
  refine ⟨hUi, ?_⟩
  have hpoint (x : Phase) : ‖arr_weighted_ui g a b x‖ ≤ ∫ t, G (t,x) ∂ν :=
    (intervalIntegral.norm_integral_le_integral_norm (f := fun t => g t x) hab).trans_eq
      (intervalIntegral.integral_of_le hab)
  refine (integral_mono hUi hGi.swap.integral_prod_left hpoint).trans ?_
  rw [← integral_integral_swap hGi]
  calc
    (∫ t, ∫ x, G (t,x) ∂μ ∂ν) ≤ ‖∫ t, ∫ x, G (t,x) ∂μ ∂ν‖ := le_abs_self _
    _ ≤ H * volume.real (Ioc a b) := norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
      (fun t ht => by rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact hrow t ht)
    _ = _ := by rw [Real.volume_real_Ioc_of_le hab]


theorem out_o_tail_change (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ (E : Env) (I : Step N),
      E.Good pad Cf cf → E.T = T → I.InTime E.T → 0 < I.h → I.h ≤ 1 →
      ∀ r d : ℝ, charge N ≤ r → r ≤ d → d ≤ 1 → ∀ (b : Bool) (J : Finset (Fin N))
      (w : ℝ → ℝ), Continuous w → (∀ u ∈ Icc I.a I.b, |w u| ≤ 1) →
      ∀ (Z Z' : Config N) (k : Fin N), (∀ i, i ≠ k → Z i = Z' i) →
      (∫ x, ‖out_o_diff E I b χ r d w J Z x - out_o_diff E I b χ r d w J Z' x‖
        ∂RepulsiveChaos.markLaw E.f (I.from' b)) ≤ C * charge N * I.h * d := by
  classical
  let B := RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol)
  refine ⟨2*max 1 B, by positivity, ?_⟩
  intro N hn E I hE _ hI hh _ r d hqr hrd _ b J w hw hwB Z Z' k hZ
  let s := I.from' b
  let μ := RepulsiveChaos.markLaw E.f s
  have hs := miss_padded hE hI (miss_from_mem hI b)
  have : IsProbabilityMeasure μ := (RepulsiveChaos.markLaw_facts hE.data.toRepulsive s hs).1
  have hn₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 < charge N := inv_pos.mpr hn₀
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn₀ _
  have hr := hq.trans_le hqr
  have hd := hr.trans_le hrd
  let c (u : ℝ) := max I.a (min u I.b)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcm (u : ℝ) : c u ∈ Icc I.a I.b := ⟨le_max_left _ _, max_le hI.order (min_le_right _ _)⟩
  have hce (u : ℝ) (hu : u ∈ Icc I.a I.b) : c u = u := by
    simp [c, min_eq_left hu.2, max_eq_right hu.1]
  have hflow := visit_flow_continuous_on_clock hE.flow hs c hc (fun u => miss_padded hE hI (hcm u))
  let g (e : ℝ) (u : ℝ) (p : Phase × Phase) := out_o_tail_g E I b χ e w p.1 (c u) p.2
  have hgm (e : ℝ) : Measurable (Function.uncurry (g e)) := by
    have h₁ : Continuous (fun p : ℝ × (Phase × Phase) => E.φ (c p.1) s p.2.1) :=
      hflow.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
    have h₂ : Continuous (fun p : ℝ × (Phase × Phase) => E.φ (c p.1) s p.2.2) :=
      hflow.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
    have hw' : Measurable (fun p : ℝ × (Phase × Phase) => w (c p.1)) :=
      (hw.comp hc).measurable.comp measurable_fst
    exact hw'.smul (((xt_out_meas hχ hE.cut hε e).comp
      (h₁.fst.sub h₂.fst).measurable).const_smul (charge N))
  let M (e : ℝ) := charge N * (16/e^2)
  have hcap (e : ℝ) (he : 0 < e) (u : ℝ) (p : Phase × Phase) : ‖g e u p‖ ≤ M e := by
    unfold g out_o_tail_g
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hq.le]
    exact (mul_le_of_le_one_left (mul_nonneg hq.le (norm_nonneg _)) (hwB _ (hcm u))).trans
      (mul_le_mul_of_nonneg_left (xt_out_le hχ hE.cut hε he _).2 hq.le)
  let A (e : ℝ) (x z : Phase) := arr_weighted_ui (fun u z => g e u (x,z)) I.a I.b z
  let G (z : Phase) (u : ℝ) (x : Phase) := g r u (x,z) - g d u (x,z)
  let U (z x : Phase) := arr_weighted_ui (G z) I.a I.b x
  have hGm (z : Phase) : Measurable (Function.uncurry (G z)) :=
    ((hgm r).sub (hgm d)).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hGcap (z : Phase) (u : ℝ) (x : Phase) : ‖G z u x‖ ≤ M r + M d :=
    (norm_sub_le _ _).trans (add_le_add (hcap r hr u (x,z)) (hcap d hd u (x,z)))
  have hU (x z : Phase) : A r x z - A d x z = U z x := by
    have hi (e : ℝ) (he : 0 < e) :
        IntervalIntegrable (fun u => g e u (x,z)) volume I.a I.b := by
      have hm : Measurable (Function.uncurry fun u (_ : Phase) => g e u (x,z)) :=
        (hgm e).comp (measurable_fst.prodMk measurable_const)
      exact arr_weighted_ui_integrable _ hm hI.order (fun u _ _ => hcap e he u (x,z)) z
    exact (intervalIntegral.integral_sub (hi r hr) (hi d hd)).symm
  have hrow (z : Phase) (u : ℝ) (hu : u ∈ Ioc I.a I.b) :
      (∫ x, ‖G z u x‖ ∂μ) ≤ charge N * max 1 B * d := by
    let R (y : Pos) := outForce χ E.ζ (E.ε N) r y - outForce χ E.ζ (E.ε N) d y
    have hu' : u ∈ Icc I.a I.b := ⟨hu.1.le, hu.2⟩
    have hup := miss_padded hE hI hu'
    let y := (E.φ u s z).1
    have hnorm (x : Phase) : ‖G z u x‖ =
        (|w u| * charge N) * ‖R (y-(E.φ u s x).1)‖ := by
      unfold G g out_o_tail_g R y
      rw [hce u hu', ← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_of_nonneg hq.le, ← mul_assoc,
        ← neg_sub (E.φ u s z).1 (E.φ u s x).1, xt_out_odd, xt_out_odd, neg_sub_neg]
      congr 1
      exact norm_sub_rev _ _
    have hm : Measurable (fun x : Phase => ‖R (y-x.1)‖) :=
      (((xt_out_meas hχ hE.cut hε r).sub (xt_out_meas hχ hE.cut hε d)).comp
        (measurable_const.sub measurable_fst)).norm
    simp_rw [hnorm]
    rw [integral_const_mul]
    change (|w u| * charge N) * (∫ x, ‖R (y-(E.φ u s x).1)‖ ∂RepulsiveChaos.markLaw E.f s) ≤ _
    rw [im_transport hE.data hE.flow hs hup hm]
    have hb := out_o_diff_mass hE.data hup hχ hE.cut hε hr hrd y
    have hB : 0 ≤ B := mul_nonneg (RepulsiveChaos.rhoBound_nonneg hE.data.C_pos.le)
      (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    calc
      _ ≤ (|w u| * charge N) * (B*d) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ charge N * (max 1 B * d) := mul_le_mul
        (mul_le_of_le_one_left hq.le (hwB u hu'))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le) (mul_nonneg hB hd.le) hq.le
      _ = _ := by ring
  have hM : 0 ≤ M r + M d := by unfold M; positivity
  have hUi (z : Phase) := out_o_diff_mean μ (G z) (hGm z) hI.order hM (hGcap z) (hrow z)
  have hsum (e : ℝ) (he : 0 < e) (Y : Config N) (x : Phase) :
      out_o_tail_Z E I b χ e w J Y x = ∑ i ∈ J, (A e x (Y i) - ∫ z, A e x z ∂μ) := by
    have hme : Measurable (Function.uncurry fun u z => g e u (x,z)) :=
      (hgm e).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    rw [← arr_weighted_Z_as_sum μ J _ hme hI.order (fun t _ z => hcap e he t (x,z))]
    unfold out_o_tail_Z arr_weighted_Z
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hI.order] at hu
    simp only [g, hce u hu]
    rfl
  have hbound (x : Phase) :
      ‖out_o_diff E I b χ r d w J Z x - out_o_diff E I b χ r d w J Z' x‖ ≤
        ‖U (Z k) x‖ + ‖U (Z' k) x‖ := by
    unfold out_o_diff
    rw [sub_sub_sub_comm, hsum r hr, hsum r hr, hsum d hd, hsum d hd]
    simp_rw [← sum_sub_distrib, sub_sub_sub_cancel_right]
    by_cases hk : k ∈ J
    · rw [sum_eq_single_of_mem k hk (fun i _ hi => by rw [hZ i hi, sub_self, sub_self, sub_self])]
      rw [sub_sub_sub_comm, hU, hU]
      exact norm_sub_le _ _
    · rw [sum_eq_zero (fun i hi => by rw [hZ i (fun h => hk (h ▸ hi)), sub_self, sub_self, sub_self]),
        norm_zero]
      positivity
  change (∫ x, ‖out_o_diff E I b χ r d w J Z x - out_o_diff E I b χ r d w J Z' x‖ ∂μ) ≤ _
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((hUi (Z k)).1.add (hUi (Z' k)).1) (Filter.Eventually.of_forall hbound)).trans ?_
  rw [integral_add' (hUi (Z k)).1 (hUi (Z' k)).1]
  refine (add_le_add (hUi (Z k)).2 (hUi (Z' k)).2).trans ?_
  calc
    _ = (2 * charge N * max 1 B * d) * (I.b-I.a) := by ring
    _ ≤ (2 * charge N * max 1 B * d) * I.h := mul_le_mul_of_nonneg_left hI.length (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
