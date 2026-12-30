module

public import ChaosF.Section4.StepDefs
public import ChaosF.Section4.Proofs.PointwiseContinuity
public import ChaosF.Section6.Proofs.PairCapKernel
public import ChaosF.Section7.Proofs.CurProjectionKernel
public import RepulsiveChaos.Step.Exterior.Kernel
public import RepulsiveChaos.Likelihood.ShellProof

/-! Kernels of the row estimate in `work_to_signed`: `K^R = P + F` with `P` supported below `2y`. -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical RepulsiveChaos
open scoped ENNReal

variable {N : ℕ}

noncomputable def wts_P (E : Env) (χ : ℝ → ℝ) (N : ℕ) (y : ℝ) : Pos → Pos := radialForce χ (nearK E χ N) y
noncomputable def wts_F (E : Env) (χ : ℝ → ℝ) (N : ℕ) (y : ℝ) : Pos → Pos := fun x => nearK E χ N x - wts_P E χ N y x

lemma wts_radial_le {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (K : Pos → Pos) (r : ℝ) (x : Pos) : ‖radialForce χ K r x‖ ≤ ‖K x‖ := by
  unfold radialForce
  rw [norm_smul, Real.norm_of_nonneg (hχ.range _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2

lemma wts_radial_zero {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (K : Pos → Pos) {r : ℝ} (hr : 0 < r) {x : Pos} (hx : 2 * r ≤ ‖x‖) :
    radialForce χ K r x = 0 := by
  unfold radialForce
  rw [hχ.outer _ (by rw [ge_iff_le, le_div_iff₀ hr]; linarith), zero_smul]

lemma wts_radial_cont {χ : ℝ → ℝ} (hχ : RadialCutoff χ) {K : Pos → Pos} (hK : Continuous K) (r : ℝ) : Continuous (radialForce χ K r) :=
  (hχ.smooth.continuous.comp (continuous_norm.div_const r)).smul hK

lemma wts_radial_odd (χ : ℝ → ℝ) {K : Pos → Pos} (hK : ∀ x, K (-x) = -K x) (r : ℝ) (x : Pos) : radialForce χ K r (-x) = -radialForce χ K r x := by
  unfold radialForce
  rw [norm_neg, hK, smul_neg]

lemma wts_core_odd (ζ : ℝ → ℝ) (ε : ℝ) (x : Pos) : coreForce ζ ε (-x) = -coreForce ζ ε x := by
  by_cases hx : x = 0
  · subst hx; simp [coreForce]
  · unfold coreForce
    rw [if_neg hx, if_neg (neg_ne_zero.mpr hx), norm_neg, smul_neg, smul_neg]

/-- The properties of the three kernels. -/
structure wts_KernFacts (E : Env) (χ : ℝ → ℝ) (N : ℕ) (y : ℝ) : Prop where
  R_cont : Continuous (nearK E χ N)
  P_cont : Continuous (wts_P E χ N y)
  F_cont : Continuous (wts_F E χ N y)
  R_odd : ∀ x, nearK E χ N (-x) = -nearK E χ N x
  P_odd : ∀ x, wts_P E χ N y (-x) = -wts_P E χ N y x
  R_le : ∀ x, ‖nearK E χ N x‖ ≤ 2 / (max (E.ε N) ‖x‖) ^ 2
  P_le : ∀ x, ‖wts_P E χ N y x‖ ≤ 2 / (max (E.ε N) ‖x‖) ^ 2
  F_le : ∀ x, ‖wts_F E χ N y x‖ ≤ 2 / (max (E.ε N) ‖x‖) ^ 2
  R_supp : ∀ x, 2 * scTau N ≤ ‖x‖ → nearK E χ N x = 0
  P_supp : ∀ x, 2 * y ≤ ‖x‖ → wts_P E χ N y x = 0
  F_zero : ∀ x, ‖x‖ ≤ y → wts_F E χ N y x = 0
  F_cap : ∀ x, ‖wts_F E χ N y x‖ ≤ 2 / y ^ 2
  F_max : ∀ x, ‖wts_F E χ N y x‖ ≤ 2 / (max y ‖x‖) ^ 2

theorem wts_kern (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (N : ℕ)
    (hε : 0 < E.ε N) (hN : 1 ≤ N) {y : ℝ} (hy : 0 < y) : wts_KernFacts E χ N y := by
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hKc : Continuous (E.K N) := pointwise_core_cont hE.cut hε
  have hKo : ∀ x, E.K N (-x) = -E.K N x := fun x => wts_core_odd _ _ x
  have hKb : ∀ x, ‖E.K N x‖ ≤ 2 / (max (E.ε N) ‖x‖) ^ 2 := fun x => cap_core_bound hE.cut hε x
  have hRle : ∀ x, ‖nearK E χ N x‖ ≤ 2 / (max (E.ε N) ‖x‖) ^ 2 := fun x => (wts_radial_le hχ _ _ x).trans (hKb x)
  have hFR : ∀ x, ‖wts_F E χ N y x‖ ≤ ‖nearK E χ N x‖ := by
    intro x
    have he : wts_F E χ N y x = (1 - χ (‖x‖ / y)) • nearK E χ N x := by
      unfold wts_F wts_P
      change _ - χ (‖x‖ / y) • nearK E χ N x = _
      rw [sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_of_nonneg (by linarith [(hχ.range (‖x‖ / y)).2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχ.range (‖x‖ / y)).1])
  have hF0 : ∀ x, ‖x‖ ≤ y → wts_F E χ N y x = 0 := by
    intro x hx
    unfold wts_F wts_P
    change _ - χ (‖x‖ / y) • nearK E χ N x = 0
    rw [hχ.inner _ ((div_le_one hy).mpr hx), one_smul, sub_self]
  have hFmax : ∀ x, ‖wts_F E χ N y x‖ ≤ 2 / (max y ‖x‖) ^ 2 := by
    intro x
    rcases le_or_gt ‖x‖ y with hx | hx
    · rw [hF0 x hx, norm_zero]; positivity
    · rw [max_eq_right hx.le]
      refine (hFR x).trans ((hRle x).trans ?_)
      have h0 : 0 < ‖x‖ := hy.trans hx
      gcongr
      exact le_max_right _ _
  have hRc : Continuous (nearK E χ N) := wts_radial_cont hχ hKc _
  have hPc : Continuous (wts_P E χ N y) := wts_radial_cont hχ hRc _
  refine
    { R_cont := hRc
      P_cont := hPc
      F_cont := hRc.sub hPc
      R_odd := wts_radial_odd χ hKo _
      P_odd := wts_radial_odd χ (wts_radial_odd χ hKo _) _
      R_le := hRle
      P_le := fun x => (wts_radial_le hχ _ _ x).trans (hRle x)
      F_le := fun x => (hFR x).trans (hRle x)
      R_supp := ?_
      P_supp := fun x hx => wts_radial_zero hχ _ hy hx
      F_zero := hF0
      F_cap := fun x => (hFmax x).trans (by
        gcongr
        exact le_max_left _ _)
      F_max := hFmax }
  exact fun x hx => wts_radial_zero hχ _ hτ hx

/-- `∫ max(1,|w|)^{-4} dw`. -/
noncomputable def wts_J : ℝ := ∫ w : Pos, ((max 1 ‖w‖) ^ 4)⁻¹

lemma wts_J_int : Integrable (fun w : Pos => ((max 1 ‖w‖) ^ 4)⁻¹) := by
  have h : Integrable (fun w : Pos => (1 + ‖w‖) ^ (-(4 : ℝ))) := by
    refine integrable_one_add_norm ?_
    norm_num [Pos]
  refine (h.const_mul 16).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact (((continuous_const.max continuous_norm).pow 4).inv₀ (fun w => by
      have : (0:ℝ) < max 1 ‖w‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
      exact (pow_pos this 4).ne')).aestronglyMeasurable
  · have h1 : (0:ℝ) < max 1 ‖w‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h2 : (0:ℝ) < 1 + ‖w‖ := by positivity
    have h3 : 1 + ‖w‖ ≤ 2 * max 1 ‖w‖ := by linarith [le_max_left (1:ℝ) ‖w‖, le_max_right (1:ℝ) ‖w‖]
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg h2.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (1 + ‖w‖) ^ 4 ≤ (2 * max 1 ‖w‖) ^ 4 := pow_le_pow_left₀ h2.le h3 4
      _ = 16 * max 1 ‖w‖ ^ 4 := by ring

lemma wts_J_nonneg : 0 ≤ wts_J := integral_nonneg fun _ => by positivity

lemma wts_max_int {y : ℝ} (hy : 0 < y) :
    Integrable (fun w : Pos => ((max y ‖w‖) ^ 4)⁻¹) ∧ ∫ w : Pos, ((max y ‖w‖) ^ 4)⁻¹ = wts_J / y := by
  have he : (fun w : Pos => ((max y ‖w‖) ^ 4)⁻¹) = fun w => (y ^ 4)⁻¹ * ((max 1 ‖y⁻¹ • w‖) ^ 4)⁻¹ := by
    funext w
    have : max y ‖w‖ = y * max 1 ‖y⁻¹ • w‖ := by
      rw [mul_max_of_nonneg _ _ hy.le, mul_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy.le), ← mul_assoc,
        mul_inv_cancel₀ hy.ne', one_mul]
    rw [this, mul_pow, mul_inv]
  have hi : Integrable (fun w : Pos => ((max 1 ‖y⁻¹ • w‖) ^ 4)⁻¹) :=
    (integrable_comp_smul_iff volume (fun w : Pos => ((max 1 ‖w‖) ^ 4)⁻¹) (inv_ne_zero hy.ne')).mpr wts_J_int
  refine ⟨he ▸ hi.const_mul _, ?_⟩
  rw [he, integral_const_mul]
  have hs := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Pos) (fun w : Pos => ((max 1 ‖w‖) ^ 4)⁻¹) hy.le
  rw [hs, show Module.finrank ℝ Pos = 3 by simp [Pos], smul_eq_mul]
  unfold wts_J
  field_simp

/-- The constants of the reference density. -/
noncomputable def wts_M (Cf cf : ℝ) : ℝ := |Cf| * ∫ v : Pos, Real.exp (-(cf * ‖v‖))

lemma wts_M_nonneg (Cf cf : ℝ) : 0 ≤ wts_M Cf cf := mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)

/-- The second moment of a row entry of `F`. -/
theorem wts_variance {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {χ : ℝ → ℝ} {y : ℝ} (hy : 0 < y)
    (hk : wts_KernFacts E χ N y) {u : ℝ} (hu : u ∈ paddedWindow E.T pad) (x : Pos) :
    ∫ z, ‖wts_F E χ N y (x - z.1)‖ ^ 2 ∂markLaw E.f u ≤ wts_M Cf cf * (4 * wts_J) / y := by
  obtain ⟨e, he⟩ : ∃ e : Pos, ‖e‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let G : Pos → Pos := fun w => ‖wts_F E χ N y w‖ ^ 2 • e
  have hGm : Measurable G := (hk.F_cont.norm.pow 2).measurable.smul_const e
  have hGb (w : Pos) : ‖G w‖ ≤ (2 / y ^ 2) ^ 2 := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hk.F_cap w) 2
  have hf := hE.data
  have hsh := cur_forceMean_shifted hf hu G hGm _ hGb x
  have hlhs : forceMean G E.f u x = (∫ z, ‖wts_F E χ N y (x - z.1)‖ ^ 2 ∂markLaw E.f u) • e := by
    unfold forceMean
    exact integral_smul_const _ _
  have hn : ∫ z, ‖wts_F E χ N y (x - z.1)‖ ^ 2 ∂markLaw E.f u = ‖forceMean G E.f u x‖ := by
    rw [hlhs, norm_smul, he, mul_one, Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
  rw [hn, hsh]
  obtain ⟨hmi, hmv⟩ := wts_max_int hy
  refine (norm_integral_le_of_norm_le (hmi.const_mul (wts_M Cf cf * 4)) (Filter.Eventually.of_forall fun w => ?_)).trans
    (le_of_eq ?_)
  · rw [norm_smul]
    have h1 := dns_rho_bound' hf.toDensData hu (x - w)
    have h2 : ‖G w‖ ≤ 4 * ((max y ‖w‖) ^ 4)⁻¹ := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hk.F_max w) 2).trans (le_of_eq ?_)
      ring
    refine (mul_le_mul h1 h2 (norm_nonneg _) (wts_M_nonneg _ _)).trans (le_of_eq ?_)
    unfold wts_M
    ring
  · rw [integral_const_mul, hmv]
    ring

/-- Lipschitz bound of the mean field of `K^R`, proportional to the truncation radius. -/
theorem wts_mean_lip {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {χ : ℝ → ℝ} {y : ℝ}
    (hk : wts_KernFacts E χ N y) (hε : 0 < E.ε N) (hτ : 0 < scTau N) {u : ℝ} (hu : u ∈ paddedWindow E.T pad) (x x' : Pos) :
    ‖forceMean (nearK E χ N) E.f u x - forceMean (nearK E χ N) E.f u x'‖ ≤
      wts_M Cf cf * (2 * (3 * ballVol * (2 * scTau N))) * ‖x - x'‖ := by
  have hf := hE.data
  set R := 2 * scTau N with hR
  have hR0 : 0 < R := by positivity
  have hcap (w : Pos) : ‖nearK E χ N w‖ ≤ 2 / (E.ε N) ^ 2 :=
    (hk.R_le w).trans (by
      gcongr
      exact le_max_left _ _)
  have hdom (w : Pos) : ‖nearK E χ N w‖ ≤ 2 * (if ‖w‖ ≤ R then (‖w‖ ^ 2)⁻¹ else 0) := by
    by_cases hw : ‖w‖ ≤ R
    · rw [if_pos hw]
      by_cases h0 : w = 0
      · have hz : nearK E χ N w = 0 := by
          have := hk.R_odd 0
          rw [neg_zero] at this
          have h2 : (2:ℝ) • nearK E χ N 0 = 0 := by rw [two_smul]; nth_rewrite 2 [this]; simp
          rw [h0]; exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
        rw [hz, norm_zero]; positivity
      · refine (hk.R_le w).trans (le_of_eq_of_le (div_eq_mul_inv _ _) ?_)
        have hwp : 0 < ‖w‖ := norm_pos_iff.mpr h0
        gcongr
        exact le_max_right _ _
    · rw [if_neg hw, hk.R_supp w (le_of_lt (not_le.mp hw)), norm_zero, mul_zero]
  have hKint : Integrable (fun w => ‖nearK E χ N w‖) :=
    ((integrable_inv_sq_ball R).const_mul 2).mono' hk.R_cont.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by rw [norm_norm]; exact hdom w)
  have hρm := dns_rho_measurable hf.toDensData hu
  have hI (a : Pos) : Integrable (fun w => CoulombCutoff.spatialDensity E.f u (a - w) • nearK E χ N w) := by
    refine (hKint.const_mul (wts_M Cf cf)).mono'
      ((hρm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.smul hk.R_cont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (dns_rho_bound' hf.toDensData hu _) (norm_nonneg _)
  rw [cur_forceMean_shifted hf hu _ hk.R_cont.measurable _ hcap x, cur_forceMean_shifted hf hu _ hk.R_cont.measurable _ hcap x']
  change ‖(∫ w, CoulombCutoff.spatialDensity E.f u (x - w) • nearK E χ N w) - ∫ w, CoulombCutoff.spatialDensity E.f u (x' - w) • nearK E χ N w‖ ≤ _
  rw [← integral_sub (hI x) (hI x')]
  have hint : ∫ w : Pos, (if ‖w‖ ≤ R then (‖w‖ ^ 2)⁻¹ else 0) = 3 * ballVol * R := integral_inv_sq_ball hR0.le
  refine (norm_integral_le_of_norm_le (((integrable_inv_sq_ball R).const_mul 2).const_mul (wts_M Cf cf * ‖x - x'‖))
    (Filter.Eventually.of_forall fun w => ?_)).trans (le_of_eq ?_)
  · rw [← sub_smul, norm_smul]
    have h1 := dns_rho_lip' hf.toDensData hu (x - w) (x' - w)
    rw [sub_sub_sub_cancel_right] at h1
    exact mul_le_mul h1 (hdom w) (norm_nonneg _) (mul_nonneg (wts_M_nonneg _ _) (norm_nonneg _))
  · rw [integral_const_mul, integral_const_mul, hint]
    ring

end ChaosF.Proofs
