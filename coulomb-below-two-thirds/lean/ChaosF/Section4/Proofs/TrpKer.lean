module
public import ChaosF.Section4.Proofs.TrpDefs
public import ChaosF.Section2.Likelihood
public import ChaosF.Level1.Proofs.ShellDerivative
public import RepulsiveChaos.Likelihood.ShellProof
public import RepulsiveChaos.Likelihood.Outer.Regularity

/-! # `triple_sum_test`: the kernel `H` (pointwise, integrated and mean bounds) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-! ## A logarithmic time integral -/

noncomputable def trp_w (y : ℝ) : ℝ := max 0 (min 1 (3 - |y|))

theorem trp_w_props (y : ℝ) : 0 ≤ trp_w y ∧ trp_w y ≤ 1 ∧ (|y| ≤ 2 → trp_w y = 1) ∧ (3 ≤ |y| → trp_w y = 0) := by
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _), fun h => ?_, fun h => ?_⟩
  · unfold trp_w; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · unfold trp_w; rw [max_eq_left ((min_le_right _ _).trans (by linarith))]

noncomputable def trp_g (r y : ℝ) : ℝ := trp_w y / max r |y|

theorem trp_g_cont {r : ℝ} (hr : 0 < r) : Continuous (trp_g r) := by
  unfold trp_g trp_w
  exact Continuous.div (by fun_prop) (by fun_prop) fun y => (hr.trans_le (le_max_left _ _)).ne'

theorem trp_g_int {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 3) {p q : ℝ} (hpq : p ≤ q) :
    ∫ y in p..q, trp_g r y ≤ 2 + 2 * Real.log (3 / r) := by
  have hc := trp_g_cont hr
  have h0 : ∀ y, 0 ≤ trp_g r y := fun y =>
    div_nonneg (trp_w_props y).1 (le_trans hr.le (le_max_left _ _))
  have hbig : ∫ y in p..q, trp_g r y ≤ ∫ y in (min p (-3))..(max q 3), trp_g r y :=
    intervalIntegral.integral_mono_interval (min_le_left _ _) hpq (le_max_left _ _)
      (ae_of_all _ h0) (hc.intervalIntegrable _ _)
  have hzero : ∀ u v : ℝ, (∀ y ∈ uIcc u v, 3 ≤ |y|) → ∫ y in u..v, trp_g r y = 0 := by
    intro u v h
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun y hy => ?_).trans (by simp)
    simp [trp_g, (trp_w_props y).2.2.2 (h y hy)]
  have hsplit : ∫ y in (min p (-3))..(max q 3), trp_g r y = ∫ y in (-3 : ℝ)..3, trp_g r y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := -3) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (a := -3) (b := 3) (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _), hzero (min p (-3)) (-3), hzero 3 (max q 3), zero_add, add_zero]
    · intro y hy
      rw [uIcc_of_le (le_max_right _ _)] at hy
      exact le_trans hy.1 (le_abs_self _)
    · intro y hy
      rw [uIcc_of_le (min_le_right _ _)] at hy
      exact le_trans (by linarith [hy.2]) (neg_le_abs _)
  have heven : ∫ y in (-3 : ℝ)..0, trp_g r y = ∫ y in (0 : ℝ)..3, trp_g r y := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 3) (trp_g r)
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp [trp_g, trp_w, abs_neg]
  have hhalf : ∫ y in (0 : ℝ)..3, trp_g r y ≤ 1 + Real.log (3 / r) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := r) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    refine add_le_add ?_ ?_
    · have : ∫ y in (0 : ℝ)..r, trp_g r y ≤ ∫ _y in (0 : ℝ)..r, r⁻¹ := by
        refine intervalIntegral.integral_mono_on hr.le (hc.intervalIntegrable _ _) intervalIntegrable_const fun y _ => ?_
        unfold trp_g
        rw [inv_eq_one_div]
        exact div_le_div₀ zero_le_one (trp_w_props y).2.1 hr (le_max_left _ _)
      refine this.trans_eq ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_inv_cancel₀ hr.ne']
    · have h0m : (0 : ℝ) ∉ uIcc r 3 := by
        rw [uIcc_of_le hr3]; exact fun h => absurd h.1 (not_le.2 hr)
      rw [← integral_inv h0m]
      refine intervalIntegral.integral_mono_on hr3 (hc.intervalIntegrable _ _)
        (intervalIntegral.intervalIntegrable_inv (fun y hy => fun e => h0m (e ▸ hy)) continuousOn_id) fun y hy => ?_
      have hy0 : 0 < y := hr.trans_le hy.1
      unfold trp_g
      rw [inv_eq_one_div, abs_of_pos hy0, max_eq_right hy.1]
      exact div_le_div_of_nonneg_right (trp_w_props y).2.1 hy0.le
  refine hbig.trans (hsplit.le.trans ?_)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    heven]
  linarith

/-- A nearly straight relative motion spends logarithmic "inverse distance". -/
theorem trp_log_time {a b h k R r : ℝ} (hab : a ≤ b) (hlen : b - a ≤ h) (hk : 0 ≤ k) (hsm : 10 * k * h ^ 2 ≤ 1)
    (hr : 0 < r) (hr3 : r ≤ 3) (X V : ℝ → Pos) (hX : ∀ t ∈ Icc a b, HasDerivAt X (V t) t)
    (hV : ContinuousOn V (Icc a b)) (hR : ∀ t ∈ Icc a b, ‖X t‖ ≤ R) (hRmax : ∃ t ∈ Icc a b, ‖X t‖ = R)
    (hVa : ∀ t ∈ Icc a b, ‖V t - V a‖ ≤ k * h * R) (G : ℝ → ℝ) (hGi : IntervalIntegrable G volume a b)
    (hG : ∀ t ∈ Icc a b, G t ≤ if ‖X t‖ ≤ 2 then ‖V t‖ / max r ‖X t‖ else 0) :
    ∫ t in a..b, G t ≤ 5 + 4 * Real.log (3 / r) := by
  have hh : 0 ≤ h := le_trans (sub_nonneg.2 hab) hlen
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hlog : 0 ≤ Real.log (3 / r) := Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
  have hXc : ContinuousOn X (Icc a b) := fun t ht => (hX t ht).continuousAt.continuousWithinAt
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR a haI)
  by_cases hs : 4 * k * h * R ≤ ‖V a‖ ∧ V a ≠ 0
  · obtain ⟨hs, hVa0⟩ := hs
    set s := ‖V a‖ with hsdef
    have hs0 : 0 < s := norm_pos_iff.2 hVa0
    set e : Pos := s⁻¹ • V a with he
    have hen : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs0, inv_mul_cancel₀ hs0.ne']
    set p : ℝ → ℝ := fun t => inner ℝ e (X t) with hp
    have hpd : ∀ t ∈ Icc a b, HasDerivAt p (inner ℝ e (V t)) t := fun t ht => by
      have := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t (hX t ht)
      simpa only [innerSL_apply_apply, Function.comp_def] using this
    have hdiff : ∀ t ∈ Icc a b, ‖V t - V a‖ ≤ s / 4 := fun t ht => (hVa t ht).trans (by linarith)
    have hsp : ∀ t ∈ Icc a b, 3 / 4 * s ≤ inner ℝ e (V t) := by
      intro t ht
      have h1 : inner ℝ e (V a) = s := by
        rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, ← hsdef]
        field_simp
      have h2 := abs_real_inner_le_norm e (V t - V a)
      rw [hen, one_mul, inner_sub_right, h1] at h2
      have h3 := (abs_le.1 (h2.trans (hdiff t ht))).1
      linarith
    have hnv : ∀ t ∈ Icc a b, ‖V t‖ ≤ 5 / 4 * s := by
      intro t ht
      have := norm_le_norm_add_norm_sub' (V t) (V a)
      linarith [hdiff t ht]
    have hpv : ContinuousOn (fun t => inner ℝ e (V t)) (Icc a b) := continuousOn_const.inner hV
    have hpc : ContinuousOn p (Icc a b) := continuousOn_const.inner hXc
    have hgp : ContinuousOn (fun t => trp_g r (p t)) (Icc a b) := (trp_g_cont hr).comp_continuousOn hpc
    have hsub : ∫ t in a..b, trp_g r (p t) * inner ℝ e (V t) = ∫ y in p a..p b, trp_g r y := by
      refine intervalIntegral.integral_comp_mul_deriv' (g := trp_g r) (f := p)
        (f' := fun t => inner ℝ e (V t)) (fun t ht => ?_) ?_ (trp_g_cont hr).continuousOn
      · rw [uIcc_of_le hab] at ht; exact hpd t ht
      · rw [uIcc_of_le hab]; exact hpv
    have hmono : p a ≤ p b := by
      have : MonotoneOn p (Icc a b) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hpc
          (f' := fun t => inner ℝ e (V t)) (fun t ht => ?_) (fun t ht => ?_)
        · exact (hpd t (interior_subset ht)).hasDerivWithinAt
        · exact le_trans (by positivity) (hsp t (interior_subset ht))
      exact this haI ⟨hab, le_rfl⟩ hab
    have hint : IntervalIntegrable (fun t => 5 / 3 * (trp_g r (p t) * inner ℝ e (V t))) volume a b :=
      (continuousOn_const.mul (hgp.mul hpv)).intervalIntegrable_of_Icc hab
    have hle : ∫ t in a..b, G t ≤ ∫ t in a..b, 5 / 3 * (trp_g r (p t) * inner ℝ e (V t)) := by
      refine intervalIntegral.integral_mono_on hab hGi hint fun t ht => ?_
      have hg0 : 0 ≤ trp_g r (p t) := div_nonneg (trp_w_props _).1 (le_trans hr.le (le_max_left _ _))
      have hrhs : 0 ≤ 5 / 3 * (trp_g r (p t) * inner ℝ e (V t)) :=
        mul_nonneg (by norm_num) (mul_nonneg hg0 (le_trans (by positivity) (hsp t ht)))
      refine (hG t ht).trans ?_
      split_ifs with h2
      swap
      · exact hrhs
      have hpX : |p t| ≤ ‖X t‖ := by
        have := abs_real_inner_le_norm e (X t)
        rwa [hen, one_mul] at this
      have hg1 : trp_g r (p t) = 1 / max r |p t| := by
        unfold trp_g; rw [(trp_w_props _).2.2.1 (hpX.trans h2)]
      have hm : 0 < max r |p t| := hr.trans_le (le_max_left _ _)
      calc ‖V t‖ / max r ‖X t‖ ≤ (5 / 4 * s) / max r |p t| :=
            div_le_div₀ (by positivity) (hnv t ht) hm (max_le_max le_rfl hpX)
        _ ≤ 5 / 3 * (trp_g r (p t) * inner ℝ e (V t)) := by
            rw [hg1, show (5 / 4 * s) / max r |p t| = 5 / 3 * (1 / max r |p t| * (3 / 4 * s)) by ring]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsp t ht) (by positivity)) (by norm_num)
    rw [intervalIntegral.integral_const_mul, hsub] at hle
    have := trp_g_int hr hr3 hmono
    linarith
  · have hVt : ∀ t ∈ Icc a b, ‖V t‖ ≤ 5 * k * h * R := by
      intro t ht
      have h1 : ‖V a‖ ≤ 4 * k * h * R := by
        by_cases h0 : V a = 0
        · rw [h0, norm_zero]; positivity
        · exact le_of_lt (lt_of_not_ge fun h => hs ⟨h, h0⟩)
      have := norm_le_norm_add_norm_sub' (V t) (V a)
      linarith [hVa t ht]
    have hlow : ∀ t ∈ Icc a b, R / 2 ≤ ‖X t‖ := by
      intro t ht
      obtain ⟨t₀, ht₀, he⟩ := hRmax
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := X) (f' := V) (C := 5 * k * h * R)
        (s := Icc a b) (fun u hu => (hX u hu).hasDerivWithinAt) hVt (convex_Icc a b) ht ht₀
      have htd : ‖t₀ - t‖ ≤ h := by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
      have h2 : ‖X t₀ - X t‖ ≤ 5 * k * h * R * h := hmv.trans (mul_le_mul_of_nonneg_left htd (by positivity))
      have h3 := norm_le_norm_add_norm_sub' (X t₀) (X t)
      have h4 := mul_le_mul_of_nonneg_right hsm hR0
      nlinarith
    have hle : ∫ t in a..b, G t ≤ ∫ _t in a..b, 10 * k * h := by
      refine intervalIntegral.integral_mono_on hab hGi intervalIntegrable_const fun t ht => ?_
      refine (hG t ht).trans ?_
      split_ifs
      swap
      · positivity
      have hm : 0 < max r ‖X t‖ := hr.trans_le (le_max_left _ _)
      rw [div_le_iff₀ hm]
      refine (hVt t ht).trans ?_
      have h1 : R ≤ 2 * max r ‖X t‖ := by linarith [hlow t ht, le_max_right r ‖X t‖]
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 5 * k * h by positivity)
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have h1 : (b - a) * (10 * k * h) ≤ 10 * k * h ^ 2 := by
      have := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 10 * k * h by positivity)
      linarith [show h * (10 * k * h) = 10 * k * h ^ 2 by ring]
    linarith

/-! ## The derivative of the kernel -/

theorem trp_deriv_far {ε CK : ℝ} {K : Pos → Pos} (hK : TrpKernel ε CK K) {x : Pos} (hx : 2 < ‖x‖) :
    fderiv ℝ K x = 0 := by
  have : K =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hK.support y hy
  rw [this.fderiv_eq]; simp

/-- The derivative bound in the two forms used. -/
theorem trp_deriv {ε CK : ℝ} {K : Pos → Pos} (hK : TrpKernel ε CK K) (hC : 0 ≤ CK) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : Pos} (hx : x ≠ 0) :
    (∀ r, 0 < r → r ≤ ε → r ≤ ‖x‖ → ‖fderiv ℝ K x‖ ≤ CK * (ε / r) ^ sigmaStar * (ε ^ 2)⁻¹ / ‖x‖) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → ‖fderiv ℝ K x‖ ≤ CK * ε ^ (-δ) * ‖x‖ ^ (-(3 - δ))) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hσ : 0 ≤ sigmaStar := by norm_num [sigmaStar, eta]
  have hσ1 : sigmaStar ≤ 1 := by norm_num [sigmaStar, eta]
  have h3 : ∀ y : ℝ, 0 < y → y ^ (-3 : ℝ) = (y ^ 3)⁻¹ := fun y hy => by
    rw [Real.rpow_neg hy.le]; norm_num [Real.rpow_natCast]
  refine ⟨fun r hr hrε hrx => ?_, fun δ hδ hδ1 => ?_⟩
  · refine (hK.deriv x hx).trans ?_
    have h1 : 1 ≤ (ε / r) ^ sigmaStar := Real.one_le_rpow (by rw [le_div_iff₀ hr]; linarith) hσ
    split_ifs with h
    · have e : ε ^ (-3 : ℝ) * (ε / ‖x‖) ^ (1 + sigmaStar) = (ε / ‖x‖) ^ sigmaStar * (ε ^ 2)⁻¹ / ‖x‖ := by
        rw [h3 ε hε, Real.rpow_add (by positivity), Real.rpow_one]; field_simp
      rw [e]
      have h2 : (ε / ‖x‖) ^ sigmaStar ≤ (ε / r) ^ sigmaStar :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hε.le hr hrx) hσ
      have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (ε ^ 2)⁻¹)) hn.le) hC
      refine this.trans_eq ?_
      ring
    · have hεx : ε ≤ ‖x‖ := (not_le.1 h).le
      have h2 : ‖x‖ ^ (-3 : ℝ) ≤ (ε ^ 2)⁻¹ / ‖x‖ := by
        rw [h3 _ hn, pow_succ, mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le hεx 2))
          (inv_nonneg.2 hn.le)
      calc CK * ‖x‖ ^ (-3 : ℝ) ≤ CK * ((ε ^ 2)⁻¹ / ‖x‖) := mul_le_mul_of_nonneg_left h2 hC
        _ ≤ CK * (ε / r) ^ sigmaStar * ((ε ^ 2)⁻¹ / ‖x‖) :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC h1) (by positivity)
        _ = _ := by ring
  · refine (hK.deriv x hx).trans ?_
    split_ifs with h
    · have h1 : ε ^ (-3 : ℝ) * (ε / ‖x‖) ^ (1 + sigmaStar) ≤ ε ^ (-δ) * ‖x‖ ^ (-(3 - δ)) := by
        have hrat : 1 ≤ ε / ‖x‖ := by rw [le_div_iff₀ hn]; linarith
        have h2 : (ε / ‖x‖) ^ (1 + sigmaStar) ≤ (ε / ‖x‖) ^ (3 - δ) :=
          Real.rpow_le_rpow_of_exponent_le hrat (by linarith)
        refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
        rw [Real.div_rpow hε.le hn.le, Real.rpow_neg hn.le (3 - δ), ← div_eq_mul_inv (ε ^ (-δ)),
          mul_div_assoc', ← Real.rpow_add hε]
        congr 2
        ring
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hC
    · have e : ‖x‖ ^ (-3 : ℝ) = ‖x‖ ^ (-δ) * ‖x‖ ^ (-(3 - δ)) := by
        rw [← Real.rpow_add hn]; congr 1; ring
      have h5 : ‖x‖ ^ (-δ) ≤ ε ^ (-δ) := Real.rpow_le_rpow_of_nonpos hε (not_le.1 h).le (by linarith)
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (by positivity)) hC

end ChaosF.Proofs
