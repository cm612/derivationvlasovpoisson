module

public import ChaosF.Section4.Proofs.SttM
public import ChaosF.Section4.Proofs.PointwiseContinuity
public import ChaosF.Section4.Proofs.FdiffRegSmall
public import ChaosF.Section2.Virial

/-! # `signed_to_triple`: helpers of the repeated source `stt_SrcPiece` (P4, see `SttS.lean`) -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S4

/-- The kernel at `x`, when `x` is within half of `max(ε, |y|)` from the reference `y`. -/
theorem stt_K_le {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hε : 0 < E.ε N)
    (x y : Pos) (h : ‖x - y‖ ≤ 1 / 2 * max (E.ε N) ‖y‖) :
    ‖E.K N x‖ ≤ 32 / (max (E.ε N) ‖y‖) ^ 2 := by
  have hK : ‖E.K N x‖ ≤ 8 / (E.ε N + ‖x‖) ^ 2 := ChaosF.coreForce_le_softened E.ζ hE.cut hε x
  have hM : 0 < max (E.ε N) ‖y‖ := lt_of_lt_of_le hε (le_max_left _ _)
  have h1 : max (E.ε N) ‖y‖ ≤ E.ε N + ‖y‖ := max_le (by linarith [norm_nonneg y]) (by linarith)
  have h2 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    have := norm_sub_norm_le y x
    rw [norm_sub_rev y x] at this
    linarith
  have h3 : max (E.ε N) ‖y‖ / 2 ≤ E.ε N + ‖x‖ := by linarith
  have h4 : 8 / (E.ε N + ‖x‖) ^ 2 ≤ 8 / (max (E.ε N) ‖y‖ / 2) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos (half_pos hM) 2) (pow_le_pow_left₀ (half_pos hM).le h3 2)
  calc ‖E.K N x‖ ≤ 8 / (E.ε N + ‖x‖) ^ 2 := hK
    _ ≤ 8 / (max (E.ε N) ‖y‖ / 2) ^ 2 := h4
    _ = 32 / (max (E.ε N) ‖y‖) ^ 2 := by
      have := hM.ne'
      field_simp
      ring

/-- An integral over `a..b` is the integral over `Icc a b`. -/
theorem stt_icc_eq {a b : ℝ} (h : a ≤ b) (f : ℝ → ℝ) : ∫ v in a..b, f v = ∫ v in Icc a b, f v := by
  rw [intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]

/-- The repeated-source term at time `t` is bounded by the integral of the kernel bound. -/
theorem stt_duh_le {N : ℕ} {E : Env} (I : Step N) (ht : I.InTime E.T) (back : Bool) (F : ℝ → Pos) (g : ℝ → ℝ)
    (hF : ContinuousOn F (Icc I.a I.b)) (hg : ContinuousOn g (Icc I.a I.b))
    (hFg : ∀ v ∈ Icc I.a I.b, ‖F v‖ ≤ g v) (t : ℝ) (ht' : t ∈ Icc I.a I.b) :
    ‖stt_duh I back F t‖ ≤ ∫ v in I.a..I.b, |t - v| * g v := by
  have hu : uIcc I.a I.b = Icc I.a I.b := uIcc_of_le ht.order
  have hf0 : I.from' back ∈ uIcc I.a I.b := by rw [hu]; exact stt_from_mem I ht back
  have ht0 : t ∈ uIcc I.a I.b := by rw [hu]; exact ht'
  have hsub : ∀ x ∈ uIoc (I.from' back) t, x ∈ Icc I.a I.b := fun x hx => by
    rw [← hu]; exact uIcc_subset_uIcc hf0 ht0 (uIoc_subset_uIcc hx)
  have hH : ContinuousOn (fun v => |t - v| * g v) (Icc I.a I.b) :=
    ((continuousOn_const.sub continuousOn_id).abs).mul hg
  have hN : ContinuousOn (fun v => ‖(t - v) • F v‖) (Icc I.a I.b) :=
    ((continuousOn_const.sub continuousOn_id).smul hF).norm
  have hg0 : ∀ v ∈ Icc I.a I.b, 0 ≤ |t - v| * g v := fun v hv =>
    mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hFg v hv))
  have h1 : ‖stt_duh I back F t‖ ≤ ∫ x in uIoc (I.from' back) t, ‖(t - x) • F x‖ :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc
  have h2 : ∫ x in uIoc (I.from' back) t, ‖(t - x) • F x‖ ≤ ∫ x in uIoc (I.from' back) t, |t - x| * g x := by
    refine setIntegral_mono_on (hN.integrableOn_Icc.mono_set fun x hx => hsub x hx)
      ((hH.integrableOn_Icc).mono_set fun x hx => hsub x hx) measurableSet_uIoc fun x hx => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hFg x (hsub x hx)) (abs_nonneg _)
  have h3 : ∫ x in uIoc (I.from' back) t, |t - x| * g x ≤ ∫ x in Icc I.a I.b, |t - x| * g x :=
    setIntegral_mono_set (hH.integrableOn_Icc)
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => hg0 x hx))
      (ae_of_all _ fun x hx => hsub x hx)
  rw [stt_icc_eq ht.order]
  exact h1.trans (h2.trans h3)

/-- The integral of a function continuous in the parameter `t`, when the weight is bounded on the step. -/
theorem stt_conv_cont {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) {Cb : ℝ}
    (hCb : ∀ v ∈ Icc a b, |g v| ≤ Cb) :
    ContinuousOn (fun t => ∫ v in a..b, |t - v| * g v) (Icc a b) := by
  have hsub : uIoc a b ⊆ Icc a b := fun x hx => by
    have := uIoc_subset_uIcc hx
    rwa [uIcc_of_le hab] at this
  intro t0 ht0
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => (b - a) * Cb) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards with x
    exact ((continuous_const.sub continuous_id).abs.continuousOn.mul (hg.mono hsub)).aestronglyMeasurable
      measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with x hx
    refine ae_of_all _ fun v hv => ?_
    have hv' := hsub hv
    have hd : |x - v| ≤ b - a := abs_sub_le_iff.2 ⟨by linarith [hx.1, hv'.1, hx.2, hv'.2], by linarith [hx.1, hx.2, hv'.1, hv'.2]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul hd (hCb v hv') (abs_nonneg _) (sub_nonneg.2 hab)
  · refine ae_of_all _ fun v _ => ?_
    exact ((continuous_id.sub continuous_const).abs.mul continuous_const).continuousWithinAt

/-- Numerics: the polynomial losses are absorbed by `p h` with room `N^{-1/20}`. -/
theorem stt_numerics2 {N : ℕ} (hN : 2 ≤ N) :
    (N:ℝ) ^ (1 / 100 : ℝ) * powScale 1 N * scH N ≤ (N:ℝ) ^ (-(1 / 20 : ℝ)) * (likelihoodScale N * scH N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpS : powScale 1 N = (N:ℝ) ^ eta := by unfold powScale; simp
  have hp : likelihoodScale N = (N:ℝ) ^ (100315 * eta) := rfl
  have hh0 : 0 ≤ scH N := by unfold scH powScale; positivity
  have e1 : (N:ℝ) ^ (1 / 100 : ℝ) * powScale 1 N = (N:ℝ) ^ ((1 / 100 : ℝ) + eta) := by
    rw [hpS, Real.rpow_add hn]
  have e2 : (N:ℝ) ^ (-(1 / 20 : ℝ)) * likelihoodScale N = (N:ℝ) ^ (-(1 / 20 : ℝ) + 100315 * eta) := by
    rw [hp, Real.rpow_add hn]
  have key : (N:ℝ) ^ ((1 / 100 : ℝ) + eta) ≤ (N:ℝ) ^ (-(1 / 20 : ℝ) + 100315 * eta) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  calc (N:ℝ) ^ (1 / 100 : ℝ) * powScale 1 N * scH N = (N:ℝ) ^ ((1 / 100 : ℝ) + eta) * scH N := by rw [e1]
    _ ≤ (N:ℝ) ^ (-(1 / 20 : ℝ) + 100315 * eta) * scH N := mul_le_mul_of_nonneg_right key hh0
    _ = (N:ℝ) ^ (-(1 / 20 : ℝ)) * (likelihoodScale N * scH N) := by rw [← e2]; ring

/-- Restricting the sums of a nonnegative double sum to a smaller list, with the filter of the list. -/
theorem stt_sum_sub {N : ℕ} (P : Fin N → Fin N → Prop) [∀ i j, Decidable (P i j)] (f : Fin N → Fin N → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) {S S₀ : Finset (Fin N)} (hS : S ⊆ S₀) :
    ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (P i), f i j ≤ ∑ i ∈ S₀, ∑ j ∈ (S₀.erase i).filter (P i), f i j := by
  refine (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (erase_subset_erase i hS)) fun j _ _ => hf i j).trans ?_
  exact sum_le_sum_of_subset_of_nonneg hS fun i _ _ => sum_nonneg fun j _ => hf i j

end ChaosF.Proofs
