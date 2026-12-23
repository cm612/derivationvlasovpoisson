module

public import CoulombCutoff.Infra.Flow.Dependence
public import CoulombCutoff.Infra.Flow.TimeDependent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Differentiability of the flow and the variation equation

Infrastructure I1, node A.I1.5 (PLAN §3). Realises the variation equation used in rev4 L279-295
("The variation equation now gives uniform `C^α` bounds on the flow derivatives") and R4.4.3,
R4.4.17a (`∂_v x_s = s (Id + O(s²))`, the free-streaming expansion of the Vlasov flow).
Lean form: for a jointly `C¹` field with `‖∇_x F‖ ≤ K`, `x ↦ φ t s x` is differentiable and
`D(r) = ∇φ_{r,s}(x)` solves `Ḋ = (∇F)(r, φ_{r,s}x) D`, `D(s) = Id`. For the Vlasov field
`(v, G(t,x))` with `‖∇G‖ ≤ L`: `‖∂_v x_{t₀+s} - s Id‖ ≤ L |s|³` whenever `L s² ≤ 1`
(constant derived by Gronwall-type bootstrap; both Picard iterates stay within `4/3` of free
streaming).

Main declarations: `flow_differentiableAt`, `flow_fderiv_self`, `flow_fderiv_hasDerivAt`,
`dvFlow_approx`.
-/

@[expose] public section

namespace CoulombCutoff

open Set

section Aux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma gronwallBound_zero_le {K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound 0 K ε x ≤ ε * x * Real.exp (K * x) := by
  unfold gronwallBound
  split_ifs with h
  · simp [h]
  · have hKp : 0 < K := lt_of_le_of_ne hK (Ne.symm h)
    have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have h3 := Real.add_one_le_exp (-(K * x))
      have h2 : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (K * x)]
    have h4 : ε / K * (Real.exp (K * x) - 1) ≤ ε / K * (K * x * Real.exp (K * x)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : ε / K * (K * x * Real.exp (K * x)) = ε * x * Real.exp (K * x) := by
      field_simp
    simpa [h5] using h4

lemma gronwallBound_eps_zero (δ K x : ℝ) : gronwallBound δ K 0 x = δ * Real.exp (K * x) := by
  unfold gronwallBound
  split_ifs with h
  · simp [h]
  · simp

/-- Two-sided Gronwall bound for a solution of a differential inequality starting from zero. -/
lemma norm_le_gronwall_two_sided {w w' : ℝ → E} (hw : ∀ t, HasDerivAt w (w' t) t) {K ε a b : ℝ}
    (hbound : ∀ t ∈ uIcc a b, ‖w' t‖ ≤ K * ‖w t‖ + ε) (h0 : w a = 0) (hK : 0 ≤ K)
    (hε : 0 ≤ ε) : ‖w b‖ ≤ ε * |b - a| * Real.exp (K * |b - a|) := by
  rcases le_total a b with hab | hab
  · have := norm_le_gronwallBound_of_norm_deriv_right_le (f := w) (f' := w') (δ := 0) (K := K)
      (ε := ε) (a := a) (b := b) (fun t _ => (hw t).continuousAt.continuousWithinAt)
      (fun t _ => (hw t).hasDerivWithinAt) (by simp [h0])
      (fun t ht => hbound t (by rw [uIcc_of_le hab]; exact Ico_subset_Icc_self ht)) b
      ⟨hab, le_rfl⟩
    rw [abs_of_nonneg (sub_nonneg.2 hab)]
    exact this.trans (gronwallBound_zero_le hK hε (sub_nonneg.2 hab))
  · have := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => w (-t))
      (f' := fun t => -w' (-t)) (δ := 0) (K := K) (ε := ε) (a := -a) (b := -b)
      (fun t _ => by
        have := (hw (-t)).scomp t (hasDerivAt_neg t)
        exact this.continuousAt.continuousWithinAt)
      (fun t _ => by
        have := (hw (-t)).scomp t (hasDerivAt_neg t)
        simpa [Function.comp_def] using this.hasDerivWithinAt)
      (by simp [h0])
      (fun t ht => by
        have := hbound (-t) (by
          rw [uIcc_of_ge hab]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        simpa using this) (-b) ⟨by linarith, le_rfl⟩
    rw [abs_of_nonpos (sub_nonpos.2 hab)]
    have h2 := this.trans (gronwallBound_zero_le hK hε (x := -b - -a) (by linarith))
    simpa [show -b - -a = -(b - a) by ring, neg_neg] using h2


lemma norm_le_of_deriv_bound {f f' : ℝ → E} {B B' : ℝ → ℝ} {s : ℝ}
    (hf : ∀ τ, HasDerivAt f (f' τ) τ) (hB : ∀ τ, HasDerivAt B (B' τ) τ) (h0 : ‖f 0‖ ≤ B 0)
    (hbound : ∀ τ ∈ Icc 0 s, ‖f' τ‖ ≤ B' τ) : ∀ τ ∈ Icc 0 s, ‖f τ‖ ≤ B τ :=
  fun _ hτ => image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun τ _ => (hf τ).continuousAt.continuousWithinAt) (fun τ _ => (hf τ).hasDerivWithinAt)
    h0 hB (fun τ hτ => hbound τ ⟨hτ.1, hτ.2.le⟩) hτ

/-- Second order expansion for the system `a' = b`, `b' = M a` from time `0`, forward. -/
lemma second_order_approx_zero {L : ℝ} {a b : ℝ → E} {M : ℝ → E →L[ℝ] E} {w : E}
    (ha : ∀ τ, HasDerivAt a (b τ) τ) (hb : ∀ τ, HasDerivAt b (M τ (a τ)) τ)
    (hM : ∀ τ, ‖M τ‖ ≤ L) (ha0 : a 0 = 0) (hb0 : b 0 = w) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : L * s ^ 2 ≤ 1) : ‖a s - s • w‖ ≤ L * s ^ 3 * ‖w‖ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hM 0)
  set lam : ℝ := Real.sqrt L with hlam
  have hlam0 : 0 ≤ lam := Real.sqrt_nonneg _
  have hlam2 : lam * lam = L := Real.mul_self_sqrt hL0
  have hls : lam * s ≤ 1 := by
    have : (lam * s) ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hlam0 hs0]
  have hMa : ∀ τ, ‖M τ (a τ)‖ ≤ L * ‖a τ‖ := fun τ =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM τ) (norm_nonneg _))
  -- Gronwall for `z = (lam • a, b)`
  set z : ℝ → E × E := fun τ => (lam • a τ, b τ) with hz
  have hzd : ∀ τ, HasDerivAt z (lam • b τ, M τ (a τ)) τ := fun τ =>
    ((ha τ).const_smul lam).prodMk (hb τ)
  have hzb : ∀ τ ∈ Ico 0 s, ‖((lam • b τ, M τ (a τ)) : E × E)‖ ≤ lam * ‖z τ‖ + 0 := by
    intro τ _
    have h1 : ‖b τ‖ ≤ ‖z τ‖ := by simp only [hz, Prod.norm_def]; exact le_max_right _ _
    have h2 : ‖lam • a τ‖ ≤ ‖z τ‖ := by simp only [hz, Prod.norm_def]; exact le_max_left _ _
    rw [add_zero, Prod.norm_def]
    refine max_le ?_ ?_
    · simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam0]
      exact mul_le_mul_of_nonneg_left h1 hlam0
    · calc ‖M τ (a τ)‖ ≤ L * ‖a τ‖ := hMa τ
        _ = lam * ‖lam • a τ‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam0]; rw [← hlam2]; ring
        _ ≤ lam * ‖z τ‖ := mul_le_mul_of_nonneg_left h2 hlam0
  have hz0 : ‖z 0‖ ≤ ‖w‖ := by
    simp [hz, ha0, hb0, Prod.norm_def]
  have hzG := norm_le_gronwallBound_of_norm_deriv_right_le (f := z) (f' := fun τ => (lam • b τ, M τ (a τ)))
    (δ := ‖w‖) (K := lam) (ε := 0) (a := 0) (b := s)
    (fun τ _ => (hzd τ).continuousAt.continuousWithinAt) (fun τ _ => (hzd τ).hasDerivWithinAt)
    hz0 hzb
  have hbb : ∀ τ ∈ Icc 0 s, ‖b τ‖ ≤ 3 * ‖w‖ := by
    intro τ hτ
    have h1 := hzG τ hτ
    rw [gronwallBound_eps_zero, sub_zero] at h1
    have h2 : Real.exp (lam * τ) ≤ 3 := by
      calc Real.exp (lam * τ) ≤ Real.exp 1 :=
            Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left hτ.2 hlam0).trans hls)
        _ ≤ 3 := by exact Real.exp_one_lt_three.le
    have h3 : ‖b τ‖ ≤ ‖z τ‖ := by simp only [hz, Prod.norm_def]; exact le_max_right _ _
    calc ‖b τ‖ ≤ ‖z τ‖ := h3
      _ ≤ ‖w‖ * Real.exp (lam * τ) := h1
      _ ≤ ‖w‖ * 3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = 3 * ‖w‖ := by ring
  -- first bootstrap: `‖a τ‖ ≤ 3 ‖w‖ τ`
  have haa : ∀ τ ∈ Icc 0 s, ‖a τ‖ ≤ 3 * ‖w‖ * τ :=
    norm_le_of_deriv_bound (B := fun τ => 3 * ‖w‖ * τ) (B' := fun _ => 3 * ‖w‖) ha
      (fun τ => by simpa using (hasDerivAt_id τ).const_mul (3 * ‖w‖)) (by simp [ha0]) hbb
  -- `‖b τ - w‖ ≤ (3/2) L ‖w‖ τ²`
  have hqq : ∀ τ ∈ Icc 0 s, ‖b τ - w‖ ≤ 3 / 2 * L * ‖w‖ * τ ^ 2 :=
    norm_le_of_deriv_bound (f := fun τ => b τ - w) (f' := fun τ => M τ (a τ))
      (B := fun τ => 3 / 2 * L * ‖w‖ * τ ^ 2) (B' := fun τ => 3 * L * ‖w‖ * τ)
      (fun τ => (hb τ).sub_const w)
      (fun τ => by
        have := (hasDerivAt_pow 2 τ).const_mul (3 / 2 * L * ‖w‖)
        convert this using 1; push_cast; ring)
      (by simp [hb0]) (fun τ hτ => by
        refine (hMa τ).trans ?_
        calc L * ‖a τ‖ ≤ L * (3 * ‖w‖ * τ) := mul_le_mul_of_nonneg_left (haa τ hτ) hL0
          _ = 3 * L * ‖w‖ * τ := by ring)
  have hpp : ∀ τ ∈ Icc 0 s, ‖a τ - τ • w‖ ≤ L / 2 * ‖w‖ * τ ^ 3 :=
    norm_le_of_deriv_bound (f := fun τ => a τ - τ • w) (f' := fun τ => b τ - w)
      (B := fun τ => L / 2 * ‖w‖ * τ ^ 3) (B' := fun τ => 3 / 2 * L * ‖w‖ * τ ^ 2)
      (fun τ => by
        have := (ha τ).sub ((hasDerivAt_id τ).smul_const w)
        simp only [one_smul, id] at this
        exact this)
      (fun τ => by
        have := (hasDerivAt_pow 3 τ).const_mul (L / 2 * ‖w‖)
        convert this using 1; push_cast; ring)
      (by simp [ha0]) (fun τ hτ => hqq τ hτ)
  have := hpp s ⟨hs0, le_rfl⟩
  refine this.trans ?_
  have h3 : 0 ≤ s ^ 3 * ‖w‖ := by positivity
  nlinarith

/-- Second order expansion for `a' = b`, `b' = M a` from time `t₀`, for `L s² ≤ 1`. -/
lemma second_order_approx {L : ℝ} {a b : ℝ → E} {M : ℝ → E →L[ℝ] E} {w : E} {t₀ : ℝ}
    (ha : ∀ τ, HasDerivAt a (b τ) τ) (hb : ∀ τ, HasDerivAt b (M τ (a τ)) τ)
    (hM : ∀ τ, ‖M τ‖ ≤ L) (ha0 : a t₀ = 0) (hb0 : b t₀ = w) {s : ℝ}
    (hs : L * s ^ 2 ≤ 1) : ‖a (t₀ + s) - s • w‖ ≤ L * |s| ^ 3 * ‖w‖ := by
  rcases le_total 0 s with h0 | h0
  · rw [abs_of_nonneg h0]
    exact second_order_approx_zero (a := fun τ => a (t₀ + τ)) (b := fun τ => b (t₀ + τ))
      (M := fun τ => M (t₀ + τ)) (fun τ => (ha (t₀ + τ)).comp_const_add t₀ τ)
      (fun τ => (hb (t₀ + τ)).comp_const_add t₀ τ) (fun τ => hM _) (by simpa using ha0)
      (by simpa using hb0) h0 hs
  · rw [abs_of_nonpos h0]
    have := second_order_approx_zero (a := fun τ => a (t₀ - τ)) (b := fun τ => -b (t₀ - τ))
      (M := fun τ => M (t₀ - τ)) (w := -w)
      (fun τ => by simpa using (ha (t₀ - τ)).comp_const_sub t₀ τ)
      (fun τ => by
        have := ((hb (t₀ - τ)).comp_const_sub t₀ τ).neg
        simp only [neg_neg] at this
        exact this)
      (fun τ => hM _) (by simpa using ha0) (by simpa using hb0) (s := -s) (by linarith)
      (by simpa using hs)
    have e1 : t₀ - -s = t₀ + s := by ring
    rw [e1, neg_smul_neg, norm_neg] at this
    exact this

end Aux

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The partial derivative `∇_x F(r, x)` of a jointly `C¹` field is jointly continuous. -/
lemma continuous_fderiv_field {F : ℝ → E → E} (hF1 : ContDiff ℝ 1 (Function.uncurry F)) :
    Continuous (fun p : ℝ × E => fderiv ℝ (F p.1) p.2) := by
  have hc : Continuous (fderiv ℝ (Function.uncurry F)) := hF1.continuous_fderiv one_ne_zero
  have h : ∀ p : ℝ × E, fderiv ℝ (F p.1) p.2 =
      (fderiv ℝ (Function.uncurry F) p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    intro p
    have h1 : HasFDerivAt (fun y : E => (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 :=
      hasFDerivAt_prodMk_right p.1 p.2
    have h2 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) p) p :=
      ((hF1.differentiable one_ne_zero) p).hasFDerivAt
    exact (h2.comp p.2 h1).fderiv
  simp_rw [h]
  exact hc.clm_comp continuous_const

lemma contDiff_slice {F : ℝ → E → E} (hF1 : ContDiff ℝ 1 (Function.uncurry F)) (t : ℝ) :
    ContDiff ℝ 1 (F t) :=
  hF1.comp (contDiff_const.prodMk contDiff_id)

/-- Uniform (in `t ∈ I`, `I` compact) first order Taylor remainder bound along a continuous
curve. -/
lemma exists_uniform_taylor {F : ℝ → E → E} (hF1 : ContDiff ℝ 1 (Function.uncurry F))
    {y₀ : ℝ → E} (hy₀ : Continuous y₀) {I : Set ℝ} (hI : IsCompact I) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t ∈ I, ∀ y, ‖y - y₀ t‖ ≤ δ →
      ‖F t y - F t (y₀ t) - fderiv ℝ (F t) (y₀ t) (y - y₀ t)‖ ≤ η * ‖y - y₀ t‖ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hS : IsCompact ((fun t => (t, y₀ t)) '' I) := hI.image (continuous_id.prodMk hy₀)
  have hS' : IsCompact (Metric.cthickening 1 ((fun t => (t, y₀ t)) '' I)) := hS.cthickening
  have hUC := hS'.uniformContinuousOn_of_continuous (continuous_fderiv_field hF1).continuousOn
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.uniformContinuousOn_iff.1 hUC η hη
  refine ⟨min (δ₀ / 2) 1, by positivity, fun t ht y hy => ?_⟩
  set δ := min (δ₀ / 2) 1 with hδdef
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ2 : δ ≤ δ₀ / 2 := min_le_left _ _
  have hmem : ∀ z ∈ Metric.closedBall (y₀ t) δ, ‖fderiv ℝ (F t) z - fderiv ℝ (F t) (y₀ t)‖ ≤ η := by
    intro z hz
    have hz' : dist z (y₀ t) ≤ δ := Metric.mem_closedBall.1 hz
    have hd : dist ((t, z) : ℝ × E) (t, y₀ t) ≤ δ := by
      rw [Prod.dist_eq]; simp only [dist_self]
      exact max_le (by positivity) hz'
    have h1 : ((t, z) : ℝ × E) ∈ Metric.cthickening 1 ((fun t => (t, y₀ t)) '' I) :=
      Metric.mem_cthickening_of_dist_le _ (t, y₀ t) 1 _ ⟨t, ht, rfl⟩ (hd.trans hδ1)
    have h2 : ((t, y₀ t) : ℝ × E) ∈ Metric.cthickening 1 ((fun t => (t, y₀ t)) '' I) :=
      Metric.self_subset_cthickening _ ⟨t, ht, rfl⟩
    have := hδ _ h1 _ h2 (lt_of_le_of_lt hd (by linarith))
    rw [dist_eq_norm] at this
    exact this.le
  have hdiff : ∀ z, DifferentiableAt ℝ (F t) z := fun z =>
    ((contDiff_slice hF1 t).differentiable one_ne_zero) z
  set A := fderiv ℝ (F t) (y₀ t) with hA
  have hg : ∀ z, HasFDerivAt (fun z => F t z - A z) (fderiv ℝ (F t) z - A) z := fun z =>
    (hdiff z).hasFDerivAt.sub A.hasFDerivAt
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun z => F t z - A z)
    (s := Metric.closedBall (y₀ t) δ) (C := η) (x := y₀ t) (y := y)
    (fun z _ => (hg z).differentiableAt)
    (fun z hz => by rw [(hg z).fderiv]; exact hmem z hz)
    (convex_closedBall _ _) (Metric.mem_closedBall_self (by positivity))
    (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hy)
  have e : F t y - A y - (F t (y₀ t) - A (y₀ t)) = F t y - F t (y₀ t) - A (y - y₀ t) := by
    rw [map_sub]; abel
  rw [e] at this
  exact this


lemma lipschitz_of_fderiv_bound {K : NNReal} {F : ℝ → E → E}
    (hF1 : ContDiff ℝ 1 (Function.uncurry F)) (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) (t : ℝ) :
    LipschitzWith K (F t) :=
  lipschitzWith_of_nnNorm_fderiv_le ((contDiff_slice hF1 t).differentiable one_ne_zero)
    (fun x => by exact_mod_cast hK t x)

/-- Given a solution `D` of the variation equation, `D r` is the Fréchet derivative of `φ r s`. -/
lemma hasFDerivAt_of_variation {K : NNReal} {F : ℝ → E → E}
    (hF1 : ContDiff ℝ 1 (Function.uncurry F)) (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K)
    {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (s : ℝ) (x : E) {D : ℝ → E →L[ℝ] E}
    (hD0 : D s = ContinuousLinearMap.id ℝ E)
    (hD : ∀ r, HasDerivAt D ((fderiv ℝ (F r) (φ r s x)).comp (D r)) r) (r : ℝ) :
    HasFDerivAt (φ r s) (D r) x := by
  have hLip := lipschitz_of_fderiv_bound hF1 hK
  have hy0 : Continuous fun r => φ r s x :=
    continuous_iff_continuousAt.2 fun r => (hφ.deriv s x r).continuousAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set T : ℝ := |r - s| with hT
  have hT0 : 0 ≤ T := abs_nonneg _
  set c' : ℝ := Real.exp (K * T) with hc'
  have hc'0 : 0 < c' := Real.exp_pos _
  set η : ℝ := c / ((T + 1) * (c' * c')) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hTaylor⟩ := exists_uniform_taylor hF1 hy0 (isCompact_uIcc (a := s) (b := r)) hη0
  filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < δ / c' by positivity)] with h hh
  have hh' : ‖h‖ < δ / c' := by simpa using hh
  have hh'' : c' * ‖h‖ ≤ δ := by
    have := (lt_div_iff₀ hc'0).1 hh'
    nlinarith
  set w : ℝ → E := fun t => φ t s (x + h) - φ t s x - D t h with hw
  set w' : ℝ → E := fun t => F t (φ t s (x + h)) - F t (φ t s x) -
    fderiv ℝ (F t) (φ t s x) (D t h) with hw'
  have hwd : ∀ t, HasDerivAt w (w' t) t := by
    intro t
    have h1 := hφ.deriv s (x + h) t
    have h2 := hφ.deriv s x t
    have h3 : HasDerivAt (fun t => D t h) (fderiv ℝ (F t) (φ t s x) (D t h)) t :=
      ((ContinuousLinearMap.apply ℝ E h).hasFDerivAt.comp_hasDerivAt t (hD t))
    exact (h1.sub h2).sub h3
  have hw0 : w s = 0 := by simp [hw, hφ.self, hD0]
  have key := norm_le_gronwall_two_sided hwd (K := K) (ε := η * c' * ‖h‖) (a := s) (b := r)
    (fun t ht => by
      have hts : |t - s| ≤ T := by
        have := Set.abs_sub_left_of_mem_uIcc ht
        simpa [hT] using this
      have hdist : ‖φ t s (x + h) - φ t s x‖ ≤ c' * ‖h‖ := by
        have := timedepFlow_lipschitz_in_initial hLip hφ t s (x + h) x
        simp only [add_sub_cancel_left] at this
        refine this.trans ?_
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts K.2))
          (norm_nonneg _)
      have hdist' : ‖φ t s (x + h) - φ t s x‖ ≤ δ := hdist.trans hh''
      have hρ := hTaylor t ht (φ t s (x + h)) (by simpa using hdist')
      have hAK : ‖fderiv ℝ (F t) (φ t s x)‖ ≤ K := hK t _
      have e : w' t = fderiv ℝ (F t) (φ t s x) (w t) +
          (F t (φ t s (x + h)) - F t (φ t s x) -
            fderiv ℝ (F t) (φ t s x) (φ t s (x + h) - φ t s x)) := by
        simp only [hw', hw, map_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hAK (norm_nonneg _))
      · refine hρ.trans ?_
        calc η * ‖φ t s (x + h) - φ t s x‖ ≤ η * (c' * ‖h‖) := by gcongr
          _ = η * c' * ‖h‖ := by ring)
    hw0 K.2 (by positivity)
  have : ‖w r‖ ≤ c * ‖h‖ := by
    refine key.trans ?_
    rw [← hT]
    have e1 : η * c' * ‖h‖ * T * c' = (η * (c' * c')) * T * ‖h‖ := by ring
    have e2 : η * (c' * c') * (T + 1) = c := by
      rw [hη]; field_simp
    calc η * c' * ‖h‖ * T * Real.exp (K * T) = (η * (c' * c')) * T * ‖h‖ := by rw [← hc']; ring
      _ ≤ (η * (c' * c')) * (T + 1) * ‖h‖ := by gcongr; linarith
      _ = c * ‖h‖ := by rw [e2]
  simpa [hw] using this

/-- Existence of the derivative of the flow in the initial point, as the solution of the
variation equation. -/
theorem flow_hasFDerivAt_variation {K : NNReal} {F : ℝ → E → E}
    (hF1 : ContDiff ℝ 1 (Function.uncurry F)) (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K)
    {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (s : ℝ) (x : E) :
    ∃ D : ℝ → E →L[ℝ] E, D s = ContinuousLinearMap.id ℝ E ∧
      (∀ r, HasDerivAt D ((fderiv ℝ (F r) (φ r s x)).comp (D r)) r) ∧
      ∀ r, HasFDerivAt (φ r s) (D r) x := by
  have hy0 : Continuous fun r => φ r s x :=
    continuous_iff_continuousAt.2 fun r => (hφ.deriv s x r).continuousAt
  have hA : Continuous fun r => fderiv ℝ (F r) (φ r s x) :=
    (continuous_fderiv_field hF1).comp (continuous_id.prodMk hy0)
  obtain ⟨D, hD0, hD⟩ := exists_global_solution (E := E →L[ℝ] E) (K := K)
    (F := fun r D => (fderiv ℝ (F r) (φ r s x)).comp D)
    ((hA.comp continuous_fst).clm_comp continuous_snd)
    (fun r => LipschitzWith.of_dist_le_mul fun D D' => by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hK r _) (norm_nonneg _))) s (ContinuousLinearMap.id ℝ E)
  exact ⟨D, hD0, hD, hasFDerivAt_of_variation hF1 hK hφ s x hD0 hD⟩

/-- A.I1.5 (E4): the two-parameter flow of a jointly `C¹` field with bounded spatial derivative
is differentiable in the initial point. -/
theorem flow_differentiableAt {K : NNReal} {F : ℝ → E → E}
    (hF1 : ContDiff ℝ 1 (Function.uncurry F)) (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K)
    {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (t s : ℝ) (x : E) :
    DifferentiableAt ℝ (φ t s) x := by
  obtain ⟨D, -, -, h⟩ := flow_hasFDerivAt_variation hF1 hK hφ s x
  exact (h t).differentiableAt

/-- A.I1.5: `∇φ_{s,s}(x) = Id`. -/
theorem flow_fderiv_self {F : ℝ → E → E} {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (s : ℝ) (x : E) : fderiv ℝ (φ s s) x = ContinuousLinearMap.id ℝ E := by
  have : φ s s = id := funext (hφ.self s)
  rw [this]; exact fderiv_id

/-- A.I1.5 (variation equation): `d/dr ∇φ_{r,s}(x) = (∇F)(r, φ_{r,s} x) ∘ ∇φ_{r,s}(x)`. -/
theorem flow_fderiv_hasDerivAt {K : NNReal} {F : ℝ → E → E}
    (hF1 : ContDiff ℝ 1 (Function.uncurry F)) (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K)
    {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (s : ℝ) (x : E) (r : ℝ) :
    HasDerivAt (fun r' => fderiv ℝ (φ r' s) x)
      ((fderiv ℝ (F r) (φ r s x)).comp (fderiv ℝ (φ r s) x)) r := by
  obtain ⟨D, -, hD, h⟩ := flow_hasFDerivAt_variation hF1 hK hφ s x
  have e : (fun r' => fderiv ℝ (φ r' s) x) = D := funext fun r' => (h r').fderiv
  rw [e, (h r).fderiv]
  exact hD r

end General

/-- The derivative of the Vlasov field `(x, v) ↦ (v, G(t, x))`. -/
lemma fderiv_vlasovField {G : ℝ → Pos → Pos} (hG1 : ContDiff ℝ 1 (fun p : ℝ × Pos => G p.1 p.2))
    (t : ℝ) (z : Phase) :
    fderiv ℝ (vlasovField G t) z = (ContinuousLinearMap.snd ℝ Pos Pos).prod
      ((fderiv ℝ (G t) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) := by
  have hd : DifferentiableAt ℝ (G t) z.1 :=
    ((hG1.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ 1 (G t)).differentiable
      one_ne_zero) _
  exact ((hasFDerivAt_snd).prodMk (hd.hasFDerivAt.comp z hasFDerivAt_fst)).fderiv

/-- A.I1.5 (R4.4.3, R4.4.17a): for the Vlasov flow of `(v, G(t, x))` with `G` jointly `C¹` and
`‖∇_x G‖ ≤ L`, the derivative of the position at time `t₀ + s` with respect to the initial
velocity at time `t₀` is `s Id` up to `L |s|³`, provided `L s² ≤ 1`. -/
theorem dvFlow_approx {L : ℝ} {G : ℝ → Pos → Pos}
    (hG1 : ContDiff ℝ 1 (fun p : ℝ × Pos => G p.1 p.2)) (hL : ∀ t x, ‖fderiv ℝ (G t) x‖ ≤ L)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsTimeDepFlow (vlasovField G) φ) (t₀ s : ℝ)
    (hs : L * s ^ 2 ≤ 1) (z : Phase) :
    ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp
        ((fderiv ℝ (φ (t₀ + s) t₀) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))
      - s • ContinuousLinearMap.id ℝ Pos‖ ≤ L * |s| ^ 3 := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 0)
  have hF1 : ContDiff ℝ 1 (Function.uncurry (vlasovField G)) :=
    (contDiff_snd.comp contDiff_snd).prodMk
      (hG1.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  have hK : ∀ t y, ‖fderiv ℝ (vlasovField G t) y‖ ≤ ((Real.toNNReal (max 1 L) : NNReal) : ℝ) := by
    intro t y
    rw [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left _ _)), fderiv_vlasovField hG1]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left _ _))
      (fun p => ?_)
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
    simp only [ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst']
    have h1 : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have h2 : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    refine max_le ?_ ?_
    · exact h1.trans (by nlinarith [norm_nonneg p, le_max_left 1 L])
    · calc ‖(fderiv ℝ (G t) y.1) p.1‖ ≤ ‖fderiv ℝ (G t) y.1‖ * ‖p.1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ L * ‖p‖ := mul_le_mul (hL _ _) h2 (norm_nonneg _) hL0
        _ ≤ max 1 L * ‖p‖ := by gcongr; exact le_max_right _ _
  obtain ⟨D, hD0, hD, hDF⟩ := flow_hasFDerivAt_variation hF1 hK hφ t₀ z
  have hfd : fderiv ℝ (φ (t₀ + s) t₀) z = D (t₀ + s) := (hDF _).fderiv
  rw [hfd]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
  show ‖(D (t₀ + s) ((0 : Pos), w)).1 - s • w‖ ≤ L * |s| ^ 3 * ‖w‖
  set u : ℝ → Phase := fun r => D r (0, w) with hu
  have hud : ∀ r, HasDerivAt u ((fderiv ℝ (vlasovField G r) (φ r t₀ z)) (u r)) r := fun r => by
    have := (ContinuousLinearMap.apply ℝ Phase ((0 : Pos), w)).hasFDerivAt.comp_hasDerivAt r (hD r)
    exact this
  have hA : ∀ r p, (fderiv ℝ (vlasovField G r) (φ r t₀ z)) p =
      (p.2, (fderiv ℝ (G r) (φ r t₀ z).1) p.1) := by
    intro r p
    rw [fderiv_vlasovField hG1]
    rfl
  have ha : ∀ τ, HasDerivAt (fun r => (u r).1) (u τ).2 τ := fun τ => by
    have := (hud τ).fst
    rwa [hA] at this
  have hb : ∀ τ, HasDerivAt (fun r => (u r).2)
      ((fderiv ℝ (G τ) (φ τ t₀ z).1) (u τ).1) τ := fun τ => by
    have := (hud τ).snd
    rwa [hA] at this
  have key := second_order_approx (E := Pos) (L := L) (a := fun r => (u r).1)
    (b := fun r => (u r).2) (M := fun τ => fderiv ℝ (G τ) (φ τ t₀ z).1) (w := w) (t₀ := t₀)
    ha hb (fun τ => hL _ _) (by simp [hu, hD0]) (by simp [hu, hD0]) hs
  simpa [hu] using key.trans_eq (by ring)

end CoulombCutoff
