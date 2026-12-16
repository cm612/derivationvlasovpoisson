module

public import CoulombCutoff.Infra.VP.Apriori.Reduction
public import CoulombCutoff.Infra.VP.Transport
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# `eq:bounds` (A.I4.3--A.I4.5): helpers for the characteristic steps

Auxiliary to `BoundsParts/Stages.lean` (route in `harness/notes/A.I4.md`); no statement of the
paper is realised here. Three tools:

* the derivative of the Vlasov field `(x, v) ↦ (v, G(t, x))`: it is
  `vlasovLinConst + vlasovLinPart (∇G(t, x))`, with `‖vlasovLinConst‖, ‖vlasovLinPart‖ ≤ 1`;
* the self field with time clamped to `[a, b]` (`clampedSelfField`): it is continuous, bounded
  and locally Lipschitz uniformly in time, so it has a global measure-preserving flow, which agrees
  with the characteristics on `[a, b]²` by uniqueness (`IsVlasovCharacteristic.eq_of_clampedFlow`).
  This replaces the time-dependent hypotheses on `E` (which is not assumed `C¹` in `t`) by
  hypotheses on `[a, b]` only;
* monotonicity of the log-Lipschitz modulus `u (1 + |log u|)` (used for the Hölder flow).

Main declarations: `hasFDerivAt_vlasovField`, `clampedSelfField`, `mul_one_add_abs_log_le`,
`IsClassicalVPSolution.exists_clampedFlow`, `IsVlasovCharacteristic.eq_of_clampedFlow`,
`IsVlasovCharacteristic.measurableEmbedding`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-! ### The derivative of the Vlasov field -/

/-- Constant part `(x, v) ↦ (v, 0)` of the derivative of `vlasovField G t`. -/
noncomputable def vlasovLinConst : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.inl ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Pos Pos)

/-- Linear part `L ↦ ((x, v) ↦ (0, L x))` of the derivative of `vlasovField G t` as a function
of `L = ∇G(t, x)`. -/
noncomputable def vlasovLinPart : (Pos →L[ℝ] Pos) →L[ℝ] (Phase →L[ℝ] Phase) :=
  (ContinuousLinearMap.compL ℝ Phase Pos Phase (ContinuousLinearMap.inr ℝ Pos Pos)).comp
    ((ContinuousLinearMap.compL ℝ Phase Pos Pos).flip (ContinuousLinearMap.fst ℝ Pos Pos))

/-- `vlasovLinConst (x, v) = (v, 0)`. -/
theorem vlasovLinConst_apply (z : Phase) : vlasovLinConst z = (z.2, 0) := rfl

/-- `vlasovLinPart L (x, v) = (0, L x)`. -/
theorem vlasovLinPart_apply (L : Pos →L[ℝ] Pos) (z : Phase) : vlasovLinPart L z = (0, L z.1) :=
  rfl

/-- `‖vlasovLinConst‖ ≤ 1`. -/
theorem norm_vlasovLinConst_le : ‖vlasovLinConst‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [vlasovLinConst_apply, one_mul, Prod.norm_def, norm_zero]
  exact max_le (norm_snd_le z) (norm_nonneg _)

/-- `‖vlasovLinPart L‖ ≤ ‖L‖`. -/
theorem norm_vlasovLinPart_apply_le (L : Pos →L[ℝ] Pos) : ‖vlasovLinPart L‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  rw [vlasovLinPart_apply, Prod.norm_def, norm_zero]
  exact max_le (by positivity) ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _)))

/-- `‖vlasovLinPart‖ ≤ 1`. -/
theorem norm_vlasovLinPart_le : ‖vlasovLinPart‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    rw [one_mul]; exact norm_vlasovLinPart_apply_le L

/-- The derivative of the Vlasov field: `∇(v, G(t, x)) = vlasovLinConst + vlasovLinPart ∇G`. -/
theorem hasFDerivAt_vlasovField {G : ℝ → Pos → Pos} {t : ℝ} {z : Phase} {L : Pos →L[ℝ] Pos}
    (h : HasFDerivAt (G t) L z.1) :
    HasFDerivAt (vlasovField G t) (vlasovLinConst + vlasovLinPart L) z := by
  have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk
    (h.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z)))
  have e : vlasovLinConst + vlasovLinPart L =
      (ContinuousLinearMap.snd ℝ Pos Pos).prod (L.comp (ContinuousLinearMap.fst ℝ Pos Pos)) := by
    refine ContinuousLinearMap.ext fun w => ?_
    show (w.2, (0 : Pos)) + ((0 : Pos), L w.1) = (w.2, L w.1)
    simp
  rw [e]
  exact h1

/-- The derivative of the Vlasov field, as a function. -/
theorem fderiv_vlasovField_eq {G : ℝ → Pos → Pos} {t : ℝ} (h : Differentiable ℝ (G t)) :
    fderiv ℝ (vlasovField G t) =
      fun z => vlasovLinConst + vlasovLinPart (fderiv ℝ (G t) z.1) :=
  funext fun z => (hasFDerivAt_vlasovField (h z.1).hasFDerivAt).fderiv

/-- `‖∇(vlasovField G t)‖ ≤ 1 + ‖∇G‖`. -/
theorem norm_fderiv_vlasovField_le {G : ℝ → Pos → Pos} {t : ℝ} (h : Differentiable ℝ (G t))
    (z : Phase) : ‖fderiv ℝ (vlasovField G t) z‖ ≤ 1 + ‖fderiv ℝ (G t) z.1‖ := by
  rw [fderiv_vlasovField_eq h]
  exact (norm_add_le _ _).trans (add_le_add norm_vlasovLinConst_le (norm_vlasovLinPart_apply_le _))

/-- Second derivative of the Vlasov field: `∇²(v, G(t, x)) = vlasovLinPart ∘ ∇²G ∘ fst`. -/
theorem hasFDerivAt_fderiv_vlasovField {G : ℝ → Pos → Pos} {t : ℝ} (h : Differentiable ℝ (G t))
    {z : Phase} {L₂ : Pos →L[ℝ] Pos →L[ℝ] Pos} (h₂ : HasFDerivAt (fderiv ℝ (G t)) L₂ z.1) :
    HasFDerivAt (fderiv ℝ (vlasovField G t))
      (vlasovLinPart.comp (L₂.comp (ContinuousLinearMap.fst ℝ Pos Pos))) z := by
  rw [fderiv_vlasovField_eq h]
  have := (vlasovLinPart.hasFDerivAt).comp z (h₂.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z)))
  exact this.const_add vlasovLinConst

/-! ### The clamped self field -/

/-- The self field with time clamped to `[a, b]`: `E(max a (min b τ), x)`. -/
noncomputable def clampedSelfField (ω : ℝ) (f : ℝ → Phase → ℝ) (a b τ : ℝ) (x : Pos) : Pos :=
  selfField ω f (max a (min b τ)) x

/-- Clamping lands in `[a, b]`. -/
theorem clamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (τ : ℝ) : max a (min b τ) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-- Clamping fixes `[a, b]`. -/
theorem clamp_eq_self {a b τ : ℝ} (h : τ ∈ Icc a b) : max a (min b τ) = τ := by
  rw [min_eq_right h.2, max_eq_right h.1]

/-- The clamped field is the self field on `[a, b]`. -/
theorem clampedSelfField_eq {ω : ℝ} {f : ℝ → Phase → ℝ} {a b τ : ℝ} (h : τ ∈ Icc a b) :
    clampedSelfField ω f a b τ = selfField ω f τ := by
  funext x; rw [clampedSelfField, clamp_eq_self h]

section Clamped

variable {ω : ℝ} {f : ℝ → Phase → ℝ} {a b : ℝ}

/-- The clamped field is jointly continuous. -/
theorem IsClassicalVPSolution.continuous_clampedSelfField (hf : IsClassicalVPSolution ω f) :
    Continuous (fun p : ℝ × Pos => clampedSelfField ω f a b p.1 p.2) :=
  hf.field_continuous.comp ((by fun_prop : Continuous fun p : ℝ × Pos => max a (min b p.1)).prodMk
    continuous_snd)

/-- The clamped field is bounded. -/
theorem IsClassicalVPSolution.clampedSelfField_bounded (hf : IsClassicalVPSolution ω f)
    (hab : a ≤ b) : ∃ C : ℝ, ∀ τ x, ‖clampedSelfField ω f a b τ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.field_bounded (max |a| |b|)
  refine ⟨C, fun τ x => hC _ ?_ x⟩
  have h := clamp_mem_Icc hab τ
  constructor
  · have := neg_abs_le a; have := le_max_left |a| |b|; linarith [h.1]
  · have := le_abs_self b; have := le_max_right |a| |b|; linarith [h.2]

/-- The clamped field is Lipschitz on balls, uniformly in time. -/
theorem IsClassicalVPSolution.clampedSelfField_lipschitzOnBall (hf : IsClassicalVPSolution ω f)
    (hab : a ≤ b) (R : ℝ) : ∃ L : NNReal, ∀ τ,
      LipschitzOnWith L (clampedSelfField ω f a b τ) (Metric.closedBall 0 R) := by
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOn (max |a| |b|) R
  refine ⟨L, fun τ => ?_⟩
  have h := clamp_mem_Icc hab τ
  exact hL _ ⟨by have := neg_abs_le a; have := le_max_left |a| |b|; linarith [h.1],
    by have := le_abs_self b; have := le_max_right |a| |b|; linarith [h.2]⟩

/-- The clamped field has a global measure-preserving flow. -/
theorem IsClassicalVPSolution.exists_clampedFlow (hf : IsClassicalVPSolution ω f)
    (hab : a ≤ b) : ∃ ψ : ℝ → ℝ → Phase → Phase,
      IsTimeDepFlow (vlasovField (clampedSelfField ω f a b)) ψ ∧
        ∀ s t, MeasurePreserving (ψ s t) volume volume := by
  obtain ⟨ψ, hself, hderiv, -, -, hmp⟩ := exists_flow_of_bounded_lipschitzOnBall
    hf.continuous_clampedSelfField (hf.clampedSelfField_bounded hab)
    (hf.clampedSelfField_lipschitzOnBall hab)
  exact ⟨ψ, ⟨hself, hderiv⟩, hmp⟩

/-- The characteristics agree with any flow of the clamped field on `[a, b]²` (uniqueness for
the characteristic equation, `vlasov_solutions_eq_Icc`). -/
theorem IsVlasovCharacteristic.eq_of_clampedFlow (hf : IsClassicalVPSolution ω f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    {ψ : ℝ → ℝ → Phase → Phase} (hψ : IsTimeDepFlow (vlasovField (clampedSelfField ω f a b)) ψ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : φ s t = ψ s t := by
  funext z
  exact vlasov_solutions_eq_Icc hf (γ₁ := fun r => φ r t z) (γ₂ := fun r => ψ r t z)
    (c := a) (d := b) (a := t) (fun r _ => hφ.deriv t z r)
    (fun r hr => by
      have := hψ.deriv t z r
      have e : vlasovField (clampedSelfField ω f a b) r = vlasovField (selfField ω f) r := by
        funext w; simp only [vlasovField, clampedSelfField_eq hr]
      rwa [e] at this) ht
    (by simp only [hφ.self, hψ.self]) s hs

/-- The Vlasov field of the clamped field is jointly continuous. -/
theorem IsClassicalVPSolution.continuous_vlasovField_clamped (hf : IsClassicalVPSolution ω f) :
    Continuous (Function.uncurry (vlasovField (clampedSelfField ω f a b))) := by
  have : Continuous fun p : ℝ × Phase => clampedSelfField ω f a b p.1 p.2.1 :=
    hf.continuous_clampedSelfField.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  exact (continuous_snd.comp continuous_snd).prodMk this

/-- Each clamped field is differentiable. -/
theorem IsClassicalVPSolution.differentiable_clampedSelfField (hf : IsClassicalVPSolution ω f)
    (τ : ℝ) : Differentiable ℝ (clampedSelfField ω f a b τ) :=
  hf.field_differentiable _

/-- The Vlasov field of the clamped field is differentiable in `z`. -/
theorem IsClassicalVPSolution.differentiable_vlasovField_clamped (hf : IsClassicalVPSolution ω f)
    (τ : ℝ) : Differentiable ℝ (vlasovField (clampedSelfField ω f a b) τ) := fun z =>
  (hasFDerivAt_vlasovField
    ((hf.differentiable_clampedSelfField (a := a) (b := b) τ z.1).hasFDerivAt)).differentiableAt

/-- `∇ₓ` of the clamped field is jointly continuous. -/
theorem IsClassicalVPSolution.continuous_fderiv_clampedSelfField (hf : IsClassicalVPSolution ω f) :
    Continuous (fun p : ℝ × Pos => fderiv ℝ (clampedSelfField ω f a b p.1) p.2) :=
  hf.field_fderiv_continuous.comp
    ((by fun_prop : Continuous fun p : ℝ × Pos => max a (min b p.1)).prodMk continuous_snd)

/-- The derivative of the Vlasov field of the clamped field is jointly continuous. -/
theorem IsClassicalVPSolution.continuous_fderiv_vlasovField_clamped
    (hf : IsClassicalVPSolution ω f) :
    Continuous (fun p : ℝ × Phase =>
      fderiv ℝ (vlasovField (clampedSelfField ω f a b) p.1) p.2) := by
  have e : (fun p : ℝ × Phase => fderiv ℝ (vlasovField (clampedSelfField ω f a b) p.1) p.2) =
      fun p => vlasovLinConst + vlasovLinPart (fderiv ℝ (clampedSelfField ω f a b p.1) p.2.1) := by
    funext p; rw [fderiv_vlasovField_eq (hf.differentiable_clampedSelfField p.1)]
  rw [e]
  exact continuous_const.add (vlasovLinPart.continuous.comp
    (hf.continuous_fderiv_clampedSelfField.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))

end Clamped

/-- Each `φ s t` is a measurable embedding (a homeomorphism with inverse `φ t s`). -/
theorem IsVlasovCharacteristic.measurableEmbedding {ω : ℝ} (hω : ω = 1 ∨ ω = -1)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (s t : ℝ) : MeasurableEmbedding (φ s t) := by
  have hcont : ∀ a b, Continuous (φ a b) := fun a b =>
    (IsVlasovCharacteristic.continuous hω hf h).comp
      (by fun_prop : Continuous fun z : Phase => (a, b, z))
  have hinv : ∀ a b z, φ b a (φ a b z) = z := fun a b z => by
    rw [IsVlasovCharacteristic.comp hω hf h b a b z, h.self]
  let e : Phase ≃ₜ Phase :=
    { toFun := φ s t, invFun := φ t s, left_inv := hinv s t, right_inv := hinv t s,
      continuous_toFun := hcont s t, continuous_invFun := hcont t s }
  exact e.measurableEmbedding

/-! ### The log-Lipschitz modulus -/

/-- The log-Lipschitz modulus `u ↦ u (1 + |log u|)` is monotone on `[0, ∞)` (its derivative is
`-log u ≥ 0` on `(0, 1)` and `2 + log u > 0` on `(1, ∞)`). -/
theorem mul_one_add_abs_log_le {u d : ℝ} (hu : 0 ≤ u) (hud : u ≤ d) :
    u * (1 + |Real.log u|) ≤ d * (1 + |Real.log d|) := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [zero_mul]; have hd : 0 ≤ d := hud; positivity
  have hd : 0 < d := hu.trans_le hud
  have key : u * Real.log d - u * Real.log u ≤ d - u := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hd hu)
    rw [Real.log_div hd.ne' hu.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hu.le
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hu.ne'] at h2
    linarith
  rcases le_total 1 u with h1 | h1
  · have hlu : 0 ≤ Real.log u := Real.log_nonneg h1
    have hld : Real.log u ≤ Real.log d := Real.log_le_log hu hud
    rw [abs_of_nonneg hlu, abs_of_nonneg (hlu.trans hld)]
    exact mul_le_mul hud (by linarith) (by linarith) hd.le
  · have hlu : Real.log u ≤ 0 := Real.log_nonpos hu.le h1
    rw [abs_of_nonpos hlu]
    rcases le_total 1 d with h2 | h2
    · have hld : 0 ≤ Real.log d := Real.log_nonneg h2
      rw [abs_of_nonneg hld]
      nlinarith [mul_nonneg hu.le hld, mul_nonneg hd.le hld]
    · have hld : Real.log d ≤ 0 := Real.log_nonpos hd.le h2
      rw [abs_of_nonpos hld]
      nlinarith [mul_le_mul_of_nonpos_right hud hld]

end CoulombCutoff
