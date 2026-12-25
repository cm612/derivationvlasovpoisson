module

public import ChaosF.Final.Proofs.ThpLoc7

/-! # Job T2d, part 5: classical solution, gradient tail bound, and `thp_local_existence_uniform`.

* `IsLEClass'.isClassicalVPSolutionOn'`: Part A `IsLEClass.isClassicalVPSolutionOn` (renamed).
* `IsLEClass'.grad_le'`: `‖Df_t(z)‖ ≤ B e^{-c|z_v|}`, from the chain rule
  `Df_t = Df_in(φ) ∘ Dφ_{0,τ}`, `‖Dφ_{0,τ}‖ ≤ e^{K δ}` (`flow_fderiv_continuous_bound`) and the
  velocity displacement `|φ_v - z_v| ≤ 1`. Replaces Part A `IsLEClass.grad_log_bdd`.
* `thp_local_existence_uniform` (statement of `ThpLoc2`, now proved). -/

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology

/-- The fixed point is a classical solution on `(-δ, δ)` (P13, M, ~150 lines). Hint: `E` is
jointly continuous, `C¹` in `x`, `∇E` jointly continuous and bounded (`continuous_selfField'`,
`selfField_bounds'`, `continuous_fderiv_selfField'`), hence so is `vlasovField E`
(`hasFDerivAt_vlasovField`, `norm_fderiv_vlasovField_le`); `hasFDerivAt_timedepFlow_initial`
gives `(t, z) ↦ φ 0 t z` jointly `C¹` with `∂ₜ = -∇φ_{0,t}(v, E_t x)`; on `(-δ, δ)`,
`f t z = f_in (φ 0 t z)` (`clampLE` is the identity), `C¹` by `ContDiff.comp` (congruence on the
open set); equation: chain rule, the two terms cancel; nonnegativity, integrability from the
class; `field_bounded` from `selfField_bounds'`. -/
theorem IsLEClass'.isClassicalVPSolutionOn' {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {δ A c H₀ α : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) {fin : Phase → ℝ}
    (hfin : IsLocalDatum' A c fin) {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsLEClass' δ A c H₀ α f) (hφ : IsVlasovCharacteristic ω f φ)
    (hfix : ∀ t z, f t z = fin (φ 0 (clampLE δ t) z)) :
    IsClassicalVPSolutionOn ω (Ioo (-δ) δ) f := by
  obtain ⟨R, L₀, -, -, hB⟩ := IsLEClass'.selfField_bounds' hω (A := A) hc
  obtain ⟨K₁, hK₁0, hK⟩ := hB α H₀ hα0 hα1
  have hEc := hf.continuous_selfField' (ω := ω) hc hα0
  have hEd : ∀ t, Differentiable ℝ (selfField ω f t) := fun t =>
    (hK δ f hf t).2.2.1.differentiable one_ne_zero
  have hDE := hf.continuous_fderiv_selfField' hω hδ.le hc hα0 hα1
  -- the Vlasov field satisfies the hypotheses of the flow tools
  have hFc : Continuous (Function.uncurry (vlasovField (selfField ω f))) := by
    have h2 : Continuous fun p : ℝ × Phase => (p.1, p.2.1) := by fun_prop
    have h3 := hEc.comp h2
    unfold Function.uncurry vlasovField
    exact continuous_snd.snd.prodMk h3
  have hFd : ∀ t, Differentiable ℝ (vlasovField (selfField ω f) t) := fun t z =>
    (hasFDerivAt_vlasovField ((hEd t) z.1).hasFDerivAt).differentiableAt
  have hDF : Continuous fun p : ℝ × Phase => fderiv ℝ (vlasovField (selfField ω f) p.1) p.2 := by
    have e : (fun p : ℝ × Phase => fderiv ℝ (vlasovField (selfField ω f) p.1) p.2) =
        fun p => vlasovLinConst + vlasovLinPart (fderiv ℝ (selfField ω f p.1) p.2.1) :=
      funext fun p => by rw [fderiv_vlasovField_eq (hEd p.1)]
    rw [e]
    have h2 : Continuous fun p : ℝ × Phase => (p.1, p.2.1) := by fun_prop
    have h3 := vlasovLinPart.continuous.comp (hDE.comp h2)
    exact continuous_const.add h3
  set K : NNReal := ⟨1 + K₁, by positivity⟩ with hKdef
  have hKb : ∀ t z, ‖fderiv ℝ (vlasovField (selfField ω f) t) z‖ ≤ K := fun t z =>
    (norm_fderiv_vlasovField_le (hEd t) z).trans
      (by show _ ≤ 1 + K₁; linarith [(hK δ f hf t).2.2.2.1 z.1])
  have hφ' := (isVlasovCharacteristic_iff ω f φ).1 hφ
  obtain ⟨hG1, hGd⟩ := hasFDerivAt_timedepFlow_initial hFc hFd hDF hKb hφ' 0
  have hGc : ContDiff ℝ 1 (fun p : ℝ × Phase => fin (φ 0 p.1 p.2)) := hfin.contDiff.comp hG1
  have hclamp : ∀ t ∈ Ioo (-δ) δ, clampLE δ t = t := fun t ht => by
    unfold clampLE; rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
  have hfG : ∀ p ∈ Ioo (-δ) δ ×ˢ (univ : Set Phase), f p.1 p.2 = fin (φ 0 p.1 p.2) :=
    fun p hp => by rw [hfix, hclamp p.1 hp.1]
  have hopen : IsOpen (Ioo (-δ) δ ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  refine ⟨isOpen_Ioo, ordConnected_Ioo, hGc.contDiffOn.congr hfG, fun t _ z => (hf.pos t z).le,
    fun t _ => hf.integrable t, hEc.continuousOn, fun t _ => hEd t, hDE.continuousOn,
    fun a _ b _ => ⟨R, fun t _ x => (hK δ f hf t).1 x⟩, fun t ht x v => ?_⟩
  have hev : (fun p : ℝ × Phase => f p.1 p.2) =ᶠ[𝓝 (t, (x, v))]
      fun p : ℝ × Phase => fin (φ 0 p.1 p.2) :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨ht, mem_univ _⟩) hfG
  rw [hev.fderiv_eq]
  have hD := ((hfin.contDiff.differentiable one_ne_zero) (φ 0 t (x, v))).hasFDerivAt.comp
    (t, (x, v)) (hGd t (x, v))
  rw [show (fun p : ℝ × Phase => fin (φ 0 p.1 p.2)) = fin ∘ (fun p : ℝ × Phase => φ 0 p.1 p.2)
    from rfl, hD.fderiv]
  have hF' : vlasovField (selfField ω f) t (x, v) = (v, selfField ω f t x) := rfl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.smulRight_apply, ← hF']
  simp

/-- Tail bound of the gradient of the time slice (replaces Part A `IsLEClass.grad_log_bdd`): for
`f_t = f_in ∘ φ_{0,τ}` with `τ = clampLE δ t`, `‖Df_t(z)‖ ≤ B e^{-c|z_v|}` with
`B = B₁ e^c e^{Kδ}`. -/
theorem IsLEClass'.grad_le' {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {δ A c H₀ α : ℝ} (hδ : 0 ≤ δ)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) {fin : Phase → ℝ}
    (hfin : IsLocalDatum' A c fin) {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsLEClass' δ A c H₀ α f) (hφ : IsVlasovCharacteristic ω f φ)
    (hfix : ∀ t z, f t z = fin (φ 0 (clampLE δ t) z))
    (hvel : ∀ t z, ‖(φ 0 (clampLE δ t) z).2 - z.2‖ ≤ 1) (t : ℝ) :
    ∃ B : ℝ, ∀ z, ‖fderiv ℝ (f t) z‖ ≤ B * Real.exp (-(c * ‖z.2‖)) := by
  obtain ⟨B₁, hB₁⟩ := hfin.grad_le
  have hB0 : 0 ≤ B₁ := thpT_B_nonneg hB₁
  obtain ⟨R, L₀, -, -, hB⟩ := IsLEClass'.selfField_bounds' hω (A := A) hc
  obtain ⟨K₁, hK₁0, hK⟩ := hB α H₀ hα0 hα1
  have hEc := hf.continuous_selfField' (ω := ω) hc hα0
  have hEd : ∀ t, Differentiable ℝ (selfField ω f t) := fun t =>
    (hK δ f hf t).2.2.1.differentiable one_ne_zero
  have hFc : Continuous (Function.uncurry (vlasovField (selfField ω f))) := by
    have h2 : Continuous fun p : ℝ × Phase => (p.1, p.2.1) := by fun_prop
    have h3 := hEc.comp h2
    unfold Function.uncurry vlasovField
    exact continuous_snd.snd.prodMk h3
  have hFd : ∀ t, Differentiable ℝ (vlasovField (selfField ω f) t) := fun t z =>
    (hasFDerivAt_vlasovField ((hEd t) z.1).hasFDerivAt).differentiableAt
  have hDE := hf.continuous_fderiv_selfField' hω hδ hc hα0 hα1
  have hDF : Continuous fun p : ℝ × Phase => fderiv ℝ (vlasovField (selfField ω f) p.1) p.2 := by
    have e : (fun p : ℝ × Phase => fderiv ℝ (vlasovField (selfField ω f) p.1) p.2) =
        fun p => vlasovLinConst + vlasovLinPart (fderiv ℝ (selfField ω f p.1) p.2.1) :=
      funext fun p => by rw [fderiv_vlasovField_eq (hEd p.1)]
    rw [e]
    have h2 : Continuous fun p : ℝ × Phase => (p.1, p.2.1) := by fun_prop
    have h3 := vlasovLinPart.continuous.comp (hDE.comp h2)
    exact continuous_const.add h3
  set K : NNReal := ⟨1 + K₁, by positivity⟩ with hKdef
  have hKb : ∀ t z, ‖fderiv ℝ (vlasovField (selfField ω f) t) z‖ ≤ K := fun t z =>
    (norm_fderiv_vlasovField_le (hEd t) z).trans
      (by show _ ≤ 1 + K₁; linarith [(hK δ f hf t).2.2.2.1 z.1])
  have hφ' := (isVlasovCharacteristic_iff ω f φ).1 hφ
  have hτ : |clampLE δ t| ≤ δ := (abs_clampLE_le hδ t).1
  obtain ⟨hdφ, -, hnφ⟩ := flow_fderiv_continuous_bound hFc hFd hDF hKb hφ' 0 (clampLE δ t)
  have hfeq : f t = fin ∘ φ 0 (clampLE δ t) := funext fun z => hfix t z
  refine ⟨B₁ * Real.exp c * Real.exp (K * δ), fun z => ?_⟩
  rw [hfeq, fderiv_comp z ((hfin.contDiff.differentiable one_ne_zero) (φ 0 (clampLE δ t) z))
    (hdφ z)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hw := hB₁ (φ 0 (clampLE δ t) z)
  have hv := hvel t z
  have h1 := norm_sub_norm_le z.2 (φ 0 (clampLE δ t) z).2
  rw [norm_sub_rev] at h1
  have h2 : ‖z.2‖ - ‖(φ 0 (clampLE δ t) z).2‖ ≤ 1 := h1.trans hv
  have hexp : Real.exp (-(c * ‖(φ 0 (clampLE δ t) z).2‖)) ≤
      Real.exp c * Real.exp (-(c * ‖z.2‖)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  have hnφ' : ‖fderiv ℝ (φ 0 (clampLE δ t)) z‖ ≤ Real.exp (K * δ) :=
    (hnφ z).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (by rw [zero_sub, abs_neg]; exact hτ) K.2))
  calc ‖fderiv ℝ fin (φ 0 (clampLE δ t) z)‖ * ‖fderiv ℝ (φ 0 (clampLE δ t)) z‖
      ≤ (B₁ * Real.exp (-(c * ‖(φ 0 (clampLE δ t) z).2‖))) * Real.exp (K * δ) :=
        mul_le_mul hw hnφ' (norm_nonneg _) (mul_nonneg hB0 (Real.exp_pos _).le)
    _ ≤ (B₁ * (Real.exp c * Real.exp (-(c * ‖z.2‖)))) * Real.exp (K * δ) := by gcongr
    _ = B₁ * Real.exp c * Real.exp (K * δ) * Real.exp (-(c * ‖z.2‖)) := by ring

/-- Local existence, uniform in the tail data class (the statement of `ThpLoc2`, proved): for
`IsLocalDatum' A c` there is `δ = δ(ω, A, c) > 0` and a classical solution on `(-δ, δ)` with
`f 0 = f_in` and `‖Df_t‖ ≤ B₁ e^{-c|v|}` for each `t`. -/
theorem thp_local_existence_uniform {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (A c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ fin : Phase → ℝ, IsLocalDatum' A c fin →
      ∃ f : ℝ → Phase → ℝ, IsClassicalVPSolutionOn ω (Ioo (-δ) δ) f ∧ f 0 = fin ∧
        ∀ t ∈ Ioo (-δ) δ, ∃ B₁ : ℝ, ∀ z, ‖fderiv ℝ (f t) z‖ ≤ B₁ * Real.exp (-(c * ‖z.2‖)) := by
  by_cases hc : 0 < c
  · obtain ⟨δ, α, hδ, hα0, hα1, hfix⟩ := exists_leFixedPoint' hω (A := A) hc
    refine ⟨δ, hδ, fun fin hfin => ?_⟩
    obtain ⟨H₀, f, φ, hf, hφ, hff, hvel⟩ := hfix fin hfin
    refine ⟨f, hf.isClassicalVPSolutionOn' hω hδ hc hα0 hα1 hfin hφ hff, ?_,
      fun t _ => IsLEClass'.grad_le' hω hδ.le hc hα0 hα1 hfin hf hφ hff hvel t⟩
    funext z
    rw [hff, clampLE_zero hδ.le, hφ.self]
  · exact ⟨1, one_pos, fun fin hfin => absurd hfin.c_pos hc⟩

end CoulombCutoff.Thp
