module

public import ChaosF.Final.Proofs.TheSco6

/-! # Thermal score, S2 (`tsc_hess`): the Hessian identity along the characteristics

With `ψ` the clamped flow (`tsc_flow`), `A_s ξ = D_w ψ_{s,t}(w) ξ` and `P(s) = ⟨V_s, (A_s ξ)_v⟩ - ⟨E(s,X_s), (A_s ξ)_x⟩`,
`P' = -⟨∂_s E(s, X_s), (A_s ξ)_x⟩` (symmetry `tsc_symm`), so `P(t) - P(0)` gives the bracket `tsc_scoT`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- Partial time derivative of `E` at a fixed point, as a directional derivative of the joint map. -/
theorem tsc_dE {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 2) (x : Pos) :
    deriv (fun τ => E f τ x) r = fderiv ℝ (fun q : ℝ × Pos => E f q.1 q.2) (r, x) (1, 0) := by
  obtain ⟨c, hc, hJ⟩ := the_joint hS 1 le_rfl
  obtain ⟨hEC, -⟩ := ex_joint_field hc hJ
  have hmem : (r, x) ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos) := ⟨hr, mem_univ _⟩
  have hdiffU : DifferentiableAt ℝ (fun q : ℝ × Pos => E f q.1 q.2) (r, x) :=
    (hEC.differentiableOn (by norm_num)).differentiableAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)
  have h2p : HasDerivAt (fun τ : ℝ => (τ, x)) ((1 : ℝ), (0 : Pos)) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
  exact (HasFDerivAt.comp_hasDerivAt r hdiffU.hasFDerivAt h2p).deriv

/-- Continuity of the partial time derivative of `E` along a continuous path in `(-1, 2)`. -/
theorem tsc_dE_cont {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {S : Set ℝ} (hS' : S ⊆ Ioo (-1 : ℝ) 2) {p : ℝ → Pos} (hp : ContinuousOn p S) :
    ContinuousOn (fun s => deriv (fun τ => E f τ (p s)) s) S := by
  obtain ⟨c, hc, hJ⟩ := the_joint hS 1 le_rfl
  obtain ⟨hEC, -⟩ := ex_joint_field hc hJ
  have hcU : ContinuousOn (fderiv ℝ (fun q : ℝ × Pos => E f q.1 q.2)) (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) :=
    hEC.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by norm_num)
  have hpath : ContinuousOn (fun s => (s, p s)) S := continuousOn_id.prodMk hp
  have hmaps : MapsTo (fun s => (s, p s)) S (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) :=
    fun s hs => ⟨hS' hs, mem_univ _⟩
  have hc2 := (hcU.comp hpath hmaps).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : Pos))))
  refine hc2.congr fun s hs => ?_
  exact tsc_dE hS (hS' hs) (p s)

/-- The first component of the variation: `D_w ψ_{s,t}(w) ξ` has the components of the variation equation. -/
theorem tsc_vl {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {r : ℝ} (hr : r ∈ Icc (-3 / 4 : ℝ) (7 / 4)) (z ζ : Phase) :
    fderiv ℝ (CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4)) r) z ζ =
      (ζ.2, fderiv ℝ (E f r) z.1 ζ.1) := by
  rw [CoulombCutoff.fderiv_vlasovField_eq (hS.sol.differentiable_clampedSelfField (a := -3 / 4) (b := 7 / 4) r)]
  rw [show CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4) r = E f r from
    CoulombCutoff.clampedSelfField_eq hr]
  simp [CoulombCutoff.vlasovLinConst_apply, CoulombCutoff.vlasovLinPart_apply]

/-- Differentiability in `w` of the clamped characteristics. -/
theorem tsc_fdiffw {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψ : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4))) ψ)
    (t : ℝ) (w : Phase) (r : ℝ) :
    HasFDerivAt (fun u => ψ r t u) (fderiv ℝ (fun u => ψ r t u) w) w := by
  obtain ⟨K, hK⟩ := tsc_fbound hS
  obtain ⟨D, -, -, hD⟩ := CoulombCutoff.flow_hasFDerivAt_variation_of_continuous
    (hS.sol.continuous_vlasovField_clamped (a := -3 / 4) (b := 7 / 4))
    (fun τ => hS.sol.differentiable_vlasovField_clamped (a := -3 / 4) (b := 7 / 4) τ)
    (hS.sol.continuous_fderiv_vlasovField_clamped (a := -3 / 4) (b := 7 / 4)) hK hψ t w
  exact (hD r).differentiableAt.hasFDerivAt

/-- The derivative in `r` of `P(r) = ⟨V_r, (A_r ξ)_v⟩ - ⟨E(r, X_r), (A_r ξ)_x⟩`, using the symmetry `tsc_symm`. -/
theorem tsc_Pderiv {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψ : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4))) ψ)
    (t : ℝ) (w ξ : Phase) {r : ℝ} (hr : r ∈ Icc (-3 / 4 : ℝ) (7 / 4)) :
    HasDerivAt
      (fun r' => inner ℝ (ψ r' t w).2 (fderiv ℝ (fun u => ψ r' t u) w ξ).2
        - inner ℝ (E f r' (ψ r' t w).1) (fderiv ℝ (fun u => ψ r' t u) w ξ).1)
      (-(inner ℝ (deriv (fun τ => E f τ (ψ r t w).1) r) (fderiv ℝ (fun u => ψ r t u) w ξ).1)) r := by
  have hrO : r ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hb : HasDerivAt (fun r' => ψ r' t w) ((ψ r t w).2, E f r (ψ r t w).1) r := by
    have h := hψ.deriv t w r
    convert h using 1
    have hGx : ∀ x, CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4) r x = E f r x :=
      fun x => congrFun (CoulombCutoff.clampedSelfField_eq hr) x
    simp only [CoulombCutoff.vlasovField, hGx]
  have hA := tsc_Aderiv hS hψ t w ξ r
  rw [tsc_vl hS hr] at hA
  have hXd : HasDerivAt (fun r' => (ψ r' t w).2) (E f r (ψ r t w).1) r := hb.snd
  have hVd : HasDerivAt (fun r' => (fderiv ℝ (fun u => ψ r' t u) w ξ).1)
      (fderiv ℝ (fun u => ψ r t u) w ξ).2 r := hA.fst
  have hYd : HasDerivAt (fun r' => (fderiv ℝ (fun u => ψ r' t u) w ξ).2)
      (fderiv ℝ (E f r) (ψ r t w).1 (fderiv ℝ (fun u => ψ r t u) w ξ).1) r := hA.snd
  have hZd : HasDerivAt (fun r' => E f r' (ψ r' t w).1)
      (deriv (fun τ => E f τ (ψ r t w).1) r + fderiv ℝ (E f r) (ψ r t w).1 (ψ r t w).2) r :=
    tsc_Ederiv hS hrO (p := fun τ => (ψ τ t w).1) (hb.fst)
  have hP := (HasDerivAt.inner ℝ hXd hYd).sub (HasDerivAt.inner ℝ hZd hVd)
  convert hP using 1
  have hs := tsc_symm hS hrO (ψ r t w).1 (fderiv ℝ (fun u => ψ r t u) w ξ).1 (ψ r t w).2
  have hc := real_inner_comm (fderiv ℝ (E f r) (ψ r t w).1 (fderiv ℝ (fun u => ψ r t u) w ξ).1) (ψ r t w).2
  rw [inner_add_left, hc, hs]
  ring

/-- Derivative of `ψ_{s,t}(w)` in `w`, first component. -/
theorem tsc_fst_apply {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψ : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4))) ψ)
    (t : ℝ) (w ξ : Phase) (s : ℝ) :
    fderiv ℝ (fun u => (ψ s t u).1) w ξ = (fderiv ℝ (fun u => ψ s t u) w ξ).1 := by
  rw [(tsc_fdiffw hS hψ t w s).fst.fderiv]
  simp

/-- Derivative of `ψ_{s,t}(w)` in `w`, second component. -/
theorem tsc_snd_apply {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψ : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4))) ψ)
    (t : ℝ) (w ξ : Phase) (s : ℝ) :
    fderiv ℝ (fun u => (ψ s t u).2) w ξ = (fderiv ℝ (fun u => ψ s t u) w ξ).2 := by
  rw [(tsc_fdiffw hS hψ t w s).snd.fderiv]
  simp

/-- Continuity of the `w`-derivative of the clamped characteristics in the time variable. -/
theorem tsc_Dcont {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψ : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4))) ψ)
    (t : ℝ) (w : Phase) :
    Continuous (fun s => fderiv ℝ (fun u => ψ s t u) w) := by
  obtain ⟨K, hK⟩ := tsc_fbound hS
  refine continuous_iff_continuousAt.2 fun s => ?_
  exact (CoulombCutoff.flow_fderiv_hasDerivAt_of_continuous
    (hS.sol.continuous_vlasovField_clamped (a := -3 / 4) (b := 7 / 4))
    (fun τ => hS.sol.differentiable_vlasovField_clamped (a := -3 / 4) (b := 7 / 4) τ)
    (hS.sol.continuous_fderiv_vlasovField_clamped (a := -3 / 4) (b := 7 / 4)) hK hψ t w s).continuousAt

/-- The bracket `tsc_scoT` evaluated on `ξ`, written with the clamped flow `ψ`. -/
theorem tsc_scoT_psi {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψ : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4))) ψ)
    (hφψ : ∀ s ∈ Icc (-3 / 4 : ℝ) (7 / 4), ∀ t ∈ Icc (-3 / 4 : ℝ) (7 / 4), φ s t = ψ s t)
    {t : ℝ} (ht : t ∈ Icc (-3 / 4 : ℝ) (7 / 4)) (w ξ : Phase) :
    tsc_scoT f φ t w ξ = inner ℝ (E f t w.1) ξ.1 - inner ℝ (E f 0 (ψ 0 t w).1) (fderiv ℝ (fun u => ψ 0 t u) w ξ).1
      - ∫ s in (0 : ℝ)..t, inner ℝ (deriv (fun τ => E f τ (ψ s t w).1) s) (fderiv ℝ (fun u => ψ s t u) w ξ).1 := by
  have h0 : (0 : ℝ) ∈ Icc (-3 / 4 : ℝ) (7 / 4) := ⟨by norm_num, by norm_num⟩
  have hsub : uIcc (0 : ℝ) t ⊆ Icc (-3 / 4 : ℝ) (7 / 4) := uIcc_subset_Icc h0 ht
  have hS' : uIcc (0 : ℝ) t ⊆ Ioo (-1 : ℝ) 2 := fun s hs => by
    have := hsub hs
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have e0 : φ 0 t = ψ 0 t := hφψ 0 h0 t ht
  have hint : ∫ s in (0 : ℝ)..t, (innerSL ℝ (deriv (fun τ => E f τ (φ s t w).1) s)).comp
      (fderiv ℝ (fun u => (φ s t u).1) w) =
      ∫ s in (0 : ℝ)..t, (innerSL ℝ (deriv (fun τ => E f τ (ψ s t w).1) s)).comp
      (fderiv ℝ (fun u => (ψ s t u).1) w) :=
    intervalIntegral.integral_congr fun s hs => by simp only [hφψ s (hsub hs) t ht]
  have hcont : Continuous (fun s => ψ s t w) :=
    continuous_iff_continuousAt.2 fun s => (CoulombCutoff.IsTimeDepFlow.deriv hψ t w s).continuousAt
  have hp : ContinuousOn (fun s => (ψ s t w).1) (uIcc (0 : ℝ) t) := (hcont.fst).continuousOn
  have hcdE := tsc_dE_cont hS hS' hp
  have hG : ContinuousOn (fun s => (innerSL ℝ (deriv (fun τ => E f τ (ψ s t w).1) s)).comp
      (fderiv ℝ (fun u => (ψ s t u).1) w)) (uIcc (0 : ℝ) t) := by
    have e : ∀ s, fderiv ℝ (fun u => (ψ s t u).1) w =
        (ContinuousLinearMap.fst ℝ Pos Pos).comp (fderiv ℝ (fun u => ψ s t u) w) :=
      fun s => (tsc_fdiffw hS hψ t w s).fst.fderiv
    simp only [e]
    exact ContinuousOn.clm_comp ((innerSL ℝ).continuous.comp_continuousOn hcdE)
      (continuous_const.clm_comp (tsc_Dcont hS hψ t w)).continuousOn
  have hGint : IntervalIntegrable (fun s => (innerSL ℝ (deriv (fun τ => E f τ (ψ s t w).1) s)).comp
      (fderiv ℝ (fun u => (ψ s t u).1) w)) MeasureTheory.volume 0 t := hG.intervalIntegrable
  have hI : (∫ s in (0 : ℝ)..t, (innerSL ℝ (deriv (fun τ => E f τ (ψ s t w).1) s)).comp
      (fderiv ℝ (fun u => (ψ s t u).1) w)) ξ =
      ∫ s in (0 : ℝ)..t, inner ℝ (deriv (fun τ => E f τ (ψ s t w).1) s) (fderiv ℝ (fun u => (ψ s t u).1) w ξ) := by
    have := ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousLinearMap.apply ℝ ℝ ξ) hGint
    simpa using this.symm
  have hsub_apply : ∀ (a b : Phase →L[ℝ] ℝ) (x : Phase), (a - b) x = a x - b x := fun a b x => rfl
  unfold tsc_scoT
  rw [hint, e0, hsub_apply, hsub_apply, hI]
  simp only [ContinuousLinearMap.comp_apply, tsc_fst_apply hS hψ t w ξ]
  rfl

/-- The FTC along the characteristic: `P(t) - P(0) = -∫_0^t ⟨∂_s E(s, X_s), (A_s ξ)_x⟩ ds`. -/
theorem tsc_ident {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψ : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4))) ψ)
    {t : ℝ} (ht : t ∈ Icc (-3 / 4 : ℝ) (7 / 4)) (w ξ : Phase) :
    inner ℝ w.2 ξ.2 - inner ℝ (ψ 0 t w).2 (fderiv ℝ (fun u => ψ 0 t u) w ξ).2
      = inner ℝ (E f t w.1) ξ.1 - inner ℝ (E f 0 (ψ 0 t w).1) (fderiv ℝ (fun u => ψ 0 t u) w ξ).1
        - ∫ s in (0 : ℝ)..t, inner ℝ (deriv (fun τ => E f τ (ψ s t w).1) s)
            (fderiv ℝ (fun u => ψ s t u) w ξ).1 := by
  have h0 : (0 : ℝ) ∈ Icc (-3 / 4 : ℝ) (7 / 4) := ⟨by norm_num, by norm_num⟩
  have hsub : uIcc (0 : ℝ) t ⊆ Icc (-3 / 4 : ℝ) (7 / 4) := uIcc_subset_Icc h0 ht
  have hS' : uIcc (0 : ℝ) t ⊆ Ioo (-1 : ℝ) 2 := fun s hs => by
    have := hsub hs
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hcont : Continuous (fun s => ψ s t w) :=
    continuous_iff_continuousAt.2 fun s => (CoulombCutoff.IsTimeDepFlow.deriv hψ t w s).continuousAt
  have hp : ContinuousOn (fun s => (ψ s t w).1) (uIcc (0 : ℝ) t) := (hcont.fst).continuousOn
  have hcdE := tsc_dE_cont hS hS' hp
  have hAc : Continuous (fun s => fderiv ℝ (fun u => ψ s t u) w ξ) :=
    continuous_iff_continuousAt.2 fun s => (tsc_Aderiv hS hψ t w ξ s).continuousAt
  have hint : IntervalIntegrable (fun s => -(inner ℝ (deriv (fun τ => E f τ (ψ s t w).1) s)
      (fderiv ℝ (fun u => ψ s t u) w ξ).1)) MeasureTheory.volume 0 t :=
    ((hcdE.inner hAc.fst.continuousOn).neg).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => tsc_Pderiv hS hψ t w ξ (hsub hs)) hint
  have hAt : fderiv ℝ (fun u => ψ t t u) w ξ = ξ := by
    show fderiv ℝ (ψ t t) w ξ = ξ
    rw [CoulombCutoff.flow_fderiv_self hψ t w]
    rfl
  beta_reduce at hFTC
  rw [hψ.self t w, hAt, intervalIntegral.integral_neg] at hFTC
  linarith [hFTC]

/-- S2 (Hessian formula along the characteristics), with the clamped flow. -/
theorem tsc_hess {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    (γ : ℝ) {t : ℝ} (ht : t ∈ paddedWindow 1 (1 / 2)) (w : Phase) :
    fderiv ℝ (fun u : Phase => Real.log (f t u) + γ / 2 * ‖u.2‖ ^ 2) w =
      fderiv ℝ (fun u : Phase => Real.log (g (φ 0 t u)) + γ / 2 * ‖(φ 0 t u).2‖ ^ 2) w
        + γ • tsc_scoT f φ t w := by
  obtain ⟨ψ, hψ, hφψ⟩ := tsc_flow hS
  have ht' : t ∈ Icc (-3 / 4 : ℝ) (7 / 4) := by
    simp only [paddedWindow, mem_Ioo] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h0 : (0 : ℝ) ∈ Icc (-3 / 4 : ℝ) (7 / 4) := ⟨by norm_num, by norm_num⟩
  have e0 : φ 0 t = ψ 0 t := hφψ 0 h0 t ht'
  have hgd : Differentiable ℝ g := hS.smooth.differentiable (by norm_num)
  have hfun : (fun u : Phase => Real.log (f t u) + γ / 2 * ‖u.2‖ ^ 2)
      = fun u => Real.log (g (ψ 0 t u)) + γ / 2 * ‖u.2‖ ^ 2 := by
    funext u
    rw [the_f_eq hS t u, e0]
  rw [hfun, e0]
  have hD0 : HasFDerivAt (fun u => ψ 0 t u) (fderiv ℝ (fun u => ψ 0 t u) w) w :=
    tsc_fdiffw hS hψ t w 0
  have hQd : DifferentiableAt ℝ (fun u : Phase => Real.log (g (ψ 0 t u))) w :=
    (DifferentiableAt.comp w (hgd (ψ 0 t w)) hD0.differentiableAt).log (hS.pos _).ne'
  have hNd : DifferentiableAt ℝ (fun u : Phase => γ / 2 * ‖u.2‖ ^ 2) w :=
    ((differentiable_snd.norm_sq ℝ).const_mul (γ / 2)) w
  have hsnd : DifferentiableAt ℝ (fun u : Phase => (ψ 0 t u).2) w :=
    DifferentiableAt.comp w differentiableAt_snd hD0.differentiableAt
  have hMd : DifferentiableAt ℝ (fun u : Phase => γ / 2 * ‖(ψ 0 t u).2‖ ^ 2) w :=
    (hsnd.norm_sq ℝ).const_mul (γ / 2)
  rw [fderiv_fun_add hQd hNd, fderiv_fun_add hQd hMd, fderiv_const_mul (differentiable_snd.norm_sq ℝ w),
    fderiv_const_mul (hsnd.norm_sq ℝ)]
  refine ContinuousLinearMap.ext fun ξ => ?_
  have hadd : ∀ (a b : Phase →L[ℝ] ℝ) (x : Phase), (a + b) x = a x + b x := fun a b x => rfl
  have hsmul : ∀ (c : ℝ) (a : Phase →L[ℝ] ℝ) (x : Phase), (c • a) x = c * a x := fun c a x => rfl
  have hN : fderiv ℝ (fun u : Phase => ‖u.2‖ ^ 2) w ξ = 2 * inner ℝ w.2 ξ.2 := by
    rw [(differentiableAt_snd.hasFDerivAt.norm_sq).fderiv]
    simp [fderiv_snd, innerSL_apply_apply]
  have hM : fderiv ℝ (fun u : Phase => ‖(ψ 0 t u).2‖ ^ 2) w ξ
      = 2 * inner ℝ (ψ 0 t w).2 (fderiv ℝ (fun u => (ψ 0 t u).2) w ξ) := by
    rw [(hsnd.hasFDerivAt.norm_sq).fderiv]
    simp [innerSL_apply_apply]
  have hsc : tsc_scoT f φ t w ξ = inner ℝ w.2 ξ.2 - inner ℝ (ψ 0 t w).2 (fderiv ℝ (fun u => ψ 0 t u) w ξ).2 := by
    rw [tsc_scoT_psi hS hψ hφψ ht' w ξ, tsc_ident hS hψ ht' w ξ]
  simp only [hadd, hsmul]
  rw [hN, hM, tsc_snd_apply hS hψ t w ξ 0, hsc]
  ring

end ChaosF.Proofs
