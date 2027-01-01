module

public import VPFPChaos.Tracking.S2.SmoothDependence
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Differentiability of the Carathéodory flow (S2)

We estimate the Taylor remainder and prove the endpoint remainder bound used for
differentiability of the flow.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal Topology
open Asymptotics

/-! ## Taylor remainder and its estimates -/

/-- Taylor remainder of the field `F` along two paths `γ₀, γ₁` at time `r`, using the
clamped linearized field `trkS2_varField`. -/
noncomputable def trkS2_taylorRem (F : ℝ → Phase → Phase) (T : ℝ)
    (γ₀ γ₁ : ℝ → Phase) (r : ℝ) : Phase :=
  F r (γ₁ r) - F r (γ₀ r) - trkS2_varField F T γ₀ r (γ₁ r - γ₀ r)

/-- Measurability of the Taylor remainder in time. -/
lemma trkS2_taylorRem_measurable {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ₀ γ₁ : ℝ → Phase} (h₀ : Measurable γ₀) (h₁ : Measurable γ₁) :
    Measurable (fun r : ℝ => trkS2_taylorRem F T γ₀ γ₁ r) := by
  have hF : Measurable (Function.uncurry F) := trkS2_Carath_uncurry_measurable hFB.carath
  have h₁m : Measurable (fun r : ℝ => F r (γ₁ r)) :=
    hF.comp (measurable_id.prodMk h₁)
  have h₀m : Measurable (fun r : ℝ => F r (γ₀ r)) :=
    hF.comp (measurable_id.prodMk h₀)
  have hξ : Measurable (fun r : ℝ => γ₁ r - γ₀ r) := h₁.sub h₀
  have hdf : Measurable (fun r : ℝ =>
      if r ∈ Icc (0 : ℝ) T then fderiv ℝ (F r) (γ₀ r) (γ₁ r - γ₀ r) else 0) :=
    trkS2_measurable_fderiv_apply hF h₀ hξ
      (fun r hr => (hC1 r hr).differentiable one_ne_zero (γ₀ r))
  have hdf' : Measurable (fun r : ℝ =>
      trkS2_varField F T γ₀ r (γ₁ r - γ₀ r)) := by
    simpa [trkS2_varField] using hdf
  exact h₁m.sub h₀m |>.sub hdf'

/-- Pointwise Taylor remainder bound from the uniform Lipschitz bound on `F`. -/
lemma trkS2_taylorRem_norm_le {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ₀ γ₁ : ℝ → Phase} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    ‖trkS2_taylorRem F T γ₀ γ₁ r‖ ≤ 2 * L * ‖γ₁ r - γ₀ r‖ := by
  have hdf := trkS2_refField_fderiv_norm_le hFB hr (γ₀ r)
  have h1 : ‖F r (γ₁ r) - F r (γ₀ r)‖ ≤ L * ‖γ₁ r - γ₀ r‖ := hFB.lip r hr _ _
  have h2 : ‖trkS2_varField F T γ₀ r (γ₁ r - γ₀ r)‖ ≤ L * ‖γ₁ r - γ₀ r‖ := by
    have hvf : trkS2_varField F T γ₀ r = fderiv ℝ (F r) (γ₀ r) := by
      funext z
      simp [trkS2_varField, hr]
    rw [hvf]
    calc ‖(fderiv ℝ (F r) (γ₀ r)) (γ₁ r - γ₀ r)‖
        ≤ ‖fderiv ℝ (F r) (γ₀ r)‖ * ‖γ₁ r - γ₀ r‖ :=
          (fderiv ℝ (F r) (γ₀ r)).le_opNorm _
      _ ≤ L * ‖γ₁ r - γ₀ r‖ := mul_le_mul_of_nonneg_right hdf (norm_nonneg _)
  unfold trkS2_taylorRem
  calc ‖F r (γ₁ r) - F r (γ₀ r) - trkS2_varField F T γ₀ r (γ₁ r - γ₀ r)‖
      ≤ ‖F r (γ₁ r) - F r (γ₀ r)‖ + ‖trkS2_varField F T γ₀ r (γ₁ r - γ₀ r)‖ :=
        norm_sub_le _ _
    _ ≤ L * ‖γ₁ r - γ₀ r‖ + L * ‖γ₁ r - γ₀ r‖ := add_le_add h1 h2
    _ = 2 * L * ‖γ₁ r - γ₀ r‖ := by ring

/-- Bound of the endpoint remainder in terms of the integral of the Taylor remainder. -/
lemma trkS2_endpoint_remainder_bound
    {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    (hs : 0 ≤ s) (hsT : s ≤ T)
    {γ : Phase → ℝ → Phase}
    (hγsol : ∀ z, trkS2_IsSolOn F s T (γ z))
    (hγ0 : ∀ z, γ z s = z)
    (hγmeas : ∀ z, Measurable (γ z))
    (z y : Phase) (u : ℝ) (hu : u ∈ Icc s T) :
    ‖γ (z + y) u - γ z u - trkS2_varSol hFB hC1 (hγmeas z) hs hsT y u‖ ≤
      Real.exp (L * (T - s)) *
        ∫ r in s..T, ‖trkS2_taylorRem F T (γ z) (γ (z + y)) r‖ := by
  set γ₀ : ℝ → Phase := γ z
  set γ₁ : ℝ → Phase := γ (z + y)
  set η : ℝ → Phase := trkS2_varSol hFB hC1 (hγmeas z) hs hsT y
  obtain ⟨hηsol, hη0, hηmeas⟩ := trkS2_varSol_spec hFB hC1 (hγmeas z) hs hsT y
  have h₀sol : trkS2_IsSolOn F s T γ₀ := hγsol z
  have h₀s : γ₀ s = z := hγ0 z
  have h₁sol : trkS2_IsSolOn F s T γ₁ := hγsol (z + y)
  have h₁s : γ₁ s = z + y := hγ0 (z + y)
  have h₁s' : γ₁ s = z + y := h₁s
  have h₀s' : γ₀ s = z := h₀s
  set R : ℝ → Phase := fun w => γ₁ w - γ₀ w - η w with hR
  -- measurability and integrability of the Taylor remainder norm on `[s,T]`
  have hmeasE : Measurable (fun r : ℝ => ‖trkS2_taylorRem F T γ₀ γ₁ r‖) :=
    (trkS2_taylorRem_measurable hFB hC1 (hγmeas z) (hγmeas (z + y))).norm
  have hlipdiff : ∀ r ∈ Icc s T, ‖γ₁ r - γ₀ r‖ ≤ ‖y‖ * Real.exp (L * (T - s)) := by
    intro r hr
    have h := trkS2_sol_lip hFB hs h₁sol h₀sol (z + y) z h₁s h₀s r hr
    have hnorm : ‖(z + y) - z‖ = ‖y‖ := by simp
    rw [hnorm] at h
    exact h
  have hEint : IntervalIntegrable (fun r : ℝ => ‖trkS2_taylorRem F T γ₀ γ₁ r‖)
      volume s T := by
    refine trkS2_intervalIntegrable_of_bound hsT hmeasE
      (C := 2 * L * (‖y‖ * Real.exp (L * (T - s)))) ?_
    intro r hr
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, hr.2⟩
    have h := trkS2_taylorRem_norm_le hFB hC1 (γ₀ := γ₀) (γ₁ := γ₁) hrT
    have hL := hFB.L_nonneg
    have hdiff := hlipdiff r hr
    have hle : ‖trkS2_taylorRem F T γ₀ γ₁ r‖ ≤
        2 * L * (‖y‖ * Real.exp (L * (T - s))) := by
      calc ‖trkS2_taylorRem F T γ₀ γ₁ r‖
          ≤ 2 * L * ‖γ₁ r - γ₀ r‖ := h
        _ ≤ 2 * L * (‖y‖ * Real.exp (L * (T - s))) := by
            gcongr
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hle
  have hEnn : ∀ r ∈ Icc s T, 0 ≤ ‖trkS2_taylorRem F T γ₀ γ₁ r‖ :=
    fun _ _ => norm_nonneg _
  have hδ_nn : 0 ≤ ∫ r in s..T, ‖trkS2_taylorRem F T γ₀ γ₁ r‖ :=
    intervalIntegral.integral_nonneg hsT hEnn
  -- integral representation of `R w`
  have hRcont : ContinuousOn R (Icc s T) :=
    (h₁sol.continuousOn.sub h₀sol.continuousOn).sub hηsol.continuousOn
  have hRmeas : Measurable R := ((hγmeas (z + y)).sub (hγmeas z)).sub hηmeas
  have hvc : trkS2_FieldBound (trkS2_varField F T γ₀) T L 0 :=
    (trkS2_varField_bound hFB (fun r hr => (hC1 r hr).differentiable one_ne_zero)
      (hγmeas z)).bound
  have hvar_sub : ∀ r (a b : Phase),
      trkS2_varField F T γ₀ r (a - b) =
        trkS2_varField F T γ₀ r a - trkS2_varField F T γ₀ r b := by
    intro r a b
    have : a - b = a + (-1 : ℝ) • b := by rw [neg_one_smul, sub_eq_add_neg]
    rw [this, trkS2_varField_add, trkS2_varField_smul]
    simp only [neg_one_smul]
    rw [sub_eq_add_neg]
  have hR_eq : ∀ w ∈ Icc s T,
      R w = (∫ r in s..w, trkS2_taylorRem F T γ₀ γ₁ r) +
        (∫ r in s..w, trkS2_varField F T γ₀ r (R r)) := by
    intro w hw
    have hsubw : uIcc s w ⊆ uIcc s T := by
      rw [uIcc_of_le hw.1, uIcc_of_le hsT]
      exact Icc_subset_Icc le_rfl hw.2
    have hRcontw : ContinuousOn R (Icc s w) :=
      hRcont.mono (fun r hr => ⟨hr.1, hr.2.trans hw.2⟩)
    have hiF₁ : IntervalIntegrable (fun r : ℝ => F r (γ₁ r)) volume s w :=
      h₁sol.integrable.mono_set hsubw
    have hiF₀ : IntervalIntegrable (fun r : ℝ => F r (γ₀ r)) volume s w :=
      h₀sol.integrable.mono_set hsubw
    have hiη : IntervalIntegrable (fun r : ℝ => trkS2_varField F T γ₀ r (η r)) volume s w :=
      hηsol.integrable.mono_set hsubw
    have hw1 : γ₁ w = (z + y) + ∫ r in s..w, F r (γ₁ r) := by
      simpa [h₁s'] using h₁sol.eq hw
    have hw0 : γ₀ w = z + ∫ r in s..w, F r (γ₀ r) := by
      simpa [h₀s'] using h₀sol.eq hw
    have hwη : η w = y + ∫ r in s..w, trkS2_varField F T γ₀ r (η r) := by
      simpa [hη0] using hηsol.eq hw
    have hRsub : R w = ∫ r in s..w,
        (F r (γ₁ r) - F r (γ₀ r) - trkS2_varField F T γ₀ r (η r)) := by
      have h := hw1
      have h' := hw0
      have h'' := hwη
      rw [hR]
      dsimp only
      rw [h, h', h'']
      have hA : (z + y + (∫ r in s..w, F r (γ₁ r))) -
          (z + (∫ r in s..w, F r (γ₀ r))) -
          (y + (∫ r in s..w, trkS2_varField F T γ₀ r (η r))) =
          ((∫ r in s..w, F r (γ₁ r)) - (∫ r in s..w, F r (γ₀ r))) -
            (∫ r in s..w, trkS2_varField F T γ₀ r (η r)) := by abel
      rw [hA]
      have hsub1 : ∫ r in s..w, (F r (γ₁ r) - F r (γ₀ r)) =
          (∫ r in s..w, F r (γ₁ r)) - (∫ r in s..w, F r (γ₀ r)) :=
        intervalIntegral.integral_sub (μ := volume) hiF₁ hiF₀
      have hsub2 : ∫ r in s..w, (F r (γ₁ r) - F r (γ₀ r) -
          trkS2_varField F T γ₀ r (η r)) =
          (∫ r in s..w, (F r (γ₁ r) - F r (γ₀ r))) -
            (∫ r in s..w, trkS2_varField F T γ₀ r (η r)) :=
        intervalIntegral.integral_sub (μ := volume) (hiF₁.sub hiF₀) hiη
      rw [← hsub1, ← hsub2]
    have hsplit : ∀ r ∈ uIcc s w,
        F r (γ₁ r) - F r (γ₀ r) - trkS2_varField F T γ₀ r (η r) =
          trkS2_taylorRem F T γ₀ γ₁ r +
            trkS2_varField F T γ₀ r (R r) := by
      intro r hr
      rw [uIcc_of_le hw.1] at hr
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, hr.2.trans hw.2⟩
      unfold trkS2_taylorRem
      rw [hR]
      dsimp only
      rw [show γ₁ r - γ₀ r - η r =
          (γ₁ r - γ₀ r) + (-1 : ℝ) • η r by rw [neg_one_smul, sub_eq_add_neg],
        trkS2_varField_add, trkS2_varField_smul]
      simp only [neg_one_smul]
      abel
    have hintLag : IntervalIntegrable
        (fun r : ℝ => trkS2_taylorRem F T γ₀ γ₁ r) volume s w := by
      refine trkS2_intervalIntegrable_of_bound hw.1 ?_
        (C := 2 * L * (‖y‖ * Real.exp (L * (T - s)))) ?_
      · exact trkS2_taylorRem_measurable hFB hC1 (hγmeas z) (hγmeas (z + y))
      · intro r hr
        have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, hr.2.trans hw.2⟩
        have h := trkS2_taylorRem_norm_le hFB hC1 (γ₀ := γ₀) (γ₁ := γ₁) hrT
        have hd : ‖γ₁ r - γ₀ r‖ ≤ ‖y‖ * Real.exp (L * (T - s)) :=
          hlipdiff r ⟨hr.1, hr.2.trans hw.2⟩
        calc ‖trkS2_taylorRem F T γ₀ γ₁ r‖ ≤ 2 * L * ‖γ₁ r - γ₀ r‖ := h
          _ ≤ 2 * L * (‖y‖ * Real.exp (L * (T - s))) :=
              mul_le_mul_of_nonneg_left hd (by linarith [hFB.L_nonneg])
    have hintR : IntervalIntegrable
        (fun r : ℝ => trkS2_varField F T γ₀ r (R r)) volume s w :=
      trkS2_intervalIntegrable_comp hvc hw.1
        (fun r hr => ⟨hs.trans hr.1, hr.2.trans hw.2⟩)
        hRcontw hRmeas
    rw [hRsub]
    rw [← intervalIntegral.integral_add hintLag hintR]
    exact intervalIntegral.integral_congr hsplit
  -- Grönwall on `‖R·‖`
  have hbound : ∀ w ∈ Icc s T,
      ‖R w‖ ≤ (∫ r in s..T, ‖trkS2_taylorRem F T γ₀ γ₁ r‖) +
        L * ∫ r in s..w, ‖R r‖ := by
    intro w hw
    rw [hR_eq w hw]
    have hsubw : uIcc s w ⊆ uIcc s T := by
      rw [uIcc_of_le hw.1, uIcc_of_le hsT]
      exact Icc_subset_Icc le_rfl hw.2
    have hRcontw : ContinuousOn R (Icc s w) :=
      hRcont.mono (fun r hr => ⟨hr.1, hr.2.trans hw.2⟩)
    have hintLag : IntervalIntegrable
        (fun r : ℝ => trkS2_taylorRem F T γ₀ γ₁ r) volume s w := by
      refine trkS2_intervalIntegrable_of_bound hw.1 ?_
        (C := 2 * L * (‖y‖ * Real.exp (L * (T - s)))) ?_
      · exact trkS2_taylorRem_measurable hFB hC1 (hγmeas z) (hγmeas (z + y))
      · intro r hr
        have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, hr.2.trans hw.2⟩
        have h := trkS2_taylorRem_norm_le hFB hC1 (γ₀ := γ₀) (γ₁ := γ₁) hrT
        have hd : ‖γ₁ r - γ₀ r‖ ≤ ‖y‖ * Real.exp (L * (T - s)) :=
          hlipdiff r ⟨hr.1, hr.2.trans hw.2⟩
        calc ‖trkS2_taylorRem F T γ₀ γ₁ r‖ ≤ 2 * L * ‖γ₁ r - γ₀ r‖ := h
          _ ≤ 2 * L * (‖y‖ * Real.exp (L * (T - s))) :=
              mul_le_mul_of_nonneg_left hd (by linarith [hFB.L_nonneg])
    have hintR : IntervalIntegrable
        (fun r : ℝ => trkS2_varField F T γ₀ r (R r)) volume s w :=
      trkS2_intervalIntegrable_comp hvc hw.1
        (fun r hr => ⟨hs.trans hr.1, hr.2.trans hw.2⟩)
        hRcontw hRmeas
    have h1 : ‖∫ r in s..w, trkS2_taylorRem F T γ₀ γ₁ r‖ ≤
        ∫ r in s..w, ‖trkS2_taylorRem F T γ₀ γ₁ r‖ :=
      intervalIntegral.norm_integral_le_integral_norm hw.1
    have h2 : ‖∫ r in s..w, trkS2_varField F T γ₀ r (R r)‖ ≤
        ∫ r in s..w, ‖trkS2_varField F T γ₀ r (R r)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hw.1
    have hRint : IntervalIntegrable (fun r : ℝ => ‖R r‖) volume s w :=
      (hRcontw.norm).intervalIntegrable_of_Icc hw.1
    have h3 : ∀ r ∈ Icc s w,
        ‖trkS2_varField F T γ₀ r (R r)‖ ≤ L * ‖R r‖ := by
      intro r hr
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, hr.2.trans hw.2⟩
      have hdf := trkS2_refField_fderiv_norm_le hFB hrT (γ₀ r)
      have hvf : trkS2_varField F T γ₀ r = fderiv ℝ (F r) (γ₀ r) := by
        funext z
        simp [trkS2_varField, hrT]
      rw [hvf]
      calc ‖(fderiv ℝ (F r) (γ₀ r)) (R r)‖
          ≤ ‖fderiv ℝ (F r) (γ₀ r)‖ * ‖R r‖ := (fderiv ℝ (F r) (γ₀ r)).le_opNorm _
        _ ≤ L * ‖R r‖ := mul_le_mul_of_nonneg_right hdf (norm_nonneg _)
    have h4 : ∫ r in s..w, ‖trkS2_varField F T γ₀ r (R r)‖ ≤
        ∫ r in s..w, L * ‖R r‖ := by
      refine intervalIntegral.integral_mono_on hw.1
        ((trkS2_intervalIntegrable_comp hvc hw.1
          (fun r hr => ⟨hs.trans hr.1, hr.2.trans hw.2⟩)
          (hRcont.mono (fun r hr => ⟨hr.1, hr.2.trans hw.2⟩)) hRmeas).norm) (hRint.const_mul L) ?_
      exact h3
    have h5 : ∫ r in s..w, L * ‖R r‖ = L * ∫ r in s..w, ‖R r‖ :=
      intervalIntegral.integral_const_mul L _
    have h6 : ∫ r in s..w, ‖trkS2_taylorRem F T γ₀ γ₁ r‖ ≤
        ∫ r in s..T, ‖trkS2_taylorRem F T γ₀ γ₁ r‖ := by
      refine intervalIntegral.integral_mono_interval (μ := volume)
        (a := s) (b := w) (c := s) (d := T) le_rfl hw.1 hw.2 ?_ hEint
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hEnn r ⟨hr.1.le, hr.2⟩
    calc ‖(∫ r in s..w, trkS2_taylorRem F T γ₀ γ₁ r) +
            (∫ r in s..w, trkS2_varField F T γ₀ r (R r))‖
        ≤ ‖∫ r in s..w, trkS2_taylorRem F T γ₀ γ₁ r‖ +
            ‖∫ r in s..w, trkS2_varField F T γ₀ r (R r)‖ := norm_add_le _ _
      _ ≤ (∫ r in s..w, ‖trkS2_taylorRem F T γ₀ γ₁ r‖) +
            (∫ r in s..w, ‖trkS2_varField F T γ₀ r (R r)‖) := add_le_add h1 h2
      _ ≤ (∫ r in s..T, ‖trkS2_taylorRem F T γ₀ γ₁ r‖) +
            (L * ∫ r in s..w, ‖R r‖) := by
          have h4' : ∫ r in s..w, ‖trkS2_varField F T γ₀ r (R r)‖ ≤
              L * ∫ r in s..w, ‖R r‖ := by rw [← h5]; exact h4
          exact add_le_add h6 h4'
  -- apply integral Grönwall
  have hRnorm_cont : ContinuousOn (fun w : ℝ => ‖R w‖) (Icc s T) := hRcont.norm
  have hgw := trkS2_gronwall_integral (u := fun w : ℝ => ‖R w‖) (a := s) (b := T)
    (c := ∫ r in s..T, ‖trkS2_taylorRem F T γ₀ γ₁ r‖) (L := L)
    hsT hRnorm_cont (fun _ _ => norm_nonneg _) hδ_nn hFB.L_nonneg hbound
  have hle := hgw u hu
  have hexp : Real.exp (L * (u - s)) ≤ Real.exp (L * (T - s)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hFB.L_nonneg, hu.2]
  have h:= hle.trans (mul_le_mul_of_nonneg_left hexp hδ_nn)
  calc ‖γ (z + y) u - γ z u - trkS2_varSol hFB hC1 (hγmeas z) hs hsT y u‖
      = ‖R u‖ := rfl
    _ ≤ Real.exp (L * (T - s)) *
          ∫ r in s..T, ‖trkS2_taylorRem F T (γ z) (γ (z + y)) r‖ := by
        rw [mul_comm]
        exact h



end VPFPChaos.Tracking.S2
