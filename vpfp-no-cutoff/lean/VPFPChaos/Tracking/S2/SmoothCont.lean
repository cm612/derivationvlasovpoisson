module

public import VPFPChaos.Tracking.S2.SmoothDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuity of the derivative of the Carathéodory flow (S2)

This file proves variational perturbation estimates and a finite-basis operator-norm
bound for the later continuity argument.  It does not yet prove continuity of the
endpoint derivative or `ContDiff ℝ 1` of the flow.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal Topology
open Asymptotics

/-! ## Measurability of the linearized field and basic perturbation bound -/

/-- Measurability in time of the linearized field applied to a measurable path. -/
lemma trkS2_varField_apply_measurable {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ ξ : ℝ → Phase} (hγ : Measurable γ) (hξ : Measurable ξ) :
    Measurable (fun r : ℝ => trkS2_varField F T γ r (ξ r)) := by
  have hF : Measurable (Function.uncurry F) := trkS2_Carath_uncurry_measurable hFB.carath
  have hdf := trkS2_measurable_fderiv_apply (T := T) hF hγ hξ
    (fun r hr => (hC1 r hr).differentiable one_ne_zero (γ r))
  simpa [trkS2_varField] using hdf

/-- `trkS2_varField` is subtractive in the phase variable. -/
lemma trkS2_varField_sub (F : ℝ → Phase → Phase) (T : ℝ) (γ : ℝ → Phase) (r : ℝ)
    (a b : Phase) :
    trkS2_varField F T γ r (a - b) =
      trkS2_varField F T γ r a - trkS2_varField F T γ r b := by
  have h : a - b = a + (-1 : ℝ) • b := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, trkS2_varField_add, trkS2_varField_smul]
  simp only [neg_one_smul]
  rw [sub_eq_add_neg]

/-- Perturbation bound for two variational solutions along two measurable paths. -/
lemma trkS2_varSol_diff_le {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    (hs : 0 ≤ s) (hsT : s ≤ T)
    {γ₁ γ₀ : ℝ → Phase} (hγ₁ : Measurable γ₁) (hγ₀ : Measurable γ₀)
    (h : Phase) (u : ℝ) (hu : u ∈ Icc s T) :
    ‖trkS2_varSol hFB hC1 hγ₁ hs hsT h u -
      trkS2_varSol hFB hC1 hγ₀ hs hsT h u‖ ≤
      Real.exp (L * (T - s)) *
        ∫ r in s..T, ‖trkS2_varField F T γ₁ r
            (trkS2_varSol hFB hC1 hγ₁ hs hsT h r) -
          trkS2_varField F T γ₀ r
            (trkS2_varSol hFB hC1 hγ₁ hs hsT h r)‖ := by
  set η₁ : ℝ → Phase := trkS2_varSol hFB hC1 hγ₁ hs hsT h with hη₁def
  set η₀ : ℝ → Phase := trkS2_varSol hFB hC1 hγ₀ hs hsT h with hη₀def
  obtain ⟨h₁sol, h₁0, h₁meas⟩ := trkS2_varSol_spec hFB hC1 hγ₁ hs hsT h
  obtain ⟨h₀sol, h₀0, h₀meas⟩ := trkS2_varSol_spec hFB hC1 hγ₀ hs hsT h
  set β : ℝ → ℝ := fun r => ‖trkS2_varField F T γ₁ r (η₁ r) -
    trkS2_varField F T γ₀ r (η₁ r)‖ with hβdef
  have hβmeas : Measurable β :=
    ((trkS2_varField_apply_measurable hFB hC1 hγ₁ h₁meas).sub
      (trkS2_varField_apply_measurable hFB hC1 hγ₀ h₁meas)).norm
  have hη₁norm : ∀ r ∈ Icc s T,
      ‖η₁ r‖ ≤ ‖h‖ * Real.exp (L * (T - s)) :=
    fun r hr => trkS2_varSol_norm_le hFB hC1 hγ₁ hs hsT h r hr
  have hβbound : ∀ r ∈ Icc s T, β r ≤ 2 * L * (‖h‖ * Real.exp (L * (T - s))) := by
    intro r hr
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, hr.2⟩
    have hdf₁ := trkS2_refField_fderiv_norm_le hFB hrT (γ₁ r)
    have hdf₀ := trkS2_refField_fderiv_norm_le hFB hrT (γ₀ r)
    have hv₁ : trkS2_varField F T γ₁ r = fderiv ℝ (F r) (γ₁ r) := by
      funext z; simp [trkS2_varField, hrT]
    have hv₀ : trkS2_varField F T γ₀ r = fderiv ℝ (F r) (γ₀ r) := by
      funext z; simp [trkS2_varField, hrT]
    have hb1 : ‖trkS2_varField F T γ₁ r (η₁ r)‖ ≤ L * ‖η₁ r‖ := by
      rw [hv₁]
      calc ‖(fderiv ℝ (F r) (γ₁ r)) (η₁ r)‖
          ≤ ‖fderiv ℝ (F r) (γ₁ r)‖ * ‖η₁ r‖ := (fderiv ℝ (F r) (γ₁ r)).le_opNorm _
        _ ≤ L * ‖η₁ r‖ := mul_le_mul_of_nonneg_right hdf₁ (norm_nonneg _)
    have hb0 : ‖trkS2_varField F T γ₀ r (η₁ r)‖ ≤ L * ‖η₁ r‖ := by
      rw [hv₀]
      calc ‖(fderiv ℝ (F r) (γ₀ r)) (η₁ r)‖
          ≤ ‖fderiv ℝ (F r) (γ₀ r)‖ * ‖η₁ r‖ := (fderiv ℝ (F r) (γ₀ r)).le_opNorm _
        _ ≤ L * ‖η₁ r‖ := mul_le_mul_of_nonneg_right hdf₀ (norm_nonneg _)
    calc β r ≤ ‖trkS2_varField F T γ₁ r (η₁ r)‖ +
          ‖trkS2_varField F T γ₀ r (η₁ r)‖ := norm_sub_le _ _
      _ ≤ L * ‖η₁ r‖ + L * ‖η₁ r‖ := add_le_add hb1 hb0
      _ = 2 * L * ‖η₁ r‖ := by ring
      _ ≤ 2 * L * (‖h‖ * Real.exp (L * (T - s))) := by
          have hL := hFB.L_nonneg
          exact mul_le_mul_of_nonneg_left (hη₁norm r hr) (by linarith)
  have hβint : IntervalIntegrable β volume s T := by
    refine trkS2_intervalIntegrable_of_bound hsT hβmeas
      (C := 2 * L * (‖h‖ * Real.exp (L * (T - s)))) ?_
    intro r hr
    have hb := hβbound r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ β r from norm_nonneg _)]
    exact hb
  have hβ_nn : ∀ r ∈ Icc s T, 0 ≤ β r := fun _ _ => norm_nonneg _
  have hδ_nn : 0 ≤ ∫ r in s..T, β r := intervalIntegral.integral_nonneg hsT hβ_nn
  have hvc₀ : trkS2_FieldBound (trkS2_varField F T γ₀) T L 0 :=
    (trkS2_varField_bound hFB (fun r hr => (hC1 r hr).differentiable one_ne_zero)
      hγ₀).bound
  set D : ℝ → Phase := fun w => η₁ w - η₀ w with hDdef
  have hDcont : ContinuousOn D (Icc s T) := h₁sol.continuousOn.sub h₀sol.continuousOn
  have hDmeas : Measurable D := h₁meas.sub h₀meas
  -- integral representation of `D w`
  have hD_eq : ∀ w ∈ Icc s T,
      D w = (∫ r in s..w, (trkS2_varField F T γ₁ r (η₁ r) -
          trkS2_varField F T γ₀ r (η₁ r))) +
        (∫ r in s..w, trkS2_varField F T γ₀ r (D r)) := by
    intro w hw
    have hsubw : uIcc s w ⊆ uIcc s T := by
      rw [uIcc_of_le hw.1, uIcc_of_le hsT]
      exact Icc_subset_Icc le_rfl hw.2
    have hsubIcc : Icc s w ⊆ Icc s T := fun r hr => ⟨hr.1, hr.2.trans hw.2⟩
    have hi₁ : IntervalIntegrable (fun r : ℝ => trkS2_varField F T γ₁ r (η₁ r))
        volume s w := h₁sol.integrable.mono_set hsubw
    have hi₀ : IntervalIntegrable (fun r : ℝ => trkS2_varField F T γ₀ r (η₀ r))
        volume s w := h₀sol.integrable.mono_set hsubw
    have hw1 : η₁ w = h + ∫ r in s..w, trkS2_varField F T γ₁ r (η₁ r) := by
      simpa [h₁0] using h₁sol.eq hw
    have hw0 : η₀ w = h + ∫ r in s..w, trkS2_varField F T γ₀ r (η₀ r) := by
      simpa [h₀0] using h₀sol.eq hw
    have hsub_int : ∫ r in s..w, (trkS2_varField F T γ₁ r (η₁ r) -
        trkS2_varField F T γ₀ r (η₁ r)) =
        (∫ r in s..w, trkS2_varField F T γ₁ r (η₁ r)) -
          (∫ r in s..w, trkS2_varField F T γ₀ r (η₁ r)) := by
      refine intervalIntegral.integral_sub (μ := volume) hi₁ ?_
      -- integrability of γ₀ field along η₁: use field bound and continuity
      exact trkS2_intervalIntegrable_comp hvc₀ hw.1
        (fun r hr => ⟨hs.trans hr.1, hr.2.trans hw.2⟩)
        ((h₁sol.continuousOn.mono hsubIcc)) h₁meas
    have hi₀η₁ : IntervalIntegrable (fun r : ℝ => trkS2_varField F T γ₀ r (η₁ r))
        volume s w :=
      trkS2_intervalIntegrable_comp hvc₀ hw.1
        (fun r hr => ⟨hs.trans hr.1, hr.2.trans hw.2⟩)
        (h₁sol.continuousOn.mono hsubIcc) h₁meas
    have hDint : IntervalIntegrable (fun r : ℝ => trkS2_varField F T γ₀ r (D r))
        volume s w :=
      trkS2_intervalIntegrable_comp hvc₀ hw.1
        (fun r hr => ⟨hs.trans hr.1, hr.2.trans hw.2⟩)
        (hDcont.mono hsubIcc) hDmeas
    have hlin : ∀ r, trkS2_varField F T γ₀ r (D r) =
        trkS2_varField F T γ₀ r (η₁ r) - trkS2_varField F T γ₀ r (η₀ r) := by
      intro r
      exact trkS2_varField_sub F T γ₀ r (η₁ r) (η₀ r)
    have hsplit : ∫ r in s..w, trkS2_varField F T γ₀ r (D r) =
        (∫ r in s..w, trkS2_varField F T γ₀ r (η₁ r)) -
          (∫ r in s..w, trkS2_varField F T γ₀ r (η₀ r)) := by
      rw [← intervalIntegral.integral_sub (μ := volume) hi₀η₁ hi₀]
      exact intervalIntegral.integral_congr (fun r _ => hlin r)
    rw [hDdef]
    dsimp only
    rw [hw1, hw0, hsub_int, hsplit]
    abel
  -- bound `‖D w‖`
  have hboundD : ∀ w ∈ Icc s T,
      ‖D w‖ ≤ (∫ r in s..T, β r) + L * ∫ r in s..w, ‖D r‖ := by
    intro w hw
    rw [hD_eq w hw]
    have hsubw : uIcc s w ⊆ uIcc s T := by
      rw [uIcc_of_le hw.1, uIcc_of_le hsT]
      exact Icc_subset_Icc le_rfl hw.2
    have hsubIcc : Icc s w ⊆ Icc s T := fun r hr => ⟨hr.1, hr.2.trans hw.2⟩
    have hi₁ : IntervalIntegrable (fun r : ℝ => trkS2_varField F T γ₁ r (η₁ r))
        volume s w := h₁sol.integrable.mono_set hsubw
    have hi₀η₁ : IntervalIntegrable (fun r : ℝ => trkS2_varField F T γ₀ r (η₁ r))
        volume s w :=
      trkS2_intervalIntegrable_comp hvc₀ hw.1
        (fun r hr => ⟨hs.trans hr.1, hr.2.trans hw.2⟩)
        (h₁sol.continuousOn.mono hsubIcc) h₁meas
    have hDcontw : ContinuousOn D (Icc s w) := hDcont.mono (fun r hr => ⟨hr.1, hr.2.trans hw.2⟩)
    have hiD : IntervalIntegrable (fun r : ℝ => trkS2_varField F T γ₀ r (D r))
        volume s w :=
      trkS2_intervalIntegrable_comp hvc₀ hw.1
        (fun r hr => ⟨hs.trans hr.1, hr.2.trans hw.2⟩)
        hDcontw hDmeas
    have hiβ : IntervalIntegrable β volume s w := hβint.mono_set hsubw
    have h1 : ‖∫ r in s..w, (trkS2_varField F T γ₁ r (η₁ r) -
          trkS2_varField F T γ₀ r (η₁ r))‖ ≤ ∫ r in s..w, β r := by
      refine (intervalIntegral.norm_integral_le_integral_norm hw.1).trans ?_
      refine intervalIntegral.integral_mono_on hw.1 (hi₁.sub hi₀η₁).norm hiβ ?_
      intro r _
      exact le_rfl
    have h2 : ‖∫ r in s..w, trkS2_varField F T γ₀ r (D r)‖ ≤
        L * ∫ r in s..w, ‖D r‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm hw.1).trans ?_
      have hDnorm : IntervalIntegrable (fun r : ℝ => ‖D r‖) volume s w :=
        (hDcontw.norm).intervalIntegrable_of_Icc hw.1
      have h3 : ∀ r ∈ Icc s w,
          ‖trkS2_varField F T γ₀ r (D r)‖ ≤ L * ‖D r‖ := by
        intro r hr
        have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, hr.2.trans hw.2⟩
        have hdf := trkS2_refField_fderiv_norm_le hFB hrT (γ₀ r)
        have hv : trkS2_varField F T γ₀ r = fderiv ℝ (F r) (γ₀ r) := by
          funext z; simp [trkS2_varField, hrT]
        rw [hv]
        calc ‖(fderiv ℝ (F r) (γ₀ r)) (D r)‖
            ≤ ‖fderiv ℝ (F r) (γ₀ r)‖ * ‖D r‖ := (fderiv ℝ (F r) (γ₀ r)).le_opNorm _
          _ ≤ L * ‖D r‖ := mul_le_mul_of_nonneg_right hdf (norm_nonneg _)
      refine (intervalIntegral.integral_mono_on hw.1 hiD.norm (hDnorm.const_mul L)
        h3).trans_eq ?_
      rw [intervalIntegral.integral_const_mul]
    have h6 : ∫ r in s..w, β r ≤ ∫ r in s..T, β r := by
      refine intervalIntegral.integral_mono_interval (μ := volume)
        (a := s) (b := w) (c := s) (d := T) le_rfl hw.1 hw.2 ?_ hβint
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hβ_nn r ⟨hr.1.le, hr.2⟩
    calc ‖(∫ r in s..w, (trkS2_varField F T γ₁ r (η₁ r) -
            trkS2_varField F T γ₀ r (η₁ r))) +
          (∫ r in s..w, trkS2_varField F T γ₀ r (D r))‖
        ≤ ‖∫ r in s..w, (trkS2_varField F T γ₁ r (η₁ r) -
            trkS2_varField F T γ₀ r (η₁ r))‖ +
          ‖∫ r in s..w, trkS2_varField F T γ₀ r (D r)‖ := norm_add_le _ _
      _ ≤ (∫ r in s..w, β r) + L * ∫ r in s..w, ‖D r‖ := add_le_add h1 h2
      _ ≤ (∫ r in s..T, β r) + L * ∫ r in s..w, ‖D r‖ :=
          add_le_add h6 le_rfl
  have hDnorm_cont : ContinuousOn (fun w : ℝ => ‖D w‖) (Icc s T) := hDcont.norm
  have hgw := trkS2_gronwall_integral (u := fun w : ℝ => ‖D w‖) (a := s) (b := T)
    (c := ∫ r in s..T, β r) (L := L) hsT hDnorm_cont (fun _ _ => norm_nonneg _)
    hδ_nn hFB.L_nonneg hboundD
  have hle := hgw u hu
  have hexp : Real.exp (L * (u - s)) ≤ Real.exp (L * (T - s)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hFB.L_nonneg, hu.2]
  have hres := hle.trans (mul_le_mul_of_nonneg_left hexp hδ_nn)
  calc ‖trkS2_varSol hFB hC1 hγ₁ hs hsT h u -
        trkS2_varSol hFB hC1 hγ₀ hs hsT h u‖ = ‖D u‖ := rfl
    _ ≤ Real.exp (L * (T - s)) * ∫ r in s..T, β r := by
      simpa only [mul_comm] using hres


/-! ## Norm bound from a finite basis -/

/-- On a finite-dimensional real normed space, the operator norm of an endomorphism
is bounded by a fixed constant times the sum of the norms of its values on a basis. -/
lemma trkS2_clm_norm_le_basis_sum (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : E →L[ℝ] E,
      ‖T‖ ≤ C * ∑ i, ‖T (Module.finBasis ℝ E i)‖ := by
  classical
  let b := Module.finBasis ℝ E
  let c : Fin (Module.finrank ℝ E) → (E →L[ℝ] ℝ) :=
    fun i => (b.coord i).toContinuousLinearMap
  let C : ℝ := ∑ i, ‖c i‖
  have hCnn : 0 ≤ C := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  refine ⟨C, hCnn, fun T => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound T (mul_nonneg hCnn
    (Finset.sum_nonneg (fun i _ => norm_nonneg _))) ?_
  intro x
  have hx : ∑ i, b.coord i x • b i = x := b.sum_repr x
  have hTx : T x = ∑ i, b.coord i x • T (b i) := by
    conv_lhs => rw [← hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
  have hcoord : ∀ i, |b.coord i x| ≤ ‖c i‖ * ‖x‖ := by
    intro i
    have h1 : |b.coord i x| ≤ ‖c i‖ * ‖x‖ := by
      have := (c i).le_opNorm x
      simpa [c, Real.norm_eq_abs] using this
    exact h1
  calc ‖T x‖ = ‖∑ i, b.coord i x • T (b i)‖ := by rw [hTx]
    _ ≤ ∑ i, ‖b.coord i x • T (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖c i‖ * ‖T (b i)‖ * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hle := hcoord i
        have hnn := norm_nonneg (T (b i))
        calc |b.coord i x| * ‖T (b i)‖ ≤ (‖c i‖ * ‖x‖) * ‖T (b i)‖ :=
              mul_le_mul_of_nonneg_right hle hnn
          _ = ‖c i‖ * ‖T (b i)‖ * ‖x‖ := by ring
    _ = (∑ i, ‖c i‖ * ‖T (b i)‖) * ‖x‖ := by
        rw [Finset.sum_mul]
    _ ≤ (C * ∑ i, ‖T (b i)‖) * ‖x‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        calc ‖c i‖ * ‖T (b i)‖ ≤ C * ‖T (b i)‖ :=
              mul_le_mul_of_nonneg_right (Finset.single_le_sum
                (f := fun i => ‖c i‖) (fun j _ => norm_nonneg _)
                (Finset.mem_univ i)) (norm_nonneg _)
          _ = C * ‖T (b i)‖ := rfl
    _ = C * (∑ i, ‖T (b i)‖) * ‖x‖ := by ring

end VPFPChaos.Tracking.S2
