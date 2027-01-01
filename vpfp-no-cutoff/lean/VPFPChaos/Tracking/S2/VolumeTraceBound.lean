module

public import VPFPChaos.Tracking.S2.VolumeDet
public import VPFPChaos.Tracking.S2.VolumeTrace
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace and small-step determinant bounds for the S2 variational flow

This file proves that `trace (trkS2_varLin - 1)` is quadratic in the interval length, and
combines it with the determinant quadratic estimate of `VolumeDet` to obtain a small-step
determinant bound for the variational map.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Topology

namespace VPFPChaos.Tracking.S2
/-- The trace of `Φ(a,u) - 1` is quadratic in `u-a`, uniformly in `a,u`. -/
lemma trkS2_trace_varLin_sub_one_bound {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    (htr : ∀ r ∈ Icc (0 : ℝ) T, ∀ w : Phase,
      LinearMap.trace ℝ Phase (fderiv ℝ (F r) w) = 0)
    {γ : ℝ → Phase} (hγ : Measurable γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (u : ℝ) (hu : u ∈ Icc a T),
      |LinearMap.trace ℝ Phase
        ((trkS2_varLin hFB hC1 hγ ha haT 0 u hu - (1 : Phase →L[ℝ] Phase) :
          Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase)|
        ≤ C * (u - a) ^ 2 := by
  classical
  let b := Module.finBasis ℝ Phase
  let ci : Fin (Module.finrank ℝ Phase) → (Phase →L[ℝ] ℝ) :=
    fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let Cc : ℝ := ∑ i, ‖ci i‖
  have hCc_nn : 0 ≤ Cc := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hcoord : ∀ (i : Fin (Module.finrank ℝ Phase)) (x : Phase),
      |b.coord i x| ≤ Cc * ‖x‖ := by
    intro i x
    have h1 : |b.coord i x| ≤ ‖ci i‖ * ‖x‖ := by
      have := (ci i).le_opNorm x
      simpa [ci, Real.norm_eq_abs] using this
    have h2 : ‖ci i‖ ≤ Cc := Finset.single_le_sum
      (f := fun j => ‖ci j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
  let Cb : ℝ := ∑ j, ‖b j‖
  have hCb_nn : 0 ≤ Cb := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hbasis : ∀ j : Fin (Module.finrank ℝ Phase), ‖b j‖ ≤ Cb := by
    intro j
    exact Finset.single_le_sum (f := fun j => ‖b j‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ j)
  let A := trkS2_varField F T γ
  have hvc := (trkS2_varField_bound hFB
    (fun r hr => (hC1 r hr).differentiable one_ne_zero) hγ).bound
  have hLnn : 0 ≤ L := hFB.L_nonneg
  have hC_nn : 0 ≤ Cc * L ^ 2 * Real.exp (L * T) * Cb := by positivity
  refine ⟨Cc * L ^ 2 * Real.exp (L * T) * Cb, hC_nn, ?_⟩
  intro a ha haT u hu
  let M := trkS2_varLin hFB hC1 hγ ha haT 0 u hu
  -- basis trace formula
  have htrace_formula :
      LinearMap.trace ℝ Phase ((M - (1 : Phase →L[ℝ] Phase) : Phase →L[ℝ] Phase) :
        Phase →ₗ[ℝ] Phase) =
      ∑ i, b.coord i ((M - (1 : Phase →L[ℝ] Phase)) (b i)) := by
    rw [trkS2_trace_clm_eq_basis_sum]
  -- each basis diagonal entry is an integral
  have hdiag_int : ∀ i : Fin (Module.finrank ℝ Phase),
      b.coord i ((M - (1 : Phase →L[ℝ] Phase)) (b i)) =
        ∫ r in a..u, b.coord i (A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r)) := by
    intro i
    let z := b i
    let η := trkS2_varSol hFB hC1 hγ ha haT z
    obtain ⟨hηsol, hη0, -⟩ := trkS2_varSol_spec hFB hC1 hγ ha haT z
    have hMz : (M - (1 : Phase →L[ℝ] Phase)) z = η u - z := by
      simp [M, trkS2_varLin_apply, η]
    have hint : IntervalIntegrable (fun r => A r (η r)) volume a u := by
      refine hηsol.integrable.mono_set ?_
      rw [uIcc_of_le hu.1, uIcc_of_le haT]
      exact Icc_subset_Icc le_rfl hu.2
    have hηeq : η u = z + ∫ r in a..u, A r (η r) := by
      have h := hηsol.eq hu
      simpa [η, hη0] using h
    have hdiff : η u - z = ∫ r in a..u, A r (η r) := by
      rw [hηeq]; abel
    have hci := (ci i).intervalIntegral_comp_comm hint
    have hval : b.coord i ((M - (1 : Phase →L[ℝ] Phase)) z) =
        ∫ r in a..u, b.coord i (A r (η r)) := by
      rw [hMz, hdiff]
      exact hci.symm
    simpa [z, η] using hval
  -- integrability of the pieces
  have hintG : ∀ i : Fin (Module.finrank ℝ Phase),
      IntervalIntegrable (fun r => b.coord i (A r (b i))) volume a u := by
    intro i
    refine trkS2_intervalIntegrable_clm_comp (ci i) ?_
    refine trkS2_intervalIntegrable_of_bound hu.1
      (hvc.carath.1 (b i)) (C := L * ‖b i‖) ?_
    intro r hr
    exact trkS2_varField_norm_le hFB ⟨ha.trans hr.1, hr.2.trans hu.2⟩ (b i)
  have hintH : ∀ i : Fin (Module.finrank ℝ Phase),
      IntervalIntegrable
        (fun r => b.coord i (A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i)))
        volume a u := by
    intro i
    have hsub : Icc a u ⊆ Icc (0 : ℝ) T := fun r hr => ⟨ha.trans hr.1, hr.2.trans hu.2⟩
    have hηsol := (trkS2_varSol_spec hFB hC1 hγ ha haT (b i)).1
    have hcont : ContinuousOn
        (fun r => trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i) (Icc a u) :=
      (hηsol.continuousOn.sub continuousOn_const).mono (fun r hr => ⟨hr.1, hr.2.trans hu.2⟩)
    have hmeas : Measurable
        (fun r => trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i) :=
      (trkS2_varSol_spec hFB hC1 hγ ha haT (b i)).2.2.sub measurable_const
    have hint := trkS2_intervalIntegrable_comp hvc hu.1 hsub hcont hmeas
    exact trkS2_intervalIntegrable_clm_comp (ci i) hint
  -- split the integral into the traceless part and the small remainder
  have hsplit :
      ∑ i, ∫ r in a..u, b.coord i (A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r)) =
        (∑ i, ∫ r in a..u, b.coord i (A r (b i))) +
          ∑ i, ∫ r in a..u,
            b.coord i (A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsol_int : IntervalIntegrable
        (fun r => A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r)) volume a u := by
      have hηsol := (trkS2_varSol_spec hFB hC1 hγ ha haT (b i)).1
      refine hηsol.integrable.mono_set ?_
      rw [uIcc_of_le hu.1, uIcc_of_le haT]
      exact Icc_subset_Icc le_rfl hu.2
    have hintF := trkS2_intervalIntegrable_clm_comp (ci i) hsol_int
    have hA_add : ∀ (r : ℝ) (x y : Phase), A r (x + y) = A r x + A r y :=
      fun r x y => trkS2_varField_add F T γ r x y
    have hpt : ∀ r, b.coord i (A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r)) =
        b.coord i (A r (b i)) +
          b.coord i (A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i)) := by
      intro r
      have hlin : trkS2_varSol hFB hC1 hγ ha haT (b i) r =
          b i + (trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i) := by abel
      conv_lhs => rw [hlin]
      rw [hA_add r, map_add]
    have hcongr : (fun r => b.coord i (A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r))) =
        fun r => b.coord i (A r (b i)) +
          b.coord i (A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i)) := by
      funext r; exact hpt r
    rw [hcongr]
    exact intervalIntegral.integral_add (hintG i) (hintH i)
  -- the trace part of the coefficient integrates to zero
  have hsumG_zero : ∑ i, ∫ r in a..u, b.coord i (A r (b i)) = 0 := by
    rw [← intervalIntegral.integral_finsetSum (fun i _ => hintG i)]
    have hzero : ∀ r : ℝ, (∑ i, b.coord i (A r (b i))) = 0 := by
      intro r
      by_cases hr : r ∈ Icc (0 : ℝ) T
      · have hA_eq : ∀ z : Phase, A r z = fderiv ℝ (F r) (γ r) z := by
          intro z
          simp [A, trkS2_varField, hr]
        have hsum_eq : (∑ i, b.coord i (A r (b i))) =
            ∑ i, b.coord i (fderiv ℝ (F r) (γ r) (b i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hA_eq]
        have htr_eq := trkS2_trace_clm_eq_basis_sum (fderiv ℝ (F r) (γ r))
        rw [hsum_eq, ← htr_eq]
        exact htr r hr (γ r)
      · have hA0 : ∀ z : Phase, A r z = 0 := by
          intro z; simp [A, trkS2_varField, hr]
        simp [hA0]
    rw [show (fun r => ∑ i, b.coord i (A r (b i))) = fun _ : ℝ => (0:ℝ) from funext hzero]
    simp
  -- bound the remainder
  have hrem_bound : ∀ i : Fin (Module.finrank ℝ Phase),
      |∫ r in a..u, b.coord i (A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i))|
        ≤ Cc * L ^ 2 * Real.exp (L * T) * ‖b i‖ * (u - a) ^ 2 := by
    intro i
    let H : ℝ → ℝ := fun r =>
      b.coord i (A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i))
    have hhi := hintH i
    have h1 : |∫ r in a..u, H r| ≤ ∫ r in a..u, |H r| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := H) hu.1
    have h2 : ∫ r in a..u, |H r| ≤
        ∫ r in a..u, Cc * L ^ 2 * Real.exp (L * T) * ‖b i‖ * (u - a) := by
      refine intervalIntegral.integral_mono_on hu.1 hhi.norm intervalIntegrable_const ?_
      intro r hr
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨ha.trans hr.1, hr.2.trans hu.2⟩
      have hcoord_le := hcoord i (A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i))
      have hA_le := trkS2_varField_norm_le (γ := γ) hFB hrT
        (trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i)
      have hsol_le := trkS2_varSol_diff_init_bound hFB hC1 hγ ha haT (b i) r
        ⟨hr.1, hr.2.trans hu.2⟩
      have hexp_le : Real.exp (L * (T - a)) ≤ Real.exp (L * T) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hLnn, ha]
      have hra : r - a ≤ u - a := by linarith [hr.2]
      have hnn1 : 0 ≤ Cc := hCc_nn
      have hnn2 : 0 ≤ L := hLnn
      have hnn3 : 0 ≤ Real.exp (L * T) := (Real.exp_pos _).le
      have hnn4 : 0 ≤ (u - a) := sub_nonneg.mpr hu.1
      calc |H r| ≤ Cc * ‖A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i)‖ := hcoord_le
        _ ≤ Cc * (L * ‖trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i‖) :=
            mul_le_mul_of_nonneg_left hA_le hnn1
        _ ≤ Cc * (L * (L * Real.exp (L * (T - a)) * ‖b i‖ * (r - a))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsol_le hnn2) hnn1
        _ ≤ Cc * (L * (L * Real.exp (L * T) * ‖b i‖ * (u - a))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hnn2) hnn1
            have hs1 : Real.exp (L * (T - a)) * ‖b i‖ ≤ Real.exp (L * T) * ‖b i‖ :=
              mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
            have hs2 : Real.exp (L * (T - a)) * ‖b i‖ * (r - a) ≤
                Real.exp (L * T) * ‖b i‖ * (u - a) :=
              mul_le_mul hs1 hra (sub_nonneg.mpr hr.1)
                (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
            have hs3 : L * (Real.exp (L * (T - a)) * ‖b i‖ * (r - a)) ≤
                L * (Real.exp (L * T) * ‖b i‖ * (u - a)) :=
              mul_le_mul_of_nonneg_left hs2 hnn2
            simpa [mul_assoc] using hs3
        _ ≤ Cc * L ^ 2 * Real.exp (L * T) * ‖b i‖ * (u - a) := by
            have e1 : Cc * (L * (L * Real.exp (L * T) * ‖b i‖ * (u - a))) =
                Cc * L ^ 2 * Real.exp (L * T) * ‖b i‖ * (u - a) := by ring
            rw [e1]
    have h3 : ∫ r in a..u, Cc * L ^ 2 * Real.exp (L * T) * ‖b i‖ * (u - a) =
        Cc * L ^ 2 * Real.exp (L * T) * ‖b i‖ * (u - a) ^ 2 := by
      rw [intervalIntegral.integral_const]
      have hsub : u - a ≥ 0 := sub_nonneg.mpr hu.1
      have : (u - a) * (Cc * L ^ 2 * Real.exp (L * T) * ‖b i‖ * (u - a)) =
          Cc * L ^ 2 * Real.exp (L * T) * ‖b i‖ * (u - a) ^ 2 := by ring
      simpa using this
    exact h1.trans (h2.trans_eq h3)
  rw [htrace_formula]
  rw [show (∑ i, b.coord i ((M - (1 : Phase →L[ℝ] Phase)) (b i))) =
      ∑ i, ∫ r in a..u, b.coord i (A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r)) by
    refine Finset.sum_congr rfl fun i _ => hdiag_int i]
  rw [hsplit, hsumG_zero, zero_add]
  calc |∑ i, ∫ r in a..u,
        b.coord i (A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i))|
      ≤ ∑ i, |∫ r in a..u,
        b.coord i (A r (trkS2_varSol hFB hC1 hγ ha haT (b i) r - b i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, Cc * L ^ 2 * Real.exp (L * T) * ‖b i‖ * (u - a) ^ 2 :=
        Finset.sum_le_sum (fun i _ => hrem_bound i)
    _ = (Cc * L ^ 2 * Real.exp (L * T) * (u - a) ^ 2) * ∑ i, ‖b i‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = Cc * L ^ 2 * Real.exp (L * T) * Cb * (u - a) ^ 2 := by
        simp only [Cb]
        ring

/-- Small-step determinant bound: for `u-a` small, `|det Φ(a,u) - 1| ≤ C (u-a)²`. -/
lemma trkS2_varLin_det_step_bound {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    (htr : ∀ r ∈ Icc (0 : ℝ) T, ∀ w : Phase,
      LinearMap.trace ℝ Phase (fderiv ℝ (F r) w) = 0)
    {γ : ℝ → Phase} (hγ : Measurable γ) :
    ∃ δs Cs : ℝ, 0 < δs ∧ 0 ≤ Cs ∧
      ∀ {a u : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (hu : u ∈ Icc a T),
        u - a ≤ δs →
        |LinearMap.det ((trkS2_varLin hFB hC1 hγ ha haT 0 u hu :
            Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) - 1| ≤ Cs * (u - a) ^ 2 := by
  classical
  obtain ⟨δ0, Cq, hδ0_pos, hCq_nn, hquad⟩ := trkS2_det_one_add_small_bound
  obtain ⟨Ct, hCt_nn, htrace_bound⟩ := trkS2_trace_varLin_sub_one_bound hFB hC1 htr hγ
  let Cstep : ℝ := L * Real.exp (L * T)
  have hCstep_nn : 0 ≤ Cstep := mul_nonneg hFB.L_nonneg (Real.exp_pos _).le
  let δs : ℝ := δ0 / (Cstep + 1)
  have hδs_pos : 0 < δs := by
    have hpos : 0 < Cstep + 1 := by positivity
    positivity
  let Cs : ℝ := Cq * Cstep ^ 2 + Ct
  have hCs_nn : 0 ≤ Cs := add_nonneg (mul_nonneg hCq_nn (sq_nonneg _)) hCt_nn
  refine ⟨δs, Cs, hδs_pos, hCs_nn, ?_⟩
  intro a u ha haT hu hlen
  let M := trkS2_varLin hFB hC1 hγ ha haT 0 u hu
  let E : Phase →L[ℝ] Phase := M - (1 : Phase →L[ℝ] Phase)
  have hE_le_raw := trkS2_varLin_sub_one_norm_le hFB hC1 hγ ha haT u hu
  have hexp_le : Real.exp (L * (T - a)) ≤ Real.exp (L * T) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hFB.L_nonneg, ha]
  have hstep_nn : 0 ≤ u - a := sub_nonneg.mpr hu.1
  have hE_norm : ‖E‖ ≤ Cstep * (u - a) := by
    have h1 : L * Real.exp (L * (T - a)) * (u - a) ≤ L * Real.exp (L * T) * (u - a) := by
      have h2 : L * Real.exp (L * (T - a)) ≤ L * Real.exp (L * T) :=
        mul_le_mul_of_nonneg_left hexp_le hFB.L_nonneg
      exact mul_le_mul_of_nonneg_right h2 hstep_nn
    exact hE_le_raw.trans (by simpa [E, M, Cstep] using h1)
  have hE_small : ‖E‖ ≤ δ0 := by
    have h1 : Cstep * (u - a) ≤ Cstep * δs :=
      mul_le_mul_of_nonneg_left hlen hCstep_nn
    have h2 : Cstep * δs ≤ δ0 := by
      have hpos : 0 < Cstep + 1 := by positivity
      calc Cstep * δs = Cstep * δ0 / (Cstep + 1) := by
            rw [show δs = δ0 / (Cstep + 1) from rfl, mul_div_assoc]
        _ ≤ δ0 := by
            rw [div_le_iff₀ hpos]
            nlinarith [hδ0_pos, hCstep_nn]
    exact hE_norm.trans (h1.trans h2)
  have h1E : (1 + E : Phase →L[ℝ] Phase) = M := by
    simp [E]
  have hquadE := hquad E hE_small
  rw [h1E] at hquadE
  have htrE := htrace_bound ha haT u hu
  have htrE' : |LinearMap.trace ℝ Phase (E : Phase →ₗ[ℝ] Phase)| ≤ Ct * (u - a) ^ 2 := by
    simpa [E, M] using htrE
  have hcombine : |LinearMap.det ((M : Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) - 1| ≤
      Cq * ‖E‖ ^ 2 + Ct * (u - a) ^ 2 := by
    have hsum := abs_add_le
      (LinearMap.det ((M : Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) - 1
        - LinearMap.trace ℝ Phase (E : Phase →ₗ[ℝ] Phase))
      (LinearMap.trace ℝ Phase (E : Phase →ₗ[ℝ] Phase))
    have heq : (LinearMap.det ((M : Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) - 1
        - LinearMap.trace ℝ Phase (E : Phase →ₗ[ℝ] Phase))
        + LinearMap.trace ℝ Phase (E : Phase →ₗ[ℝ] Phase) =
        LinearMap.det ((M : Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) - 1 := by ring
    rw [heq] at hsum
    exact hsum.trans (add_le_add hquadE htrE')
  have hnorm_sq : ‖E‖ ^ 2 ≤ Cstep ^ 2 * (u - a) ^ 2 := by
    have hnn : 0 ≤ ‖E‖ := norm_nonneg _
    nlinarith [hE_norm, hCstep_nn, hstep_nn]
  calc |LinearMap.det ((M : Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) - 1|
      ≤ Cq * ‖E‖ ^ 2 + Ct * (u - a) ^ 2 := hcombine
    _ ≤ Cq * (Cstep ^ 2 * (u - a) ^ 2) + Ct * (u - a) ^ 2 := by
        exact add_le_add (mul_le_mul_of_nonneg_left hnorm_sq hCq_nn) le_rfl
    _ = Cs * (u - a) ^ 2 := by simp [Cs]; ring



end VPFPChaos.Tracking.S2
