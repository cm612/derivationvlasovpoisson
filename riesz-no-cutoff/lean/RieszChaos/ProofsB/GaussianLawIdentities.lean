module

public import RieszChaos.Loss.GaussianPathLossInputs
public import RieszChaos.ProofsB.HSVolterra
public import RieszChaos.ProofsB.QuadraticFormGaussian
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Covariance identities for the Gaussian quadratic loss bound

This module supplies the parts of the empirical-to-Gaussian comparison which
do not involve the finite-dimensional replacement estimate:

* uniform operator-norm bounds for `D.Ufam` and `D.Ufam τ 0` (from the
  Duhamel integral equation, without any profile decay hypothesis);
* the propagator `U_t` and its adjoint fix constants, because the generator
  kills constants (separate centring of the pulled-back kernel);
* the tube covariance matrix `B` is Hermitian and `1 + B` is positive
  semidefinite;
* the spectral Gaussian law `eigenGaussianLaw B hB` has covariance `1 + B`;
* second-moment identities for the empirical vectors `X` and `Y`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

noncomputable section

/-! ## Propagator norm bound without a profile hypothesis -/

section Propagator

variable {T : ℝ} {f : ℝ → Phase → ℝ} (D : LinearisedPropagatorData 2 T f)

/-- Strong continuity of `s ↦ U_{s,0} x` on `[0,t]`. -/
lemma U_continuousOn_apply_gauss (hT : 0 < T) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Lp ℝ 2 (vlasovMeasure f 0)) :
    ContinuousOn (fun s : ℝ => D.Ufam s 0 x) (Set.Icc 0 t) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hInt : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 t :=
    D.propagator.integrable 0 h0 t ht x
  have hprim := intervalIntegral.continuousOn_primitive_interval' hInt Set.left_mem_uIcc
  rw [Set.uIcc_of_le ht.1] at hprim
  refine ((continuousOn_const (c := x)).sub hprim).congr ?_
  intro s hs
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans ht.2⟩
  exact (D.propagator.integral_eq 0 h0 s hsp x)

/-- A uniform bound on `‖D.Tfam s‖` over the profile interval. -/
lemma Tfam_uniform_bound_gauss (hT : 0 < T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ‖D.Tfam s‖ ≤ M := by
  have hmem : (T + 1 : ℝ) ∈ profileTimeInterval T := ⟨by linarith, le_rfl⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn
    (D.T_continuous : ContinuousOn D.Tfam (Set.Icc (0 : ℝ) (T + 1)))
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  exact (hC s hs).trans (le_max_left _ _)

/-- Uniform operator-norm bound for the propagator `U_{s,0}` on the profile
time interval: scalar Grönwall on the integral equation.  Only `0 < T` is
needed; no decay of the profile is used. -/
lemma Ufam_norm_bound_gauss (hT : 0 < T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ‖D.Ufam s 0‖ ≤ M := by
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_uniform_bound_gauss D hT
  have hmem : (T + 1 : ℝ) ∈ profileTimeInterval T := ⟨by linarith, le_rfl⟩
  have hvec : ∀ x : Lp ℝ 2 (vlasovMeasure f 0), ∀ s ∈ Set.Icc (0 : ℝ) (T + 1),
      ‖D.Ufam s 0 x‖ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := by
    intro x s hs
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
    have hsp : s ∈ profileTimeInterval T := hs
    let g : ℝ → ℝ := fun r => ‖D.Ufam r 0 x‖
    have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) (T + 1)) :=
      (U_continuousOn_apply_gauss D hT hmem x).norm
    have hgnonneg : ∀ r ∈ Set.Icc (0 : ℝ) (T + 1), 0 ≤ g r := fun _ _ => norm_nonneg _
    have hbound : ∀ u ∈ Set.Icc (0 : ℝ) (T + 1),
        g u ≤ ‖x‖ + MT * ∫ r in (0 : ℝ)..u, g r := by
      intro u hu
      have hup : u ∈ profileTimeInterval T := hu
      have hInt : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 u :=
        D.propagator.integrable 0 h0 u hup x
      have hIntnorm : IntervalIntegrable (fun r : ℝ => ‖D.Tfam r (D.Ufam r 0 x)‖)
          volume 0 u := hInt.norm
      have hIntg : IntervalIntegrable g volume 0 u :=
        (hgcont.mono (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
      have heq := D.propagator.integral_eq 0 h0 u hup x
      have hstep1 : g u ≤ ‖x‖ + ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ := by
        change ‖D.Ufam u 0 x‖ ≤ _
        rw [heq]
        have h := norm_sub_le x (∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x))
        simpa using h
      have hstep2 : ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ ≤
          ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hu.1
      have hstep3 : ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ ≤
          ∫ r in (0 : ℝ)..u, MT * g r := by
        refine intervalIntegral.integral_mono_on hu.1 hIntnorm (hIntg.const_mul MT) ?_
        intro r hr
        exact (D.Tfam r).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hMT r ⟨hr.1, hr.2.trans hu.2⟩) (norm_nonneg _))
      have hstep4 : ∫ r in (0 : ℝ)..u, MT * g r = MT * ∫ r in (0 : ℝ)..u, g r :=
        intervalIntegral.integral_const_mul _ _
      calc g u ≤ ‖x‖ + ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ := hstep1
        _ ≤ ‖x‖ + ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ := by linarith
        _ ≤ ‖x‖ + ∫ r in (0 : ℝ)..u, MT * g r := by linarith
        _ = ‖x‖ + MT * ∫ r in (0 : ℝ)..u, g r := by rw [hstep4]
    have hgron := ProofsB.hsvolterra_integral_gronwall_bound
      (g := g) (a := (0 : ℝ)) (b := T + 1) (A := ‖x‖) (K := MT)
      (by linarith) hMT0 hgcont hgnonneg hbound
    have hs' := hgron s hs
    rw [sub_zero] at hs'
    calc g s ≤ ‖x‖ * Real.exp (MT * s) := hs'
      _ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hMT0)
  refine ⟨Real.exp (MT * (T + 1)), (Real.exp_pos _).le, fun s hs => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  have h := hvec x s ⟨hs.1, hs.2⟩
  calc ‖D.Ufam s 0 x‖ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := h
    _ = Real.exp (MT * (T + 1)) * ‖x‖ := by ring

/-- Uniform bound on `‖U_{τ,0}‖` for `0 < τ ≤ T`. -/
lemma Ufam_tau_opNorm_bound_gauss (hT : 0 < T) {τ : ℝ} (hτ0 : 0 < τ) (hτT : τ ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ‖D.Ufam τ 0‖ ≤ M := by
  have hτ : τ ∈ profileTimeInterval T := ⟨hτ0.le, by linarith⟩
  obtain ⟨M, hM0, hM⟩ := Ufam_norm_bound_gauss D hT
  exact ⟨M, hM0, hM τ hτ⟩

end Propagator

/-! ## The generator and the propagator fix constants -/

section FixesConstants

variable {T : ℝ} {f : ℝ → Phase → ℝ} (D : LinearisedPropagatorData 2 T f)

lemma Tfam_killsConstants_gauss {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    KillsConstants (D.Tfam t) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  exact RepresentsIntegralOperator.killsConstants (D.kernel_centred t ht)
    (D.propagator.represents t ht)

lemma Tfam_adjoint_killsConstants_gauss {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    KillsConstants (ContinuousLinearMap.adjoint (D.Tfam t)) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  exact RepresentsIntegralOperator.killsConstants (D.kernel_centred t ht).transposed
    (representsIntegralOperator_adjoint (D.kernel_schur t ht) (D.propagator.represents t ht))

/-- The propagator `U_{s,0}` fixes constants, because `T_r` kills constants. -/
lemma Ufam_fixes_constants_gauss (hT : 0 < T) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (c : ℝ) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    D.Ufam s 0 (Lp.const 2 (vlasovMeasure f 0) c) =
      Lp.const 2 (vlasovMeasure f 0) c := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  let μ : Measure Phase := vlasovMeasure f 0
  let x : Lp ℝ 2 μ := Lp.const 2 μ c
  let w : ℝ → Lp ℝ 2 μ := fun r => D.Ufam r 0 x
  let g : ℝ → ℝ := fun r => ‖w r - x‖
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hmem : (T + 1 : ℝ) ∈ profileTimeInterval T := ⟨by linarith, le_rfl⟩
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_uniform_bound_gauss D hT
  have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) (T + 1)) := by
    have hc := (U_continuousOn_apply_gauss D hT hmem x).sub (continuousOn_const (c := x))
    simpa [g, w, x] using hc.norm
  have hgnonneg : ∀ r ∈ Set.Icc (0 : ℝ) (T + 1), 0 ≤ g r := fun _ _ => norm_nonneg _
  have hbound : ∀ u ∈ Set.Icc (0 : ℝ) (T + 1),
      g u ≤ (0 : ℝ) + MT * ∫ r in (0 : ℝ)..u, g r := by
    intro u hu
    have hup : u ∈ profileTimeInterval T := hu
    have hInt : IntervalIntegrable (fun r : ℝ => D.Tfam r (w r)) volume 0 u :=
      D.propagator.integrable 0 h0 u hup x
    have hIntnorm : IntervalIntegrable (fun r : ℝ => ‖D.Tfam r (w r)‖) volume 0 u :=
      hInt.norm
    have hIntg : IntervalIntegrable g volume 0 u :=
      (hgcont.mono (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
    have heq := D.propagator.integral_eq 0 h0 u hup x
    have hsub : w u - x = -∫ r in (0 : ℝ)..u, D.Tfam r (w r) := by
      simp only [w]
      rw [heq]
      abel
    have hstep1 : g u = ‖∫ r in (0 : ℝ)..u, D.Tfam r (w r)‖ := by
      simp only [g]
      rw [hsub, norm_neg]
    have hstep2 : ‖∫ r in (0 : ℝ)..u, D.Tfam r (w r)‖ ≤
        ∫ r in (0 : ℝ)..u, ‖D.Tfam r (w r)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hu.1
    have hstep3 : ∫ r in (0 : ℝ)..u, ‖D.Tfam r (w r)‖ ≤
        ∫ r in (0 : ℝ)..u, MT * g r := by
      refine intervalIntegral.integral_mono_on hu.1 hIntnorm (hIntg.const_mul MT) ?_
      intro r hr
      have hrn : r ∈ profileTimeInterval T := ⟨hr.1, hr.2.trans hu.2⟩
      have hTx : D.Tfam r (w r - x) = D.Tfam r (w r) := by
        have hkill : D.Tfam r x = 0 := Tfam_killsConstants_gauss D hrn c
        simp only [w]
        rw [map_sub, hkill, sub_zero]
      have hlip : ‖D.Tfam r (w r)‖ = ‖D.Tfam r (w r - x)‖ := by rw [hTx]
      rw [hlip]
      calc ‖D.Tfam r (w r - x)‖ ≤ ‖D.Tfam r‖ * ‖w r - x‖ :=
            (D.Tfam r).le_opNorm _
        _ ≤ MT * g r :=
            mul_le_mul_of_nonneg_right (hMT r hrn) (norm_nonneg _)
    have hstep4 : ∫ r in (0 : ℝ)..u, MT * g r = MT * ∫ r in (0 : ℝ)..u, g r :=
      intervalIntegral.integral_const_mul _ _
    calc g u = ‖∫ r in (0 : ℝ)..u, D.Tfam r (w r)‖ := hstep1
      _ ≤ ∫ r in (0 : ℝ)..u, ‖D.Tfam r (w r)‖ := hstep2
      _ ≤ ∫ r in (0 : ℝ)..u, MT * g r := hstep3
      _ = MT * ∫ r in (0 : ℝ)..u, g r := hstep4
      _ = (0 : ℝ) + MT * ∫ r in (0 : ℝ)..u, g r := by ring
  have hgron := ProofsB.hsvolterra_integral_gronwall_bound
    (g := g) (a := (0 : ℝ)) (b := T + 1) (A := 0) (K := MT)
    (by linarith) hMT0 hgcont hgnonneg hbound
  have hs' := hgron s ⟨hs.1, hs.2⟩
  rw [sub_zero] at hs'
  have hzero : g s ≤ 0 := by simpa using hs'
  have hgs : g s = 0 := le_antisymm hzero (norm_nonneg _)
  have hw := sub_eq_zero.mp (norm_eq_zero.mp hgs)
  exact hw

/-- The adjoint propagator `U_{s,0}^*` fixes constants, because `T_r^*` kills
constants and `U` preserves the total integral. -/
lemma Ufam_adjoint_fixes_constants_gauss (hT : 0 < T) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (c : ℝ) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    (ContinuousLinearMap.adjoint (D.Ufam s 0)) (Lp.const 2 (vlasovMeasure f 0) c) =
      Lp.const 2 (vlasovMeasure f 0) c := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  let μ : Measure Phase := vlasovMeasure f 0
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hup : s ∈ profileTimeInterval T := hs
  have hpair : ∀ z : Lp ℝ 2 μ,
      ⟪z, (ContinuousLinearMap.adjoint (D.Ufam s 0)) (Lp.const 2 μ c)⟫_ℝ =
        ⟪z, Lp.const 2 μ c⟫_ℝ := by
    intro z
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hInt : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 z)) volume 0 s :=
      D.propagator.integrable 0 h0 s hup z
    have hU := D.propagator.integral_eq 0 h0 s hup z
    have hval : ⟪D.Ufam s 0 z, Lp.const 2 μ c⟫_ℝ = ⟪z, Lp.const 2 μ c⟫_ℝ := by
      rw [hU, inner_sub_left]
      have hIntIoc : IntegrableOn (fun r : ℝ => D.Tfam r (D.Ufam r 0 z))
          (Set.Ioc 0 s) volume := hInt.1
      have hzeroSet : ∫ r in Set.Ioc 0 s,
          ⟪Lp.const 2 μ c, D.Tfam r (D.Ufam r 0 z)⟫_ℝ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hrp : r ∈ profileTimeInterval T := ⟨le_of_lt hr.1, hr.2.trans hup.2⟩
        rw [← ContinuousLinearMap.adjoint_inner_left (D.Tfam r) (D.Ufam r 0 z) (Lp.const 2 μ c)]
        have hkill := Tfam_adjoint_killsConstants_gauss D hrp c
        rw [hkill]
        simp
      have hinner0 : ⟪(∫ r in (0 : ℝ)..s, D.Tfam r (D.Ufam r 0 z)),
          Lp.const 2 μ c⟫_ℝ = 0 := by
        rw [intervalIntegral.integral_of_le hup.1, real_inner_comm,
          ← integral_inner (μ := volume.restrict (Set.Ioc 0 s)) hIntIoc (Lp.const 2 μ c)]
        exact hzeroSet
      rw [hinner0, sub_zero]
    exact hval
  let v : Lp ℝ 2 μ := (ContinuousLinearMap.adjoint (D.Ufam s 0)) (Lp.const 2 μ c)
  let w : Lp ℝ 2 μ := Lp.const 2 μ c
  have hvw : v = w := by
    rw [← sub_eq_zero]
    rw [← inner_self_eq_zero (𝕜 := ℝ) (x := v - w)]
    have hdecomp : ⟪v - w, v - w⟫_ℝ = ⟪v, v - w⟫_ℝ - ⟪w, v - w⟫_ℝ := by
      rw [inner_sub_left]
    rw [hdecomp]
    have hpv : ⟪v, v⟫_ℝ = ⟪v, w⟫_ℝ := hpair v
    have hpw : ⟪w, v⟫_ℝ = ⟪w, w⟫_ℝ := hpair w
    rw [inner_sub_right, inner_sub_right, hpv, real_inner_comm w v, hpw]
    ring
  exact hvw

end FixesConstants

end

end RieszChaos
