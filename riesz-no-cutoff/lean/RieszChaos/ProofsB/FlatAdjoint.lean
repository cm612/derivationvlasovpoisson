module

public import RieszChaos.ProofsB.FlatAdjointCore

/-!
# Flat-profile adjoint representative

Flat-profile proof of `exists_adjointRepresentative_flat`: the backward Dyson
solution is bounded and jointly continuous by `FlatDyson`, and its `L²`
identification with `U_t^* φ_t` uses the flat `f_t ψ_t = ∇_v f_t` estimates
together with `fc_linKernel_prod_integrable`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.I1

open RieszChaos
open RieszChaos.Proofs
open RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Uniqueness for the backward `L²` Volterra equation: the backward Dyson
class agrees with the adjoint propagator action. -/
lemma flat_dysonSolClass_eq_Ufam_adjoint
    (hf : FlatProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T) :
    ∀ s ∈ Set.Icc (0 : ℝ) T, s ≤ t0 →
      flat_dysonSolClass hf hα1 hαmax D φ ht0 s =
        ((D.Ufam t0 s)†) (φ.toLp t0) := by
  haveI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  let μ : Measure Phase := vlasovMeasure f 0
  let v : ℝ → Lp ℝ 2 μ := flat_dysonSolClass hf hα1 hαmax D φ ht0
  let w : ℝ → Lp ℝ 2 μ := fun r => ((D.Ufam t0 r)†) (φ.toLp t0)
  have hIcc_sub_prof : Set.Icc (0 : ℝ) T ⊆ profileTimeInterval T :=
    fun r hr => mem_profileTimeInterval_of_mem_processTimeInterval hr
  have ht0_prof : t0 ∈ profileTimeInterval T := hIcc_sub_prof ht0
  have hvcont : ContinuousOn v (Set.Icc (0 : ℝ) T) := by
    simpa [v, μ] using flat_continuousOn_dysonSolClass
      (hf := hf) (hα1 := hα1) (hαmax := hαmax)
      (D := D) (φ := φ) ht0
  have hwcont_prof : ContinuousOn w (profileTimeInterval T) := by
    intro r hr
    exact (flat_hasDerivWithinAt_Ufam_adjoint_second
      (hf := hf) (D := D) (φLp := φ.toLp t0) ht0_prof hr).continuousWithinAt
  have hwcont : ContinuousOn w (Set.Icc (0 : ℝ) T) :=
    hwcont_prof.mono hIcc_sub_prof
  -- uniform operator-norm bound for the adjoint generator on `[0,T]`
  have hTcont : ContinuousOn (fun r : ℝ => (D.Tfam r)†) (Set.Icc (0 : ℝ) T) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (D.T_continuous.mono hIcc_sub_prof)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hTcont
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖(D.Tfam r)†‖ ≤ M := by
    intro r hr
    exact (hC r hr).trans (le_max_left _ _)
  have hδcont : ContinuousOn (fun r : ℝ => v r - w r) (Set.Icc (0 : ℝ) T) :=
    hvcont.sub hwcont
  -- the difference satisfies the homogeneous backward integral equation
  have hδ_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, s ≤ t0 →
      (v s - w s : Lp ℝ 2 μ) =
        -∫ r in s..t0,
          ((D.Tfam r)†) (v r - w r) ∂(volume : Measure ℝ) := by
    intro s hs hst
    have hv_eq := flat_dysonSolLp_integral_eq
      (hf := hf) (hα1 := hα1) (hαmax := hαmax)
      (D := D) (φ := φ) ht0 hs hst
    have hw_eq := flat_Ufam_adjoint_backward_integral_eq
      (hf := hf) (D := D) (φLp := φ.toLp t0) ht0 hs hst
    have hsub : Set.Icc s t0 ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc hs.1 ht0.2
    have hintv : IntervalIntegrable
        (fun r : ℝ => ((D.Tfam r)†) (v r)) volume s t0 := by
      have hOp : ContinuousOn (fun r : ℝ => ((D.Tfam r)†) (v r))
          (Set.Icc (0 : ℝ) T) :=
        hTcont.clm_apply hvcont
      exact (hOp.mono hsub).intervalIntegrable_of_Icc hst
    have hintw : IntervalIntegrable
        (fun r : ℝ => ((D.Tfam r)†) (w r)) volume s t0 := by
      have hOp : ContinuousOn (fun r : ℝ => ((D.Tfam r)†) (w r))
          (Set.Icc (0 : ℝ) T) :=
        hTcont.clm_apply hwcont
      exact (hOp.mono hsub).intervalIntegrable_of_Icc hst
    have hmapint : ∫ r in s..t0, ((D.Tfam r)†) (v r - w r) =
        ∫ r in s..t0, (((D.Tfam r)†) (v r) - ((D.Tfam r)†) (w r)) := by
      refine intervalIntegral.integral_congr ?_
      intro r hr
      exact map_sub ((D.Tfam r)†) (v r) (w r)
    have hdiffint := intervalIntegral.integral_sub hintv hintw
    have hv_eq' : v s = ((φ.toLp t0) -
        ∫ r in s..t0, ((D.Tfam r)†) (v r)) := by
      simpa [v] using hv_eq
    have hw_eq' : w s = ((φ.toLp t0) -
        ∫ r in s..t0, ((D.Tfam r)†) (w r)) := by
      simpa [w] using hw_eq
    calc (v s - w s : Lp ℝ 2 μ)
        = (((φ.toLp t0) - ∫ r in s..t0, ((D.Tfam r)†) (v r)) -
            ((φ.toLp t0) - ∫ r in s..t0, ((D.Tfam r)†) (w r))) := by
          rw [hv_eq', hw_eq']
      _ = (∫ r in s..t0, ((D.Tfam r)†) (w r)) -
            (∫ r in s..t0, ((D.Tfam r)†) (v r)) := by abel
      _ = -∫ r in s..t0,
            (((D.Tfam r)†) (v r) - ((D.Tfam r)†) (w r)) := by
          rw [hdiffint]; abel
      _ = -∫ r in s..t0, ((D.Tfam r)†) (v r - w r) := by rw [hmapint.symm]
  -- norm inequality
  have hnormineq : ∀ s ∈ Set.Icc (0 : ℝ) T, s ≤ t0 →
      ‖v s - w s‖ ≤ M * ∫ r in s..t0, ‖v r - w r‖ := by
    intro s hs hst
    have hδeq := hδ_eq s hs hst
    have hsub : Set.Icc s t0 ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc hs.1 ht0.2
    have hnormcont : ContinuousOn (fun r : ℝ => ‖v r - w r‖)
        (Set.Icc (0 : ℝ) T) := continuous_norm.comp_continuousOn hδcont
    have hnormint : ContinuousOn (fun r : ℝ => ‖((D.Tfam r)†) (v r - w r)‖)
        (Set.Icc s t0) := by
      have hOp : ContinuousOn (fun r : ℝ => ((D.Tfam r)†) (v r - w r))
          (Set.Icc (0 : ℝ) T) := hTcont.clm_apply hδcont
      exact continuous_norm.comp_continuousOn (hOp.mono hsub)
    have hint1 : IntervalIntegrable
        (fun r : ℝ => ‖((D.Tfam r)†) (v r - w r)‖) volume s t0 :=
      hnormint.intervalIntegrable_of_Icc hst
    have hint2 : IntervalIntegrable (fun r : ℝ => M * ‖v r - w r‖)
        volume s t0 :=
      ((hnormcont.mono hsub).intervalIntegrable_of_Icc hst).const_mul M
    calc ‖v s - w s‖
        = ‖∫ r in s..t0, ((D.Tfam r)†) (v r - w r)‖ := by
          rw [hδeq, norm_neg]
      _ ≤ ∫ r in s..t0, ‖((D.Tfam r)†) (v r - w r)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hst
      _ ≤ ∫ r in s..t0, M * ‖v r - w r‖ := by
          refine intervalIntegral.integral_mono_on hst hint1 hint2 ?_
          intro r hr
          have hrI : r ∈ Set.Icc (0 : ℝ) T := hsub hr
          calc ‖((D.Tfam r)†) (v r - w r)‖
              ≤ ‖(D.Tfam r)†‖ * ‖v r - w r‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ M * ‖v r - w r‖ :=
                mul_le_mul_of_nonneg_right (hM r hrI) (norm_nonneg _)
      _ = M * ∫ r in s..t0, ‖v r - w r‖ := by
          rw [intervalIntegral.integral_const_mul]
  -- reverse time and apply scalar Grönwall
  let h : ℝ → ℝ := fun u => ‖v (t0 - u) - w (t0 - u)‖
  have hhcont : ContinuousOn h (Set.Icc (0 : ℝ) t0) := by
    have hmap : ContinuousOn (fun u : ℝ => t0 - u) (Set.Icc (0 : ℝ) t0) :=
      (continuous_const.sub continuous_id).continuousOn
    refine ContinuousOn.comp
      (f := fun u : ℝ => t0 - u)
      (s := Set.Icc (0 : ℝ) t0)
      (t := Set.Icc (0 : ℝ) T)
      (g := fun r : ℝ => ‖v r - w r‖)
      (continuous_norm.comp_continuousOn hδcont) hmap ?_
    intro u hu
    exact ⟨by linarith [hu.2, ht0.1], by linarith [hu.1, ht0.2]⟩
  have hhnonneg : ∀ u ∈ Set.Icc (0 : ℝ) t0, 0 ≤ h u :=
    fun u _ => norm_nonneg _
  have hhbound : ∀ u ∈ Set.Icc (0 : ℝ) t0,
      h u ≤ 0 + M * ∫ r in (0 : ℝ)..u, h r := by
    intro u hu
    have hs : t0 - u ∈ Set.Icc (0 : ℝ) T :=
      ⟨by linarith [hu.2, ht0.1], by linarith [hu.1, ht0.2]⟩
    have hst : t0 - u ≤ t0 := by linarith [hu.1]
    have hline := hnormineq (t0 - u) hs hst
    have htrans : ∫ r in (0 : ℝ)..u, h r =
        ∫ r in (t0 - u)..t0, ‖v r - w r‖ := by
      have hcv := intervalIntegral.integral_comp_sub_left
        (f := fun r : ℝ => ‖v r - w r‖) (d := t0) (a := (0 : ℝ)) (b := u)
      simpa [h] using hcv
    rw [htrans]
    simpa using hline
  have hgron := hsvolterra_integral_gronwall_bound
    (a := (0 : ℝ)) (b := t0) (A := 0) (K := M) ht0.1 hM0 hhcont hhnonneg hhbound
  have hhzero : ∀ u ∈ Set.Icc (0 : ℝ) t0, h u = 0 := by
    intro u hu
    have hle := hgron u hu
    have hnn := hhnonneg u hu
    have : (0 : ℝ) * Real.exp (M * (u - 0)) = 0 := by ring
    rw [this] at hle
    exact le_antisymm hle hnn
  intro s hs hst
  have hu : t0 - s ∈ Set.Icc (0 : ℝ) t0 :=
    ⟨by linarith [hst], by linarith [hs.1]⟩
  have hzero := hhzero (t0 - s) hu
  have hsub_eq : t0 - (t0 - s) = s := by ring
  have : v s - w s = 0 := by
    have hnorm : ‖v s - w s‖ = 0 := by
      simpa [h, hsub_eq] using hzero
    exact norm_eq_zero.mp hnorm
  exact sub_eq_zero.mp this


/-- Existence of the adjoint representative (proof of the frozen node). -/
theorem exists_adjointRepresentative_flat_I1
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (D : LinearisedData α T f) (φ : ProcessTest f T) :
    Nonempty (AdjointRepresentative D φ) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  let ψ : ℝ → Phase → ℝ := fun t z =>
    if ht : t ∈ processTimeInterval T then dysonRep α f D.Φ φ t z else 0
  have hrep : AdjointRepresentative D φ := by
    refine ⟨ψ, ?_, ?_, ?_⟩
    · have hcont := flat_dysonRep_continuous (hf := hf) (hα1 := hα1)
        (hαmax := hαmax) (hframe := D.frame) (φ := φ)
      refine hcont.congr (fun p hp => ?_)
      change ψ p.1 p.2 = dysonRep α f D.Φ φ p.1 p.2
      dsimp [ψ]
      rw [ite_eq_left (show p.1 ∈ processTimeInterval T from hp.1)]
    · obtain ⟨C, hC0, hC⟩ := flat_dysonRep_bound (hf := hf) (hα1 := hα1)
        (hαmax := hαmax) (hframe := D.frame) (φ := φ)
      refine ⟨C, hC0, fun t ht z => ?_⟩
      change |ψ t z| ≤ C
      have htI : t ∈ Set.Icc (0 : ℝ) T := ht
      simp only [ψ, dite_eq_left htI]
      exact hC t htI z
    · intro t ht
      have htI : t ∈ Set.Icc (0 : ℝ) T := ht
      have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hf.hT.le⟩
      have hEq := flat_dysonSolClass_eq_Ufam_adjoint
        (hf := hf) (hα1 := hα1) (hαmax := hαmax)
        (D := D) (φ := φ) htI 0 h0I htI.1
      have hcoef := flat_dysonSolClass_coeFn
        (hf := hf) (hα1 := hα1) (hαmax := hαmax)
        (D := D) (φ := φ) htI h0I
      have hfun : (fun z : Phase => ψ t z) =
          fun z : Phase => dysonSol α f D.Φ φ t 0 z := by
        funext z
        have hval : ψ t z = dysonRep α f D.Φ φ t z := by
          simp only [ψ, dite_eq_left htI]
        rw [hval, dysonRep_eq_dysonSol_zero]
      change (fun z : Phase => ψ t z) =ᵐ[vlasovMeasure f 0]
        (adjointTestClass D φ t : Phase → ℝ)
      rw [hfun]
      have hclass_eq : (flat_dysonSolClass hf hα1 hαmax D φ htI 0 : Phase → ℝ) =ᵐ[vlasovMeasure f 0]
          ((((D.Ufam t 0)†) (φ.toLp t) : Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) := by
        rw [hEq]
      have htrans := hcoef.symm.trans hclass_eq
      simpa [adjointTestClass, U_t] using htrans
  exact ⟨hrep⟩


end RieszChaos.I1
