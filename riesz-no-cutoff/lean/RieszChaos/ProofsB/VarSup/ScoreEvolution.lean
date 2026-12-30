module

public import RieszChaos.ProofsB.VarSup.LocalOperator

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace RieszChaos.ProofsB

set_option maxHeartbeats 150000 in
/-- The continuous score satisfying the linearised integral equation is the evolution of its
initial score under the local propagator. -/
theorem varSup_score_evolution {α T : ℝ} {f : ℝ → Phase → ℝ}
    [IsProbabilityMeasure (vlasovMeasure f 0)] (D : LinearisedPropagatorData α T f)
    (u : ℝ → Lp ℝ 2 (vlasovMeasure f 0)) (hu : ContinuousOn u (profileTimeInterval T))
    (heq : ∀ t ∈ profileTimeInterval T, u t = u 0 - ∫ s in (0 : ℝ)..t, D.Tfam s (u s)) :
    ∀ t ∈ profileTimeInterval T, u t = D.Ufam t 0 (u 0) := by
  intro t ht
  have hsub : Icc 0 t ⊆ profileTimeInterval T := Icc_subset_Icc_right ht.2
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := hsub ⟨le_rfl, ht.1⟩
  let v (r : ℝ) := D.Ufam r 0 (u 0)
  have hvEq : ∀ r ∈ Icc 0 t, v r = u 0 - ∫ s in (0 : ℝ)..r, D.Tfam s (v s) :=
    fun r hr => D.propagator.integral_eq 0 h0 r (hsub hr) (u 0)
  have hv : ContinuousOn v (Icc 0 t) := by
    have hPrim := intervalIntegral.continuousOn_primitive_interval'
      (D.propagator.integrable 0 h0 t ht (u 0)) Set.left_mem_uIcc
    rw [uIcc_of_le ht.1] at hPrim
    exact (continuousOn_const.sub hPrim).congr hvEq
  let d (r : ℝ) := u r - v r
  have hd : ContinuousOn d (Icc 0 t) := (hu.mono hsub).sub hv
  have hIntegrand : ContinuousOn (fun s => D.Tfam s (d s)) (Icc 0 t) :=
    (D.T_continuous.mono hsub).clm_apply hd
  let P (r : ℝ) := -∫ s in (0 : ℝ)..r, D.Tfam s (d s)
  have hEq : ∀ r ∈ Icc 0 t, d r = P r := by
    intro r hr
    have hIntU : IntervalIntegrable (fun s => D.Tfam s (u s)) volume 0 r := (((D.T_continuous.mono hsub).clm_apply (hu.mono hsub)).mono
      (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc
      hr.1
    have hIntV : IntervalIntegrable (fun s => D.Tfam s (v s)) volume 0 r :=
      D.propagator.integrable 0 h0 r (hsub hr) (u 0)
    dsimp only [d, P]
    rw [heq r (hsub hr), hvEq r hr]
    simp only [map_sub, intervalIntegral.integral_sub hIntU hIntV]
    abel
  have hDeriv : ∀ r ∈ Ico 0 t, HasDerivWithinAt d (-(D.Tfam r (d r))) (Ici r) r := by
    intro r hr
    have hr' := Ico_subset_Icc_self hr
    let _ : Fact (r ∈ Icc 0 t) := ⟨hr'⟩
    have hInt : IntervalIntegrable (fun s => D.Tfam s (d s)) volume 0 r := (hIntegrand.mono (Icc_subset_Icc_right hr'.2)).intervalIntegrable_of_Icc hr.1
    have hP : HasDerivWithinAt P (-(D.Tfam r (d r))) (Ici r) r := by
      apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ (Icc_mem_nhdsGE_of_mem hr)
      exact (intervalIntegral.integral_hasDerivWithinAt_right hInt
        (hIntegrand.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
        (hIntegrand.continuousWithinAt hr')).neg
    refine hP.congr_of_eventuallyEq ?_ (hEq r hr')
    filter_upwards [Icc_mem_nhdsGE_of_mem hr] with s hs
    exact hEq s hs
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (D.T_continuous.mono hsub)
  have hBound (r : ℝ) (hr : r ∈ Ico 0 t) : ‖-(D.Tfam r (d r))‖ ≤ C * ‖d r‖ := by
    rw [norm_neg]
    exact ((D.Tfam r).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC r (Ico_subset_Icc_self hr)) (norm_nonneg _))
  have hZero : d 0 = 0 := by rw [hEq 0 ⟨le_rfl, ht.1⟩]; simp [P]
  exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hd hDeriv hZero hBound t ⟨ht.1, le_rfl⟩)

set_option maxHeartbeats 150000 in
private theorem varSup_L2_inner_eq (μ : Measure Phase) (ψ X : Lp ℝ 2 μ) :
    inner ℝ ψ X = ∫ p, (ψ : Phase → ℝ) p * (X:Phase → ℝ) p ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by simp [RCLike.inner_apply, mul_comm]

set_option maxHeartbeats 150000 in
/-- Identify the pointwise time integral with the L² integral by
testing against arbitrary L² vectors and applying Fubini. -/
private theorem varSup_pointwise_bochner_bridge (μ : Measure Phase) [SFinite μ]
    (ν : Measure ℝ) [SFinite ν] (P : ℝ → Lp ℝ 2 μ) (K : ℝ → Phase → ℝ)
    (hP : Integrable P ν)
    (hK : ∀ᵐ s ∂ν, (P s : Phase → ℝ) =ᵐ[μ] K s)
    (Y : Lp ℝ 2 μ) (hY : (Y : Phase → ℝ) =ᵐ[μ] fun p => ∫ s, K s p ∂ν)
    (hi : ∀ ψ : Lp ℝ 2 μ, Integrable (fun p : Phase × ℝ => (ψ : Phase → ℝ) p.1 * K p.2 p.1) (μ.prod ν)) :
    Y = ∫ s, P s ∂ν := by
  apply ext_inner_left ℝ
  intro ψ
  let F (p : Phase) (s : ℝ) := (ψ : Phase → ℝ) p * K s p
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := hi ψ
  change inner ℝ ψ Y = (innerSL ℝ ψ) (∫ s, P s ∂ν)
  rw [← (innerSL ℝ ψ).integral_comp_comm hP]
  change inner ℝ ψ Y = ∫ s, inner ℝ ψ (P s) ∂ν
  calc
    _ = ∫ p, ∫ s, F p s ∂ν ∂μ := by
      rw [varSup_L2_inner_eq]
      apply integral_congr_ae
      filter_upwards [hY] with p hp
      rw [hp, ← integral_const_mul]
    _ = ∫ s, ∫ p, F p s ∂μ ∂ν := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hK] with s hs
      rw [varSup_L2_inner_eq]
      apply integral_congr_ae
      filter_upwards [hs] with p hp
      exact congrArg (fun b => (ψ : Phase → ℝ) p * b) hp.symm

set_option maxHeartbeats 150000 in
private theorem varSup_L2_abs_pair (μ : Measure Phase) (A B : Lp ℝ 2 μ) :
    (∫ p, ‖(A : Phase → ℝ) p * (B : Phase → ℝ) p‖ ∂μ) ≤ ‖A‖ * ‖B‖ := by
  let hA := (Lp.memLp A).norm
  let hB := (Lp.memLp B).norm
  let A' := hA.toLp (fun p => ‖(A : Phase → ℝ) p‖)
  let B' := hB.toLp (fun p => ‖(B : Phase → ℝ) p‖)
  have hnorm (V : Lp ℝ 2 μ) : ‖(Lp.memLp V).norm.toLp (fun p => ‖(V : Phase → ℝ) p‖)‖ = ‖V‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.memLp V).aestronglyMeasurable]
  have h := abs_real_inner_le_norm A' B'
  have he : inner ℝ A' B' = ∫ p, ‖(A : Phase → ℝ) p * (B : Phase → ℝ) p‖ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp] with p ha hb
    simp only [A', B', RCLike.inner_apply, conj_trivial, ha, hb, norm_mul, mul_comm]
  rw [he, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h
  exact h.trans_eq (congrArg₂ (· * ·) (hnorm A) (hnorm B))

set_option maxHeartbeats 150000 in
/-- The Fubini premise of the Bochner bridge can be discharged by joint
measurability of the chosen row representative, Hölder in phase and
ordinary Bochner integrability in time. -/
private theorem varSup_bochner_product_integrable (μ : Measure Phase) [SFinite μ]
    (ν : Measure ℝ) [SFinite ν] (P : ℝ → Lp ℝ 2 μ) (K : ℝ → Phase → ℝ)
    (hP : Integrable P ν)
    (hK : ∀ᵐ s ∂ν, (P s : Phase → ℝ) =ᵐ[μ] K s)
    (hMeas : AEStronglyMeasurable (fun p : ℝ × Phase => K p.1 p.2) (ν.prod μ))
    (ψ : Lp ℝ 2 μ) :
    Integrable (fun p : Phase × ℝ => (ψ : Phase → ℝ) p.1 * K p.2 p.1) (μ.prod ν) := by
  let F (p : ℝ × Phase) := (ψ : Phase → ℝ) p.2 * K p.1 p.2
  have hψ : AEStronglyMeasurable (fun p : ℝ × Phase => (ψ : Phase → ℝ) p.2) (ν.prod μ) := by
    have h := (Lp.memLp ψ).aestronglyMeasurable
    exact h.comp_snd
  have hM : AEStronglyMeasurable F (ν.prod μ) := hψ.mul hMeas
  have hi : Integrable F (ν.prod μ) := by
    rw [integrable_prod_iff hM]
    constructor
    · filter_upwards [hK] with s h
      have hI := (Lp.memLp ψ).integrable_mul (Lp.memLp (P s))
      apply hI.congr
      filter_upwards [h] with p hp
      exact congrArg (fun b => (ψ : Phase → ℝ) p * b) hp
    · refine (hP.norm.const_mul ‖ψ‖).mono' (hM.norm.integral_prod_right') ?_
      filter_upwards [hK] with s h
      have he : (∫ p, ‖F (s, p)‖ ∂μ) = ∫ p, ‖(ψ : Phase → ℝ) p * (P s : Phase → ℝ) p‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards [h] with p hp
        exact congrArg (fun b => ‖(ψ : Phase → ℝ) p * b‖) hp.symm
      rw [he, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact varSup_L2_abs_pair μ ψ (P s)
  exact hi.swap

set_option maxHeartbeats 150000 in
/-- A jointly measurable representative of the operator action can be used to verify the
score equation pointwise almost everywhere before applying the propagator. -/
theorem varSup_score_evolution_ae {α T : ℝ} {f : ℝ → Phase → ℝ}
    [IsProbabilityMeasure (vlasovMeasure f 0)] (D : LinearisedPropagatorData α T f)
    (u : ℝ → Lp ℝ 2 (vlasovMeasure f 0)) (hu : ContinuousOn u (profileTimeInterval T))
    (J : ℝ → Phase → ℝ)
    (hJ : AEStronglyMeasurable (fun p : ℝ × Phase => J p.1 p.2)
      ((volume.restrict (Ioc 0 (T + 1))).prod (vlasovMeasure f 0)))
    (hRep : ∀ s ∈ profileTimeInterval T,
      (D.Tfam s (u s) : Phase → ℝ) =ᵐ[vlasovMeasure f 0] J s)
    (hPoint : ∀ t ∈ profileTimeInterval T, ∀ᵐ p ∂vlasovMeasure f 0,
      (u t : Phase → ℝ) p = (u 0 : Phase → ℝ) p - ∫ s in (0 : ℝ)..t, J s p) :
    ∀ t ∈ profileTimeInterval T, u t = D.Ufam t 0 (u 0) := by
  apply varSup_score_evolution D u hu
  intro t ht
  let μ := vlasovMeasure f 0
  let ν := (volume : Measure ℝ).restrict (Ioc 0 t)
  let P (s : ℝ) := D.Tfam s (u s)
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 (T + 1) := Ioc_subset_Ioc_right ht.2
  have hν : ∀ᵐ s ∂ν, s ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have hi : Integrable P ν := by
    have hc : ContinuousOn P (Icc 0 t) :=
      ((D.T_continuous.clm_apply hu).mono (Icc_subset_Icc_right ht.2))
    exact (hc.intervalIntegrable_of_Icc (μ := volume) ht.1).1
  have hRow : ∀ᵐ s ∂ν, (P s : Phase → ℝ) =ᵐ[μ] J s :=
    hν.mono fun s hs => hRep s ⟨hs.1.le, hs.2.trans ht.2⟩
  have hJ' : AEStronglyMeasurable (fun p : ℝ × Phase => J p.1 p.2) (ν.prod μ) :=
    hJ.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  have hY : (u 0 - u t : Lp ℝ 2 μ) =ᵐ[μ] fun p => ∫ s, J s p ∂ν := by
    filter_upwards [Lp.coeFn_sub (u 0) (u t), hPoint t ht] with p hp hq
    rw [hp, Pi.sub_apply, hq, intervalIntegral.integral_of_le ht.1]
    change (u 0 : Phase → ℝ) p - ((u 0 : Phase → ℝ) p - ∫ s, J s p ∂ν) = _
    abel
  have he := varSup_pointwise_bochner_bridge μ ν P J hi hRow (u 0 - u t) hY
    (fun ψ => varSup_bochner_product_integrable μ ν P J hi hRow hJ' ψ)
  rw [intervalIntegral.integral_of_le ht.1]
  change u t = u 0 - ∫ s, P s ∂ν
  rw [← he]
  abel

end RieszChaos.ProofsB
