module

public import RieszChaos.Estimates.BackwardDefs
public import RieszChaos.Proofs.RegKernelFamily
public import RieszChaos.Proofs.PulledBackContinuity2
public import RieszChaos.Proofs.RegBackward1
public import RieszChaos.Proofs.KernelP2
public import RieszChaos.Proofs.KernelP3
public import RieszChaos.Proofs.KernelP13
public import RieszChaos.Proofs.KernelHS
public import RieszChaos.Proofs.SpectralExists
public import RieszChaos.Proofs.SchurOperator

/-!
# Assembly of the regularised backward data (JOB 4)

`exists_regularisedBackwardData_proof` proves the existence statement of
`exists_regularisedBackwardData` (in `RieszChaos/Estimates/Backward.lean`, not imported here).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace
open RieszChaos

namespace RieszChaos.Proofs

/-- Existence of a representing operator `TR_t` for the regularised pulled-back kernel. -/
theorem bd_TR_exists {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∃ TR : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      ∀ t ∈ profileTimeInterval T,
        RepresentsIntegralOperator (regularisedPulledBackKernel α χ R f Φ t) (TR t) := by
  haveI := isProbabilityMeasure_vlasovMeasure_zero hbase
  obtain ⟨M, hM0, hM⟩ := rb_regPulled_bound hα hbase hχ hR Φ
  have hex : ∀ t : ℝ, ∃ S : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
      t ∈ profileTimeInterval T →
        RepresentsIntegralOperator (regularisedPulledBackKernel α χ R f Φ t) S := by
    intro t
    by_cases ht : t ∈ profileTimeInterval T
    · have hc : ContinuousOn (fun q : Phase × Phase =>
          regularisedPulledBackKernel α χ R f Φ t q.1 q.2) (univ : Set (Phase × Phase)) :=
        ContinuousOn.comp
          (g := fun p : ℝ × (Phase × Phase) => regularisedPulledBackKernel α χ R f Φ p.1 p.2.1 p.2.2)
          (f := fun q : Phase × Phase => ((t, q) : ℝ × (Phase × Phase)))
          (rk_family_cont hα hbase hframe hχ hR)
          (continuous_const.prodMk continuous_id).continuousOn (fun q _ => ⟨ht, mem_univ _⟩)
      have hKm : Measurable (Function.uncurry (regularisedPulledBackKernel α χ R f Φ t)) :=
        (continuousOn_univ.mp hc).measurable
      have hMn : ∀ z z', ‖regularisedPulledBackKernel α χ R f Φ t z z'‖ ≤ M :=
        fun z z' => by rw [Real.norm_eq_abs]; exact hM t ht z z'
      obtain ⟨S, hS⟩ := pr_schur_exists_operator (μ := vlasovMeasure f 0) hKm
        (Cr := Real.toNNReal M) (Cc := Real.toNNReal M)
        (Filter.Eventually.of_forall fun z => pr_bounded_row hMn z)
        (Filter.Eventually.of_forall fun z' => pr_bounded_col hMn z')
      exact ⟨S, fun _ => hS⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose TR hTR using hex
  exact ⟨TR, hTR⟩

/-- Spectral data from a linearised propagator with a Hilbert-Schmidt `P_R` at `(0,t)`. -/
theorem bd_spectral_of_prop {μ : Measure Phase} {S : Set ℝ}
    {K : ℝ → Phase → Phase → ℝ} {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hU : IsLinearisedPropagator S K T U)
    (hs0 : (0 : ℝ) ∈ S) {t : ℝ} (ht : t ∈ S) (hHS : IsHilbertSchmidt (A_t_R U t)) :
    Nonempty (HasSpectralResolution (A_t_R U t)) := by
  have hsa : IsSelfAdjoint (A_t_R U t) := by
    unfold A_t_R P_R
    have hB : IsSelfAdjoint (ContinuousLinearMap.adjoint (U t 0) ∘L U t 0) := by
      have h := IsSelfAdjoint.star_mul_self (U t 0)
      rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] at h
    exact (IsSelfAdjoint.sub (IsSelfAdjoint.one _) hB).neg
  have hpos : ∀ x : Lp ℝ 2 μ, x ≠ 0 → 0 < ⟪x, x⟫_ℝ + ⟪A_t_R U t x, x⟫_ℝ := by
    intro x hx
    have hcomp := hU.composition 0 hs0 t ht 0 hs0
    have hid := hU.identity 0 hs0
    have hinv : ∀ y : Lp ℝ 2 μ, U 0 t (U t 0 y) = y := fun y => by
      have := congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L y) (hcomp.trans hid)
      simpa using this
    have hUx : U t 0 x ≠ 0 := fun h => hx (by rw [← hinv x, h, map_zero])
    have hnum : 0 < ‖U t 0 x‖ ^ 2 := pow_pos (norm_pos_iff.2 hUx) 2
    have e : A_t_R U t x = ContinuousLinearMap.adjoint (U t 0) (U t 0 x) - x := by
      simp [A_t_R, P_R] <;> abel
    have key : ⟪x, x⟫_ℝ + ⟪A_t_R U t x, x⟫_ℝ = ‖U t 0 x‖ ^ 2 := by
      rw [e, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
      simp only [real_inner_self_eq_norm_sq]
      ring
    rw [key]
    exact hnum
  exact exists_spectralResolution_of_quadratic_pos (A_t_R U t) hHS hsa hpos

/-- Hilbert-Schmidt property of `A_t^R = -P^R_{0,t}` from a bounded continuous kernel. -/
theorem bd_A_HS {α T : ℝ} {f : ℝ → Phase → ℝ} {P : ℝ → ℝ → Phase → Phase → ℝ}
    (hbase : BaseProfile α T f) {U : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hd : ∀ t ∈ Icc (0:ℝ) (T+1), ContDiff ℝ 1 (fun p : Phase × Phase => P 0 t p.1 p.2))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) (T+1), ∀ t ∈ Icc (0:ℝ) (T+1), ∀ z z' : Phase,
      |P s t z z'| ≤ C)
    (hrep : ∀ t ∈ Icc (0:ℝ) (T+1), RepresentsIntegralOperator (P 0 t) (P_R U 0 t))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) (T+1)) :
    IsHilbertSchmidt (A_t_R U t) := by
  have := isProbabilityMeasure_vlasovMeasure_zero hbase
  have hmem : (0:ℝ) ∈ Icc (0:ℝ) (T+1) := ⟨le_rfl, by linarith [hbase.hT]⟩
  obtain ⟨C, _, hC⟩ := hb
  have hcont : Continuous (fun q : Phase × Phase => P 0 t q.1 q.2) :=
    (hd t ht).continuous
  have hK : IsHilbertSchmidtKernel (vlasovMeasure f 0) (P 0 t) := by
    unfold IsHilbertSchmidtKernel
    refine MemLp.of_bound hcont.aestronglyMeasurable C (Filter.Eventually.of_forall fun q => ?_)
    have h := hC 0 hmem t ht q.1 q.2
    show ‖P 0 t q.1 q.2‖ ≤ C
    rw [Real.norm_eq_abs]
    exact h
  have hPHS : IsHilbertSchmidt (P_R U 0 t) :=
    isHilbertSchmidt_of_representsIntegralOperator_proof hK (hrep t ht)
  obtain ⟨w, b, hs⟩ := hPHS
  refine ⟨w, b, ?_⟩
  unfold A_t_R
  simpa [norm_neg] using hs

/-- **Existence of the regularised backward data** (proof of `exists_regularisedBackwardData`). -/
theorem exists_regularisedBackwardData_proof {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    Nonempty (RegularisedBackwardData α T f χ R) := by
  have := isProbabilityMeasure_vlasovMeasure_zero hbase
  obtain ⟨base⟩ := exists_linearisedPropagatorData_proof hα hbase.toC2
  obtain ⟨TR, hrep⟩ := bd_TR_exists hα hbase base.frame hχ hR
  have hTc : ContinuousOn TR (profileTimeInterval T) :=
    rb_regTR_continuousOn hα hbase hχ hR base.frame hrep
  have hTc' : ContinuousOn TR (Icc (0:ℝ) (T+1)) := hTc
  have hab : (0:ℝ) ≤ T + 1 := by linarith [hbase.hT]
  have hs0 : (0:ℝ) ∈ Icc (0:ℝ) (T+1) := ⟨le_rfl, hab⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hTc'
  have hcontTx : Continuous (kpExt TR 0 (T+1)) :=
    hTc'.comp_continuous (kpProj_continuous 0 (T+1)) (fun x => kpProj_mem hab x)
  have hbdd : ∀ r, ‖kpExt TR 0 (T+1) r‖ ≤ C := fun r => hC _ (kpProj_mem hab r)
  have hrepIcc : ∀ t ∈ Icc (0:ℝ) (T+1),
      RepresentsIntegralOperator (regularisedPulledBackKernel α χ R f base.Φ t) (TR t) :=
    hrep
  have hprop := kp_isProp (K := regularisedPulledBackKernel α χ R f base.Φ) hrepIcc hTc' hab
  have hsmooth : SmoothKernelFamily (vlasovMeasure f 0) (Icc (0:ℝ) (T+1))
      (regularisedPulledBackKernel α χ R f base.Φ) :=
    rk_smoothFamily hα hbase base.frame hχ hR
  have hG := kp_global_of_smooth hab hsmooth
  obtain ⟨P, hPc, hPd, hPb, hPdb, hPdiff, hPsym, hPcen, hPrep⟩ :=
    kp_exists_kernel hG hcontTx hbdd (fun r => hrepIcc (kpProj 0 (T+1) r) (kpProj_mem hab r))
      0 (T+1)
  have hHS : ∀ t ∈ profileTimeInterval T,
      IsHilbertSchmidt (A_t_R (fun x y => pr_U (kpExt TR 0 (T+1)) x y) t) :=
    fun t ht => bd_A_HS hbase (fun t' ht' => hPd 0 hs0 t' ht') hPb
      (fun t' ht' => hPrep 0 hs0 t' ht') t ht
  exact ⟨{ base := base
           TR := TR
           UR := fun x y => pr_U (kpExt TR 0 (T+1)) x y
           regularisedPropagator := hprop
           Pkernel := P
           joint_continuous := hPc
           phase_contDiff := hPd
           bounded := hPb
           bounded_phase_deriv := hPdb
           differentiable_s := hPdiff
           symmetric := hPsym
           centred := hPcen
           represents_Pkernel := hPrep
           spectral := fun t ht => (bd_spectral_of_prop hprop hs0 ht (hHS t ht)).some }⟩

end RieszChaos.Proofs

end
