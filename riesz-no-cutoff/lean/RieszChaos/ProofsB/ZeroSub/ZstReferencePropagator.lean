module

public import RieszChaos.ProofsB.ZeroSub.ZstReferenceAssembly
public import RieszChaos.ProofsB.ZeroSub.ZstReferenceOperator
public import RieszChaos.ProofsB.HSVolterra
public import RieszChaos.ProofsB.KernelNorm

/-! # Hilbert–Schmidt and constant action of the reference propagator -/

@[expose] public section

open MeasureTheory Set Filter RieszChaos.Proofs
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

theorem zst_prop_hs_all {μ : Measure Phase} {S : Set ℝ} (h0 : (0 : ℝ) ∈ S)
    {K : ℝ → Phase → Phase → ℝ}
    {TR : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {UR : ℝ → ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hprop : IsLinearisedPropagator S K TR UR)
    (hHS : ∀ t ∈ S, IsHilbertSchmidt (UR t 0 - 1))
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    IsHilbertSchmidt (UR t s - 1) := by
  have he : UR t s - 1 = (UR t 0 - UR s 0) ∘L UR 0 s := by
    rw [ContinuousLinearMap.sub_comp, hprop.composition t ht 0 h0 s hs,
      hprop.composition s hs 0 h0 s hs, hprop.identity s hs]
  have hD : IsHilbertSchmidt (UR t 0 - UR s 0) := by
    have he' : UR t 0 - UR s 0 = (UR t 0 - 1) - (UR s 0 - 1) := by abel
    rw [he']
    exact ps_isHilbertSchmidt_sub _ _ (hHS t ht) (hHS s hs)
  rw [he]
  exact ps_isHilbertSchmidt_comp_right _ _ hD

theorem zst_prop_constants_all {μ : Measure Phase} [IsFiniteMeasure μ] {b : ℝ}
    {K : ℝ → Phase → Phase → ℝ}
    {TR : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {UR : ℝ → ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hprop : IsLinearisedPropagator (Icc 0 b) K TR UR)
    (hTR : ContinuousOn TR (Icc 0 b))
    (hHS : ∀ t ∈ Icc 0 b, IsHilbertSchmidtKernel μ (K t))
    (hc : ∀ t ∈ Icc 0 b, IsSeparatelyCentredKernel μ (K t))
    {s t : ℝ} (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b) :
    FixesConstants (UR t s) ∧ FixesConstants ((UR t s)†) := by
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hs.1.trans hs.2⟩
  have hr (r : ℝ) (hr : r ∈ Icc 0 b) : KillsConstants (TR r) :=
    (hprop.represents r hr).killsConstants (hc r hr)
  have hAvg (r : ℝ) (hr : r ∈ Icc 0 b) (u : Lp ℝ 2 μ) :
      integralCLM₂ μ (TR r u) = 0 := by
    have hrep := representsIntegralOperator_adjoint_of_hilbertSchmidt_proof (hHS r hr)
      (hprop.represents r hr)
    have hKill := hrep.killsConstants (show IsSeparatelyCentredKernel μ (transposedKernel (K r))
      from ⟨(hc r hr).2, (hc r hr).1⟩)
    have hinner := ContinuousLinearMap.adjoint_inner_left (TR r) u (Lp.const 2 μ (1 : ℝ))
    rw [hKill, inner_zero_left, inner_const_eq_mul_integralCLM₂, one_mul] at hinner
    exact hinner.symm
  have hf0 (r : ℝ) (hh : r ∈ Icc 0 b) : FixesConstants (UR r 0) :=
    fixesConstants_of_killsConstants hprop hTR hr hh
  have ha0 (r : ℝ) (hh : r ∈ Icc 0 b) : PreservesAverage (UR r 0) :=
    preservesAverage_of_killsAverage hprop hAvg hh
  have hcomp : UR t s ∘L UR s 0 = UR t 0 := hprop.composition t ht s hs 0 h0
  have he (u : Lp ℝ 2 μ) : UR t s (UR s 0 u) = UR t 0 u := by
    simpa using congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L u) hcomp
  refine ⟨fun c => ?_, fixesConstants_adjoint_of_preservesAverage fun u => ?_⟩
  · exact ((congrArg (UR t s) (hf0 s hs c)).symm.trans (he _)).trans (hf0 t ht c)
  · have h_inv (u : Lp ℝ 2 μ) : UR s 0 (UR 0 s u) = u := by
      simpa using congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L u)
        ((hprop.composition s hs 0 h0 s hs).trans (hprop.identity s hs))
    calc
      _ = integralCLM₂ μ (UR t 0 (UR 0 s u)) := by rw [← he, h_inv]
      _ = integralCLM₂ μ (UR 0 s u) := ha0 t ht _
      _ = integralCLM₂ μ u := by rw [← ha0 s hs (UR 0 s u), h_inv]

theorem zst_kernel_operator_hs_bound {μ : Measure Phase} [SFinite μ]
    (k : Lp ℝ 2 (μ.prod μ)) :
    ∃ h : IsHilbertSchmidt (zstKernelOperator k), hsNorm _ h ≤ ‖k‖ := by
  let K (x y : Phase) := k (x,y)
  have hK : IsHilbertSchmidtKernel μ K := Lp.memLp k
  have hr : RepresentsIntegralOperator K (zstKernelOperator k) := by
    have he : hK.toLp _ = k := Lp.toLp_coeFn k hK
    exact he ▸ zst_kernel_operator_rep hK
  have hhs := isHilbertSchmidt_of_representsIntegralOperator_proof hK hr
  refine ⟨hhs, (hsNorm_le_kernelHSNorm_of_representsIntegralOperator hK hr hhs).trans_eq ?_⟩
  have hnorm : ‖k‖ ^ 2 = kernelHSNormSq μ K := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp [K, sq]
  rw [kernelHSNorm, ← hnorm, Real.sqrt_sq (norm_nonneg _)]

theorem zst_prop_of_kernel_path {μ : Measure Phase} [SFinite μ] {b : ℝ} (hb : 0 ≤ b)
    {K : ℝ → Phase → Phase → ℝ} {L : ℝ → Lp ℝ 2 (μ.prod μ)}
    (hL : ContinuousOn L (Icc 0 b))
    (hrep : ∀ t ∈ Icc 0 b, RepresentsIntegralOperator (K t) (zstKernelOperator (L t))) :
    ∃ U : ℝ → ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      IsLinearisedPropagator (Icc 0 b) K (fun t => zstKernelOperator (L t)) U ∧
      ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b, IsHilbertSchmidt (U t s - 1) := by
  let G := fun t => zstKernelOperator (L t)
  have hG : ContinuousOn G (Icc 0 b) := zstKernelOperator.continuous.comp_continuousOn hL
  let U := fun t s => pr_U (kpExt G 0 b) t s
  have hprop : IsLinearisedPropagator (Icc 0 b) K G U := kp_isProp hrep hG hb
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  have hB0 := (norm_nonneg _).trans (hB 0 h0)
  have hHS (t : ℝ) (ht : t ∈ Icc 0 b) : IsHilbertSchmidt (U t 0 - 1) := by
    have hI : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
    apply hsvolterra_isLinearisedPropagator_isHilbertSchmidt ht.1 hI hprop (hG.mono hI)
      (fun s hs => hM s (hI hs)) (mul_nonneg hB0 hb)
    intro s hs
    have hIs : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc le_rfl (hs.2.trans ht.2)
    have hLi : IntervalIntegrable L volume 0 s := (hL.mono hIs).intervalIntegrable_of_Icc hs.1
    rw [show (∫ r in (0:ℝ)..s, G r) = zstKernelOperator (∫ r in (0:ℝ)..s, L r) from
      zstKernelOperator.intervalIntegral_comp_comm hLi]
    obtain ⟨hh, hle⟩ := zst_kernel_operator_hs_bound (∫ r in (0:ℝ)..s, L r)
    refine ⟨hh, hle.trans ?_⟩
    have hN := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := s)
      (fun r hr => hB r (hIs (by
        rw [uIoc_of_le hs.1] at hr
        exact Ioc_subset_Icc_self hr)))
    exact hN.trans (by
      rw [sub_zero, abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_left (hs.2.trans ht.2) hB0)
  exact ⟨U, hprop, fun s hs t ht => zst_prop_hs_all h0 hprop hHS hs ht⟩

#print axioms zst_prop_hs_all
#print axioms zst_prop_constants_all
#print axioms zst_kernel_operator_hs_bound
#print axioms zst_prop_of_kernel_path

end RieszChaos.ProofsB
