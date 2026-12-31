module

public import RieszChaos.ProofsB.Cut.SubMixturePrimitive
public import RieszChaos.ProofsB.M3.JointShift
public import RieszChaos.ProofsB.Mid.MidRawCorrectionActualReg
public import RieszChaos.ProofsB.MshSSC

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- Fixed-scale smoothness, symmetry and transport differentiability
of the untruncated pair and shifted triple. -/
structure cut_mix_physical_reg (D : CutTrial) {N : ℕ} (P Z : ConfigObservable N) : Prop where
  smoothP : ContDiffOn ℝ 1 (Function.uncurry P) (profileTimeInterval D.T ×ˢ (univ : Set (Config N)))
  smoothZ : ContDiffOn ℝ 1 (Function.uncurry Z) (profileTimeInterval D.T ×ˢ (univ : Set (Config N)))
  symP : ∀ t (τ : Equiv.Perm (Fin N)) X, P t (X ∘ τ) = P t X
  symZ : ∀ t (τ : Equiv.Perm (Fin N)) X, Z t (X ∘ τ) = Z t X
  measP : Measurable (Function.uncurry P)
  measZ : Measurable (Function.uncurry Z)
  tdP : TransportDifferentiable D.T (D.S N) P
  tdZ : TransportDifferentiable D.T (D.S N) Z

set_option maxHeartbeats 420000 in
theorem cut_sub_pair_average_smooth {N : ℕ} {I : Set ℝ} {p : ℝ → Phase → Phase → ℝ}
    (hp : ContDiffOn ℝ 1 (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2)
      (I ×ˢ (univ : Set (Phase × Phase)))) :
    ContDiffOn ℝ 1 (fun q : ℝ × Config N => pairKernelAverage (p q.1) q.2)
      (I ×ˢ (univ : Set (Config N))) := by
  unfold pairKernelAverage
  apply contDiffOn_const.mul
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  by_cases e : i < j
  · simp only [e,ite_true]
    let L (q : ℝ × Config N) : ℝ × Phase × Phase := (q.1,q.2 i,q.2 j)
    have hi : ContDiff ℝ 1 (fun q : ℝ × Config N => q.2 i) :=
      (contDiff_apply ℝ (fun _ : Fin N => Phase) i).comp contDiff_snd
    have hj : ContDiff ℝ 1 (fun q : ℝ × Config N => q.2 j) :=
      (contDiff_apply ℝ (fun _ : Fin N => Phase) j).comp contDiff_snd
    have hl : ContDiff ℝ 1 L := contDiff_fst.prodMk (hi.prodMk hj)
    change ContDiffOn ℝ 1 ((fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2) ∘ L) _
    exact hp.comp hl.contDiffOn (fun q hq => ⟨hq.1,mem_univ _⟩)
  · simp only [e,ite_false]
    exact contDiffOn_const

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
theorem cut_sub_mix_physical_reg (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hN : 1 ≤ N) (sc : MidScales) (hsc : MidPhysicalScales sc N) :
    cut_mix_physical_reg D (midPhysicalP (N := N) D.α D.T (D.F N) D.flow.Φ D.χ sc)
      (midPhysicalZ D.α D.T (D.F N) D.flow.Φ D.χ sc) := by
  obtain ⟨hr,hh,_,hc,hcB,hν,_,_⟩ := hsc
  let β := shellSymmetrisedKernel D.α D.χ (sc.r N) (D.F N)
  let p := shlP D.T (sc.h N) D.α D.χ (sc.r N) (D.F N) D.flow.Φ
  let p' (t : ℝ) := p (micClamp D.T t)
  let A := midAClamped D.α D.T D.χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) (D.F N) D.flow.Φ
  have hΦ := cut_path_flow_all D
  have hβ := cut_sub_mix_shell_param D hm ha hN hr
  have hp := cut_sub_mix_primitive_smooth D hΦ (h := sc.h N) hβ
  have hA := cut_sub_mix_A_smooth D hΦ hm hN hc hcB hν (sc.L N)
  have hp' : ContDiffOn ℝ 1 (fun q : ℝ × Phase × Phase => p' q.1 q.2.1 q.2.2)
      (profileTimeInterval D.T ×ˢ univ) :=
    hp.contDiffOn.congr (fun q hq => by unfold p'; rw [micClamp_of_mem hq.1])
  have hpm : Measurable (fun q : ℝ × Phase × Phase => p' q.1 q.2.1 q.2.2) :=
    (hp.continuous.comp (((micClamp_continuous D.T).comp continuous_fst).prodMk continuous_snd)).measurable
  have hAm : Measurable (fun q : ℝ × Phase × Phase => A q.1 q.2.1 q.2.2) := by
    have H := mid_clamp_kernel_measurable D.hT _ hA.continuousOn
    have he (q : ℝ × Phase × Phase) : A (micClamp D.T q.1) q.2.1 q.2.2 = A q.1 q.2.1 q.2.2 := by
      unfold A midAClamped
      rw [micClamp_of_mem (micClamp_mem D.hT q.1)]
    change Measurable (fun q : ℝ × Phase × Phase => A (micClamp D.T q.1) q.2.1 q.2.2) at H
    simpa only [he] using H
  let P : ConfigObservable N := midPhysicalP D.α D.T (D.F N) D.flow.Φ D.χ sc
  have hP : ContDiffOn ℝ 1 (Function.uncurry P) (profileTimeInterval D.T ×ˢ univ) :=
    cut_sub_pair_average_smooth hp'
  have hβc : ContinuousOn (fun q : ℝ × Phase × Phase => β q.1 q.2.1 q.2.2)
      (profileTimeInterval D.T ×ˢ univ) := by
    apply hβ.cont.continuousOn.congr
    intro q hq
    change β q.1 q.2.1 q.2.2 = β (micClamp D.T q.1) q.2.1 q.2.2
    rw [micClamp_of_mem hq.1]
  have hPj : CutParam (fun t (q : Phase × Phase) => p t q.1 q.2) := cut_param_smooth hp
  have hPg : ContinuousOn (fun w : ℝ × Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => p w.1 q.1 q.2) w.2)
      (profileTimeInterval D.T ×ˢ univ) := hPj.der.continuousOn
  have hPd (s : ℝ) (_ : s ∈ profileTimeInterval D.T) (q : Phase × Phase) :
      DifferentiableAt ℝ (fun w : Phase × Phase => p s w.1 w.2) q := hPj.diff s q
  have hLag := mic_lagWeak_transport D.hT D.frame (D.hS N) p
    (micTriDrift D.T (sc.h N) β D.flow.Φ) hPd hPg
    (fun t ht z w => mic_tri_hasDerivWithinAt D.hT D.frame hh hβc ht z w)
  exact ⟨hP,mthree_joint_shift hp' hA,
    fun t τ X => msh_pairAvg_perm (p' t) (mic_tri_symmetric (mic_shell_symmetric D.α D.χ _ (D.F N)) _) X τ,
    mid_raw_correction_symmetric p' A,
    msh_mshPClamp_measurable D.hT D.frame hβc,
    mid_raw_correction_measurable p' A hpm hAm,
    msh_mshPClamp_transport (α := D.α) (f := D.g) D.hT hLag.1,
    mid_raw_correction_transport (D.hS N) p' A
      (fun q hq => hp'.differentiableOn one_ne_zero q hq)
      (fun q hq => hA.differentiableOn one_ne_zero q hq)⟩

end RieszChaos.ProofsB
