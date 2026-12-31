module
public import RieszChaos.ProofsB.Cut.SymRegPrimitive
public import RieszChaos.ProofsB.Cut.SymRegAnnulus
public import RieszChaos.ProofsB.Cut.SubMixturePhysicalReg
@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
theorem cut_sym_physical_reg (D : CutTrial) (R : ℕ → ℝ)
    (h : cut_sym_data D R) {N : ℕ} (sc : MidScales) (hsc : MidPhysicalScales sc N) :
    cut_mix_physical_reg D (cut_sym_raw_P D R (N:=N) sc)
      (cut_sym_raw_Z D R (N:=N) sc) := by
  obtain ⟨hr,hh,_,hc,hcB,hν,_,_⟩ := hsc
  let β := cut_sym_Q D R N (sc.r N)
  let p := cut_sym_p D R N (sc.r N) (sc.h N)
  let p' (t : ℝ) := p (micClamp D.T t)
  let A := midAClamped 2 D.T D.χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) D.g D.flow.Φ
  have hp := cut_sym_p_smooth D R h N hr (sc.h N)
  have hA := cut_sym_A_smooth D R h hc hcB hν (sc.L N)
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
  let P : ConfigObservable N := cut_sym_raw_P D R sc
  have hP : ContDiffOn ℝ 1 (Function.uncurry P) (profileTimeInterval D.T ×ˢ univ) :=
    cut_sub_pair_average_smooth hp'
  have hβc := cut_sym_Q_continuousOn D R h N hr
  have hS : IsRieszParticleFlow 2 (D.S N) := by simpa only [h.alpha] using D.hS N
  have hPj : CutParam (fun t (q : Phase × Phase) => p t q.1 q.2) := cut_param_smooth hp
  have hPg : ContinuousOn (fun w : ℝ × Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => p w.1 q.1 q.2) w.2)
      (profileTimeInterval D.T ×ˢ univ) := hPj.der.continuousOn
  have hPd (s : ℝ) (_ : s ∈ profileTimeInterval D.T) (q : Phase × Phase) :
      DifferentiableAt ℝ (fun w : Phase × Phase => p s w.1 w.2) q := hPj.diff s q
  have hLag := mic_lagWeak_transport D.hT h.frame hS p
    (micTriDrift D.T (sc.h N) β D.flow.Φ) hPd hPg
    (fun t ht z w => mic_tri_hasDerivWithinAt D.hT h.frame hh hβc ht z w)
  exact ⟨hP,mthree_joint_shift hp' hA,
    fun t τ X => msh_pairAvg_perm (p' t) (mic_tri_symmetric (cut_sym_Q_comm D R N (sc.r N)) _) X τ,
    mid_raw_correction_symmetric p' A,
    msh_mshPClamp_measurable D.hT h.frame hβc,
    mid_raw_correction_measurable p' A hpm hAm,
    msh_mshPClamp_transport (α := 2) (f := D.g) D.hT hLag.1,
    mid_raw_correction_transport hS p' A
      (fun q hq => hp'.differentiableOn one_ne_zero q hq)
      (fun q hq => hA.differentiableOn one_ne_zero q hq)⟩

end RieszChaos.ProofsB
