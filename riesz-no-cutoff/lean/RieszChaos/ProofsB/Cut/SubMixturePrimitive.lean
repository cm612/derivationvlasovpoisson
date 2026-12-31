module

public import RieszChaos.ProofsB.Cut.SubMixtureShellReg
public import RieszChaos.ProofsB.Cut.MovingRaw

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped InnerProductSpace

set_option maxHeartbeats 710000 in
/-- The actual shell kernel has continuous time dependence and continuous
phase derivatives under the mixture law. No time derivative of the score enters. -/
theorem cut_sub_mix_shell_param (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    CutParam (fun t (q : Phase × Phase) => shellSymmetrisedKernel D.α D.χ r (D.F N)
      (micClamp D.T t) q.1 q.2) := by
  let a (t : ℝ) (z : Phase) := velocityScore (D.F N) (micClamp D.T t) z
  have hA : CutParam a := by
    have h := cut_path_symbol_all D N hN
    unfold cut_moving_symbol at h
    rw [ha N] at h
    simpa only [a, flowClamp, micClamp, min_comm] using h
  let E (t : ℝ) (z : Phase) := shellRieszField D.α D.χ r (D.F N) (micClamp D.T t) (position z)
  have hE : CutParam E := cut_sub_mix_shell_field_param D hm hN hr
  let K (q : Phase × Phase) := shellRieszKernel D.α D.χ r (position q.1-position q.2)
  have hK : ContDiff ℝ 1 K :=
    ((mthree_kernel_smooth (α := D.α) D.hχ hr).of_le (by norm_cast)).comp
      (contDiff_fst.fst.sub contDiff_snd.fst)
  let f (t : ℝ) (q : Phase × Phase) := shellLinearisedKernel D.α D.χ r (D.F N)
    (micClamp D.T t) q.1 q.2
  have h₁ : CutParam (fun (_ : ℝ) (q : Phase × Phase) => q.1) :=
    cut_param_smooth contDiff_snd.fst
  have hf : CutParam f := by
    change CutParam (fun t q => ⟪a t q.1, K q - E t q.1⟫_ℝ)
    exact cut_param_inner (cut_param_comp h₁ hA)
      (cut_param_sub (cut_param_smooth (hK.comp contDiff_snd)) (cut_param_comp h₁ hE))
  have hswap : CutParam (fun (_ : ℝ) (q : Phase × Phase) => (q.2,q.1)) :=
    cut_param_smooth (contDiff_snd.snd.prodMk contDiff_snd.fst)
  change CutParam (fun t q => f t q + f t (q.2,q.1))
  exact cut_param_map₂ hf (cut_param_comp hswap hf) (fun q : ℝ × ℝ => q.1+q.2)
    (contDiff_fst.add contDiff_snd)

theorem cut_sub_mix_primitive_smooth (D : CutTrial) (hΦ : cut_flow_smooth D)
    {N : ℕ} {r h : ℝ}
    (hβ : CutParam (fun t (q : Phase × Phase) => shellSymmetrisedKernel D.α D.χ r (D.F N)
      (micClamp D.T t) q.1 q.2)) :
    ContDiff ℝ 1 (fun q : ℝ × Phase × Phase => shlP D.T h D.α D.χ r (D.F N)
      D.flow.Φ q.1 q.2.1 q.2.2) := by
  let β (t : ℝ) (q : Phase × Phase) := shellSymmetrisedKernel D.α D.χ r (D.F N)
      (micClamp D.T t) q.1 q.2
  have he (q : ℝ × Phase × Phase) : (∫ u in (0:ℝ)..h, (1-u/h) •
      β (micClamp D.T (q.1+u))
        (D.flow.Φ (micClamp D.T (q.1+u)) q.1 q.2.1,
          D.flow.Φ (micClamp D.T (q.1+u)) q.1 q.2.2)) =
      shlP D.T h D.α D.χ r (D.F N) D.flow.Φ q.1 q.2.1 q.2.2 := by
    unfold β shlP micTriKernel
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [micClamp_of_mem (micClamp_mem D.hT _),smul_eq_mul]
  have H' := cut_sub_triangular_smooth D hΦ β hβ h
  simpa only [he] using H'

end RieszChaos.ProofsB
