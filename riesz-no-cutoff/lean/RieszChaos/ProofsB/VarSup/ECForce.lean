module

public import RieszChaos.ProofsB.EcTPair
public import RieszChaos.ProofsB.EcWDiscMeas

@[expose] public section

open MeasureTheory Set
open RieszChaos.Proofs

namespace RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- The spatial derivative of the physical pair kernel, applied to a
direction, is jointly continuous after clamping the initial time. -/
theorem varSup_ec_space_deriv (D : ExactCoulombSetup σ T0 χ f)
    [IsProbabilityMeasure (vlasovMeasure f 0)] {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht0 : 0 ≤ t) (htT0 : t ≤ T0) :
    Continuous (fun q : ℝ × (Phase × Phase) × (Phase × Phase) =>
      fderiv ℝ (fun e : Phase × Phase =>
        exactCoulombPhysicalKernel D N t (ecwCl t q.1) e.1 e.2) q.2.1 q.2.2) := by
  let _ : ContinuousSMul ℝ Pos := inferInstance
  let _ : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let _ : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  let s (q : ℝ × (Phase × Phase) × (Phase × Phase)) := ecwCl t q.1
  have hsc : Continuous s := (ecwCl_cont t).comp continuous_fst
  have hterminal : t ∈ softTimeInterval T0 := ⟨ht0, htT0⟩
  have hsm (q : ℝ × (Phase × Phase) × (Phase × Phase)) :
      s q ∈ softTimeInterval T0 := ecwCl_mem ht0 htT0 q.1
  have hB := (ect_B_cont D D.base.hT0 hN hterminal).comp_continuous
    (hsc.prodMk continuous_snd) (fun q => ⟨hsm q, mem_univ _, mem_univ _⟩)
  convert hB using 1
  funext q
  simp only [exactCoulombPhysicalKernel, Function.comp_apply]
  rw [(ect_P_hasFDerivAt D hN (hsm q) hterminal q.2.1).fderiv,
    ContinuousLinearMap.comp_apply,
    ect_space_deriv_eq (F := ect_F3 D) (ect_F3_contDiffOn D) (hsm q) q.2.1 q.2.2]

/-- The truncated acceleration terms are jointly continuous in the clamped
initial time and in the configuration. -/
theorem varSup_ec_force (D : ExactCoulombSetup σ T0 χ f)
    [IsProbabilityMeasure (vlasovMeasure f 0)] {T : ℝ} (_hTpos : 0 < T) (hT : T ≤ T0)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    Continuous (fun p : ℝ × Config N =>
      exactCoulombTruncatedForceTerm D N (ecwCl t p.1) t p.2) := by
  have hK : Continuous (regularisedKernel 2 χ (exactTruncationScale N)) :=
    pr_regKernel_continuous ⟨by norm_num, by norm_num⟩ D.base.cutoff
      (exactTruncationScale_pos (by omega))
  have hpos (i : Fin N) : Continuous (fun Z : Config N => configPosition Z i) :=
    (continuous_apply i).fst
  have hacc (i : Fin N) : Continuous (fun Z : Config N =>
      regularisedAcceleration χ (exactTruncationScale N) Z i) :=
    (continuous_const (y := (N : ℝ)⁻¹)).smul
      (continuous_finsetSum (Finset.univ.erase i) fun j _ => hK.comp ((hpos i).sub (hpos j)))
  have hvel (i : Fin N) : Continuous (fun p : ℝ × Config N =>
      phaseVelocityTangent (regularisedAcceleration χ (exactTruncationScale N) p.2 i)) :=
    continuous_const.prodMk ((hacc i).comp continuous_snd)
  have hD := varSup_ec_space_deriv D hN ht.1.le (ht.2.trans hT)
  unfold exactCoulombTruncatedForceTerm
  refine continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_)
  by_cases hij : i < j
  · simp only [hij, ite_true, pairKernelVelocityDerivFirst, pairKernelVelocityDerivSecond]
    have hpair : Continuous (fun p : ℝ × Config N => (p.2 i,p.2 j)) :=
      ((continuous_apply i).comp continuous_snd).prodMk
        ((continuous_apply j).comp continuous_snd)
    exact (hD.comp (continuous_fst.prodMk (hpair.prodMk ((hvel i).prodMk continuous_const)))).add
      (hD.comp (continuous_fst.prodMk (hpair.prodMk (continuous_const.prodMk (hvel j)))))
  · simp only [hij, ite_false]
    exact continuous_const

end RieszChaos.ProofsB
