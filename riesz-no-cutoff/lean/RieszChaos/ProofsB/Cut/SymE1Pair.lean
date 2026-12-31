module

public import RieszChaos.ProofsB.Mid.MidIndependentActualResidual
public import RieszChaos.ProofsB.Cut.CutMicroRows

public import RieszChaos.ProofsB.Cut.SymRegCenter
@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs

set_option maxHeartbeats 740000 in
/-- Pair transport and retained-force subtraction for a shell drawn
from the sampling law, along the distinct generating characteristics. -/
theorem cut_sym_pair_retained_transport (D : CutTrial) (R₀ : ℕ → ℝ)
    (hd : cut_sym_data D R₀) {N : ℕ} {h r : ℝ} (hh : 0 < h)
    (hβ : ContinuousOn (fun q : ℝ × Phase × Phase =>
      cut_sym_Q D R₀ N r q.1 q.2.1 q.2.2)
      (profileTimeInterval D.T ×ˢ (univ : Set (Phase × Phase))))
    (hpd : ∀ t ∈ profileTimeInterval D.T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase =>
        cut_sym_p D R₀ N r h t q.1 q.2) w)
    (hpg : ContinuousOn (fun w : ℝ × Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase =>
        cut_sym_p D R₀ N r h w.1 q.1 q.2) w.2)
      (profileTimeInterval D.T ×ˢ (univ : Set (Phase × Phase))))
    {s : ℝ} (hs : s ∈ Icc 0 D.T) {Z : Config N} (hZ : IsCollisionFree Z)
    (R : Phase → Phase → Pos) :
    let p := cut_sym_p D R₀ N r h s
    let G (i j : Phase) := fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2
    let E (i : Phase) := rieszField 2 D.g s (position i)
    let K (i k : Phase) := rieszKernel 2 (position i-position k)
    particleTransportDerivative D.T (D.S N)
        (mshPClamp D.T h (cut_sym_Q D R₀ N r) D.flow.Φ) s Z +
      pairKernelAverage (cut_sym_Q D R₀ N r s) Z - midRetainedTerm p R Z =
      pairKernelAverage (fun z w => h⁻¹*cut_sym_hint D R₀ N r h s z w) Z +
        ((N:ℝ)^2)⁻¹*midPairSum (fun i j => G (Z i) (Z j) (K (Z i) (Z j)-2•E (Z i))) +
        ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k => G (Z i) (Z j) (K (Z i) (Z k)-E (Z i)-R (Z i) (Z k))) := by
  intro p G E K
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  let β := cut_sym_Q D R₀ N r
  let q := micTriKernel D.T h β D.flow.Φ
  let Δ (i : Fin N) := rieszAcceleration 2 Z i - E (Z i)
  have hs' := profileTimeInterval_subset hs
  have hS : IsRieszParticleFlow 2 (D.S N) := by simpa only [hd.alpha] using D.hS N
  have hLag := mic_lagWeak_transport D.hT hd.frame hS q
    (micTriDrift D.T h β D.flow.Φ) hpd hpg
    (fun t ht z w => mic_tri_hasDerivWithinAt D.hT hd.frame hh hβ ht z w)
  have hSym (z w) : q s z w = q s w z :=
    mic_tri_symmetric (cut_sym_Q_comm D R₀ N r) s z w
  have hG (z w : Phase) (v : Pos) :
      fderiv ℝ (fun y : Phase => q s y w) z (0,v) = G z w v := by
    have hd : DifferentiableAt ℝ (fun y : Phase => q s y w) z :=
      (hpd s hs' (z,w)).comp z ((differentiable_id.prodMk (differentiable_const w)).differentiableAt)
    let L := ContinuousLinearMap.inr ℝ Pos Pos
    have hL : HasFDerivAt (fun v : Pos => (z.1,v)) L z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have hPv := hd.hasFDerivAt.comp z.2 hL
    change HasFDerivAt (fun v : Pos => p (z.1,v) w) _ z.2 at hPv
    change _ = fderiv ℝ (fun v : Pos => p (z.1,v) w) z.2 v
    rw [hPv.fderiv]
    rfl
  have hForce (i j : Fin N) : micForcePair 2 D.g q s Z i j =
      G (Z i) (Z j) (Δ i) + G (Z j) (Z i) (Δ j) := by
    unfold micForcePair
    rw [show (fun y => q s (Z i) y) = (fun y => q s y (Z i)) from funext (hSym (Z i)),hG,hG]
  have hPair := indd_pair_swap (fun i j : Fin N => G (Z i) (Z j)) Δ
  have hforce : (N:ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      (if i < j then micForcePair 2 D.g q s Z i j else 0) =
      (N:ℝ)⁻¹ * midPairSum (fun i j => G (Z i) (Z j) (Δ i)) := by
    unfold midPairSum
    simp_rw [hForce]
    rw [hPair]
  have hDrift : micTriDrift D.T h β D.flow.Φ s =
      (fun z w => h⁻¹*cut_sym_hint D R₀ N r h s z w - β s z w) := rfl
  rw [ind_transport_clamp_eq hs' Z,hLag.2 hs' hZ,hDrift,indd_pairAvg_sub,hforce]
  have H := mid_independent_retained_balance (fun i j : Fin N => G (Z i) (Z j))
    (fun i => position (Z i)) (rieszKernel 2) (rieszField 2 D.g s) (fun i k => R (Z i) (Z k))
  change (N:ℝ)⁻¹*midPairSum (fun i j => G (Z i) (Z j) (Δ i)) - midRetainedTerm p R Z =
    ((N:ℝ)^2)⁻¹*midPairSum (fun i j => G (Z i) (Z j) (K (Z i) (Z j)-2•E (Z i))) +
    ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k => G (Z i) (Z j) (K (Z i) (Z k)-E (Z i)-R (Z i) (Z k))) at H
  have he : cut_sym_Q D R₀ N r s = β s := rfl
  rw [he]
  linarith only [H]

end RieszChaos.ProofsB
