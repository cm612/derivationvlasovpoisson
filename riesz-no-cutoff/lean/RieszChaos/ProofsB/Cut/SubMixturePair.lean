module

public import RieszChaos.ProofsB.Mid.MidIndependentActualResidual
public import RieszChaos.ProofsB.Cut.CutMicroRows

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs

set_option maxHeartbeats 740000 in
/-- Pair transport and retained-force subtraction for a shell drawn
from the sampling law, along the distinct generating characteristics. -/
theorem cut_sub_pair_retained_transport (D : CutTrial) {N : ℕ} {h r : ℝ} (hh : 0 < h)
    (hβ : ContinuousOn (fun q : ℝ × Phase × Phase =>
      shellSymmetrisedKernel D.α D.χ r (D.F N) q.1 q.2.1 q.2.2)
      (profileTimeInterval D.T ×ˢ (univ : Set (Phase × Phase))))
    (hpd : ∀ t ∈ profileTimeInterval D.T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase =>
        shlP D.T h D.α D.χ r (D.F N) D.flow.Φ t q.1 q.2) w)
    (hpg : ContinuousOn (fun w : ℝ × Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase =>
        shlP D.T h D.α D.χ r (D.F N) D.flow.Φ w.1 q.1 q.2) w.2)
      (profileTimeInterval D.T ×ˢ (univ : Set (Phase × Phase))))
    {s : ℝ} (hs : s ∈ Icc 0 D.T) {Z : Config N} (hZ : IsCollisionFree Z)
    (R : Phase → Phase → Pos) :
    let p := shlP D.T h D.α D.χ r (D.F N) D.flow.Φ s
    let G (i j : Phase) := fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2
    let E (i : Phase) := rieszField D.α D.g s (position i)
    let K (i k : Phase) := rieszKernel D.α (position i-position k)
    particleTransportDerivative D.T (D.S N)
        (mshPClamp D.T h (shellSymmetrisedKernel D.α D.χ r (D.F N)) D.flow.Φ) s Z +
      pairKernelAverage (shellSymmetrisedKernel D.α D.χ r (D.F N) s) Z - midRetainedTerm p R Z =
      pairKernelAverage (fun z w => h⁻¹*shlHint D.T h D.α D.χ r (D.F N) D.flow.Φ s z w) Z +
        ((N:ℝ)^2)⁻¹*midPairSum (fun i j => G (Z i) (Z j) (K (Z i) (Z j)-2•E (Z i))) +
        ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k => G (Z i) (Z j) (K (Z i) (Z k)-E (Z i)-R (Z i) (Z k))) := by
  intro p G E K
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  let β := shellSymmetrisedKernel D.α D.χ r (D.F N)
  let q := micTriKernel D.T h β D.flow.Φ
  let Δ (i : Fin N) := rieszAcceleration D.α Z i - E (Z i)
  have hs' := profileTimeInterval_subset hs
  have hLag := mic_lagWeak_transport D.hT D.frame (D.hS N) q
    (micTriDrift D.T h β D.flow.Φ) hpd hpg
    (fun t ht z w => mic_tri_hasDerivWithinAt D.hT D.frame hh hβ ht z w)
  have hSym (z w) : q s z w = q s w z :=
    mic_tri_symmetric (mic_shell_symmetric D.α D.χ r (D.F N)) s z w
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
  have hForce (i j : Fin N) : micForcePair D.α D.g q s Z i j =
      G (Z i) (Z j) (Δ i) + G (Z j) (Z i) (Δ j) := by
    unfold micForcePair
    rw [show (fun y => q s (Z i) y) = (fun y => q s y (Z i)) from funext (hSym (Z i)),hG,hG]
  have hPair := indd_pair_swap (fun i j : Fin N => G (Z i) (Z j)) Δ
  have hforce : (N:ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      (if i < j then micForcePair D.α D.g q s Z i j else 0) =
      (N:ℝ)⁻¹ * midPairSum (fun i j => G (Z i) (Z j) (Δ i)) := by
    unfold midPairSum
    simp_rw [hForce]
    rw [hPair]
  have hDrift : micTriDrift D.T h β D.flow.Φ s =
      (fun z w => h⁻¹*shlHint D.T h D.α D.χ r (D.F N) D.flow.Φ s z w - β s z w) := rfl
  rw [ind_transport_clamp_eq hs' Z,hLag.2 hs' hZ,hDrift,indd_pairAvg_sub,hforce]
  have H := mid_independent_retained_balance (fun i j : Fin N => G (Z i) (Z j))
    (fun i => position (Z i)) (rieszKernel D.α) (rieszField D.α D.g s) (fun i k => R (Z i) (Z k))
  change (N:ℝ)⁻¹*midPairSum (fun i j => G (Z i) (Z j) (Δ i)) - midRetainedTerm p R Z =
    ((N:ℝ)^2)⁻¹*midPairSum (fun i j => G (Z i) (Z j) (K (Z i) (Z j)-2•E (Z i))) +
    ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k => G (Z i) (Z j) (K (Z i) (Z k)-E (Z i)-R (Z i) (Z k))) at H
  have he : shellSymmetrisedKernel D.α D.χ r (D.F N) s = β s := rfl
  rw [he]
  linarith only [H]

end RieszChaos.ProofsB
