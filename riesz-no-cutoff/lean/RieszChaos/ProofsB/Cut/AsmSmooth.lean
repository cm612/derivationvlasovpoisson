module

public import RieszChaos.ProofsB.Cut.AsmCommute

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- Exact tapered transport identity off the collision set. Joint C¹
regularity of the switched pair multiplier supplies both derivative
commutation and the offset integration by parts. -/
theorem cut_asm_transport_of_joint_smooth (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (Z : Config N) (hZ : IsCollisionFree Z)
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval D.T) s) :
    let h := signH D.row N
    let L := cutL D.χ D.row (cut_raw D n N)
    let U := ((1 : ℝ), RieszChaos.rieszParticleField D.α Z)
    let G (i j : Fin N) (u : ℝ) :=
      fderiv ℝ (fun p : ℝ × Config N => L p.1 i j u p.2) (s,Z) U
    let V (i j : Fin N) (u : ℝ) := deriv (fun v => L s i j v Z) u
    (∀ i j : Fin N, i < j →
      ContDiff ℝ 1 (fun p : (ℝ × Config N) × ℝ => L p.1.1 i j p.2 p.1.2)) →
    particleTransportDerivative D.T (D.S N) (cut_primitive D n N) s Z =
      -((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        cut_raw D n N s i j 0 Z) +
      cutA D.row L s Z +
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in (0 : ℝ)..h, (1 - u / h) * (G i j u - V i j u) := by
  intro h L U G V hL
  have hsmooth (i j : Fin N) (hij : i < j) : ContDiff ℝ 1 (fun u : ℝ => L s i j u Z) := by
    let e (u : ℝ) : (ℝ × Config N) × ℝ := ((s,Z),u)
    have he : ContDiff ℝ 1 e :=
      (contDiff_const (c := (s,Z))).prodMk (contDiff_id (E := ℝ))
    change ContDiff ℝ 1 ((fun p : (ℝ × Config N) × ℝ => L p.1.1 i j p.2 p.1.2) ∘ e)
    exact (hL i j hij).comp he
  have hG (i j : Fin N) (hij : i < j) : Continuous (G i j) := by
    let F (u : ℝ) (p : ℝ × Config N) := L p.1 i j u p.2
    let e (p : ℝ × (ℝ × Config N)) : (ℝ × Config N) × ℝ := (p.2,p.1)
    have he : ContDiff ℝ 1 e := contDiff_snd.prodMk contDiff_fst
    have hF : ContDiff ℝ 1 (Function.uncurry F) := by
      change ContDiff ℝ 1 ((fun p : (ℝ × Config N) × ℝ => L p.1.1 i j p.2 p.1.2) ∘ e)
      exact (hL i j hij).comp he
    have hfd := (hF.fderiv (g := fun _ => (s,Z)) (n := 0) contDiff_const (by norm_num)).continuous
    exact hfd.clm_apply continuous_const
  exact cut_asm_transport_identity D n hN s Z G V huniq
    (fun i j hij => (cut_asm_pair_commute D n hN s i j Z hZ (hL i j hij)).hasDerivWithinAt)
    (fun i j hij => (hsmooth i j hij).continuous.continuousOn)
    (fun i j hij u _ => ((hsmooth i j hij).differentiable (by norm_num) u).hasDerivAt)
    (fun i j hij => (hG i j hij).intervalIntegrable _ _)
    (fun i j hij => (hsmooth i j hij).continuous_deriv_one.intervalIntegrable _ _)

end RieszChaos.ProofsB
