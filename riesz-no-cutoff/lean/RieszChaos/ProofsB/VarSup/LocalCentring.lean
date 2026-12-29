module

public import RieszChaos.Proofs.KernelAdjoint

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

set_option maxHeartbeats 100000 in
/-- Subtracting constants from either test leaves the integrated generator pairing unchanged. -/
theorem varSup_local_centring {α T : ℝ} {f : ℝ → Phase → ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)] (D : LinearisedPropagatorData α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (x y : Lp ℝ 2 (vlasovMeasure f 0)) (a b : ℝ) :
    inner ℝ (x - Lp.const 2 (vlasovMeasure f 0) a)
        (J_t D.Tfam t (y - Lp.const 2 (vlasovMeasure f 0) b)) =
      inner ℝ x (J_t D.Tfam t y) := by
  let μ := vlasovMeasure f 0
  have ht₀ : 0 ≤ t := ht.1
  have hinterval : uIcc (0 : ℝ) t ⊆ profileTimeInterval T := by
    rw [uIcc_of_le ht₀]
    exact fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hint : IntervalIntegrable (b_s D.Tfam) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    exact ((D.T_continuous.add (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      D.T_continuous)).mono hinterval)
  have hpair (u v : Lp ℝ 2 μ) :
      inner ℝ u (J_t D.Tfam t v) = ∫ s in (0 : ℝ)..t, inner ℝ u (b_s D.Tfam s v) := by
    let eval : (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) →L[ℝ] ℝ :=
      (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) v)
    exact (eval.intervalIntegral_comp_comm hint).symm
  rw [hpair, hpair]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' := hinterval hs
  have hrep := D.propagator.represents s hs'
  have hcen := D.kernel_centred s hs'
  have hT := RepresentsIntegralOperator.killsConstants hcen hrep
  have hAdj := RepresentsIntegralOperator.killsConstants hcen.transposed
    (Proofs.representsIntegralOperator_adjoint_proof (D.kernel_schur s hs') hrep)
  have hright : b_s D.Tfam s (Lp.const 2 μ b) = 0 := by
    change D.Tfam s (Lp.const 2 μ b) + ((D.Tfam s)†) (Lp.const 2 μ b) = 0
    rw [hT b, hAdj b, add_zero]
  have hleft : inner ℝ (Lp.const 2 μ a) (b_s D.Tfam s y) = 0 := by
    change inner ℝ (Lp.const 2 μ a) (D.Tfam s y + ((D.Tfam s)†) y) = 0
    rw [inner_add_right,
      ← ContinuousLinearMap.adjoint_inner_left (D.Tfam s) y (Lp.const 2 μ a),
      ContinuousLinearMap.adjoint_inner_right, hT a, hAdj a]
    simp
  dsimp only
  rw [map_sub, hright, sub_zero, inner_sub_left, hleft, sub_zero]

end RieszChaos.ProofsB
