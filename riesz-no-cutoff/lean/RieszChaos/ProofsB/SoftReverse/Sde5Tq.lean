module

public import RieszChaos.ProofsB.SoftReverse.Sde5Sym

/-! # The pair projection `q` of the physical gradient as `indeT` (prefix `sde5_`, P3 result)

`indeT q N z = -pairKernelAverage (sdeTQ μ W s Q) ξ` for `z_i = Φ_{s,0} ξ_i`. -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform RieszChaos.ProofsB.E4Inc

/-- P3: the pair projection of the physical velocity gradient is minus the `sdeTQ` pair average. -/
theorem sde5_indeT_q {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQv : ∀ z w : Phase, |Q z w| ≤ MQ)
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ)
    (hsymm : ∀ z w : Phase, Q z w = Q w z) (N : ℕ) (ξ : Fin N → Phase) :
    indeT (fun y w : Phase => ∫ x : Phase,
        ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x w⟫_ℝ ∂(vlasovMeasure g s))
        N (fun i => Φ s 0 (ξ i))
      = -pairKernelAverage (sdeTQ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q) ξ := by
  have hpt : ∀ j k : Fin N, (∫ x : Phase,
      ⟪beG (sde5Qs Φ s Q) x (Φ s 0 (ξ j)), regularisedForceKernel 2 χ d g s x (Φ s 0 (ξ k))⟫_ℝ
        ∂(vlasovMeasure g s))
      = -sde5P (vlasovMeasure g 0) (sdyW χ d g Φ s) Q (ξ j) (ξ k) := by
    intro j k
    rw [sde5_pair_pull hD hs hQ hQv hQd]
    simp only [sde5_back_forth hD hs]
    rfl
  have hsum : ∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then (∫ x : Phase,
      ⟪beG (sde5Qs Φ s Q) x (Φ s 0 (ξ j)), regularisedForceKernel 2 χ d g s x (Φ s 0 (ξ k))⟫_ℝ
        ∂(vlasovMeasure g s)) else 0)
      = -∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then
          sde5P (vlasovMeasure g 0) (sdyW χ d g Φ s) Q (ξ j) (ξ k) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs with h
    · exact hpt j k
    · simp
  have hK : sdeTQ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q
      = fun a b => sde5P (vlasovMeasure g 0) (sdyW χ d g Φ s) Q a b
        + sde5P (vlasovMeasure g 0) (sdyW χ d g Φ s) Q b a :=
    funext fun a => funext fun b => sde5_sdeTQ_eq hD hs hQ hQv hsymm a b
  rw [hK, pairKernelAverage_symmetrized_eq_indeT]
  unfold indeT
  rw [hsum]
  ring

end RieszChaos.ProofsB
