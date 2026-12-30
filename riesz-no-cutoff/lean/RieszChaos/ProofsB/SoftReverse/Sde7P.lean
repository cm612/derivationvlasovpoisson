module

public import RieszChaos.ProofsB.SoftReverse.Sde7M4e
public import RieszChaos.ProofsB.SoftReverse.Sde5Alg
public import RieszChaos.ProofsB.SoftReverse.Sde5Tq
public import RieszChaos.ProofsB.SoftReverse.Sde5Mean

/-! # M6a: physical-coordinate form of `sdeErr` (prefix `sde7_`)

With `z_i = Φ_{s,0}(ξ_i)` the error `sdeErr` is the algebraic expression of `sde5_P4_alg`. -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.E4Inc

/-- Chain rule in vector form: `D₁Q(Φ_{0,s} z, Φ_{0,s} w)` applied to `DΦ_{0,s}(z)(0,u)`. -/
lemma sde7_P1_vec {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) (z w : Phase) (u : Pos) :
    sdeD1 Q (Φ 0 s z) (Φ 0 s w) (fderiv ℝ (fun y : Phase => Φ 0 s y) z (0, u))
      = ⟪beG (sde5Qs Φ s Q) z w, u⟫_ℝ := by
  unfold sdeD1
  rw [← sde5_chain_first hD hs hQ w z (0, u)]
  exact sde5_fderiv_vel (sde5Qs Φ s Q) (sde5_Qs_contDiff hD hs hQ) w z u

/-- P1 for the force kernel, with an arbitrary second index. -/
lemma sde7_P1 {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) (z w v : Phase) :
    sdeD1 Q (Φ 0 s z) (Φ 0 s w) (sdeK χ d g Φ s (Φ 0 s z) (Φ 0 s v))
      = ⟪beG (sde5Qs Φ s Q) z w, regularisedForceKernel 2 χ d g s z v⟫_ℝ := by
  rw [sde5_sdeK_eq hD hs z v]
  exact sde7_P1_vec hD hs hQ z w _

/-- Pointwise identity: `sdeErr` in the physical coordinates `z_i = Φ_{s,0}(ξ_i)`. -/
lemma sde7_err_phys {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQv : ∀ z w : Phase, |Q z w| ≤ MQ)
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ)
    (hsymm : ∀ z w : Phase, Q z w = Q w z) {N : ℕ} (hN : 1 ≤ N) (ξ : Fin N → Phase) :
    sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q ξ
      = indeA (fun x y w => ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x w⟫_ℝ
            - ∫ x', ⟪beG (sde5Qs Φ s Q) x' y, regularisedForceKernel 2 χ d g s x' w⟫_ℝ
                ∂(vlasovMeasure g s)) N (fun i => Φ s 0 (ξ i))
        + (2 / (N : ℝ)) * pairKernelAverage (sdeTQ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q) ξ
        + ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (⟪beG (sde5Qs Φ s Q) (Φ s 0 (ξ i)) (Φ s 0 (ξ j)),
                regularisedForceKernel 2 χ d g s (Φ s 0 (ξ i)) (Φ s 0 (ξ j))⟫_ℝ
              - pairOverallMean (vlasovMeasure g s)
                  (fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x y⟫_ℝ))
        + (1 / (N : ℝ)) * ∫ z, (∫ z', Q z z' * sdyW χ d g Φ s z z' ∂(vlasovMeasure g 0))
            ∂(vlasovMeasure g 0)
        - ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            ⟪beG (sde5Qs Φ s Q) (Φ s 0 (ξ i)) (Φ s 0 (ξ j)),
              regularisedRieszField 2 χ d g s (position (Φ s 0 (ξ i)))⟫_ℝ := by
  have hK : ∀ i j k : Fin N, sdeD1 Q (ξ i) (ξ j) (sdeK χ d g Φ s (ξ i) (ξ k))
      = ⟪beG (sde5Qs Φ s Q) (Φ s 0 (ξ i)) (Φ s 0 (ξ j)),
          regularisedForceKernel 2 χ d g s (Φ s 0 (ξ i)) (Φ s 0 (ξ k))⟫_ℝ := by
    intro i j k
    have h := sde7_P1 hD hs hQ (Φ s 0 (ξ i)) (Φ s 0 (ξ j)) (Φ s 0 (ξ k))
    simpa only [sde5_back_forth hD hs] using h
  have hE : ∀ i j : Fin N, sdeD1 Q (ξ i) (ξ j) (sdeE χ d g Φ s (ξ i))
      = ⟪beG (sde5Qs Φ s Q) (Φ s 0 (ξ i)) (Φ s 0 (ξ j)),
          regularisedRieszField 2 χ d g s (position (Φ s 0 (ξ i)))⟫_ℝ := by
    intro i j
    have h := sde5_sdeD1_sdeE hD hs hQ (Φ s 0 (ξ i)) (Φ s 0 (ξ j))
    simpa only [sde5_back_forth hD hs] using h
  have hT := sde5_indeT_q hD hs hQ hQv hQd hsymm N ξ
  have hM := sde5_pairMean hD hs hQ hQv hQd
  have P4 := sde5_P4_alg (Nat.one_le_iff_ne_zero.mpr (by omega : N ≠ 0))
    (fun a b c => ⟪beG (sde5Qs Φ s Q) a b, regularisedForceKernel 2 χ d g s a c⟫_ℝ)
    (fun y w => ∫ x, ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x w⟫_ℝ
      ∂(vlasovMeasure g s))
    (fun i => Φ s 0 (ξ i))
    (fun a b => ⟪beG (sde5Qs Φ s Q) a b, regularisedRieszField 2 χ d g s (position a)⟫_ℝ)
    (pairKernelAverage (sdeTQ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q) ξ)
    (∫ z, (∫ z', Q z z' * sdyW χ d g Φ s z z' ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0))
    (pairOverallMean (vlasovMeasure g s)
      (fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x y⟫_ℝ))
    hT hM
  unfold sdeErr
  simp only [hK, hE]
  exact P4

end RieszChaos.ProofsB
