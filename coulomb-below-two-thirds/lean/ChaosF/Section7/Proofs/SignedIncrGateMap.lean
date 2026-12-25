module
public import ChaosF.Section6.Proofs.FrozenMeanActualMap
public import ChaosF.Section7.Proofs.SignedIncrRowDensity

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- One positive gate witness controls the raw probe and the smooth
comparison map for every subsequent free offset. -/
theorem signed_incr_actual_map_of_gate {F : Pred} {N n : ℕ} (s t : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (ht : t∈Icc s F.θ) (hr : 0<scRf N) (hτ : 0 ≤ scTau N) (hτ1 : scTau N ≤ 1)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (H J : ℝ) (hH : 0 ≤ H) (hJ : 2 ≤ J)
    (hJ' : ∀ k : ℕ, 2 ≤ k → k ≤ 9 → frozenJetConst Bs k ≤ J)
    (hX : ∀ u∈Icc s F.θ, ContDiff ℝ 2 (frozenLeftPath F (N:=N) s (Zh (M e).1) u) ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (frozenLeftPath F (N:=N) s (Zh (M e).1) u) x‖ ≤ H*scRf N^2)
    (hE : ∀ u∈Icc s F.θ,
      ContDiff ℝ 2 (fun x => E F.E.f u (frozenLeftPath F (N:=N) s (Zh (M e).1) u x)) ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (fun x => E F.E.f u (frozenLeftPath F (N:=N) s (Zh (M e).1) u x)) x‖ ≤ H*scRf N^2)
    (hη : frozenErrorConst Bs H*scRf N ≤ 1/16)
    (hP : F.P.Ok) (A Λ : ℝ) (S : Finset (Fin N)) (hS : F.Coarse s Zh A Λ S) (hi : (M e).1∈S)
    (ζ : Fin N → Pos) (hζ : ∀ k, ‖ζ k‖≤1)
    (hm : 0<F.mult s (shift Zh ζ) (M e).1 (M e).2)
    (hτpos : 0<scTau N)
    (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N)
    (hsmall : ∀ B : ℝ, B ≤ 125000/gz 2 N*Λ →
      B ≤ 1 ∧ 2*scTau N+(frozenJetConst Bs 1*B+2*Cf*scTau N^2) ≤ 1/16) :
    let U := ball (0:Pos) 3
    let i := (M e).1
    let j := (M e).2
    let Z (x : Pos) := (F.path s (frozenRawArray Zh M ξ Q ω e x) i t+
      F.corr s (frozenRawArray Zh M ξ Q ω e x) i j t).1
    let φ := frozenNormalize (scRf N) Z
    let η := frozenErrorConst Bs H*scRf N
    ∃ W : Pos → Pos,
      let ψ := frozenNormalize (scRf N) W
      (∀ x∈U, DifferentiableAt ℝ φ x) ∧ ContDiffOn ℝ ∞ₛ ψ U ∧
      (∀ x∈U, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) ∧
      (∀ x∈U, ‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) ∧
      (∀ x∈U, dist (φ x) (ψ x) ≤ η) ∧
      (∀ x∈U, ‖fderiv ℝ φ x-fderiv ℝ ψ x‖ ≤ η) ∧
      (∀ x∈U, ∀ j, 1 ≤ j → j ≤ 9 → ‖iteratedFDeriv ℝ j ψ x‖ ≤ J) := by
  have hB := signed_incr_coarse_row_sum s Zh ζ P Bs T pad Cf cf A Λ h hP S hS
    (M e).1 (M e).2 hi hexp hζ hr hτpos hf hy hu hm
  exact frozen_actual_map_bounds s t Zh M ξ Q ω e P Bs T pad Cf cf h ht hr hτ hτ1 hexp
    H J hH hJ hJ' hX hE hη (hsmall _ hB)

end ChaosF.S7
