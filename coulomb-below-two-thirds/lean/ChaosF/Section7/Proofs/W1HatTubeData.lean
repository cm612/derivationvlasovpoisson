module

public import ChaosF.Section7.Proofs.ArrTubeInput
public import ChaosF.Section7.Proofs.ArrTubeCount
public import ChaosF.Section7.Proofs.ArrMonotone
public import ChaosF.Section7.Proofs.ArrVisitDegree
public import ChaosF.Section7.Proofs.ArrVisitIncidence

/-! # Uniform bounds on counts in windows and the coarse incidence graph -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 MeasureTheory Classical

structure W1HatTubeData {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos)
    (κ A : ℝ) (S : Finset (Fin N)) : Prop where
  coarse : ∃ S' : Finset (Fin N), S ⊆ S' ∧ F.Coarse (L.I.from' b) Z 20 A S'
  box : ∀ i ∈ S, ‖(Z i).1‖ ≤ logScale N^2
  spd : ∀ i ∈ S, ∀ j ∈ S, S7.spd F L b Z i j ≤ 4*logScale N^2
  adj : ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ Icc (F.E.ε N) (scRho N),
    Fine F L b Z PredY κ z (Icc L.I.b L.T') i j →
      (F.cgraph (L.I.from' b) Z 20).Adj i j
  count : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ y ∈ Icc (scRf N) (N:ℝ), ∀ u,
    y/scTau N ≤ u → ∀ W : arr_Window, W.Valid F N →
    let B := Hits F L b Z W.w y u W.l W.r
    let V := arr_tube_vol N y u
    ((S.filter fun i => B i ∧ ∃ j ∈ S, j ≠ i ∧ ∃ t ∈ Icc F.α F.θ,
      ‖(F.rel (L.I.from' b) Z i j t).1‖ ≤ 20*scRf N).card:ℝ) ≤
        A*(1+(N:ℝ)^2*scTau N*(scRf N)^2*V) ∧
    ((((S.filter B) ×ˢ S).filter fun e =>
      Fine F L b Z PredY κ z (Icc L.I.b L.T') e.1 e.2).card:ℝ) ≤
        A*(1+(N:ℝ)^2*scTau N*z^2*V)

end ChaosF.Proofs
