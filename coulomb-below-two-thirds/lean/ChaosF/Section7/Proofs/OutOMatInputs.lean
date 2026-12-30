module

public import ChaosF.Section7.Proofs.OutOMatFiveLocal
public import ChaosF.Section7.Proofs.OutONear
public import ChaosF.Section7.Proofs.OutODrowSum
public import ChaosF.Section7.Proofs.OutOUnitSum

@[expose] public section
namespace ChaosF.Proofs

open Set S6 S7 Classical

structure OutOMatInputs {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (κ z A : ℝ) (S₀ S : Finset (Fin N)) : Prop where
  unit : (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k) ≤ A*(N*scTau N^3)
  drow : out_o_sum F L b Z (ypos F L b Z) κ z S
      (fun i _ k => Drow F L b Z i + Drow F L b Z k) ≤ A*out_o_budget L
  rep : out_o_sum F L b Z (ypos F L b Z) κ z S (out_o_Grep F L b Z) ≤ A*scTau N^2
  near : scTau N * (∑ i ∈ S,
      ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E b (Z i) (Z j)),
        Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k *
            out_o_near_term F L b Z S₀ 1 i j k) ≤ tiny L eta
  four : matrixTripleSum S
      (fun i j => Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j)
      (Tw F L b Z (Icc F.α F.θ))
      (fun i j k => ∑ l ∈ ((S₀.erase i).erase j).erase k, out_o_mat_near F L b (Z j) (Z l)) ≤
        A * (N * scTau N ^ 3 * L.I.h * rr L)
  five : ∀ third : Bool,
    out_o_mat_five_sum F L b third Z κ z S₀ S ≤ A*out_o_mat_five_cost F L

end ChaosF.Proofs
