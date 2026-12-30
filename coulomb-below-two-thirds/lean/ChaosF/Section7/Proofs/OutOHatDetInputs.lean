module

public import ChaosF.Section7.Proofs.OutOMatFiveLocal
public import ChaosF.Section7.Proofs.OutONear
public import ChaosF.Section7.Proofs.OutODrowSum
public import ChaosF.Section7.Proofs.OutOUnitSum

@[expose] public section
namespace ChaosF.Proofs

open Set S6 S7 Classical

/-- The five-label matrix weight on the supplied translated visit array. -/
noncomputable def out_o_hat_five_sum {N : ℕ} (F : Pred) (L : Restart N) (third : Bool)
    (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (κ z : ℝ) (S₀ S : Finset (Fin N)) :=
  matrixTripleSum S (fun i j => Ww F L false Z y κ z (Icc L.I.b L.T') i j)
    (Tw F L false Z (Icc F.α F.θ))
    (fun i j k => ∑ l ∈ ((S₀.erase i).erase j).erase k, ∑ n ∈ (((S₀.erase i).erase j).erase k).erase l,
      L.I.Bker F.E false (rr L) (Z (if third then k else i)) (Z l) * out_o_mat_near F L false (Z l) (Z n))

/-- The six tests on a common translated visit array. -/
structure OutOHatInputs {N : ℕ} (F : Pred) (L : Restart N)
    (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (κ z A : ℝ) (S₀ S : Finset (Fin N)) : Prop where
  unit : (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L false Z y κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k) ≤ A*(N*scTau N^3)
  drow : out_o_sum F L false Z y κ z S
      (fun i _ k => Drow F L false Z i + Drow F L false Z k) ≤ A*out_o_budget L
  rep : out_o_sum F L false Z y κ z S (out_o_Grep F L false Z) ≤ A*scTau N^2
  near : scTau N * (∑ i ∈ S,
      ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E false (Z i) (Z j)),
        Ww F L false Z y κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k *
            out_o_near_term F L false Z S₀ 1 i j k) ≤ tiny L eta
  four : matrixTripleSum S
      (fun i j => Ww F L false Z y κ z (Icc L.I.b L.T') i j)
      (Tw F L false Z (Icc F.α F.θ))
      (fun i j k => ∑ l ∈ ((S₀.erase i).erase j).erase k, out_o_mat_near F L false (Z j) (Z l)) ≤
        A * (N * scTau N ^ 3 * L.I.h * rr L)
  five : ∀ third : Bool,
    out_o_hat_five_sum F L third Z y κ z S₀ S ≤ A*out_o_mat_five_cost F L

end ChaosF.Proofs
