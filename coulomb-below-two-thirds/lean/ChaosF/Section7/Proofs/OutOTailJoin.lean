module

public import ChaosF.Section7.Proofs.OutOTailDiffGood
public import ChaosF.Section7.Proofs.OutOTailFarMean
public import ChaosF.Section7.Proofs.OutOTailBias
public import ChaosF.Section7.Proofs.OutOReceiver
public import ChaosF.Section7.Proofs.TasmScale

/-! # Combining the excess estimates for the two impulse kernels -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7
open scoped ENNReal

noncomputable def out_o_excess {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (χ w : ℝ → ℝ)
    (J : Finset (Fin N)) (Z : Config N) (x : Phase) :=
  scLam N * max 0 (‖out_o_tail_Z F.E L.I b χ (rr L) w J Z x‖ - T0 L/4)

noncomputable def out_o_impulse_row {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (χ : ℝ → ℝ) (J : Finset (Fin N)) (Z : Config N) (x : Phase) :=
  out_o_excess F L b χ (fun u => (L.I.b-u)/L.I.h) J Z x +
    out_o_excess F L b χ (fun _ => 1) J Z x

theorem out_o_excess_dep {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (χ w : ℝ → ℝ)
    (J : Finset (Fin N)) (Z Y : Config N) (he : ∀ i ∈ J, Z i = Y i) (x : Phase) :
    out_o_excess F L b χ w J Z x = out_o_excess F L b χ w J Y x := by
  have ht : out_o_tail_Z F.E L.I b χ (rr L) w J Z x =
      out_o_tail_Z F.E L.I b χ (rr L) w J Y x := by
    unfold out_o_tail_Z arr_weighted_Z
    apply intervalIntegral.integral_congr
    intro u _
    exact Finset.sum_congr rfl fun i hi => by rw [he i hi]
  unfold out_o_excess
  rw [ht]

end ChaosF.Proofs
