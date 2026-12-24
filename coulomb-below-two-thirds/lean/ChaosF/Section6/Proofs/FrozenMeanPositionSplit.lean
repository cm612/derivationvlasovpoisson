module
public import ChaosF.Section6.Proofs.FrozenMeanActualModel

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory

/-- Decompose the position into its launch path, the finite sum of
integrated force contributions, and the integrated mean field. -/
theorem frozen_position_model_split {ι : Type*} (S : Finset ι) (q s t : ℝ) (hst : s ≤ t)
    (K : Pos → Pos) (X E : ℝ → Pos → Pos) (Y : ι → ℝ → Pos) (x : Pos)
    (hK : ∀ k∈S, IntegrableOn (fun u => (t-u) • K (X u x-Y k u)) (Ioc s t))
    (hE : IntegrableOn (fun u => (t-u) • E u x) (Ioc s t)) :
    frozenPositionModel S q s t K X E Y x =
      X t x+q • (∑ k ∈ S, ∫ u in Ioc s t, (t-u) • K (X u x-Y k u)) -
        ∫ u in Ioc s t, (t-u) • E u x := by
  unfold frozenPositionModel
  rw [intervalIntegral.integral_of_le hst]
  have hK' : IntegrableOn (fun u => ∑ k ∈ S, (t-u) • K (X u x-Y k u)) (Ioc s t) :=
    integrable_finsetSum _ hK
  have he : (fun u => (t-u) • (q • ∑ k ∈ S, K (X u x-Y k u) - E u x)) =
      (fun u => q • ∑ k ∈ S, (t-u) • K (X u x-Y k u)-(t-u) • E u x) := by
    funext u
    rw [smul_sub,smul_comm (t-u) q,Finset.smul_sum]
  rw [he]
  have hh : (∫ u in Ioc s t, q • ∑ k∈S, (t-u) • K (X u x-Y k u)-(t-u) • E u x) =
      (∫ u in Ioc s t, q • ∑ k∈S, (t-u) • K (X u x-Y k u)) -
        ∫ u in Ioc s t, (t-u) • E u x :=
    integral_sub (Integrable.smul q hK') hE
  rw [hh,integral_smul,integral_finsetSum _ hK,add_sub_assoc]

end ChaosF.S6
