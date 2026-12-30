module

public import RieszChaos.ProofsB.Cut.ChargeIndex

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

def cut_charge_degree {N : ℕ} (a : CutChargeIndex N) : ℕ :=
  if a.2.1.val.1 = a.2.2.val.1 then 3 else 4

/-- Each disjoint block is counted with exactly its own number of free labels. -/
def cut_charge_disjoint_at (D : CutTrial) : Prop :=
  cut_uniform D (fun N => (N:ℝ)^(-192/100:ℝ)) fun n N s B =>
    ∀ f : Fin 64 → CutChargeIndex N,
    Pairwise (fun i j => Disjoint (cut_charge_marks (f i)) (cut_charge_marks (f j))) →
    let X := fun Z => ∏ i, cut_charge_piece D n s (f i) Z
    Integrable X (productLaw (D.F N) s N) ∧
      (∫ Z, X Z ∂productLaw (D.F N) s N) ≤ B * ∏ i, ((N:ℝ)^cut_charge_degree (f i))⁻¹

end RieszChaos.ProofsB
