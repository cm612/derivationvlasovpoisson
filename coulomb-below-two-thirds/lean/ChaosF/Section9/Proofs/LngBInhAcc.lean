module

public import ChaosF.Section3.Proofs.MkDataB
public import ChaosF.Section9.Proofs.LngBExtPre
public import ChaosF.Section9.Proofs.LngBMembers

/-! # Exterior accelerations for the work estimate on a long prefix -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory

theorem lngB_inh_acc {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (H : Entries N) (hh : IsHistory D H)
    {n : ℕ} {t : ℝ} (ht : Current D H n t) :
    let A := before D H n
    (∫ u in (0:ℝ)..t, ∑ i ∈ A, ‖Work.acc D.ζ D.ε A (D.γ u) i‖) ≤ extU D H n t ∧
    (∫ u in (0:ℝ)..t, ∑ i ∈ Sparse.members A (entry D H) u,
      ‖Work.acc D.ζ D.ε (Sparse.members A (entry D H) u) (D.γ u) i‖) ≤ extB D H t := by
  intro A
  have hs : t ∈ Icc 0 D.tf := ⟨ht.2.1,ht.2.2.1⟩
  constructor
  · have hF (i j : Fin N) : ContinuousOn (fun u => D.F u i j) (Icc 0 t) :=
      (lngA_phys_F D hD hN i j).mono (Icc_subset_Icc_right hs.2)
    exact mk_int_le hs.1 (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      ((continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => hF i j)
        |>.intervalIntegrable_of_Icc hs.1) (fun u _ => lngB_acc_le D u A)
  · refine mk_int_le hs.1 (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (lngB_extB_integrable hN D hD H hs) ?_
    intro u hu
    dsimp only [A]
    rw [lngB_members_prefix D H hh ht ⟨hu.1.le,hu.2⟩]
    exact lngB_acc_le D u _

end ChaosF.Proofs
