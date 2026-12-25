module

public import ChaosF.Section9.Proofs.LngCShell
public import ChaosF.Section9.Proofs.LngAClosed
public import Mathlib.MeasureTheory.Function.Floor

/-! # Integrability of the long-interval deferred impulse -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

lemma lngA_oldU_mem_meas {N : ℕ} (R : Run N) (E : Env) (Z : ℝ → Config N)
    (te : ℝ) (D : Block N) (i : Fin N) :
    MeasurableSet {u | i ∈ oldU R E Z te D u} := by
  have hm : Measurable (fun u : ℝ => (D.t₀ + u) / blockLen E.T N) := by fun_prop
  exact (show MeasurableSet {n : ℕ | i ∈ R.U E Z te n} from trivial).preimage hm.nat_floor

lemma lngA_ext_deferred {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (H : Entries N) (R : Run N)
    (E : Env) (Z : ℝ → Config N) (te t : ℝ) (ht : t ∈ Icc 0 D.tf) :
    IntervalIntegrable (fun u => ∑ i ∈ oldU R E Z te D u \ cur D H u,
      ∑ l ∈ Finset.univ.filter (fun l => l ∉ grp D i ∧ D.r u i l ≤ sc xb N), D.F u i l)
      volume 0 t := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
  let S (i : Fin N) := {u | i ∈ oldU R E Z te D u} \ {u | i ∈ cur D H u}
  let B (i l : Fin N) := Icc 0 D.tf ∩ {u | l ∉ grp D i ∧ D.r u i l ≤ sc xb N}
  have hS (i : Fin N) : MeasurableSet (S i) :=
    (lngA_oldU_mem_meas R E Z te D i).diff (lngC_cur_meas D H i)
  have hB (i l : Fin N) : MeasurableSet (B i l) := by
    by_cases h : l ∈ grp D i
    · simp [B, h]
    · simpa only [B, h, not_false_eq_true, true_and] using
        (lngA_closed_r D hD i l (sc xb N)).measurableSet
  have hi (i l : Fin N) : IntegrableOn ((S i ∩ B i l).indicator (fun u => D.F u i l)) (Icc 0 t) :=
    (((lngA_phys_F D hD hN i l).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc).indicator
      ((hS i).inter (hB i l))
  have hsum : IntegrableOn (fun u => ∑ i : Fin N, ∑ l : Fin N,
      (S i ∩ B i l).indicator (fun v => D.F v i l) u) (Icc 0 t) :=
    integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun l _ => hi i l
  refine hsum.congr_fun ?_ measurableSet_Icc
  intro u hu
  have hu' := Icc_subset_Icc_right ht.2 hu
  dsimp only
  conv_rhs => rw [← Finset.filter_univ_mem (oldU R E Z te D u \ cur D H u), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ oldU R E Z te D u \ cur D H u
  · rw [if_pos h, Finset.sum_filter]
    have hmem : u ∈ S i := Finset.mem_sdiff.mp h
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ∉ grp D i ∧ D.r u i l ≤ sc xb N <;>
      simp [Set.indicator, B, hmem, hu', hl]
  · rw [if_neg h]
    have hmem : u ∉ S i := fun hh => h (Finset.mem_sdiff.mpr hh)
    exact Finset.sum_eq_zero fun l _ => by simp [Set.indicator, hmem]

end ChaosF.Proofs
