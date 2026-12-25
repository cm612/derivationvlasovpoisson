module

public import ChaosF.Section9.Proofs.LngAExtDeferred
public import ChaosF.Section9.Proofs.LngBExtSplit
public import ChaosF.Section9.Proofs.OmiMixedInt

/-! # Bounding deferred impulse by stopped impulses -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

theorem lngC_conc_sum {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (H : Entries N) (hh : IsHistory D H)
    (R : Run N) (E : Env) (Z : ℝ → Config N) (te t : ℝ) (ht : t ∈ Icc 0 D.tf)
    (U : Finset (Fin N)) (hU : ∀ u ∈ Ioo 0 t, oldU R E Z te D u ⊆ U) :
    deferred R E Z te D H t ≤ ∑ i ∈ U \ D.O, imp D H t i := by
  let G := fun i u => ∑ j ∈ Finset.univ.filter (fun j => j ∉ grp D i ∧ D.r u i j ≤ sc xb N), D.F u i j
  let J := fun i => (Iic (min t (entry D H i))).indicator (G i)
  let S := U \ D.O
  let K := fun u => oldU R E Z te D u \ cur D H u
  have hG (i : Fin N) : IntegrableOn (G i) (Icc 0 t) := by
    refine omi_filter_cont (fun u j => D.F u i j)
      (fun u j => j ∉ grp D i ∧ D.r u i j ≤ sc xb N)
      (fun j => (lngA_phys_F D hD hN i j).mono (Icc_subset_Icc_right ht.2)) ?_
    intro j
    by_cases hj : j ∈ grp D i
    · simp [hj]
    · have he : Icc (0 : ℝ) t ∩ {u | D.r u i j ≤ sc xb N} =
          Icc (0 : ℝ) t ∩ (Icc 0 D.tf ∩ {u | D.r u i j ≤ sc xb N}) := by
        rw [← inter_assoc, inter_eq_left.mpr (Icc_subset_Icc_right ht.2)]
      simp only [hj, not_false_eq_true, true_and]
      rw [he]
      exact measurableSet_Icc.inter (lngA_closed_r D hD i j (sc xb N)).measurableSet
  have hJ (i : Fin N) : IntervalIntegrable (J i) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hG i).indicator measurableSet_Iic)
  have hsum : IntervalIntegrable (fun u => ∑ i ∈ S, J i u) volume 0 t := by
    have he : (∑ i ∈ S, J i) = fun u => ∑ i ∈ S, J i u := by
      funext u
      exact Finset.sum_apply u S J
    rw [← he]
    exact IntervalIntegrable.sum S fun i _ => hJ i
  have hcompare : deferred R E Z te D H t ≤ ∫ u in (0 : ℝ)..t, ∑ i ∈ S, J i u := by
    unfold deferred
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1
      (lngA_ext_deferred hN D hD H R E Z te t ht) hsum
    intro u hu
    have hsub : K u ⊆ S := by
      intro i hi
      obtain ⟨hiU, hin⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨hU u hu hiU, fun h => hin (Finset.mem_union_left _ h)⟩
    change (∑ i ∈ K u, G i u) ≤ ∑ i ∈ S, J i u
    calc
      _ = ∑ i ∈ K u, J i u := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have htime : u ∈ Icc 0 D.tf := ⟨hu.1.le, hu.2.le.trans ht.2⟩
        have he := lngB_entry_of_not_mem_cur D H htime (Finset.mem_sdiff.mp hi).2
        exact (indicator_of_mem (show u ∈ Iic (min t (entry D H i)) from
          le_min hu.2.le he.le) (G i)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
        indicator_nonneg (fun _ _ => Finset.sum_nonneg fun j _ => by
          unfold Block.F Sparse.pairF charge
          positivity) u
  rw [intervalIntegral.integral_finsetSum (fun i _ => hJ i)] at hcompare
  refine hcompare.trans (Finset.sum_le_sum fun i _ => ?_)
  exact (intervalIntegral.integral_indicator (f := G i)
    ⟨le_min ht.1 (lngA_entry_nonneg D hD.range.1 H hh.range i), min_le_left _ _⟩).le

end ChaosF.Proofs
