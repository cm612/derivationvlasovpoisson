module

public import ChaosF.Section3.Proofs.HistoryCont
public import ChaosF.Section3.RegularDefs

/-! # Integrability of the three components of the mixed impulse -/

@[expose] public section

namespace ChaosF.Proofs

open Set S3 MeasureTheory Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

private lemma omi_meas_and {I : Set ℝ} {P Q : ℝ → Prop}
    (h : MeasurableSet (I ∩ {u | P u})) (k : MeasurableSet (I ∩ {u | Q u})) :
    MeasurableSet (I ∩ {u | P u ∧ Q u}) := by
  convert h.inter k using 1
  ext u
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  tauto

private lemma omi_meas_const {a : ℝ} (P : Prop) :
    MeasurableSet (Icc 0 a ∩ {_u | P}) := by
  by_cases h : P <;> simp [h, measurableSet_Icc]

private lemma omi_disp_meas (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hh : H.IsHistory D) (i : Fin N) :
    MeasurableSet (Icc 0 D.tf ∩ {u | H.Displaced D u i}) :=
  omi_meas_and (omi_meas_const _) (omi_meas_and
    (measurableSet_Icc.inter (mem_cur_meas D H i).compl)
    (closed_amax D hD hN H hh.range i _).measurableSet)

private lemma omi_filter_integrable {a : ℝ} (F : ℝ → Fin N → ℝ) (P : ℝ → Fin N → Prop)
    [∀ u i, Decidable (P u i)] (hF : ∀ i, IntegrableOn (fun u => F u i) (Icc 0 a))
    (hP : ∀ i, MeasurableSet (Icc 0 a ∩ {u | P u i})) :
    IntegrableOn (fun u => ∑ i ∈ Finset.univ.filter (fun i => P u i), F u i) (Icc 0 a) := by
  simp_rw [Finset.sum_filter]
  refine integrable_finsetSum _ fun i _ => ?_
  refine ((hF i).indicator (hP i)).congr_fun ?_ measurableSet_Icc
  intro u hu
  by_cases h : P u i <;> simp [Set.indicator, h, hu]

lemma omi_filter_cont {a : ℝ} (F : ℝ → Fin N → ℝ) (P : ℝ → Fin N → Prop)
    [∀ u i, Decidable (P u i)]
    (hF : ∀ i, ContinuousOn (fun u => F u i) (Icc 0 a))
    (hP : ∀ i, MeasurableSet (Icc 0 a ∩ {u | P u i})) :
    IntegrableOn (fun u => ∑ i ∈ Finset.univ.filter (fun i => P u i), F u i) (Icc 0 a) :=
  omi_filter_integrable F P (fun i => (hF i).integrableOn_Icc) hP

lemma omi_y_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (H : Entries N) :
    IntervalIntegrable (fun u => ∑ i ∈ H.cur D u, ∑ j ∈ Finset.univ.filter
      (fun j => j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j), D.F u i j) volume 0 D.tf := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
  have he (u : ℝ) : H.cur D u = Finset.univ.filter (fun i => i ∈ H.cur D u) := by ext; simp
  refine (omi_filter_integrable (fun u i => ∑ j ∈ Finset.univ.filter
    (fun j => j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j), D.F u i j)
    (fun u i => i ∈ H.cur D u) ?_ (fun i => measurableSet_Icc.inter (mem_cur_meas D H i))).congr_fun
    (fun u _ => by exact Finset.sum_congr (he u).symm (fun i _ => rfl)) measurableSet_Icc
  intro i
  refine omi_filter_cont (fun u j => D.F u i j)
    (fun u j => j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j) (phys_F D hD hN i) ?_
  exact fun j => omi_meas_and (measurableSet_Icc.inter (mem_cur_meas D H j).compl)
    (closed_r D hD hN i j _).measurableSet

lemma omi_disp_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hh : H.IsHistory D) :
    IntervalIntegrable (fun u => ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i),
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N),
        D.F u i j) volume 0 D.tf := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
  refine omi_filter_integrable (fun u i => ∑ j ∈ Finset.univ.filter
    (fun j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j)
    (fun u i => H.Displaced D u i) ?_ (omi_disp_meas D hD hN H hh)
  intro i
  refine omi_filter_cont (fun u j => D.F u i j)
    (fun u j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N) (phys_F D hD hN i) ?_
  exact fun j => omi_meas_and (measurableSet_Icc.inter (mem_cur_meas D H j).compl)
    (omi_meas_and (omi_meas_const _) (closed_r D hD hN i j _).measurableSet)

lemma omi_partner_int (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hh : H.IsHistory D) (i : Fin N) :
    IntegrableOn (fun u => ∑ j ∈ H.partners D u i, D.F u i j) (Icc 0 D.tf) := by
  unfold Entries.partners
  refine omi_filter_cont (fun u j => D.F u i j)
    (fun u j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ ¬ H.Displaced D u j ∧ D.r u i j ≤ sc eb N) (phys_F D hD hN i) ?_
  intro j
  have hnot : MeasurableSet (Icc 0 D.tf ∩ {u | ¬H.Displaced D u j}) := by
    convert measurableSet_Icc.diff (omi_disp_meas D hD hN H hh j) using 1
    ext u
    simp only [mem_inter_iff, mem_setOf_eq, mem_diff]
    tauto
  exact omi_meas_and (measurableSet_Icc.inter (mem_cur_meas D H j).compl)
    (omi_meas_and (omi_meas_const _) (omi_meas_and hnot (closed_r D hD hN i j _).measurableSet))

end ChaosF.Proofs
