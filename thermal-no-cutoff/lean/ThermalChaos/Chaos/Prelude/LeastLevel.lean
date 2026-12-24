module
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic

@[expose] public section
namespace ThermalChaos.ChaosProofs
open MeasureTheory Set Filter
open scoped ENNReal

/-- A measurable family of levels, with zero when no positive level contains x. -/
theorem measurable_least_positive_level {α : Type*} [MeasurableSpace α]
    (G : ℕ → Set α) (hG : ∀ j, MeasurableSet (G j)) :
    Measurable (fun x : α => sInf {j : ℕ | 1 ≤ j ∧ x ∈ G j}) := by
  apply measurable_to_countable'
  intro n
  by_cases hn : n=0
  · subst n
    have he : {x : α | sInf {j : ℕ | 1 ≤ j ∧ x ∈ G j} = 0} =
      (⋃ j : ℕ, if 1≤j then G j else ∅)ᶜ := by
      ext x
      simp only [mem_setOf_eq,mem_compl_iff,mem_iUnion]
      let S : Set ℕ := {j | 1≤j ∧ x∈G j}
      change sInf S = 0 ↔ ¬ ∃ j, x ∈ (if 1≤j then G j else ∅)
      constructor
      · intro hz ⟨j,hj⟩
        split_ifs at hj with h
        · have hm := Nat.sInf_mem (show S.Nonempty from ⟨j,h,hj⟩)
          rw [hz] at hm
          exact (by omega : ¬ 1≤0) hm.1
        · exact hj
      · intro h
        have hS : S = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro j hj
          exact h ⟨j,by rw [if_pos hj.1];exact hj.2⟩
        rw [hS,Nat.sInf_empty]
    change MeasurableSet {x : α | sInf {j : ℕ | 1 ≤ j ∧ x ∈ G j} = 0}
    rw [he]
    exact (MeasurableSet.iUnion fun j=>by by_cases h:1≤j <;> simp [h,hG]).compl
  · have hn1 : 1≤n := by omega
    have he : {x : α | sInf {j : ℕ | 1≤j ∧ x∈G j} = n} =
        G n ∩ ⋂ j : ℕ, if 1≤j ∧ j<n then (G j)ᶜ else univ := by
      ext x
      simp only [mem_setOf_eq,mem_inter_iff,mem_iInter]
      let S : Set ℕ := {j | 1≤j ∧ x∈G j}
      change sInf S = n ↔ _
      constructor
      · intro hm
        have hne : S.Nonempty := by
          by_contra h
          rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty] at hm
          exact hn hm.symm
        have hs := Nat.sInf_mem hne
        rw [hm] at hs
        refine ⟨hs.2,fun j=>?_⟩
        split_ifs with hj
        · intro h
          have hh := Nat.sInf_le (show j∈S from ⟨hj.1,h⟩)
          omega
        · trivial
      · rintro ⟨hGn,hmiss⟩
        have hnS : n∈S := ⟨hn1,hGn⟩
        have hm := Nat.sInf_mem ⟨n,hnS⟩
        have hle := Nat.sInf_le hnS
        apply le_antisymm hle
        by_contra hnle
        have hh := hmiss (sInf S)
        rw [if_pos ⟨hm.1,lt_of_not_ge hnle⟩] at hh
        exact hh hm.2
    change MeasurableSet {x : α | sInf {j : ℕ | 1 ≤ j ∧ x ∈ G j} = n}
    rw [he]
    exact (hG n).inter (MeasurableSet.iInter fun j=>by by_cases h:1≤j ∧ j<n <;> simp [h,hG])

/-- The layer count needs no monotonicity: for x∈G_n every smaller positive
index than the least level is absent, and the least level is at most n. -/
theorem least_positive_level_layer_cake {α : Type*} [MeasurableSpace α]
    (P : Measure α) (G : ℕ → Set α) (hG : ∀ j, MeasurableSet (G j))
    (n : ℕ) (hn : 1≤n) :
    ∫⁻ x in G n, ((sInf {j : ℕ | 1≤j ∧ x∈G j} : ℕ) : ℝ≥0∞) ∂P ≤
      P (G n) + ∑ j ∈ Finset.Icc 1 n, P (G j)ᶜ := by
  have hs (x : α) (hx : x∈G n) :
      ((sInf {j : ℕ | 1≤j ∧ x∈G j} : ℕ) : ℝ≥0∞) ≤
        1 + ∑ j ∈ Finset.Icc 1 n, (G j)ᶜ.indicator (fun _ => (1:ℝ≥0∞)) x := by
    let S : Set ℕ := {j | 1≤j ∧ x∈G j}
    let m := sInf S
    have hnS : n∈S := ⟨hn,hx⟩
    have hm := Nat.sInf_mem ⟨n,hnS⟩
    have hm1 : 1≤m := hm.1
    have hmn : m≤n := Nat.sInf_le hnS
    have hmiss (j : ℕ) (hj : j ∈ Finset.Ico 1 m) : x ∉ G j := by
      intro h
      have hle : m≤j := Nat.sInf_le (show j∈S from ⟨(Finset.mem_Ico.mp hj).1,h⟩)
      exact not_lt_of_ge hle (Finset.mem_Ico.mp hj).2
    have hsub : Finset.Ico 1 m ⊆ Finset.Icc 1 n := by
      intro j hj
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2.le.trans hmn⟩
    have hsum : (∑ j ∈ Finset.Ico 1 m, (G j)ᶜ.indicator (fun _ => (1:ℝ≥0∞)) x) = (m-1:ℕ) := by
      rw [Finset.sum_congr rfl (fun j hj=>indicator_of_mem (hmiss j hj) _),Finset.sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
    change (m:ℝ≥0∞) ≤ _
    calc
      _ = 1 + ((m-1:ℕ):ℝ≥0∞) := by exact_mod_cast (by omega : m=1+(m-1))
      _ ≤ _ := by
        rw [← hsum]
        have hle : (∑ j ∈ Finset.Ico 1 m, (G j)ᶜ.indicator (fun _ => (1:ℝ≥0∞)) x) ≤
            ∑ j ∈ Finset.Icc 1 n, (G j)ᶜ.indicator (fun _ => (1:ℝ≥0∞)) x :=
          Finset.sum_le_sum_of_subset hsub
        exact add_le_add le_rfl hle
  have hm (j : ℕ) : Measurable ((G j)ᶜ.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator (hG j).compl
  change (∫⁻ x in G n, ((sInf {j : ℕ | 1≤j ∧ x∈G j}:ℕ):ℝ≥0∞) ∂P) ≤ _
  calc
    _ ≤ ∫⁻ x in G n, 1 + ∑ j ∈ Finset.Icc 1 n, (G j)ᶜ.indicator (fun _ => (1:ℝ≥0∞)) x ∂P :=
      lintegral_mono_ae (by filter_upwards [ae_restrict_mem (hG n)] with x hx;exact hs x hx)
    _ = P (G n) + ∑ j ∈ Finset.Icc 1 n, ∫⁻ x in G n, (G j)ᶜ.indicator (fun _=>(1:ℝ≥0∞)) x ∂P := by
      rw [lintegral_add_left measurable_const,lintegral_const,one_mul,Measure.restrict_apply_univ,lintegral_finsetSum _ (fun j _=>hm j)]
    _ ≤ _ := by
      gcongr with j hj
      calc
        _ ≤ ∫⁻ x, (G j)ᶜ.indicator (fun _=>(1:ℝ≥0∞)) x ∂P :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        _ = _ := by rw [lintegral_indicator (hG j).compl,lintegral_const,one_mul,Measure.restrict_apply_univ]

end ThermalChaos.ChaosProofs
