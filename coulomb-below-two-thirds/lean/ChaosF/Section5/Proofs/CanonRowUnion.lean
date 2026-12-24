module
public import ChaosF.Section5.Proofs.CanonSignedRows
public import ChaosF.Section5.Proofs.AvgEventUnion

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos
open scoped ENNReal

/-- The union cost for a finite family of arbitrary good sets. -/
theorem canon_union_good {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (a p : ℝ) (hp : 0≤p) (hc : (Fintype.card ι:ℝ)≤p)
    (G : ι → Set Ω) (hm : ∀ i,MeasurableSet (G i))
    (hb : ∀ i,μ (G i)ᶜ≤ENNReal.ofReal (Real.exp (-(a+2)*p))) :
    ∃ F : Set Ω,MeasurableSet F ∧ μ Fᶜ≤ENNReal.ofReal (Real.exp (-a*p)) ∧ ∀ z∈F,∀ i,z∈G i := by
  let Bad := fun i=>(G i)ᶜ
  refine ⟨(⋃ i,Bad i)ᶜ,(MeasurableSet.iUnion fun i=>(hm i).compl).compl,?_,?_⟩
  · rw [compl_compl]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _=>hb i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _=>(Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hExp : p≤Real.exp (2*p) := by linarith [Real.add_one_le_exp (2*p)]
    have heq : Real.exp (2*p)*Real.exp (-(a+2)*p)=Real.exp (-a*p) := by rw [← Real.exp_add]; congr 1; ring
    exact (mul_le_mul_of_nonneg_right (hc.trans hExp) (Real.exp_pos _).le).trans_eq heq
  · intro z hz i
    exact not_not.mp (fun hi=>hz (mem_iUnion.mpr ⟨i,hi⟩))

/-- Full-row to arbitrary retained-list signed row, paying only the
number of deleted labels times the pair cap. -/
theorem canon_subset_row {N : ℕ} (F : Fin N → ℝ) (i : Fin N) (S : Finset (Fin N))
    (b m : ℝ) (hb : 0≤b) (hF : ∀ j,|F j|≤b)
    (hfull : |∑ j ∈ Finset.univ.erase i,F j|≤m) :
    |∑ j ∈ S.erase i,F j|≤m+(Sᶜ.card:ℝ)*b := by
  classical
  have hsub : S.erase i⊆Finset.univ.erase i := Finset.erase_subset_erase _ (Finset.subset_univ _)
  have hsd : SDiff.sdiff (Finset.univ.erase i) (S.erase i)=Sᶜ.erase i := by
    ext j
    simp [Finset.mem_sdiff,Finset.mem_erase]
    tauto
  have he := Finset.sum_sdiff hsub (f:=F)
  rw [hsd] at he
  have heq : (∑ j ∈ S.erase i,F j)=(∑ j ∈ Finset.univ.erase i,F j)-(∑ j ∈ Sᶜ.erase i,F j) := by linarith
  rw [heq]
  have ht : |(∑ j ∈ Finset.univ.erase i,F j)-(∑ j ∈ Sᶜ.erase i,F j)|≤
      |∑ j ∈ Finset.univ.erase i,F j|+|∑ j ∈ Sᶜ.erase i,F j| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (∑ j ∈ Finset.univ.erase i,F j) (-(∑ j ∈ Sᶜ.erase i,F j))
  refine ht.trans (add_le_add hfull ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _=>hF j).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hb

end ChaosF.Proofs
