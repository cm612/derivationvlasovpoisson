module
public import ChaosF.Section4.Proofs.ContactListRemove
public import ChaosF.Section4.Proofs.PackingRow

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def contactRowKernel (q d : ℝ) (x y : Pos) : ℝ :=
  q/(max d ‖x-y‖)^3

theorem contact_row_kernel_nonneg (q d : ℝ) (hq : 0≤q) (hd : 0<d) (x y : Pos) : 0≤contactRowKernel q d x y := by
  unfold contactRowKernel
  exact div_nonneg hq (pow_nonneg (hd.le.trans (le_max_left _ _)) _)

theorem contact_row_kernel_symm (q d : ℝ) (x y : Pos) : contactRowKernel q d x y=contactRowKernel q d y x := by
  unfold contactRowKernel; rw [norm_sub_rev]

theorem contact_row_kernel_cont (q d : ℝ) (hd : 0<d) : Continuous (fun p : Pos×Pos=>contactRowKernel q d p.1 p.2) := by
  unfold contactRowKernel
  exact continuous_const.div ((continuous_const.max (continuous_fst.sub continuous_snd).norm).pow _) (fun p=>pow_ne_zero _ (ne_of_gt (hd.trans_le (le_max_left _ _))))

set_option maxHeartbeats 600000 in
/-- Retained-source packing bounds every column, hence the integrated
rows from the omitted sources are large at only O(number omitted) labels. -/
theorem contact_omitted_row_test {N : ℕ} (S : Finset (Fin N)) (a b h q d B : ℝ)
    (hab : a≤b) (hbh : b-a≤h) (hh : 0<h) (hq : 0≤q) (hd : 0<d) (hB : 0<B)
    (Y : ℝ→Fin N→Pos) (hY : ∀ i,ContinuousOn (fun u=>Y u i) (Icc a b))
    (hrow : ∀ u∈Icc a b,∀ x,∑ j∈S,contactRowKernel q d x (Y u j)≤B) :
    ∃ Bad : Finset (Fin N),Bad⊆S ∧ Bad.card≤Sᶜ.card ∧
      ∀ i∈S,i∉Bad→(∫ u in a..b,∑ j∈Finset.univ.erase i,contactRowKernel q d (Y u i) (Y u j))≤2*h*B := by
  let K := fun u i j=>contactRowKernel q d (Y u i) (Y u j)
  let O := fun i=>∫ u in a..b,∑ j∈Sᶜ,K u i j
  let Bad := S.filter (fun i=>h*B<O i)
  have hK (i j : Fin N) : ContinuousOn (fun u=>K u i j) (Icc a b) := by
    unfold K contactRowKernel
    have hnorm : ContinuousOn (fun u=>‖Y u i-Y u j‖) (Icc a b) := ((hY i).sub (hY j)).norm
    have hmax : ContinuousOn (fun u=>max d ‖Y u i-Y u j‖) (Icc a b) :=
      continuous_max.comp_continuousOn ((continuous_const.continuousOn : ContinuousOn (fun _ : ℝ=>d) (Icc a b)).prodMk hnorm)
    exact continuousOn_const.div (hmax.pow _) (fun u hu=>pow_ne_zero _ (ne_of_gt (hd.trans_le (le_max_left _ _))))
  have hInt (i : Fin N) (A : Finset (Fin N)) : IntervalIntegrable (fun u=>∑ j∈A,K u i j) volume a b :=
    by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]; exact continuousOn_finsetSum _ fun j _=>hK i j
  have hO (i : Fin N) : 0≤O i := intervalIntegral.integral_nonneg hab fun u _=>sum_nonneg fun j _=>contact_row_kernel_nonneg q d hq hd _ _
  have hsum : (∑ i∈S,O i)≤(Sᶜ.card:ℝ)*(h*B) := by
    unfold O
    rw [←intervalIntegral.integral_finsetSum (fun i _=>hInt i Sᶜ)]
    have hi : IntervalIntegrable (fun u=>∑ i∈S,∑ j∈Sᶜ,K u i j) volume a b :=
      by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]; exact continuousOn_finsetSum _ fun i _=>continuousOn_finsetSum _ fun j _=>hK i j
    calc
      _ ≤ ∫ _u in a..b,(Sᶜ.card:ℝ)*B := by
        apply intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
        intro u hu
        rw [Finset.sum_comm]
        calc
          _ ≤ ∑ _j∈Sᶜ,B := sum_le_sum fun j _=>by
            simp_rw [show ∀ i,K u i j=K u j i from fun i=>contact_row_kernel_symm q d _ _]
            exact hrow u hu (Y u j)
          _ = _ := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        rw [intervalIntegral.integral_const,smul_eq_mul]
        have he := mul_le_mul_of_nonneg_right hbh (show 0≤(Sᶜ.card:ℝ)*B by positivity)
        linarith only [he]
  have hBad : Bad.card≤Sᶜ.card := by
    have he : (Bad.card:ℝ)*(h*B)≤∑ i∈Bad,O i := by
      calc
        _ = ∑ _i∈Bad,h*B := by simp [nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun i hi=>(mem_filter.mp hi).2.le
    have he' := he.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _=>hO i)).trans hsum)
    exact_mod_cast le_of_mul_le_mul_right he' (mul_pos hh hB)
  refine ⟨Bad,filter_subset _ _,hBad,?_⟩
  intro i hi hni
  have hOi : O i≤h*B := le_of_not_gt (fun h=>hni (mem_filter.mpr ⟨hi,h⟩))
  have hret : (∫ u in a..b,∑ j∈S,K u i j)≤h*B := by
    calc
      _ ≤ ∫ _u in a..b,B := intervalIntegral.integral_mono_on hab (hInt i S) intervalIntegrable_const (fun u hu=>hrow u hu (Y u i))
      _ ≤ _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; exact mul_le_mul_of_nonneg_right hbh hB.le
  have hfull : (∫ u in a..b,∑ j∈Finset.univ.erase i,K u i j)≤(∫ u in a..b,∑ j∈S,K u i j)+O i := by
    rw [←intervalIntegral.integral_add (hInt i S) (hInt i Sᶜ)]
    apply intervalIntegral.integral_mono_on hab (hInt i (Finset.univ.erase i)) ((hInt i S).add (hInt i Sᶜ))
    intro u hu
    have he := Finset.sum_add_sum_compl S (fun j=>K u i j)
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _=>contact_row_kernel_nonneg q d hq hd _ _)
  exact hfull.trans (by linarith)

end ChaosF.Proofs
