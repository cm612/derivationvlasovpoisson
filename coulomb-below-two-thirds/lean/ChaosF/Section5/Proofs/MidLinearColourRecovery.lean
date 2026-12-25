module
public import ChaosF.Section5.Proofs.MidLinearColumn
public import ChaosF.Section5.Proofs.MidPositiveAverage
public import ChaosF.Section5.Proofs.CentralDefectColour
public import ChaosF.Section5.Proofs.NoncentralScalar

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

theorem mid_part_row_sum {N : ℕ} (C : Phase→Phase→Phase×ℝ) (c : Fin N→Bool) (w : Config N)
    (i : Fin N) :
    midPartRow C c w i=∑ k∈(univ.erase i).filter (fun k=>c k=true),C (w i) (w k) := by
  unfold midPartRow midColourSum midClipArray
  rw [sum_filter]
  let f := fun k : Fin N=>if c k=true then if i=k then 0 else C (w i) (w k) else 0
  have hi : f i=0 := by simp [f]
  rw [←sum_erase_add univ f (mem_univ i),hi,add_zero]
  apply sum_congr rfl
  intro k hk
  simp [f,(mem_erase.mp hk).1.symm]

theorem mid_linear_colour_eq {N : ℕ} (G : Phase→Phase→Phase→L[ℝ]ℝ) (C : Phase→Phase→Phase×ℝ)
    (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N) :
    midColumnTotal (midLinearColumn G C S c) S c w=
      centralColourTotal (fun x y z=>G x y (C x z).1) S c w := by
  unfold midColumnTotal midLinearColumn centralColourTotal centralColourColumn centralColourRow
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  rw [mid_part_row_sum,←map_sum]
  -- first projection commutes with the finite row sum
  congr 1
  exact map_sum (AddMonoidHom.fst Phase ℝ) _ _

theorem mid_positive_colour_eq {N : ℕ} (W : Phase→Phase→ℝ) (C : Phase→Phase→Phase×ℝ) (U ell : ℝ)
    (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N) :
    midColumnTotal (midPositiveColumn W C U ell S c) S c w=
      midColourPairTotal (fun i j=>U*W (w i) (w j)) (midClipArray C w) S c
        (fun x=>F0 (4*‖x‖/ell)) := by
  unfold midColumnTotal midPositiveColumn midColourPairTotal centralOffSum
  rw [sum_comm]
  simp_rw [sum_filter]
  apply sum_congr rfl
  intro i hi
  by_cases hic : c i=true
  · simp only [hic,ite_true,true_and]
    have he : (∑ j∈S.erase i, if c j=false then U*W (w i) (w j)*F0 (4*‖midColourSum (midClipArray C w) c i‖/ell) else 0)=
        ∑ j∈S,if c j=false then U*W (w i) (w j)*F0 (4*‖midColourSum (midClipArray C w) c i‖/ell) else 0 := by
      rw [←sum_erase_add S _ hi]
      simp [hic]
    rw [he]
    rfl
  · simp [hic]

theorem mid_F0_sum_majorant (ell b : ℝ) (hell : 0<ell) (hb : 0≤b) (x y : Phase×ℝ) :
    F0 (b*‖x+y‖/ell)≤F0 (2*b*‖x‖/ell)+F0 (2*b*‖y‖/ell) := by
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_add_le x y) hb) hell.le
  have h' : b*‖x+y‖/ell≤b*‖x‖/ell+b*‖y‖/ell := h.trans_eq (by ring)
  change ncF0 (b*‖x+y‖/ell)≤_
  have hm := ncF0_mono (by positivity : 0≤b*‖x+y‖/ell) h'
  have hs := ncF0_sum_majorant (b*‖x‖/ell) (b*‖y‖/ell) (by positivity) (by positivity)
  exact (hm.trans hs).trans_eq (by congr 1 <;> congr 1 <;> ring)

/-- Reinsert the repeated source in a positive F0 row. It is charged
linearly, with the actual clipped norm, even when ell<tStar. -/
theorem mid_positive_full_row {N : ℕ} (C : Phase→Phase→Phase×ℝ) (w : Config N)
    (W : Fin N→Fin N→ℝ) (hW : ∀ i j,0≤W i j) (ell : ℝ) (hell : 0<ell)
    (S : Finset (Fin N)) :
    centralOffSum S (fun i j=>W i j*F0 (‖∑ k∈univ.erase i,C (w i) (w k)‖/ell))≤
      centralOffSum S (fun i j=>W i j*F0 (2*‖∑ k∈(univ.erase i).erase j,midClipArray C w i k‖/ell))+
        2*centralOffSum S (fun i j=>W i j*‖C (w i) (w j)‖/ell) := by
  rw [←central_off_mul,←central_off_add]
  apply central_off_le
  intro i hi j hj
  have hij := (mem_erase.mp hj).1
  have hj' : j∈univ.erase i := mem_erase.mpr ⟨hij,mem_univ _⟩
  have he := sum_erase_add (univ.erase i) (fun k=>C (w i) (w k)) hj'
  have h := mid_F0_sum_majorant ell 1 hell (by norm_num) (∑ k∈(univ.erase i).erase j,C (w i) (w k)) (C (w i) (w j))
  have hdiag : F0 (2*(1:ℝ)*‖C (w i) (w j)‖/ell)≤2*‖C (w i) (w j)‖/ell := by
    unfold F0; norm_num only [mul_one]
    exact mul_le_of_le_one_right (by positivity) (min_le_right _ _)
  have ha : (∑ k∈(univ.erase i).erase j,midClipArray C w i k)=(∑ k∈(univ.erase i).erase j,C (w i) (w k)) := by
    apply sum_congr rfl; intro k hk
    simp [midClipArray,(mem_erase.mp (mem_erase.mp hk).2).1.symm]
  rw [←he,ha]
  have hlocal : F0 (‖(∑ k∈(univ.erase i).erase j,C (w i) (w k))+C (w i) (w j)‖/ell)≤
      F0 (2*‖∑ k∈(univ.erase i).erase j,C (w i) (w k)‖/ell)+2*‖C (w i) (w j)‖/ell := by
    simpa only [one_mul,mul_one] using h.trans (add_le_add le_rfl hdiag)
  exact (mul_le_mul_of_nonneg_left hlocal (hW i j)).trans_eq (by ring)

theorem mid_linear_full_row {N : ℕ} (G : Phase→Phase→Phase→L[ℝ]ℝ) (C : Phase→Phase→Phase×ℝ)
    (w : Config N) (S : Finset (Fin N)) :
    (∑ i∈S,∑ j∈S.erase i,G (w i) (w j) (∑ k∈univ.erase i,C (w i) (w k)).1)=
      centralDistinctTotal (fun x y z=>G x y (C x z).1) S w+
        centralOffSum S (fun i j=>G (w i) (w j) (C (w i) (w j)).1) := by
  unfold centralDistinctTotal centralOffSum
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hj' : j∈univ.erase i := mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_univ _⟩
  rw [←sum_erase_add (univ.erase i) (fun k=>C (w i) (w k)) hj']
  simp only [Prod.fst_add,map_add]
  congr 1
  rw [←map_sum]
  congr 1
  exact map_sum (AddMonoidHom.fst Phase ℝ) _ _

end ChaosF.Proofs
