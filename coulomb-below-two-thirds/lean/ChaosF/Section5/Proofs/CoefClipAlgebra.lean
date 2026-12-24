module
public import ChaosF.Section5.Proofs.CoefClassDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S5

/-- Scalar row bounds from the two clipping inequalities.
The threshold is imposed on a symmetric upper envelope, not
on the actual matrix, so selected small edges are truly unclipped. -/
theorem coef_clip_row {ι : Type} [DecidableEq ι] (J : Finset ι)
    (A B : ι→Phase) (U W : ι→ℝ) (t b ell z K : ℝ)
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hell : 0 ≤ ell) (hz : 0 ≤ z) (hK : 0 ≤ K)
    (hU : ∀ j∈J,0 ≤ U j) (hW : ∀ j∈J,0 ≤ W j)
    (hA : ∀ j∈J,‖A j‖ ≤ U j) (hB : ∀ j∈J,‖B j‖ ≤ U j ∧ ‖B j‖ ≤ b)
    (hCap : ∀ j∈J,U j ≤ z)
    (hsmall : ∀ j∈J,U j ≤ t → ‖A j-B j‖ ≤ W j)
    (hdeg : ((J.filter (fun j=>t < U j)).card:ℝ) ≤ K)
    (g : Phase→Phase×ℝ) (hg : IsClip ell t g) :
    let big := J.filter (fun j=>t < U j)
    let e := ‖∑ j∈J,B j‖
    let s := ∑ j∈J,W j
    ‖∑ j∈J,g (A j)‖ ≤ e+K*min (2*(ell+t)+b) (z+b)+s ∧
    ‖∑ j∈J,g (A j)‖^2 ≤ 3*(e^2+4*K*(∑ j∈big,U j^2)+s^2) := by
  classical
  intro big e s
  let small := J.filter (fun j=>¬t < U j)
  let r := fun j=>(g (A j)-(B j,0))
  have hB0 (j : ι) : ‖(B j,(0:ℝ))‖=‖B j‖ := by rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  have hbig (j : ι) (hj : j∈big) : ‖r j‖ ≤ min (2*(ell+t)+b) (z+b) ∧ ‖r j‖ ≤ 2*U j := by
    have hjJ := (mem_filter.mp hj).1
    have h := norm_sub_le (g (A j)) (B j,0)
    rw [hB0] at h
    refine ⟨le_min (h.trans (add_le_add (hg.bound _) (hB j hjJ).2))
      (h.trans (add_le_add ((hg.linear _).trans ((hA j hjJ).trans (hCap j hjJ))) (hB j hjJ).2)),?_⟩
    exact h.trans ((add_le_add ((hg.linear _).trans (hA j hjJ)) (hB j hjJ).1).trans_eq (by ring))
  have hsmall' (j : ι) (hj : j∈small) : ‖r j‖ ≤ W j := by
    have hjJ := (mem_filter.mp hj).1
    have hjt := not_lt.mp (mem_filter.mp hj).2
    unfold r
    rw [hg.small _ ((hA j hjJ).trans hjt)]
    change ‖(A j-B j,(0:ℝ)-0)‖ ≤ _
    rw [sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact hsmall j hjJ hjt
  have hsum : (∑ j∈J,g (A j))=(∑ j∈J,B j,0)+(∑ j∈big,r j)+(∑ j∈small,r j) := by
    have he : (∑ j∈J,(B j,(0:ℝ)))=(∑ j∈J,B j,0) := by
      simpa only [AddMonoidHom.inl_apply] using (map_sum (AddMonoidHom.inl Phase ℝ) B J).symm
    have hr : (∑ j∈big,r j)+(∑ j∈small,r j)=∑ j∈J,r j := sum_filter_add_sum_filter_not J (fun j=>t < U j) r
    rw [add_assoc,hr,←he,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold r
    abel
  have hbnd : ‖∑ j∈J,g (A j)‖ ≤ e+(∑ j∈big,‖r j‖)+(∑ j∈small,‖r j‖) := by
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add (norm_add_le _ _ |>.trans ?_) (norm_sum_le _ _)
    have he : ‖(∑ j∈J,B j,(0:ℝ))‖=e := by unfold e; rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    rw [he]
    exact add_le_add_right (norm_sum_le _ _) _
  have hs' : ∑ j∈small,‖r j‖ ≤ s := (sum_le_sum hsmall').trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j hj _=>hW j hj))
  have hb' : ∑ j∈big,‖r j‖ ≤ K*min (2*(ell+t)+b) (z+b) := by
    calc
      _ ≤ ∑ _j∈big,min (2*(ell+t)+b) (z+b) := sum_le_sum fun j hj=>(hbig j hj).1
      _ = (big.card:ℝ)*min (2*(ell+t)+b) (z+b) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hdeg (le_min (by positivity) (by positivity))
  refine ⟨by linarith only [hbnd,hs',hb'],?_⟩
  let T := ∑ j∈big,U j
  have hT : 0 ≤ T := sum_nonneg fun j hj=>hU j (mem_filter.mp hj).1
  have hbt : ∑ j∈big,‖r j‖ ≤ 2*T := by
    calc
      _ ≤ ∑ j∈big,2*U j := sum_le_sum fun j hj=>(hbig j hj).2
      _ = _ := by rw [mul_sum]
  have hT2 : T^2 ≤ K*(∑ j∈big,U j^2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq big (fun _=> (1:ℝ)) U
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right hdeg (sum_nonneg fun _ _=>sq_nonneg _))
  have hnorm : ‖∑ j∈J,g (A j)‖ ≤ e+2*T+s := by linarith only [hbnd,hbt,hs']
  calc
    _ ≤ (e+2*T+s)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ 3*(e^2+4*T^2+s^2) := by nlinarith [sq_nonneg (e-2*T),sq_nonneg (e-s),sq_nonneg (2*T-s)]
    _ ≤ _ := by nlinarith only [hT2]

end ChaosF.Proofs
