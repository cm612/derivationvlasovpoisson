module
public import ChaosF.Section7.Proofs.CurShiftWorkCompare

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped Classical RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- Absolute work on one fast trajectory, charged by q/z rather
than by q/ε at every shell. This is the correct shell bound for
removing the multiplier, including the core ball. -/
theorem cur_shift_work_shell_cap {F : Pred} {N : ℕ} (hN : 2≤N) (hβ : BetaRange F.E.β)
    (a b : ℝ) (hab : a≤b) (ε : ℝ) (hε : 0<ε) (he : ε=F.E.ε N)
    (K : Pos→Pos) (hKc : Continuous K) (A H q : ℝ) (hA : 0≤A) (hH : 0≤H) (hq : 0≤q)
    (hk : ∀ x,‖K x‖≤A/(max ε ‖x‖)^2) (hsupp : ∀ x,scRho N≤‖x‖→K x=0)
    (v : Pos) (hv : 0<‖v‖) (X V coef : ℝ→Pos) (hc : ContinuousOn coef (Icc a b))
    (hX : ∀ t∈Icc a b,HasDerivWithinAt X (V t) (Icc a b) t)
    (hV : ContinuousOn V (Icc a b)) (hvel : ∀ t∈Icc a b,‖V t-v‖≤‖v‖/4)
    (hcoef : ∀ t∈Icc a b,‖X t‖≤scRho N→‖coef t‖≤H*‖v‖) :
    |q*∫ t in Icc a b,inner ℝ (K (X t)) (coef t)|≤
      112*A*H*(∑ z∈shells F.E N,if ∃ t∈Icc a b,‖X t‖≤2*z then q/z else 0) := by
  classical
  let w := ‖v‖
  let J := Icc a b
  let S := shells F.E N
  have hx : ContinuousOn X J := fun t ht=>(hX t ht).continuousWithinAt
  let f := fun t=>q*inner ℝ (K (X t)) (coef t)
  have hf : IntegrableOn f J := (continuousOn_const.mul ((hKc.comp_continuousOn hx).inner hc)).integrableOn_Icc
  have hz (z : ℝ) (hz : z∈S) : 0<z := hε.trans_le (he ▸ (pth_work_shell_range F hN hβ z hz).1)
  obtain ⟨G,hGi,hGn,hGa,hGb⟩ := pth_work_occupation hab ε hε v hv hX hV hvel
  let D := fun (z : ℝ) (k : Bool)=>if k then 0 else if ∃ t∈J,‖X t‖≤2*z then q/z else 0
  let G' := fun (z : ℝ) (_k : Bool) t=>if ‖X t‖≤2*z then G t else 0
  have hD (z : ℝ) (hzS : z∈S) (k : Bool) : 0≤D z k := by have := hz z hzS; unfold D; split_ifs <;> positivity
  have hG' (z : ℝ) (hz : z∈S) (k : Bool) : IntervalIntegrable (G' z k) volume a b ∧
      (∀ t∈J,0≤G' z k t) ∧ (∫ t in a..b,G' z k t)≤28*z/w := by
    obtain ⟨hI,hB⟩ := hGb z (he ▸ (pth_work_shell_range F hN hβ z hz).1)
    refine ⟨hI,?_,hB⟩
    intro t ht
    unfold G'; split
    · exact hGn t ht
    · exact le_rfl
  have hchoice : ∀ᵐ t ∂volume.restrict (Ioc a b),f t=0 ∨
      ∃ z∈S,∃ k : Bool,|f t-0|≤(4*A*H)*(w/z)*D z k*G' z k t := by
    filter_upwards [hGa,ae_restrict_mem measurableSet_Ioc] with t hg ht
    have ht' := Ioc_subset_Icc_self ht
    by_cases ho : scRho N≤‖X t‖
    · exact Or.inl (by unfold f; rw [hsupp _ ho,inner_zero_left,mul_zero])
    obtain ⟨z,hzS,hvisit,hzr⟩ := pth_work_shell F hN hβ ‖X t‖ (norm_nonneg _) (by linarith [norm_nonneg (X t)])
    have hz' := hz z hzS
    have hG1 : 1≤G t := (pth_work_profile_one _ _).trans hg.2
    have hKr : ‖K (X t)‖≤4*A/z^2 := by
      have H : z/2≤max ε ‖X t‖ := by rw [he]; linarith
      have H' := div_le_div_of_nonneg_left hA (sq_pos_of_pos (by positivity : 0<z/2))
        (pow_le_pow_left₀ (by positivity : 0≤z/2) H 2)
      exact (hk _).trans (H'.trans_eq (by field_simp; ring))
    have hcoef' := hcoef t ht' (le_of_not_ge ho)
    have hbound : |f t|≤(4*A*H)*(w/z)*(q/z) := by
      unfold f
      rw [abs_mul,abs_of_nonneg hq]
      exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hKr hcoef' (norm_nonneg _) (by positivity))) hq).trans_eq (by ring)
    refine Or.inr ⟨z,hzS,false,?_⟩
    have hvisit' : ∃ t∈J,‖X t‖≤2*z := ⟨t,ht',hvisit⟩
    have hD0 : D z false=q/z := by unfold D; simp [hvisit']
    have hG0 : G' z false t=G t := if_pos hvisit
    rw [sub_zero,hD0,hG0]
    exact hbound.trans (le_mul_of_one_le_right (by positivity) hG1)
  have Hsum := pth_work_sum a b (4*A*H) hab (by positivity) S hz (fun _=>w) (fun _=>hv) D hD G' hG' f (fun _=>0) hf
    (integrableOn_const measure_Icc_lt_top.ne) hchoice
  simp only [f,integral_const_mul,integral_zero,sub_zero] at Hsum
  refine Hsum.trans_eq ?_
  have hDsum : (∑ z∈S,∑ k : Bool,D z k)=(∑ z∈S,if ∃ t∈J,‖X t‖≤2*z then q/z else 0) := by
    apply Finset.sum_congr rfl
    intro z _
    rw [Fintype.sum_bool]
    simp [D]
  rw [hDsum]
  ring

end ChaosF.Proofs
