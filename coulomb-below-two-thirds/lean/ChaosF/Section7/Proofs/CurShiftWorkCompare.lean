module
public import ChaosF.Section7.Proofs.PthWorkShell
public import ChaosF.Section7.Proofs.PthWorkOccupation
public import ChaosF.Section7.Proofs.PthWorkSum

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped RealInnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000 in
/-- Fine work on two curves with the same score coefficient. A small
relative position difference is charged on the shell of the smaller
actual radius, never on an enlarged radius of the unshifted path.
The integrable square-root core profile is treated by monotone
projection on each curve. -/
theorem cur_shift_work_compare {F : Pred} {N : ℕ} (hN : 2≤N) (hβ : BetaRange F.E.β)
    (a b : ℝ) (hab : a≤b) (ε : ℝ) (hε : 0<ε) (he : ε=F.E.ε N)
    (K : Pos→Pos) (hKc : Continuous K) (A H d q : ℝ) (hA : 0≤A) (hH : 0≤H) (hd : 0≤d) (hq : 0≤q)
    (hk : ∀ x y : Pos,y≠0→‖y‖≤‖x‖→‖K x-K y‖≤A*‖x-y‖*pth_work_profile ε ‖y‖*((max ε ‖y‖)^3)⁻¹)
    (hsupp : ∀ x,scRho N≤‖x‖→K x=0)
    (v : Pos) (hv : 0<‖v‖) (X V : Bool→ℝ→Pos) (coef : ℝ→Pos)
    (hc : ContinuousOn coef (Icc a b))
    (hX : ∀ k t,t∈Icc a b→HasDerivWithinAt (X k) (V k t) (Icc a b) t)
    (hV : ∀ k,ContinuousOn (V k) (Icc a b))
    (hvel : ∀ k t,t∈Icc a b→‖V k t-v‖≤‖v‖/4)
    (hpos : ∀ t∈Icc a b,‖X false t-X true t‖≤d)
    (hcoef : ∀ k t,t∈Icc a b→‖X k t‖≤scRho N→‖coef t‖≤H*‖v‖) :
    |q*(∫ t in Icc a b,inner ℝ (K (X false t)) (coef t))-
      q*(∫ t in Icc a b,inner ℝ (K (X true t)) (coef t))|≤
      224*A*H*d*(∑ z∈shells F.E N,∑ k : Bool,if ∃ t∈Icc a b,‖X k t‖≤2*z then q/z^2 else 0) := by
  classical
  let w := ‖v‖
  let J := Icc a b
  let S := shells F.E N
  have hx (k : Bool) : ContinuousOn (X k) J := fun t ht=>(hX k t ht).continuousWithinAt
  let f := fun k t=>q*inner ℝ (K (X k t)) (coef t)
  have hf (k : Bool) : IntegrableOn (f k) J := (continuousOn_const.mul ((hKc.comp_continuousOn (hx k)).inner hc)).integrableOn_Icc
  have hz (z : ℝ) (hz : z∈S) : 0<z := hε.trans_le (he ▸ (pth_work_shell_range F hN hβ z hz).1)
  have Hocc (k : Bool) := pth_work_occupation hab ε hε v hv (hX k) (hV k) (hvel k)
  choose G hGi hGn hGa hGb using Hocc
  let D := fun z k=>if ∃ t∈J,‖X k t‖≤2*z then q*d/z^2 else 0
  let G' := fun z k t=>if ‖X k t‖≤2*z then G k t else 0
  have hD (z : ℝ) (hz : z∈S) (k : Bool) : 0≤D z k := by unfold D; split <;> positivity
  have hG' (z : ℝ) (hz : z∈S) (k : Bool) : IntervalIntegrable (G' z k) volume a b ∧
      (∀ t∈J,0≤G' z k t) ∧ (∫ t in a..b,G' z k t)≤28*z/w := by
    obtain ⟨hI,hB⟩ := hGb k z (he ▸ (pth_work_shell_range F hN hβ z hz).1)
    refine ⟨hI,?_,hB⟩
    intro t ht
    unfold G'; split
    · exact hGn k t ht
    · exact le_rfl
  have hpt (t : ℝ) (ht : t∈J) (k : Bool)
      (hmin : ‖X k t‖≤‖X (!k) t‖) (hzero : X k t≠0)
      (hG : pth_work_profile ε ‖X k t‖≤G k t) :
      f false t=f true t ∨ ∃ z∈S,∃ l : Bool,|f false t-f true t|≤(8*A*H)*(w/z)*D z l*G' z l t := by
    by_cases ho : scRho N≤‖X k t‖
    · have h₁ := hsupp _ ho
      have h₂ := hsupp _ (ho.trans hmin)
      left
      cases k
      · change K (X false t)=0 at h₁
        change K (X true t)=0 at h₂
        simp [f,h₁,h₂]
      · change K (X true t)=0 at h₁
        change K (X false t)=0 at h₂
        simp [f,h₁,h₂]
    obtain ⟨z,hzS,hvisit,hzr⟩ := pth_work_shell F hN hβ ‖X k t‖ (norm_nonneg _) (by linarith [show 0≤‖X k t‖ from norm_nonneg _])
    have hz' : 0<z := hz z hzS
    have hδ : ‖X (!k) t-X k t‖≤d := by cases k <;> simp only [Bool.not_false,Bool.not_true] <;> first | exact hpos t ht | rw [norm_sub_rev]; exact hpos t ht
    have hprof : 0≤pth_work_profile ε ‖X k t‖ := zero_le_one.trans (pth_work_profile_one _ _)
    have hG0 : 0≤G k t := hprof.trans hG
    have hKr := hk _ _ hzero hmin
    have hc' := hcoef k t ht (le_of_not_ge ho)
    have hbound : ‖K (X (!k) t)-K (X k t)‖≤A*d*G k t*(8/z^3) := by
      have hi : ((max ε ‖X k t‖)^3)⁻¹≤8/z^3 := by
        have hpos : 0<z/2 := by positivity
        have H : z/2≤max ε ‖X k t‖ := by rw [he]; linarith
        exact (inv_anti₀ (pow_pos hpos 3) (pow_le_pow_left₀ hpos.le H 3)).trans_eq (by field_simp; norm_num)
      exact hKr.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hδ hA) hG hprof (by positivity)) hi (by positivity) (by positivity))
    have hh : |f (!k) t-f k t|≤(8*A*H)*(w/z)*(q*d/z^2)*G k t := by
      unfold f
      rw [←mul_sub,abs_mul,abs_of_nonneg hq,←inner_sub_left]
      refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hbound hc' (norm_nonneg _) (by positivity))) hq).trans_eq (by ring)
    refine Or.inr ⟨z,hzS,k,?_⟩
    have hD' : D z k=q*d/z^2 := if_pos ⟨t,ht,hvisit⟩
    have hG'' : G' z k t=G k t := if_pos hvisit
    rw [hD',hG'']
    cases k
    · rw [abs_sub_comm]; exact hh
    · exact hh
  have hchoice : ∀ᵐ t ∂volume.restrict (Ioc a b),f false t=f true t ∨
      ∃ z∈S,∃ k : Bool,|f false t-f true t|≤(8*A*H)*(w/z)*D z k*G' z k t := by
    filter_upwards [hGa false,hGa true,ae_restrict_mem measurableSet_Ioc] with t h₀ h₁ ht
    have ht' := Ioc_subset_Icc_self ht
    rcases le_total ‖X false t‖ ‖X true t‖ with hx'|hx'
    · exact hpt t ht' false hx' h₀.1 h₀.2
    · exact hpt t ht' true hx' h₁.1 h₁.2
  have Hsum := pth_work_sum a b (8*A*H) hab (by positivity) S hz (fun _=>w) (fun _=>hv) D hD G' hG' (f false) (f true) (hf false) (hf true) hchoice
  simp_rw [f,integral_const_mul] at Hsum
  refine Hsum.trans_eq ?_
  unfold D
  have hDsum : (∑ z∈S,∑ k : Bool, if ∃ t∈J,‖X k t‖≤2*z then q*d/z^2 else 0)=
      d*(∑ z∈S,∑ k : Bool, if ∃ t∈J,‖X k t‖≤2*z then q/z^2 else 0) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro k _
    split <;> ring
  rw [hDsum]
  ring

end ChaosF.Proofs
