module
public import ChaosF.Section4.Proofs.FrameFineOuterBudget
public import ChaosF.Section4.Proofs.FrameFineGroupedTelescope

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S6

noncomputable def frameFineWorkAt {N : ℕ} (R : Run N) (E : Env) (Kt : Pos→Pos)
    (Z : ℝ→Config N) (te : ℝ) (S : ℕ→Finset (Fin N)) (j : ℕ) : ℝ :=
  let I := R.inner E Z te j
  I.work E (fineK E Kt N) (S j) (I.ref E Z false)

/-- The precise local comparisons which remain to instantiate from
the Section 6–7 predictor, marker, and current-step theorems.
The scalar witnesses are the canonical forecasts at the two grids;
no hypothesis is added to any frozen statement. -/
structure FrameFineRestartData {N : ℕ} (R : Run N) (E : Env) (Kt : Pos→Pos)
    (Z : ℝ→Config N) (te : ℝ) (S : ℕ→Finset (Fin N)) (g : ℕ) (Λ c : ℝ) where
  forecast : ℕ→ℝ
  current : ℕ→ℝ
  innerForecast : ℕ→ℕ→ℝ
  first : |forecast 0|≤(N:ℝ)^(-c)*(likelihoodScale N*scTau N)
  last : forecast (min (nAvg E.T N) (nSteps (outerLen E.T N) te-g*nAvg E.T N))=0
  outer : ∀ j<min (nAvg E.T N) (nSteps (outerLen E.T N) te-g*nAvg E.T N),
    |forecast j-current j-forecast (j+1)|≤
      Λ*R.outerP E Z te (g*nAvg E.T N+j)*sStar2 E N+(N:ℝ)^(-c)*(likelihoodScale N*sch1 N)
  start : ∀ j<min (nAvg E.T N) (nSteps (outerLen E.T N) te-g*nAvg E.T N),
    |current j-innerForecast j 0|≤(N:ℝ)^(-c)*(likelihoodScale N*sch1 N)
  finish : ∀ j<min (nAvg E.T N) (nSteps (outerLen E.T N) te-g*nAvg E.T N),
    innerForecast j (min (nInner E.T N) (nSteps (innerLen E.T N) te-(g*nAvg E.T N+j)*nInner E.T N))=0
  inner : ∀ j<min (nAvg E.T N) (nSteps (outerLen E.T N) te-g*nAvg E.T N),
    ∀ i<min (nInner E.T N) (nSteps (innerLen E.T N) te-(g*nAvg E.T N+j)*nInner E.T N),
      let k := (g*nAvg E.T N+j)*nInner E.T N+i
      |innerForecast j i-frameFineWorkAt R E Kt Z te S k-innerForecast j (i+1)|≤
        Λ*(R.inner E Z te k).P*sStar2 E N+(N:ℝ)^(-c)*(likelihoodScale N*scH N)

set_option maxHeartbeats 700000 in
/-- Combined deterministic telescope, using the exact aggregate contact
budget on both levels. The two grids are never silently aligned. -/
theorem frame_fine_restart_bound {N : ℕ} (R : Run N) (E : Env) (Kt : Pos→Pos)
    (Z : ℝ→Config N) (te : ℝ) (S : ℕ→Finset (Fin N)) (g : ℕ) (Λ c : ℝ)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hN : 2≤N) (hΛ : 0≤Λ)
    (Cl : ℝ) (hCl : 0≤Cl) (ml : ℕ)
    (hni : 1≤nInner E.T N) (hno : 1≤nOuter E.T N) (hna : 1≤nAvg E.T N)
    (hI : innerLen E.T N∈Icc (scH N/2) (scH N))
    (hO : outerLen E.T N∈Icc (sch1 N/2) (sch1 N))
    (hB : blockLen E.T N∈Icc (scBigH N/2) (scBigH N))
    (hA : avgLen E.T N∈Icc (scTau N/2) (scTau N))
    (hpart₁ : blockLen E.T N=(nOuter E.T N:ℝ)*outerLen E.T N)
    (hpart₂ : outerLen E.T N=(nInner E.T N:ℝ)*innerLen E.T N)
    (hCount : ∀ l<nSteps (blockLen E.T N) te,
      ∑ j∈(range (nSteps (innerLen E.T N) te)).filter (fun j=>j/(nOuter E.T N*nInner E.T N)=l),
        (((R.inner E Z te j).touched Z).card:ℝ)≤
        Cl*logScale N^ml*(likelihoodScale N*(1+scBigH N/hc' N)))
    (hData : FrameFineRestartData R E Kt Z te S g Λ c) :
    |∑ j∈(range (nSteps (innerLen E.T N) te)).filter (fun j=>j/(nAvg E.T N*nInner E.T N)=g),
      frameFineWorkAt R E Kt Z te S j|≤
      7*(N:ℝ)^(-c)*(likelihoodScale N*scTau N)+
      Λ*(6+8*Cl)*logScale N^ml*(likelihoodScale N*scTau N)*(sStar2 E N/scH N+sStar2 E N/hc' N) := by
  let n := nSteps (innerLen E.T N) te
  let m := nSteps (outerLen E.T N) te
  let a := nAvg E.T N
  let b := nInner E.T N
  let O := (range m).filter (fun j=>j/a=g)
  let I := (range n).filter (fun j=>j/(a*b)=g)
  let p := likelihoodScale N
  let h := scH N
  let h1 := sch1 N
  let τ := scTau N
  let ss := sStar2 E N
  let L := logScale N
  let hc := hc' N
  let u := (N:ℝ)^(-c)*p
  have hp : 0≤p := by unfold p likelihoodScale; positivity
  have hu : 0≤u := by unfold u; positivity
  have hh : 0<h := by unfold h scH powScale; positivity
  have hh1 : 0<h1 := by unfold h1 sch1 powScale; positivity
  have hτ : 0<τ := by unfold τ scTau powScale; positivity
  have hhc : 0<hc := by unfold hc hc' scD powScale; positivity
  have hss : 0≤ss := by unfold ss sStar2 charge Env.ε coreRadius; positivity
  have ha : 0<a := by unfold a; omega
  have hb : 0<b := by unfold b; omega
  have hl : 0< innerLen E.T N := (half_pos hh).trans_le hI.1
  have hmap (j : ℕ) (hj : j<n) : j/b<m := frame_fine_slot _ _ te _ hl hpart₂ hb j hj
  let B := fun j=>Λ*R.outerP E Z te j*ss+(N:ℝ)^(-c)*(p*h1)
  let C := fun (_j : ℕ)=>(N:ℝ)^(-c)*(p*h1)
  let D := fun j=>Λ*(R.inner E Z te j).P*ss+(N:ℝ)^(-c)*(p*h)
  have htel := frame_fine_grouped_telescope n m a b g ha hb hmap hData.forecast hData.current
    hData.innerForecast (frameFineWorkAt R E Kt Z te S) B C D hData.outer hData.start hData.finish hData.inner
  have hcardO : (O.card:ℝ)≤(a:ℝ) := by exact_mod_cast frame_fine_group_card m a g ha
  have hcardI : (I.card:ℝ)≤((a*b:ℕ):ℝ) := by exact_mod_cast frame_fine_group_card n (a*b) g (Nat.mul_pos ha hb)
  have hlenO : (a:ℝ)*h1≤2*τ := by
    have h := mul_le_mul_of_nonneg_left hO.1 (show 0≤(a:ℝ) by positivity)
    change (a:ℝ)*(h1/2)≤avgLen E.T N at h
    linarith [hA.2]
  have hlenI : ((a*b:ℕ):ℝ)*h≤2*τ := by
    have hEq : ((a*b:ℕ):ℝ)*innerLen E.T N=avgLen E.T N := by unfold a b avgLen; rw [hpart₂]; push_cast; ring
    have h := mul_le_mul_of_nonneg_left hI.1 (show 0≤((a*b:ℕ):ℝ) by positivity)
    rw [hEq] at h; linarith [hA.2]
  have hBO : (O.card:ℝ)*u*h1≤2*u*τ := by
    have h := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hcardO hh1.le).trans hlenO) hu
    nlinarith only [h]
  have hBI : (I.card:ℝ)*u*h≤2*u*τ := by
    have h := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hcardI hh.le).trans hlenI) hu
    nlinarith only [h]
  have hInner := frame_fine_inner_budget R E Z te hN Cl hCl ml hni hno hna hI hB hA hpart₁ hpart₂ hCount g
  have hOuter := frame_fine_outer_budget R E Z te hN (2+4*Cl) (by positivity) ml hni hna hI hO hA hpart₂ g hInner
  have hBudget : (∑ j∈O,R.outerP E Z te j)+(∑ j∈I,(R.inner E Z te j).P)≤
      (6+8*Cl)*L^ml*(p*τ)*(1/h+1/hc) :=
    (add_le_add hOuter hInner).trans_eq (by ring)
  have hbSum : (∑ j∈O,B j)+(∑ j∈O,C j)+∑ j∈I,D j=
      Λ*ss*((∑ j∈O,R.outerP E Z te j)+(∑ j∈I,(R.inner E Z te j).P))+
        2*(O.card:ℝ)*u*h1+(I.card:ℝ)*u*h := by
    unfold B C D u
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
    -- factor the constant multipliers on either grid
    have he (G : Finset ℕ) (f : ℕ→ℝ) : (∑ j∈G,Λ*f j*ss)=Λ*ss*∑ j∈G,f j := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro j hj; ring
    simp only [he]
    ring
  have hF : |hData.forecast 0|≤u*τ := hData.first.trans_eq (by unfold u; ring)
  have hlast : |hData.forecast (min a (m-g*a))|=0 := by rw [hData.last,abs_zero]
  change |∑ j∈I,frameFineWorkAt R E Kt Z te S j|≤_
  refine htel.trans ?_
  change |hData.forecast 0|+|hData.forecast (min a (m-g*a))|+(∑ j∈O,B j)+
    (∑ j∈O,C j)+∑ j∈I,D j≤_
  rw [hlast,add_zero,show |hData.forecast 0|+(∑ j∈O,B j)+(∑ j∈O,C j)+∑ j∈I,D j=
    |hData.forecast 0|+((∑ j∈O,B j)+(∑ j∈O,C j)+∑ j∈I,D j) by ring,hbSum]
  have hpay := mul_le_mul_of_nonneg_left hBudget (mul_nonneg hΛ hss)
  calc
    _ ≤ 7*u*τ+Λ*ss*((6+8*Cl)*L^ml*(p*τ)*(1/h+1/hc)) := by nlinarith only [hF,hBO,hBI,hpay]
    _ = _ := by unfold u; ring

end ChaosF.Proofs
