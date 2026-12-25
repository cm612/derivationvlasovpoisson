module
public import ChaosF.Section4.Proofs.FrameFinePartition
public import ChaosF.Section6.PredDefs
public import ChaosF.Section5.Proofs.MidDyadicCount

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

set_option maxHeartbeats 700000 in
theorem frame_fine_inner_budget {N : ℕ} (R : Run N) (E : Env) (Z : ℝ → Config N) (te : ℝ)
    (hN : 2≤N) (Cl : ℝ) (hCl : 0≤Cl) (ml : ℕ)
    (hni : 1≤nInner E.T N) (hno : 1≤nOuter E.T N) (hna : 1≤nAvg E.T N)
    (hI : innerLen E.T N∈Icc (scH N/2) (scH N))
    (hB : blockLen E.T N∈Icc (scBigH N/2) (scBigH N))
    (hA : avgLen E.T N∈Icc (scTau N/2) (scTau N))
    (hpart₁ : blockLen E.T N=(nOuter E.T N:ℝ)*outerLen E.T N)
    (hpart₂ : outerLen E.T N=(nInner E.T N:ℝ)*innerLen E.T N)
    (hCount : ∀ l<nSteps (blockLen E.T N) te,
      ∑ j∈(range (nSteps (innerLen E.T N) te)).filter (fun j=>j/(nOuter E.T N*nInner E.T N)=l),
        (((R.inner E Z te j).touched Z).card:ℝ)≤
        Cl*logScale N^ml*(likelihoodScale N*(1+scBigH N/hc' N))) (g : ℕ) :
    ∑ j∈(range (nSteps (innerLen E.T N) te)).filter (fun j=>j/(nAvg E.T N*nInner E.T N)=g),
      (R.inner E Z te j).P≤
        (2+4*Cl)*logScale N^ml*(likelihoodScale N*scTau N)*(1/scH N+1/hc' N) := by
  let n := nSteps (innerLen E.T N) te
  let k := nAvg E.T N*nInner E.T N
  let b := nOuter E.T N*nInner E.T N
  let S := (range n).filter (fun j=>j/k=g)
  let p := likelihoodScale N
  let h := scH N
  let H := scBigH N
  let τ := scTau N
  let Hc := hc' N
  let L := logScale N
  let l := innerLen E.T N
  have hL : 1≤L := mid_logScale_one_le N hN
  have hp : 0≤p := by unfold p likelihoodScale; positivity
  have hh : 0<h := by unfold h scH powScale; positivity
  have hH : 0<H := by unfold H scBigH powScale; positivity
  have hτ : 0<τ := by unfold τ scTau powScale; positivity
  have hc : 0<Hc := by unfold Hc hc' scD powScale; positivity
  have hl : 0<l := (half_pos hh).trans_le hI.1
  have hk : 0<k := Nat.mul_pos (by omega : 0<nAvg E.T N) (by omega : 0<nInner E.T N)
  have hb : 0<b := Nat.mul_pos (by omega : 0<nOuter E.T N) (by omega : 0<nInner E.T N)
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have hkl : (k:ℝ)*l=avgLen E.T N := by unfold k l avgLen; rw [hpart₂]; push_cast; ring
  have hbl : (b:ℝ)*l=blockLen E.T N := by unfold b l; rw [hpart₁,hpart₂]; push_cast; ring
  have hHτ : H≤τ := by unfold H τ scBigH scTau powScale; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hhH : h≤H := by unfold h H scH scBigH powScale; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hkh : (k:ℝ)*h≤2*τ := by
    have hk₁ := mul_le_mul_of_nonneg_left hI.1 (show 0≤(k:ℝ) by positivity)
    rw [hkl] at hk₁
    linarith [hA.2]
  have hkb : (k:ℝ)/b≤2*τ/H := by
    have ht : (k:ℝ)*l≤τ := by rw [hkl]; exact hA.2
    have hbl' : H/2≤(b:ℝ)*l := by rw [hbl]; exact hB.1
    apply (div_le_div_iff₀ hb' hH).2
    have h₁ := mul_le_mul_of_nonneg_left hbl' (show 0≤(k:ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left ht hb'.le
    nlinarith only [h₁,h₂]
  have hgroup : (k:ℝ)/b+2≤4*τ/H := by
    have h := (one_le_div hH).mpr hHτ
    rw [mul_div_assoc] at hkb ⊢
    linarith
  let f := fun j : ℕ=>(((R.inner E Z te j).touched Z).card:ℝ)
  have hf : ∀ j,0≤f j := fun _=>by unfold f; positivity
  let B := Cl*L^ml*(p*(1+H/Hc))
  have hB₀ : 0≤B := by unfold B; positivity
  have hCount' (i : ℕ) (hi : ∃ j<n,j/b=i) :
      ∑ j∈(range n).filter (fun j=>j/b=i),f j≤B := by
    obtain ⟨j,hj,rfl⟩ := hi
    exact hCount (j/b) (frame_fine_slot l (blockLen E.T N) te b hl hbl.symm hb j hj)
  have hTouch := frame_fine_group_block_sum n k b g hk hb f hf B hB₀ hCount'
  have hTouch' : ∑ j∈S,f j≤4*Cl*L^ml*(p*τ)*(1/h+1/Hc) := by
    calc
      _ ≤ ((k:ℝ)/b+2)*B := hTouch
      _ ≤ (4*τ/H)*B := mul_le_mul_of_nonneg_right hgroup hB₀
      _ = 4*Cl*L^ml*(p*τ)*(1/H+1/Hc) := by unfold B; field_simp
      _ ≤ _ := by
        have h := one_div_le_one_div_of_le hh hhH
        gcongr
  have hcard : (S.card:ℝ)≤(k:ℝ) := by exact_mod_cast frame_fine_group_card n k g hk
  have hBase : (S.card:ℝ)*p≤2*p*τ/h := by
    apply (le_div_iff₀ hh).mpr
    have h₁ := mul_le_mul_of_nonneg_right hcard hh.le
    have h₂ := mul_le_mul_of_nonneg_left (h₁.trans hkh) hp
    nlinarith only [h₂]
  have hLp : 1≤L^ml := one_le_pow₀ hL
  have hBase' : (S.card:ℝ)*p≤2*L^ml*(p*τ)*(1/h+1/Hc) := by
    refine hBase.trans ?_
    calc
      _ = 2*(p*τ)*(1/h) := by ring
      _ ≤ 2*(p*τ)*(1/h+1/Hc)  := by
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (one_div_nonneg.mpr hc.le)) (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hLp (show 0≤2*(p*τ)*(1/h+1/Hc) by positivity)
        nlinarith only [h]
  change ∑ j∈S,(R.inner E Z te j).P≤_
  calc
    _ = (S.card:ℝ)*p+∑ j∈S,f j := by
      have he (j : ℕ) : (R.inner E Z te j).P=p+f j := rfl
      simp_rw [he]
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    _ ≤ _ := (add_le_add hBase' hTouch').trans_eq (by ring)
end ChaosF.Proofs
