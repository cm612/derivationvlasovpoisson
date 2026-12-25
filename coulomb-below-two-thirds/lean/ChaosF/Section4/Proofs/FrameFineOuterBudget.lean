module
public import ChaosF.Section4.Proofs.FrameFineInnerBudget
public import ChaosF.Section4.Proofs.FrameFineBudgetScales

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S6

/-- The total outer allowance is the sum of the actual inner allowances
and the nominal p*h1/h allowance of each outer interval. -/
theorem frame_fine_outer_budget {N : ℕ} (R : Run N) (E : Env) (Z : ℝ → Config N) (te : ℝ)
    (hN : 2≤N) (Cl : ℝ) (hCl : 0≤Cl) (ml : ℕ)
    (hni : 1≤nInner E.T N) (hna : 1≤nAvg E.T N)
    (hI : innerLen E.T N∈Icc (scH N/2) (scH N))
    (hO : outerLen E.T N∈Icc (sch1 N/2) (sch1 N))
    (hA : avgLen E.T N∈Icc (scTau N/2) (scTau N))
    (hpart : outerLen E.T N=(nInner E.T N:ℝ)*innerLen E.T N) (g : ℕ)
    (hInner : ∑ j∈(range (nSteps (innerLen E.T N) te)).filter (fun j=>j/(nAvg E.T N*nInner E.T N)=g),
      (R.inner E Z te j).P≤Cl*logScale N^ml*(likelihoodScale N*scTau N)*(1/scH N+1/hc' N)) :
    ∑ j∈(range (nSteps (outerLen E.T N) te)).filter (fun j=>j/nAvg E.T N=g),
      R.outerP E Z te j≤(2+Cl)*logScale N^ml*(likelihoodScale N*scTau N)*(1/scH N+1/hc' N) := by
  let n := nSteps (innerLen E.T N) te
  let m := nSteps (outerLen E.T N) te
  let O := (range m).filter (fun j=>j/nAvg E.T N=g)
  let p := likelihoodScale N
  let τ := scTau N
  let h := scH N
  let h1 := sch1 N
  let hc := hc' N
  let L := logScale N
  have hL : 1≤L := mid_logScale_one_le N hN
  have hl : 0< innerLen E.T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hI.1
  have hp : 0≤p := by unfold p likelihoodScale; positivity
  have hh : 0<h := by unfold h scH powScale; positivity
  have hh1 : 0<h1 := by unfold h1 sch1 powScale; positivity
  have hτ : 0<τ := by unfold τ scTau powScale; positivity
  have hhc : 0<hc := by unfold hc hc' scD powScale; positivity
  have hmap (j : ℕ) (hj : j<n) : j/nInner E.T N<m :=
    frame_fine_slot _ _ te _ hl hpart (by omega) j hj
  have hEq := frame_fine_fiber_sum n m (nAvg E.T N) (nInner E.T N) g hmap (fun j=>(R.inner E Z te j).P)
  have hcard : (O.card:ℝ)≤(nAvg E.T N:ℝ) := by exact_mod_cast frame_fine_group_card m (nAvg E.T N) g (by omega)
  have hlen : (nAvg E.T N:ℝ)*h1≤2*τ := by
    have h := mul_le_mul_of_nonneg_left hO.1 (show 0≤(nAvg E.T N:ℝ) by positivity)
    change (nAvg E.T N:ℝ)*(h1/2)≤avgLen E.T N at h
    linarith [hA.2]
  have hB : (O.card:ℝ)*(p*(h1/h))≤2*L^ml*(p*τ)*(1/h+1/hc) := by
    have hp' := (mul_le_mul_of_nonneg_right hcard hh1.le).trans hlen
    calc
      _ = p/h*((O.card:ℝ)*h1) := by ring
      _ ≤ p/h*(2*τ) := mul_le_mul_of_nonneg_left hp' (by positivity)
      _ = 2*(p*τ)*(1/h) := by ring
      _ ≤ 2*(p*τ)*(1/h+1/hc) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n:=ml)) (show 0≤2*(p*τ)*(1/h+1/hc) by positivity)
        nlinarith only [h]
  change ∑ j∈O,R.outerP E Z te j≤_
  calc
    _ = (O.card:ℝ)*(p*(h1/h))+∑ j∈(range n).filter (fun j=>j/(nAvg E.T N*nInner E.T N)=g),(R.inner E Z te j).P := by
      unfold Run.outerP
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,hEq]
    _ ≤ _ := (add_le_add hB hInner).trans_eq (by ring)

end ChaosF.Proofs
