module
public import ThermalChaos.Chaos.Defs

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- On the instantaneous restriction there is at most one pair with q/r>1,
so the half-power factor times the jump cost is bounded by the sum of marked
3/2-power pair weights. Lean's zero division convention is respected. -/
theorem jump_pair_dom_of (g : Geometry) (N : ℕ) (hN : 2≤N) (X : Fin N → Position g)
    (h2 : ¬TwoClosePairs g X) (hJ : Jval g X = Sfun g X - 1) :
    (Sfun g X)^(1/2:ℝ)*Jval g X ≤
      ∑ i, ∑ j ∈ Finset.Ioi i, if pairDist g X i j<q N then
        (q N/pairDist g X i j)^(3/2:ℝ) else 0 := by
  let v := fun i j : Fin N => q N/pairDist g X i j
  have hq : 0<q N := by unfold q; positivity
  have hrd (i j : Fin N) : 0≤pairDist g X i j := by
    cases g <;> unfold pairDist distance <;> positivity
  have hv (i j : Fin N) : 0≤v i j := div_nonneg hq.le (hrd i j)
  have hvImp (i j : Fin N) (h : 1<v i j) : pairDist g X i j<q N := by
    have hr : 0<pairDist g X i j := by
      rcases (hrd i j).lt_or_eq with hi|hi
      · exact hi
      · unfold v at h
        rw [←hi,div_zero] at h
        norm_num at h
    exact (one_lt_div hr).mp h
  have huniq (i j k l : Fin N) (hij : i<j) (hkl : k<l) (hi : 1<v i j) (hk : 1<v k l) : i=k ∧ j=l := by
    have hri := hvImp i j hi
    have hrk := hvImp k l hk
    by_contra hne
    apply h2
    refine ⟨i,j,k,l,hij,hkl,?_,?_,?_⟩
    · by_contra hh
      push_neg at hh
      exact hne hh
    · linarith
    · linarith
  have hw (i j : Fin N) : 0≤(if pairDist g X i j<q N then v i j^(3/2:ℝ) else 0) := by
    split
    · exact Real.rpow_nonneg (hv i j) _
    · exact le_rfl
  change (Sfun g X)^(1/2:ℝ)*Jval g X ≤ ∑ i,∑ j ∈ Finset.Ioi i,(if pairDist g X i j<q N then v i j^(3/2:ℝ) else 0)
  by_cases hex : ∃ i j : Fin N,i<j ∧ 1<v i j
  · obtain ⟨i,j,hij,hv1⟩ := hex
    have hsup : (⨆ k : Fin N,⨆ l : Fin N,if k<l then v k l else 0)=v i j := by
      apply le_antisymm
      · refine Real.iSup_le (fun k=>Real.iSup_le (fun l=>?_) (hv i j)) (hv i j)
        split_ifs with hkl
        · by_cases hl : 1<v k l
          · obtain ⟨rfl,rfl⟩ := huniq k l i j hkl hij hl hv1
            exact le_rfl
          · linarith
        · exact hv i j
      · refine le_ciSup_of_le (Set.finite_range _).bddAbove i ?_
        refine le_ciSup_of_le (Set.finite_range _).bddAbove j ?_
        rw [if_pos hij]
    have hS : Sfun g X = v i j := by
      unfold Sfun
      change max 1 (⨆ k : Fin N,⨆ l : Fin N,if k<l then v k l else 0)=_
      rw [hsup,max_eq_right hv1.le]
    have hpair : pairDist g X i j<q N := hvImp i j hv1
    rw [hJ,hS]
    calc
      _ ≤ (v i j)^(1/2:ℝ)*v i j := mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) (Real.rpow_nonneg (hv i j) _)
      _ = (v i j)^(3/2:ℝ) := by
        calc
          _ = (v i j)^(1/2:ℝ)*(v i j)^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add (lt_trans zero_lt_one hv1)]; norm_num
      _ = (if pairDist g X i j<q N then (v i j)^(3/2:ℝ) else 0) := by rw [if_pos hpair]
      _ ≤ ∑ l ∈ Finset.Ioi i, (if pairDist g X i l<q N then (v i l)^(3/2:ℝ) else 0) :=
        Finset.single_le_sum (fun l _=>hw i l) (Finset.mem_Ioi.mpr hij)
      _ ≤ _ := Finset.single_le_sum (fun k _=>Finset.sum_nonneg fun l _=>hw k l) (Finset.mem_univ i)
  · push_neg at hex
    have hS : Sfun g X=1 := by
      unfold Sfun
      apply max_eq_left
      refine Real.iSup_le (fun i=>Real.iSup_le (fun j=>?_) zero_le_one) zero_le_one
      split_ifs with hij
      · exact hex i j hij
      · norm_num
    rw [hJ,hS,sub_self,mul_zero]
    exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>hw i j

end ThermalChaos.ChaosProofs
