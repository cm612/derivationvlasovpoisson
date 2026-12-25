module

public import ChaosF.Section9.Proofs.LngBExtSplit
public import ChaosF.Section9.Proofs.LngAClosed

/-! # Part F, Section 9: exterior impulse before entry (L10168–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries)
open S9 Set MeasureTheory Classical

lemma lngB_extB_integrable {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (H : Entries N) {t : ℝ}
    (ht : t ∈ Icc 0 D.tf) :
    IntervalIntegrable (fun u => ∑ i ∈ cur D H u,
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ cur D H u), D.F u i j) volume 0 t := by
  let P := fun u i => entry D H i ≤ u
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
  have hm (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) (i : Fin N) :=
    lngB_mem_cur D H i (Icc_subset_Icc_right ht.2 hu)
  have h (i j : Fin N) :
      IntegrableOn ((Ici (entry D H i) ∩ Iio (entry D H j)).indicator
        (fun u => D.F u i j)) (Icc 0 t) :=
    (((lngA_phys_F D hD hN i j).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc).indicator
      (measurableSet_Ici.inter measurableSet_Iio)
  have hi : IntegrableOn (fun u => ∑ i : Fin N, ∑ j : Fin N,
      (Ici (entry D H i) ∩ Iio (entry D H j)).indicator (fun v => D.F v i j) u) (Icc 0 t) :=
    integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => h i j
  refine hi.congr_fun ?_ measurableSet_Icc
  intro u hu
  dsimp only
  have he : cur D H u = Finset.univ.filter (fun i => P u i) := by
    ext i
    simpa [P] using hm u hu i
  rw [he, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hiP : P u i
  · rw [ite_eq_left hiP, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P u j <;>
      simp [Set.indicator, P, hiP, hj] at *
  · rw [ite_eq_right hiP]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Set.indicator, P, hiP] at *

theorem lngB_ext_pre {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (H : Entries N) (hh : IsHistory D H)
    {n : ℕ} {t : ℝ} (ht : Current D H n t) :
    extU D H n t ≤ extB D H t + ∑ i ∈ before D H n,
      ∫ u in (0 : ℝ)..min t (entry D H i),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ grp D i), D.F u i j := by
  let U := before D H n
  let R := fun u => ∑ i ∈ U, ∑ j ∈ Finset.univ.filter (fun j => j ∉ U), D.F u i j
  let B := fun u => ∑ i ∈ cur D H u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ cur D H u), D.F u i j
  let G := fun i u => ∑ j ∈ Finset.univ.filter (fun j => j ∉ grp D i), D.F u i j
  let J := fun i => (Iic (min t (entry D H i))).indicator (G i)
  have htf : t ∈ Icc 0 D.tf := ⟨ht.2.1, ht.2.2.1⟩
  have hc (i j : Fin N) : ContinuousOn (fun u => D.F u i j) (Icc 0 t) :=
    (lngA_phys_F D hD hN i j).mono (Icc_subset_Icc_right htf.2)
  have hR : IntervalIntegrable R volume 0 t :=
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => hc i j)
      |>.intervalIntegrable_of_Icc htf.1
  have hB : IntervalIntegrable B volume 0 t := lngB_extB_integrable hN D hD H htf
  have hJ (i : Fin N) (hi : i ∈ U) : IntervalIntegrable (J i) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htf.1).mpr
      ((continuousOn_finsetSum _ fun j _ => hc i j).integrableOn_Icc.indicator measurableSet_Iic)
  change (∫ u in (0 : ℝ)..t, R u) ≤
    (∫ u in (0 : ℝ)..t, B u) + ∑ i ∈ U, ∫ u in (0 : ℝ)..min t (entry D H i), G i u
  have hsum : IntervalIntegrable (fun u => ∑ i ∈ U, J i u) volume 0 t := by
    have he : (∑ i ∈ U, J i) = fun u => ∑ i ∈ U, J i u := by
      funext u
      exact Finset.sum_apply u U J
    rw [← he]
    exact IntervalIntegrable.sum U hJ
  have hcomp : (∫ u in (0 : ℝ)..t, R u) ≤ ∫ u in (0 : ℝ)..t, B u + ∑ i ∈ U, J i u := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo htf.1 hR (hB.add hsum)
    intro u hu
    refine (lngB_ext_split D H hh hD.omitted ht hu.1.le hu.2).trans (add_le_add le_rfl ?_)
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases he : u < entry D H i
    · simp [J, G, he, indicator_of_mem (show u ∈ Iic (min t (entry D H i)) from le_min hu.2.le he.le)]
    · rw [ite_eq_right he]
      exact indicator_nonneg (s := Iic (min t (entry D H i))) (f := G i)
        (fun v _ => Finset.sum_nonneg fun j _ => by
          unfold Block.F Sparse.pairF charge
          positivity) u
  rw [intervalIntegral.integral_add hB hsum, intervalIntegral.integral_finsetSum hJ] at hcomp
  refine hcomp.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
  exact (intervalIntegral.integral_indicator
    (f := G i) ⟨le_min htf.1 (lngA_entry_nonneg D hD.range.1 H hh.range i), min_le_left _ _⟩).le

#print axioms lngB_ext_pre

end ChaosF.Proofs
