module

public import ChaosF.Section9.Proofs.OmiMixedInt
public import ChaosF.Section9.Proofs.OmiMixedPoint

/-! # Integrating the mixed rows up to their individual stopping times -/

@[expose] public section

namespace ChaosF.Proofs

open S3 Set MeasureTheory Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma omi_stop_eq (F : ℝ → ℝ) {t e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) :
    (∫ u in (0 : ℝ)..t, if u ≤ e then F u else 0) = ∫ u in (0 : ℝ)..min t e, F u := by
  have ht' : min t e ∈ Icc 0 t := ⟨le_min ht he, min_le_left _ _⟩
  rw [← intervalIntegral.integral_indicator (f := F) ht']
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro u hu
  simp [Set.indicator, le_min_iff, hu.2]

theorem omi_mixed_split (hN : 2 ≤ N) (D : Block N) (hD : D.Physical T pad f)
    (H : Entries N) (hh : H.IsHistory D) :
    let U := H.before D H.len
    (∫ u in (0 : ℝ)..D.tf, ∑ i ∈ U, ∑ j ∈ Finset.univ.filter
      (fun j => j ∉ U ∧ D.r u i j ≤ min (scd N) (sc eb N)), D.F u i j) ≤
      H.Y D D.tf + H.displacedImpulse D D.tf +
        ∑ i ∈ U, H.crossI D 0 (min D.tf (H.entry D i)) i := by
  intro U
  let F (i : Fin N) (u : ℝ) := ∑ j ∈ H.partners D u i, D.F u i j
  let P (i : Fin N) (u : ℝ) := if u ≤ H.entry D i then F i u else 0
  have hp (i) : IntervalIntegrable (P i) volume 0 D.tf := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
    exact (omi_partner_int D hD hN H hh i).indicator (measurableSet_Iic (a := H.entry D i))
  have hsum : IntervalIntegrable (fun u => ∑ i ∈ U, P i u) volume 0 D.tf := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
    exact integrable_finsetSum _ fun i _ => (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mp (hp i)
  have heq : (∫ u in (0 : ℝ)..D.tf, ∑ i ∈ U, P i u) =
      ∑ i ∈ U, H.crossI D 0 (min D.tf (H.entry D i)) i := by
    rw [intervalIntegral.integral_finsetSum (f := P) (fun i _ => hp i)]
    exact Finset.sum_congr rfl fun i _ => omi_stop_eq (F i) hD.range.1 (entry_nonneg D hD.range.1 H hh.range i)
  have hleft : IntervalIntegrable (fun u => ∑ i ∈ U, ∑ j ∈ Finset.univ.filter
      (fun j => j ∉ U ∧ D.r u i j ≤ min (scd N) (sc eb N)), D.F u i j) volume 0 D.tf := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
    refine integrable_finsetSum _ fun i _ => ?_
    refine omi_filter_cont (fun u j => D.F u i j) (fun u j => j ∉ U ∧ D.r u i j ≤ min (scd N) (sc eb N)) (phys_F D hD hN i) ?_
    intro j
    by_cases hj : j ∈ U
    · simp [hj]
    · simpa only [hj, not_false_eq_true, true_and] using
        (closed_r D hD hN i j (min (scd N) (sc eb N))).measurableSet
  have hy := omi_y_int D hD hN H
  have hd := omi_disp_int D hD hN H hh
  have hle := intervalIntegral.integral_mono_on hD.range.1 hleft ((hy.add hd).add hsum)
    (fun u hu => omi_mixed_point hN D H hh hD.omitted u hu)
  rw [intervalIntegral.integral_add (hy.add hd) hsum, intervalIntegral.integral_add hy hd, heq] at hle
  exact hle

end ChaosF.Proofs
