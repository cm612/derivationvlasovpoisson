module

public import ChaosF.Section9.Proofs.LngBExtCross
public import ChaosF.Section9.Proofs.LngBExtInternal
public import ChaosF.Section9.Proofs.OmiCrossCost
public import ChaosF.Section3.Proofs.HistoryClosed

/-! # Part F, Section 9: fast pairs of regular labels in an old block (L10182–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3
open S9 (xr)
open Set MeasureTheory Classical

theorem lngB_ext_regular (T pad Cf cf : ℝ) (hp : 0 < pad) (hc : 0 < Cf) (r : RunConst) (hr : r.Pos) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ f (D : Block N),
      D.Ready T pad Cf cf r.m₀ r.m₁ r.K r.CR f → D.tf ≤ scBigH N →
      ∀ H : Entries N, H.IsHistory D → H.RegularBounds D f r.C r.c r.m →
      ∀ S : Finset (Fin N), Disjoint S (H.before D H.len) →
      (∫ u in (0 : ℝ)..D.tf, ∑ i ∈ S, ∑ j ∈ Finset.univ.filter (fun j =>
        j ∉ H.before D H.len ∧ D.r u i j ≤ sc eb N ∧ sc xr N ≤ D.w u i j), D.F u i j) ≤
      r.C * H.Y D D.tf + (S.card : ℝ) * (r.C * logScale N ^ r.m * (charge N / D.ε) *
        (1 / sc eUm N + scBigH N / sc ehs N)) +
        (S.card : ℝ) * (r.m₀ * (32 * Real.pi * (charge N / D.ε) / sc xr N)) := by
  obtain ⟨N₀, hN₀⟩ := lngB_ext_internal T pad Cf cf hp hc r
  refine ⟨N₀, ?_⟩
  intro N hN' hN f D hR htf H hh hreg S hS
  let U := H.before D H.len
  let P := fun i u j => j ∉ U ∧ D.r u i j ≤ sc eb N ∧ sc xr N ≤ D.w u i j
  let Q := fun i u j => j ∉ U ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N
  let A := fun u => ∑ i ∈ S, ∑ j ∈ Finset.univ.filter (P i u), D.F u i j
  let B := fun u => ∑ i ∈ S, ∑ j ∈ Finset.univ.filter (Q i u), D.F u i j
  let C := fun u => ∑ i ∈ S, ∑ j ∈ lngB_old_fast D H i, D.F u i j
  have hD := hR.physical
  have hri (i j : Fin N) := (closed_r D hD hN i j (sc eb N)).measurableSet
  have hwi (i j : Fin N) : MeasurableSet (Icc 0 D.tf ∩ {u | sc xr N ≤ D.w u i j}) :=
    (((phys_vel D hD i).sub (phys_vel D hD j)).norm.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).measurableSet
  have hA : IntervalIntegrable A volume 0 D.tf := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
    refine integrable_finsetSum _ fun i _ => omi_filter_cont (fun u j => D.F u i j)
      (P i) (phys_F D hD hN i) ?_
    intro j
    by_cases hj : j ∈ U
    · simp [P, hj]
    · convert (hri i j).inter (hwi i j) using 1
      ext u
      simp only [P, mem_inter_iff, mem_ofPred_eq]
      tauto
  have hB : IntervalIntegrable B volume 0 D.tf := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
    refine integrable_finsetSum _ fun i _ => omi_filter_cont (fun u j => D.F u i j)
      (Q i) (phys_F D hD hN i) ?_
    intro j
    by_cases hj : j ∈ U <;> by_cases hg : j ∈ D.grp i <;> simp [Q, hj, hg, hri]
  have hC : IntervalIntegrable C volume 0 D.tf :=
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => phys_F D hD hN i j)
      |>.intervalIntegrable_of_Icc hD.range.1
  have hle (u : ℝ) (hu : u ∈ Icc 0 D.tf) : A u ≤ B u + C u := by
    simp only [A, B, C, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    let K := Finset.univ.filter (P i u)
    rw [← Finset.sum_filter_add_sum_filter_not K (fun j => j ∉ D.grp i)]
    apply add_le_add
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => rg_F_nonneg D u i j)
      intro j hj
      obtain ⟨hj, hg⟩ := Finset.mem_filter.mp hj
      obtain ⟨_, hU, hr, _⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU, hg, hr⟩
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => rg_F_nonneg D u i j)
      intro j hj
      obtain ⟨hj, hg⟩ := Finset.mem_filter.mp hj
      obtain ⟨_, hU, _, hw⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨not_not.mp hg, hU, u, hu, hw⟩
  have hcmp := intervalIntegral.integral_mono_on hD.range.1 hA (hB.add hC) hle
  rw [intervalIntegral.integral_add hB hC] at hcmp
  have hcross := lngB_ext_cross hN D hD H hh S hS
  have hdisp := hreg.displaced D.tf ⟨hD.range.1, le_rfl⟩
  have hinternal := hN₀ N hN' hN f D hR H hh hreg S hS
  let M := r.C * logScale N ^ r.m * (charge N / D.ε) * (1 / sc eUm N + scBigH N / sc ehs N)
  have hcost : (∑ i ∈ S, H.crossI D 0 (min D.tf (H.entry D i)) i) ≤ (S.card : ℝ) * M := by
    calc
      _ ≤ ∑ _i ∈ S, M :=
        Finset.sum_le_sum fun i _ => omi_cross_cost hN D hD H hh hr.2.2.1 hreg htf i
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  exact hcmp.trans (add_le_add (hcross.trans (add_le_add hdisp hcost)) hinternal)

#print axioms lngB_ext_regular

end ChaosF.Proofs
