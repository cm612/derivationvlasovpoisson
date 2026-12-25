module

public import ChaosF.Section9.Proofs.OmiMixedSplit

/-! # Part F, Section 9: cross-group impulses among regular labels of an old block (L10182–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 Set MeasureTheory Classical

private noncomputable def lngB_ext_cross_value (p : Prop) (v : ℝ) : ℝ :=
  @ite ℝ p (Classical.propDecidable p) v 0

private lemma lngB_ext_cross_expand {N : ℕ} (S : Finset (Fin N))
    (P : Fin N → Fin N → Prop) [∀ i j, Decidable (P i j)] (F : Fin N → Fin N → ℝ) :
    (∑ i ∈ S, ∑ j ∈ Finset.univ.filter (P i), F i j) =
      ∑ i : Fin N, ∑ j : Fin N, lngB_ext_cross_value (i ∈ S ∧ P i j) (F i j) := by
  conv_lhs => rw [← Finset.filter_univ_mem S]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P i j <;> simp [lngB_ext_cross_value, hi, hj]
  · simp [lngB_ext_cross_value, hi]

private lemma lngB_ext_old_cur_subset {N : ℕ} (D : Block N) (H : Entries N) (u : ℝ) :
    H.cur D u ⊆ H.before D H.len := by
  intro i hi
  simp only [Entries.cur, Entries.before, min_self, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_range] at hi ⊢
  rcases hi with hi | ⟨k, hk, hi⟩
  · exact Or.inl hi
  · exact Or.inr ⟨k, hk.1, hi⟩

private lemma lngB_ext_cross_point {N : ℕ} (D : Block N) (H : Entries N)
    (S : Finset (Fin N)) (hS : Disjoint S (H.before D H.len)) (u : ℝ) :
    (∑ i ∈ S, ∑ j ∈ Finset.univ.filter
      (fun j => j ∉ H.before D H.len ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j) ≤
      (∑ j ∈ Finset.univ.filter (fun j => H.Displaced D u j), ∑ i ∈ Finset.univ.filter
        (fun i => i ∉ H.cur D u ∧ i ∉ D.grp j ∧ D.r u j i ≤ sc eb N), D.F u j i) +
      ∑ i ∈ S, ∑ j ∈ H.partners D u i, D.F u i j := by
  let U := H.before D H.len
  let B := H.cur D u
  let P := fun i j => i ∈ S ∧ j ∉ U ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N
  let Q := fun i j => H.Displaced D u j ∧ i ∉ B ∧ i ∉ D.grp j ∧ D.r u j i ≤ sc eb N
  let R := fun i j => i ∈ S ∧ j ∈ H.partners D u i
  let W := fun (p : Fin N → Fin N → Prop) => ∑ i : Fin N, ∑ j : Fin N,
    lngB_ext_cross_value (p i j) (D.F u i j)
  have hB : B ⊆ U := lngB_ext_old_cur_subset D H u
  have hQ : (∑ j ∈ Finset.univ.filter (fun j => H.Displaced D u j), ∑ i ∈ Finset.univ.filter
      (fun i => i ∉ B ∧ i ∉ D.grp j ∧ D.r u j i ≤ sc eb N), D.F u j i) = W Q := by
    rw [lngB_ext_cross_expand]
    unfold W Q
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have he : D.F u j i = D.F u i j := by
      unfold Block.F Sparse.pairF
      rw [← neg_sub (D.γ u i).1 (D.γ u j).1, coreForce_neg, norm_neg]
    simp only [he, Finset.mem_filter, Finset.mem_univ, true_and]
  have hR : (∑ i ∈ S, ∑ j ∈ H.partners D u i, D.F u i j) = W R := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ Finset.univ.filter (fun j => j ∈ H.partners D u i), D.F u i j := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr (Finset.filter_univ_mem _).symm (fun _ _ => rfl)
      _ = W R := lngB_ext_cross_expand S (fun i j => j ∈ H.partners D u i) (D.F u)
  have hP' : (∑ i ∈ S, ∑ j ∈ Finset.univ.filter
      (fun j => j ∉ H.before D H.len ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j) = W P :=
    lngB_ext_cross_expand S (fun i j => j ∉ U ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N) (D.F u)
  rw [hQ, hR, hP']
  unfold W
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hF := rg_F_nonneg D u i j
  unfold lngB_ext_cross_value
  by_cases hP : P i j
  · rw [ite_eq_left hP]
    obtain ⟨hi, hj, hg, hr⟩ := hP
    by_cases hd : H.Displaced D u j
    · have hiB : i ∉ B := fun hiB => Finset.disjoint_left.mp hS hi (hB hiB)
      have hg' : i ∉ D.grp j := fun h => hg (mem_grp_symm D h)
      have hr' : D.r u j i ≤ sc eb N := by simpa only [Block.r, norm_sub_rev (D.γ u j).1] using hr
      have hq : Q i j := ⟨hd, hiB, hg', hr'⟩
      rw [ite_eq_left hq]
      split_ifs <;> linarith
    · have hr' : R i j := ⟨hi, Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, fun hjB => hj (hB hjB), hg, hd, hr⟩⟩
      rw [ite_eq_left hr']
      split_ifs <;> linarith
  · rw [ite_eq_right hP]
    split_ifs <;> linarith

theorem lngB_ext_cross {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : D.Physical T pad f) (H : Entries N) (hh : H.IsHistory D)
    (S : Finset (Fin N)) (hS : Disjoint S (H.before D H.len)) :
    (∫ u in (0 : ℝ)..D.tf, ∑ i ∈ S, ∑ j ∈ Finset.univ.filter
      (fun j => j ∉ H.before D H.len ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j) ≤
      H.displacedImpulse D D.tf + ∑ i ∈ S, H.crossI D 0 (min D.tf (H.entry D i)) i := by
  let U := H.before D H.len
  let F := fun i u => ∑ j ∈ H.partners D u i, D.F u i j
  have hF (i : Fin N) : IntervalIntegrable (F i) volume 0 D.tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr (omi_partner_int D hD hN H hh i)
  have hsum : IntervalIntegrable (fun u => ∑ i ∈ S, F i u) volume 0 D.tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr
      (integrable_finsetSum _ fun i _ => omi_partner_int D hD hN H hh i)
  have hleft : IntervalIntegrable (fun u => ∑ i ∈ S, ∑ j ∈ Finset.univ.filter
      (fun j => j ∉ U ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j) volume 0 D.tf := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
    refine integrable_finsetSum _ fun i _ => ?_
    refine omi_filter_cont (fun u j => D.F u i j)
      (fun u j => j ∉ U ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N) (phys_F D hD hN i) ?_
    intro j
    by_cases hj : j ∈ U <;> by_cases hg : j ∈ D.grp i <;>
      simp [hj, hg, (closed_r D hD hN i j (sc eb N)).measurableSet]
  have hd := omi_disp_int D hD hN H hh
  have hle := intervalIntegral.integral_mono_on hD.range.1 hleft (hd.add hsum)
    (fun u _ => lngB_ext_cross_point D H S hS u)
  rw [intervalIntegral.integral_add hd hsum, intervalIntegral.integral_finsetSum (f := F)
    (fun i _ => hF i)] at hle
  refine hle.trans (add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_))
  have hiB : i ∉ H.cur D D.tf := fun h => Finset.disjoint_left.mp hS hi (lngB_ext_old_cur_subset D H D.tf h)
  have hie := ((rg_notmem_cur_iff D H i (le_refl D.tf)).mp hiB).2.le
  rw [Entries.crossI, min_eq_left hie]

#print axioms lngB_ext_cross

end ChaosF.Proofs
