module

public import ChaosF.Section7.Proofs.OutGroupSpeed
public import ChaosF.Section3.Proofs.PeSec
public import ChaosF.Section3.Proofs.RegFinalExt

/-! # The exterior force row for a group of regular labels -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S3
open scoped Classical

/-- The part of the exterior impulse charged to nonregular and displaced sources. -/
noncomputable def out_group_bad {N : ℕ} (D : Block N) (H : Entries N)
    (a b : ℝ) (i : Fin N) : ℝ :=
  ∫ u in a..b, (∑ k ∈ H.before D H.len, D.F u i k) +
    ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧ k ∉ D.grp i ∧ D.r u i k ≤ sc eb N),
      D.F u i k

private lemma out_group_cur_subset {N : ℕ} (D : Block N) (H : Entries N) (u : ℝ) :
    H.cur D u ⊆ H.before D H.len := by
  intro k hk
  rw [Entries.cur, Entries.before, min_self] at *
  obtain ho | hg := Finset.mem_union.mp hk
  · exact Finset.mem_union_left _ ho
  · obtain ⟨j, hj, hjk⟩ := Finset.mem_biUnion.mp hg
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, (Finset.mem_filter.mp hj).1, hjk⟩)

private lemma out_group_row_point {N : ℕ} (D : Block N) (H : Entries N)
    (i : Fin N) (u : ℝ) :
    (∑ k ∈ (D.grp i)ᶜ, D.F u i k) ≤
      ((∑ k ∈ H.before D H.len, D.F u i k) +
        ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧ k ∉ D.grp i ∧ D.r u i k ≤ sc eb N),
          D.F u i k) +
      (∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ sc eb N < D.r u k i), D.F u k i) +
      ∑ k ∈ H.partners D u i, D.F u i k := by
  classical
  have hcompl : (D.grp i)ᶜ = Finset.univ.filter (fun k => k ∉ D.grp i) := by ext; simp
  have hbefore : H.before D H.len = Finset.univ.filter (fun k => k ∈ H.before D H.len) := by
    ext; simp
  conv_lhs => rw [hcompl]
  conv_rhs =>
    rw [hbefore, Entries.partners]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have hF := rg_F_nonneg D u i k
  rw [rbv_F_symm D u k i]
  by_cases hg : k ∈ D.grp i
  · simp only [hg, not_true_eq_false, ite_false, and_false, false_and]
    split_ifs <;> linarith
  · have hki : k ≠ i := fun he => hg (he ▸ grp_self D i)
    by_cases hfar : sc eb N < D.r u k i
    · simp [hg, hki, hfar]
      split_ifs <;> linarith
    · have hnear : D.r u i k ≤ sc eb N := by rw [rbv_r_symm D u i k]; exact le_of_not_gt hfar
      simp only [hg, not_false_eq_true, hnear, hfar, ite_true, true_and, and_true, and_false, ite_false]
      by_cases hbad : k ∈ H.before D H.len
      · simp only [hbad, ite_true]
        split_ifs <;> linarith
      · have hcur : k ∉ H.cur D u := fun hm => hbad (out_group_cur_subset D H u hm)
        by_cases hdisp : H.Displaced D u k <;> simp [hbad, hcur, hdisp]

/-- The force from outside a regular group splits into the charged sources,
the absolute far row, and the regular cross impulse. -/
lemma out_group_row {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hH : H.IsHistory D)
    (hN : 2 ≤ N) {C c Λ Λ₀ : ℝ} {m : ℕ} (hreg : H.RegularBounds D f C c m)
    (hf : D.ForceTests f Λ Λ₀) (hC : 0 ≤ C) (hΛ₀ : 0 ≤ Λ₀)
    {a b h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.tf) (hlen : b - a ≤ h)
    {i : Fin N} (hi : i ∉ H.before D H.len) :
    (∫ u in a..b, ∑ k ∈ (D.grp i)ᶜ, D.F u i k) ≤ out_group_bad D H a b i +
      (Λ₀ * (h + (N : ℝ) ^ (-10 : ℝ)) + C * logScale N ^ m * (charge N / D.ε) *
        (1 / sc eUm N + h / sc ehs N)) := by
  classical
  let B := fun u => (∑ k ∈ H.before D H.len, D.F u i k) +
    ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧ k ∉ D.grp i ∧ D.r u i k ≤ sc eb N), D.F u i k
  let F := fun u => ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ sc eb N < D.r u k i), D.F u k i
  let P := fun u => ∑ k ∈ H.partners D u i, D.F u i k
  have hinterval := Icc_subset_Icc ha hb
  have hcont (S : Finset (Fin N)) : ContinuousOn (fun u => ∑ k ∈ S, D.F u i k) (Icc 0 D.tf) :=
    continuousOn_finsetSum _ fun k _ => phys_F D hD hN i k
  have hB : IntervalIntegrable B volume a b := by
    apply IntervalIntegrable.add ((hcont _).mono hinterval |>.intervalIntegrable_of_Icc hab)
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
    exact (by simpa only [rbv_r_symm D _ i _, rbv_F_symm D _ i _] using
      pe_int_cimp D hD hN H hH.range i : IntegrableOn (fun u => ∑ k ∈ Finset.univ.filter
        (fun k => H.Displaced D u k ∧ k ∉ D.grp i ∧ D.r u i k ≤ sc eb N), D.F u i k)
          (Icc 0 D.tf)).mono_set hinterval
  have hF : IntervalIntegrable F volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
    have hfarInt := integrableOn_filter_sum (fun u k => D.F u k i)
      (fun u k => k ≠ i ∧ sc eb N < D.r u k i) (fun k => phys_F D hD hN k i)
      (fun k => rfe_and_meas _ (rfe_const_meas D _) (rfe_gt_meas D hD hN _ k i))
    convert hfarInt.mono_set hinterval using 1
    funext u
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    simp [F]
  have hP : IntervalIntegrable P volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
    have hparts := integrableOn_filter_sum (fun u k => D.F u i k)
      (fun u k => k ∈ H.partners D u i) (fun k => phys_F D hD hN i k)
      (fun k => rfe_partner_meas D hD hN H hH.range i k)
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at hparts
    exact hparts.mono_set hinterval
  have hsplit := intervalIntegral.integral_mono_on hab
    ((hcont (D.grp i)ᶜ).mono hinterval |>.intervalIntegrable_of_Icc hab)
    ((hB.add hF).add hP) (fun u _ => out_group_row_point D H i u)
  rw [intervalIntegral.integral_add (hB.add hF) hP, intervalIntegral.integral_add hB hF] at hsplit
  have hFar : (∫ u in a..b, F u) ≤ Λ₀ * (h + (N : ℝ) ^ (-10 : ℝ)) :=
    (hf.absolute i a ⟨ha, hab.trans hb⟩ b ⟨hab, hb⟩).trans
      (mul_le_mul_of_nonneg_left (add_le_add hlen le_rfl) hΛ₀)
  have hent : b ≤ H.entry D i := by rw [(out_group_never_enters D H hi).2]; linarith
  have hcross := (hreg.cross i a ⟨ha, hab.trans hb⟩ b ⟨hab, hb⟩ hent).1
  have hn : 1 ≤ N := by omega
  have hs : 0 < sc ehs N := rs_sc_pos _ _ hn
  have hU : sc eUm N ≤ sc (if D.kind i = .primary then eU else eUm) N := by
    apply rg_sc_le _ N hn
    split_ifs
    · norm_num [eUm, lStar, eP, eta]
    · exact le_rfl
  have hscale := add_le_add (one_div_le_one_div_of_le (rs_sc_pos _ _ hn) hU)
    ((div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hs
      (show sc ehs N ≤ H.hi D b i from le_max_left _ _)).trans
      (div_le_div_of_nonneg_right hlen hs.le))
  have hcoef : 0 ≤ C * logScale N ^ m * (charge N / D.ε) := by
    have hlog := (pe_one_le_L hN).trans' zero_le_one
    unfold Block.ε coreRadius charge
    positivity
  have hPartner : (∫ u in a..b, P u) ≤ C * logScale N ^ m * (charge N / D.ε) *
      (1 / sc eUm N + h / sc ehs N) :=
    hcross.trans (mul_le_mul_of_nonneg_left hscale hcoef)
  exact hsplit.trans ((add_le_add (add_le_add le_rfl hFar) hPartner).trans_eq (add_assoc _ _ _))

end ChaosF.Proofs
