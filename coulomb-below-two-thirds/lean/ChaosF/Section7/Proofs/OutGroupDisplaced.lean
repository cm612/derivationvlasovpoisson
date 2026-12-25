module

public import ChaosF.Section3.Proofs.PeSec

/-! # Bounding group impulse from displaced regular labels -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory
open scoped Classical

/-- Reverse the summation over receivers and displaced sources, then enlarge
the receiver set to all regular labels outside the source group. -/
lemma out_group_displaced {N : ℕ} (D : S3.Block N) (H : S3.Entries N) (u : ℝ)
    (A : Finset (Fin N)) (ha : ∀ i ∈ A, i ∉ H.cur D u) :
    (∑ i ∈ A, ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧
        k ∉ D.grp i ∧ D.r u i k ≤ S3.sc S3.eb N), D.F u i k) ≤
    ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k),
      ∑ i ∈ Finset.univ.filter (fun i => i ∉ H.cur D u ∧ i ∉ D.grp k ∧
        D.r u k i ≤ S3.sc S3.eb N), D.F u k i := by
  classical
  conv_lhs => simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : H.Displaced D u k
  · rw [ite_eq_left hk]
    calc
      _ ≤ ∑ i ∈ A, if i ∉ H.cur D u ∧ i ∉ D.grp k ∧ D.r u k i ≤ S3.sc S3.eb N
          then D.F u k i else 0 := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hp : H.Displaced D u k ∧ k ∉ D.grp i ∧ D.r u i k ≤ S3.sc S3.eb N
        · have hr : i ∉ H.cur D u ∧ i ∉ D.grp k ∧ D.r u k i ≤ S3.sc S3.eb N :=
            ⟨ha i hi, fun hm => hp.2.1 (mem_grp_symm D hm), by simpa only [IntegrableOn, rbv_r_symm D u k i] using hp.2.2⟩
          rw [ite_eq_left hp, ite_eq_left hr, rbv_F_symm D u i k]
        · rw [ite_eq_right hp]
          split_ifs <;> first | exact rg_F_nonneg D u k i | exact le_rfl
      _ ≤ _ := by
        rw [Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          by split_ifs <;> first | exact rg_F_nonneg D u k i | exact le_rfl
  · simp [hk]

/-- The same comparison on a subinterval is bounded by the displaced
impulse over the full block. -/
lemma out_group_displaced_integral {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : S3.Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (H : S3.Entries N) (hH : H.IsHistory D) (A : Finset (Fin N))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.tf)
    (hA : ∀ u ∈ Icc a b, ∀ i ∈ A, i ∉ H.cur D u) :
    (∫ u in a..b, ∑ i ∈ A, ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧
      k ∉ D.grp i ∧ D.r u i k ≤ S3.sc S3.eb N), D.F u i k) ≤ H.displacedImpulse D D.tf := by
  classical
  let F := fun u => ∑ i ∈ A, ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧
    k ∉ D.grp i ∧ D.r u i k ≤ S3.sc S3.eb N), D.F u i k
  let G := fun u => ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k),
    ∑ i ∈ Finset.univ.filter (fun i => i ∉ H.cur D u ∧ i ∉ D.grp k ∧
      D.r u k i ≤ S3.sc S3.eb N), D.F u k i
  have hG := pe_disp_int D hD hN H hH.range
  have hsub := Icc_subset_Icc ha hb
  have hF : IntegrableOn F (Icc 0 D.tf) := by
    apply integrable_finsetSum
    intro i _
    simpa only [IntegrableOn, rbv_r_symm D _ i _, rbv_F_symm D _ i _] using pe_int_cimp D hD hN H hH.range i
  have hGa : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (hG.mono_set hsub)
  have hGt : IntervalIntegrable G volume 0 D.tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).2 hG
  change (∫ u in a..b, F u) ≤ ∫ u in 0..D.tf, G u
  calc
    _ ≤ ∫ u in a..b, G u := intervalIntegral.integral_mono_on hab
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (hF.mono_set hsub)) hGa
      (fun u hu => out_group_displaced D H u A (hA u hu))
    _ ≤ _ := intervalIntegral.integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall fun u =>
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => rg_F_nonneg D u k i) hGt

end ChaosF.Proofs
