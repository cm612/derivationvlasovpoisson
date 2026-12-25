module

public import ChaosF.Section7.Proofs.OutGroupRows
public import ChaosF.Section7.Proofs.OutGroupDisplaced

/-! # Summing the impulse charged to nonregular and displaced sources -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S3
open scoped Classical

/-- The charged impulse is nonnegative on an ordered interval. -/
lemma out_group_bad_nonneg {N : ℕ} (D : Block N) (H : Entries N) {a b : ℝ}
    (hab : a ≤ b) (i : Fin N) : 0 ≤ out_group_bad D H a b i := by
  exact intervalIntegral.integral_nonneg hab fun u _ =>
    add_nonneg (Finset.sum_nonneg fun k _ => rg_F_nonneg D u i k)
      (Finset.sum_nonneg fun k _ => rg_F_nonneg D u i k)

/-- Summing over the regular labels charges at most the final mixed and
displaced impulses of the block. -/
lemma out_group_bad_sum {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hH : H.IsHistory D) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.tf) :
    (∑ i ∈ (H.before D H.len)ᶜ, out_group_bad D H a b i) ≤
      H.extU D H.len D.tf + H.displacedImpulse D D.tf := by
  classical
  let U := H.before D H.len
  let F := fun i u => ∑ k ∈ U, D.F u i k
  let G := fun i u => ∑ k ∈ Finset.univ.filter (fun k => H.Displaced D u k ∧
    k ∉ D.grp i ∧ D.r u i k ≤ sc eb N), D.F u i k
  have hsub := Icc_subset_Icc ha hb
  have hF (i : Fin N) : IntervalIntegrable (F i) volume a b :=
    ((continuousOn_finsetSum U fun k _ => phys_F D hD hN i k).mono hsub).intervalIntegrable_of_Icc hab
  have hG (i : Fin N) : IntervalIntegrable (G i) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
    have hGi : IntegrableOn (G i) (Icc 0 D.tf) := by
      simpa only [G, rbv_r_symm D _ i _, rbv_F_symm D _ i _] using pe_int_cimp D hD hN H hH.range i
    exact hGi.mono_set hsub
  have hnonreg :
      (∫ u in a..b, ∑ i ∈ Uᶜ, F i u) ≤ H.extU D H.len D.tf := by
    have htranspose : (fun u => ∑ i ∈ Uᶜ, F i u) =
        fun u => ∑ k ∈ U, ∑ i ∈ Uᶜ, D.F u k i := by
      funext u
      simp only [F]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun i _ => rbv_F_symm D u i k
    have hcompl : Finset.univ.filter (fun i => i ∉ U) = Uᶜ := by ext; simp
    rw [htranspose, Entries.extU]
    change _ ≤ ∫ u in 0..D.tf, ∑ k ∈ U, ∑ i ∈ Finset.univ.filter (fun i => i ∉ U), D.F u k i
    rw [hcompl]
    apply intervalIntegral.integral_mono_interval ha hab hb
    · exact Filter.Eventually.of_forall fun u =>
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => rg_F_nonneg D u k i
    · exact (continuousOn_finsetSum _ fun k _ =>
        continuousOn_finsetSum _ fun i _ => phys_F D hD hN k i).intervalIntegrable_of_Icc hD.range.1
  have hdisp : (∫ u in a..b, ∑ i ∈ Uᶜ, G i u) ≤ H.displacedImpulse D D.tf := by
    apply out_group_displaced_integral D hD hN H hH Uᶜ ha hab hb
    intro u hu i hi
    obtain ⟨ho, hent⟩ := out_group_never_enters D H (Finset.mem_compl.mp hi)
    apply (rg_notmem_cur_iff D H i (hu.2.trans hb)).2
    exact ⟨ho, by rw [hent]; linarith [hu.2]⟩
  change (∑ i ∈ Uᶜ, ∫ u in a..b, F i u + G i u) ≤ _
  calc
    _ = ∑ i ∈ Uᶜ, ((∫ u in a..b, F i u) + ∫ u in a..b, G i u) :=
      Finset.sum_congr rfl fun i _ => intervalIntegral.integral_add (hF i) (hG i)
    _ = (∫ u in a..b, ∑ i ∈ Uᶜ, F i u) + ∫ u in a..b, ∑ i ∈ Uᶜ, G i u := by
      rw [Finset.sum_add_distrib, intervalIntegral.integral_finsetSum (fun i _ => hF i),
        intervalIntegral.integral_finsetSum (fun i _ => hG i)]
    _ ≤ _ := add_le_add hnonreg hdisp

end ChaosF.Proofs
