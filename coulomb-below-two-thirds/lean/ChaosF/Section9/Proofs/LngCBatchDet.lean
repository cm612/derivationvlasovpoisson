module

public import ChaosF.Section9.Proofs.LngABatch

/-! A maximal batch family gives an omission set for all disjoint tuple tests. -/

@[expose] public section

namespace ChaosF.Proofs

open Finset Set Classical
open scoped BigOperators

/-- If every admissible hit batch family is small, erase the supports of one maximal family. -/
lemma lngC_batch_det {ι : Type} [Fintype ι] {N M w : ℕ} (X : Fin M → Finset (Fin N))
    (hx : ∀ i, (X i).card ≤ w) (hne : ∀ i, (X i).Nonempty)
    (W : ι → Fin M → Set (Config N)) (b : ι → ℕ) (hb : ∀ σ, 1 ≤ b σ)
    (T : ℝ) (Z : Config N)
    (hZ : ∀ F ⊆ vc_X M b, lngA_bdis X F → Z ∈ lngA_bev W F → (vc_tot b F : ℝ) < T) :
    ∃ O : Finset (Fin N), (O.card : ℝ) ≤ w * T ∧ ∀ σ, ∀ S : Finset (Fin M),
      (∀ i ∈ S, Z ∈ W σ i) → (∀ i ∈ S, Disjoint (X i) O) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (X i) (X j)) → S.card < b σ := by
  let good := (vc_X M b).powerset.filter fun F => lngA_bdis X F ∧ Z ∈ lngA_bev W F
  have hgood : good.Nonempty := ⟨∅, by simp [good, lngA_bdis, lngA_bev]⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image good (vc_tot b) hgood
  have hFg : F ⊆ vc_X M b ∧ lngA_bdis X F ∧ Z ∈ lngA_bev W F := by
    simpa only [good, Finset.mem_filter, Finset.mem_powerset] using hF
  obtain ⟨hFX, hFd, hFh⟩ := hFg
  let O := F.biUnion fun x => x.2.biUnion X
  have hmem {x : VcBatch ι M} (hxF : x ∈ F) {i : Fin M} (hix : i ∈ x.2) : X i ⊆ O :=
    fun _ hk => Finset.mem_biUnion.mpr ⟨x, hxF, Finset.mem_biUnion.mpr ⟨i, hix, hk⟩⟩
  have hsize : O.card ≤ w * vc_tot b F := by
    calc
      _ ≤ ∑ x ∈ F, (x.2.biUnion X).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ F, w * b x.1 := by
        refine Finset.sum_le_sum fun x hxF => ?_
        calc
          _ ≤ ∑ i ∈ x.2, (X i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ x.2, w := Finset.sum_le_sum fun i _ => hx i
          _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, (vc_mem_X b x).1 (hFX hxF), mul_comm]
      _ = _ := (Finset.mul_sum ..).symm
  have hsizeR : (O.card : ℝ) ≤ (w : ℝ) * (vc_tot b F : ℝ) := by exact_mod_cast hsize
  refine ⟨O, hsizeR.trans (mul_le_mul_of_nonneg_left (hZ F hFX hFd hFh).le (Nat.cast_nonneg w)), ?_⟩
  intro σ S hhit hSO hdis
  by_contra! hle
  obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hle
  let x : VcBatch ι M := ⟨σ, A⟩
  have hxX : x ∈ vc_X M b := (vc_mem_X b x).2 hAcard
  have hxF : x ∉ F := by
    intro hxF
    have hA : A.Nonempty := by rw [← Finset.card_pos, hAcard]; exact hb σ
    obtain ⟨i, hi⟩ := hA
    obtain ⟨k, hk⟩ := hne i
    exact Finset.disjoint_left.mp (hSO i (hAS hi)) hk (hmem hxF hi hk)
  have hcross (i : Fin M) (hi : i ∈ A) {y : VcBatch ι M} (hy : y ∈ F)
      (j : Fin M) (hj : j ∈ y.2) : Disjoint (X i) (X j) :=
    Finset.disjoint_left.mpr fun _ hk hk' =>
      Finset.disjoint_left.mp (hSO i (hAS hi)) hk (hmem hy hj hk')
  have hins : insert x F ∈ good := by
    simp only [good, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hxX hFX, ?_, ?_⟩
    · intro y hy i hi z hz j hj hnePair
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hdis i (hAS hi) j (hAS hj) (fun hij => hnePair (by rw [hij]))
        · exact hcross i hi hz j hj
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (hcross j hj hy i hi).symm
        · exact hFd y hy i hi z hz j hj hnePair
    · intro y hy i hi
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hhit i (hAS hi)
      · exact hFh y hy i hi
  have hsum : vc_tot b (insert x F) = b σ + vc_tot b F := by
    unfold vc_tot
    rw [Finset.sum_insert hxF]
  have hle := hmax (insert x F) hins
  rw [hsum] at hle
  have := hb σ
  omega

end ChaosF.Proofs
