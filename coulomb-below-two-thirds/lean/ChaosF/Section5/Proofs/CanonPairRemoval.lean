module
public import RepulsiveChaos.Restart.Rest.Step.PairSums
public import ChaosF.Section5.Proofs.CanonRows

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos RepulsiveChaos.RestartRest

/-- Exact removal identity, retaining signed rows rather than replacing
them by absolute rows. -/
theorem canon_pair_erase {N : ℕ} (Q : Phase → Phase → ℝ) (hsym : ∀ z z',Q z z'=Q z' z)
    (Z : Config N) (S : Finset (Fin N)) (i : Fin N) (hi : i∈S) :
    pairSum S Q Z-pairSum (S.erase i) Q Z=∑ j∈S.erase i,Q (Z i) (Z j) := by
  classical
  let F := fun i j=>Q (Z i) (Z j)
  have hsum : offdiagSum S F =
      offdiagSum (S.erase i) F + 2*(∑ j ∈ S.erase i,F i j) := by
    unfold offdiagSum
    rw [← Finset.sum_erase_add _ _ hi]
    have hinner (j : Fin N) (hj : j∈S.erase i) :
        ∑ k ∈ S.filter (fun k=>k≠j),F j k =
          (∑ k ∈ (S.erase i).filter (fun k=>k≠j),F j k)+F i j := by
      have hji := (Finset.mem_erase.mp hj).1
      have hmem : i∈S.filter (fun k=>k≠j) := Finset.mem_filter.mpr ⟨hi,hji.symm⟩
      rw [← Finset.sum_erase_add _ _ hmem,show F j i=F i j from hsym (Z j) (Z i)]
      have hset : (S.filter (fun k=>k≠j)).erase i=(S.erase i).filter (fun k=>k≠j) := by
        ext k
        simp only [Finset.mem_erase,Finset.mem_filter]
        tauto
      rw [hset]
    rw [show (∑ j∈S.erase i,∑ k∈S.filter (fun k=>k≠j),F j k) =
      ∑ j∈S.erase i,((∑ k∈(S.erase i).filter (fun k=>k≠j),F j k)+F i j) from Finset.sum_congr rfl hinner,
      Finset.sum_add_distrib,show S.filter (fun k=>k≠i)=S.erase i by ext k;simp [and_comm]]
    ring
  have h1 := offdiagSum_twice_pairSum S Q Z (fun i j=>hsym _ _)
  have h2 := offdiagSum_twice_pairSum (S.erase i) Q Z (fun i j=>hsym _ _)
  change offdiagSum S F=2*pairSum S Q Z at h1
  change offdiagSum (S.erase i) F=2*pairSum (S.erase i) Q Z at h2
  rw [h1,h2] at hsum
  exact (by linarith only [hsum])

/-- Removing arbitrary labels within a family of intermediate lists
costs the number removed times the signed row threshold. -/
theorem canon_signed_between {N : ℕ} (Q : Phase → Phase → ℝ) (hsym : ∀ z z',Q z z'=Q z' z)
    (Z : Config N) (S S' : Finset (Fin N)) (hsub : S'⊆S) (D : ℝ) (hD : 0≤D)
    (hrow : ∀ A : Finset (Fin N),S'⊆A → A⊆S → ∀ i,|∑ j∈A.erase i,Q (Z i) (Z j)|≤D) :
    |pairSum S Q Z-pairSum S' Q Z|≤((S.card:ℝ)-S'.card)*D := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases he : S=S'
  · subst S; simp
  · have hne : (SDiff.sdiff S S').Nonempty := Finset.sdiff_nonempty.mpr (fun h=>he (Finset.Subset.antisymm h hsub))
    obtain ⟨i,hi⟩ := hne
    have hiS := (Finset.mem_sdiff.mp hi).1
    have hi' := (Finset.mem_sdiff.mp hi).2
    have hs : S'⊆S.erase i := Finset.subset_erase.mpr ⟨hsub,hi'⟩
    have hrow' (A : Finset (Fin N)) (ha : S'⊆A) (hb : A⊆S.erase i) (j : Fin N) :
        |∑ k ∈ A.erase j,Q (Z j) (Z k)|≤D := hrow A ha (hb.trans (Finset.erase_subset _ _)) j
    have hI := ih (S.erase i) (Finset.erase_ssubset hiS) hs hrow'
    have hR := hrow S hsub le_rfl i
    have hE := canon_pair_erase Q hsym Z S i hiS
    have hcard : ((S.erase i).card:ℝ)+1=S.card := by exact_mod_cast Finset.card_erase_add_one hiS
    calc
      _ = |(pairSum S Q Z-pairSum (S.erase i) Q Z)+(pairSum (S.erase i) Q Z-pairSum S' Q Z)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ D+(((S.erase i).card:ℝ)-S'.card)*D := add_le_add (by rwa [hE]) hI
      _ = _ := by rw [← hcard]; ring

end ChaosF.Proofs
