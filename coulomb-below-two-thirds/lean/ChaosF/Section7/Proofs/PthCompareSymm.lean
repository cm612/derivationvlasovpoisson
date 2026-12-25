module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.PairCap
public import ChaosF.Section4.Proofs.RatioPrefix

/-! # Symmetry of the retained regular pairs -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_compare_symm {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (S : Finset (Fin N)) (K c' : ℝ) (i j : Fin N)
    (hk : Kept F L Z K c' S (fun _ _ => False) i j) :
    Kept F L Z K c' S (fun _ _ => False) j i := by
  obtain ⟨_, ha, hreg⟩ := hk
  refine ⟨not_false, ?_, ⟨⟨hreg.small.2, hreg.small.1⟩, ?_, ?_⟩⟩
  · intro back
    obtain ⟨hmu, hmk⟩ := ha back
    exact ⟨by simpa only [mu, cap_mult_symm (L.I.from' back) (Z (L.I.from' back)) i j] using hmu,
      by simpa only [mk, cap_mark_symm (L.I.from' back) (Z (L.I.from' back)) L.Em i j] using hmk⟩
  · intro back
    simpa only [ratio_pr_symm L.I F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) j)]
      using hreg.direct back
  · intro r hr k hks hkj hki back t ht
    have hr' : r ∈ ({i, j} : Finset (Fin N)) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm] using hr
    exact hreg.third r hr' k hks hki hkj back t ht

end ChaosF.Proofs
