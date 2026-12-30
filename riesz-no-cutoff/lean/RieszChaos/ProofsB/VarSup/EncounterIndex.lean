module

public import RieszChaos.ProofsB.VarSup.EncounterLattice

@[expose] public section

namespace RieszChaos.ProofsB

open Metric

/-- The lattice centres covering the phase ball of radius ten. -/
noncomputable def varSupSites (m : ℕ) : Finset Phase :=
  if hm : 1 ≤ m then (varSup_lattice (R := 10) (by norm_num) hm).choose else ∅

noncomputable def varSupDim (m : ℕ) : ℕ := (varSupSites m).card

noncomputable def varSupSiteEquiv (m : ℕ) : ↥(varSupSites m) ≃ Fin (varSupDim m) :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (varSupSites m))

/-- The centre corresponding to a finite lattice index. -/
noncomputable def varSupSite (m : ℕ) (i : Fin (varSupDim m)) : Phase :=
  (varSupSiteEquiv m).symm i

lemma varSup_sites_spec {m : ℕ} (hm : 1 ≤ m) :
    (∀ a ∈ varSupSites m, a ∈ closedBall (0 : Phase) (2 * 10 + 4)) ∧
      (∀ p : Phase, ‖p‖ ≤ 10 → ∃ a ∈ varSupSites m, dist p a ≤ 1 / (m : ℝ)) ∧
      (∀ a ∈ varSupSites m, ∀ b ∈ varSupSites m, a ≠ b → 1 / (m : ℝ) ≤ dist a b) ∧
      ((varSupSites m).card : ℝ) ≤ (2 * 10 + 5) ^ 6 * (m : ℝ) ^ 6 := by
  simpa only [varSupSites, dite_eq_left hm] using
    (varSup_lattice (R := 10) (by norm_num) hm).choose_spec

lemma varSup_site_mem (m : ℕ) (i : Fin (varSupDim m)) : varSupSite m i ∈ varSupSites m :=
  ((varSupSiteEquiv m).symm i).property

lemma varSup_site_injective (m : ℕ) : Function.Injective (varSupSite m) :=
  Subtype.val_injective.comp (varSupSiteEquiv m).symm.injective

set_option maxHeartbeats 100000 in
/-- Reindexing selected pairs of lattice centres preserves their cardinality. -/
theorem varSup_reindex {m : ℕ} (s : Finset (Phase × Phase))
    (hs : s ⊆ varSupSites m ×ˢ varSupSites m) :
    ∃ u : Finset (Fin (varSupDim m) × Fin (varSupDim m)), u.card = s.card ∧
      ∀ p ∈ u, (varSupSite m p.1, varSupSite m p.2) ∈ s := by
  classical
  let site : Fin (varSupDim m) ↪ Phase := ⟨varSupSite m, varSup_site_injective m⟩
  let pair := site.prodMap site
  let u := Finset.univ.filter (fun p => pair p ∈ s)
  have hmem : ∀ p ∈ u, pair p ∈ s := fun _ hp => (Finset.mem_filter.mp hp).2
  have himage : u.map pair = s := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      exact hmem q hq
    · intro hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp (hs hp)
      let i := varSupSiteEquiv m ⟨p.1, ha⟩
      let j := varSupSiteEquiv m ⟨p.2, hb⟩
      have hpair : pair (i, j) = p := by
        change (varSupSite m i, varSupSite m j) = p
        simp [varSupSite, i, j]
      exact Finset.mem_map.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair.symm ▸ hp⟩, hpair⟩
  exact ⟨u, by rw [← himage, Finset.card_map], hmem⟩

end RieszChaos.ProofsB
