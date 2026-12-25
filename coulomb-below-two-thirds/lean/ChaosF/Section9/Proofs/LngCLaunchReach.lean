module

public import ChaosF.Section9.Proofs.LngAGroupBox
public import ChaosF.Section9.Proofs.LngASecondaryMass

/-! A large launch group supplies many marks near its root without a group-size upper bound. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Set Classical

/-- In a group of more than `d` labels, find `d + 1` launch marks within `d` edge widths of `i`. -/
theorem lngC_launch_reach {N d : ℕ} (D : Block N) (i : Fin N) (h : d < (grp D i).card) :
    ∃ A : Finset (Fin N), A.card = d + 1 ∧ i ∈ A ∧
      ∀ j ∈ A, (D.γ 0 i, D.γ 0 j) ∈ lngA_B d N := by
  suffices ∃ A : Finset (Fin N), A.card = d + 1 ∧ i ∈ A ∧ A ⊆ grp D i ∧
      ∀ j ∈ A, (D.γ 0 i, D.γ 0 j) ∈ lngA_B d N by
    obtain ⟨A, hA, hi, _, hbox⟩ := this
    exact ⟨A, hA, hi, hbox⟩
  induction d with
  | zero =>
    refine ⟨{i}, by simp, by simp, ?_, ?_⟩
    · intro j hj
      have hji := Finset.mem_singleton.mp hj
      subst j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩
    · intro j hj
      have hji := Finset.mem_singleton.mp hj
      subst j
      simp [lngA_B]
  | succ d ih =>
    obtain ⟨A, hA, hi, hsub, hbox⟩ := ih (by omega)
    have hcard : A.card < (grp D i).card := by omega
    obtain ⟨j, hj, hjA⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨p⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨e, _, heA, heNot⟩ := p.exists_boundary_dart (A : Set (Fin N)) hi hjA
    have hreach := (Finset.mem_filter.mp (hsub heA)).2.trans e.adj.reachable
    have hegrp : e.snd ∈ grp D i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩
    have hedge (x y : Fin N) (hadj : (linkG D).Adj x y) :
        ‖(D.γ 0 x).1 - (D.γ 0 y).1‖ ≤ 200 * sc (xT + xr) N ∧
        ‖(D.γ 0 x).2 - (D.γ 0 y).2‖ ≤ 100 * sc xr N := by
      rw [linkG, SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with hadj | hadj
      · exact hadj
      · simpa only [norm_sub_rev] using hadj
    have htri (x y z : Pos) {b : ℝ} (hxy : ‖x - y‖ ≤ (d : ℝ) * b) (hyz : ‖y - z‖ ≤ b) :
        ‖x - z‖ ≤ ((d + 1 : ℕ) : ℝ) * b := by
      push_cast
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)
    have hmono (x : ℝ) {b : ℝ} (hb : 0 ≤ b) (hx : x ≤ (d : ℝ) * b) :
        x ≤ ((d + 1 : ℕ) : ℝ) * b := by
      push_cast
      linarith
    refine ⟨insert e.snd A, ?_, Finset.mem_insert_of_mem hi, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem heNot, hA]
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hegrp
      · exact hsub hk
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · have hb := hbox e.fst heA
        have he := hedge e.fst e.snd e.adj
        exact ⟨htri _ _ _ hb.1 he.1, htri _ _ _ hb.2 he.2⟩
      · have hb := hbox k hk
        exact ⟨hmono _ (by unfold sc; positivity) hb.1, hmono _ (by unfold sc; positivity) hb.2⟩

end ChaosF.Proofs
