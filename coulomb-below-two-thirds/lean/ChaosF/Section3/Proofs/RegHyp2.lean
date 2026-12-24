module

public import ChaosF.Section3.Proofs.RegHyp
public import ChaosF.Section3.Proofs.HistoryCont

/-! # Part F, Section 3: continuity of `𝒜` and the caps at the entry time (FILE 5, prefix `rh_`, part 2) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

lemma rh_Amax_contOn (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hH : H.IsHistory D) (j : Fin N) : ContinuousOn (fun u => H.Amax D u j) (Icc 0 D.tf) := by
  have hne : (D.grp j).Nonempty := ⟨j, grp_self D j⟩
  have key : (fun u => H.Amax D u j) = fun u => (D.grp j).sup' hne (fun i => H.A D u i) := by
    funext u
    unfold Entries.Amax
    rw [Finset.sup'_eq_csSup_image]
  rw [key]
  exact ContinuousOn.finset_sup'_apply hne fun i _ => A_contOn D hD hN H hH.range i

/-- Closed sublevel sets of a continuous function on `Icc 0 tf`. -/
lemma rh_closed_sub {g : ℝ → ℝ} {tf c : ℝ} (hg : ContinuousOn g (Icc 0 tf)) :
    IsClosed (Icc 0 tf ∩ g ⁻¹' Iic c) :=
  hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

lemma rh_limit {S : Set ℝ} (hS : IsClosed S) {u : ℝ} (hu0 : 0 < u) (hsub : Ico 0 u ⊆ S) : u ∈ S :=
  closure_minimal hsub hS (by rw [closure_Ico hu0.ne]; exact right_mem_Icc.2 hu0.le)

/-- Item 2: the caps on `𝒜_j` and `C_j` up to the entry of a nonsecondary label. -/
lemma rh_cap (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D)
    {u : ℝ} (hu : u ∈ Icc 0 D.tf) {j : Fin N} (hj : u ≤ H.entry D j) (hk : D.kind j ≠ Cls.secondary) :
    H.Amax D u j ≤ sc (eD (D.g₀ j)) N ∧ H.Cimp D u j ≤ D.δ₀ j + H.Amax D u j := by
  have hN1 : 1 ≤ N := by omega
  have hrange := hH.range
  have hc0 : 0 ≤ sc (eD (D.g₀ j)) N := (rs_sc_pos _ N hN1).le
  have hδ := rh_delta_pos D hN1 j
  -- strict bounds below the entry, by `complete`
  have hlt : ∀ v ∈ Icc 0 D.tf, v < H.entry D j →
      H.Amax D v j < sc (eD (D.g₀ j)) N ∧ H.Cimp D v j < D.δ₀ j + H.Amax D v j := by
    intro v hv hvlt
    have hnO : j ∉ D.O := by
      intro hO
      have h0 : H.entry D j = 0 := by unfold Entries.entry; simp [hO]
      linarith [hv.1]
    have hcur : j ∉ H.cur D v := (rg_notmem_cur_iff D H j hv.2).2 ⟨hnO, hvlt⟩
    have hImp : ¬ H.ImpRule D v j := (hH.complete v hv j hcur).2.2.2
    have h1 : ¬ (sc (eD (D.g₀ j)) N ≤ H.Amax D v j ∨ D.δ₀ j + H.Amax D v j ≤ H.Cimp D v j) :=
      fun h => hImp ⟨hk, h⟩
    push Not at h1
    exact ⟨h1.1, h1.2⟩
  have hS1 : IsClosed (Icc 0 D.tf ∩ (fun v => H.Amax D v j) ⁻¹' Iic (sc (eD (D.g₀ j)) N)) :=
    rh_closed_sub (rh_Amax_contOn D hD hN H hH j)
  have hcimp : ContinuousOn (fun v => H.Cimp D v j - H.Amax D v j) (Icc 0 D.tf) :=
    (Cimp_contOn D hD hN H hrange j).sub (rh_Amax_contOn D hD hN H hH j)
  have hS2 : IsClosed (Icc 0 D.tf ∩ (fun v => H.Cimp D v j - H.Amax D v j) ⁻¹' Iic (D.δ₀ j)) :=
    rh_closed_sub hcimp
  rcases hu.1.eq_or_lt with h0 | hpos
  · -- the endpoint `u = 0`: both integrals are over a degenerate interval
    subst h0
    have hent0 : 0 ≤ H.entry D j := entry_nonneg D hD.range.1 H hrange j
    have hA0 : ∀ k, H.A D 0 k = 0 := fun k => by
      unfold Entries.A
      rw [min_eq_left (entry_nonneg D hD.range.1 H hrange k)]
      exact intervalIntegral.integral_same
    have hAmax0 : H.Amax D 0 j ≤ sc (eD (D.g₀ j)) N := by
      unfold Entries.Amax
      apply csSup_le (Set.Nonempty.image _ ⟨j, grp_self D j⟩)
      rintro _ ⟨i, -, rfl⟩
      simp only [hA0 i]
      exact hc0
    have hC0 : H.Cimp D 0 j = 0 := by
      unfold Entries.Cimp
      rw [min_eq_left hent0]
      exact intervalIntegral.integral_same
    have hnn := rh_Amax_nonneg D hD H hH (le_refl (0:ℝ)) j
    exact ⟨hAmax0, by rw [hC0]; linarith⟩
  · rcases hj.lt_or_eq with hlt' | heq
    · obtain ⟨h1, h2⟩ := hlt u hu hlt'
      exact ⟨h1.le, h2.le⟩
    · have hsub1 : Ico 0 u ⊆ Icc 0 D.tf ∩ (fun v => H.Amax D v j) ⁻¹' Iic (sc (eD (D.g₀ j)) N) := by
        intro v hv
        have hvI : v ∈ Icc 0 D.tf := ⟨hv.1, hv.2.le.trans hu.2⟩
        exact ⟨hvI, (hlt v hvI (hv.2.trans_eq heq)).1.le⟩
      have hsub2 : Ico 0 u ⊆ Icc 0 D.tf ∩
          (fun v => H.Cimp D v j - H.Amax D v j) ⁻¹' Iic (D.δ₀ j) := by
        intro v hv
        have hvI : v ∈ Icc 0 D.tf := ⟨hv.1, hv.2.le.trans hu.2⟩
        have := (hlt v hvI (hv.2.trans_eq heq)).2
        exact ⟨hvI, by show H.Cimp D v j - H.Amax D v j ≤ D.δ₀ j; linarith⟩
      have m1 := rh_limit hS1 hpos hsub1
      have m2 := rh_limit hS2 hpos hsub2
      have h2' : H.Cimp D u j - H.Amax D u j ≤ D.δ₀ j := m2.2
      exact ⟨m1.2, by linarith⟩

end ChaosF.Proofs
