module

public import ChaosF.Section3.MixedDefs
public import ChaosF.Section3.Proofs.RegBasicRef

/-! # Uniform speeds of the regular labels on a block -/

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- A regular label has the launch speed bound plus its guard and field impulse. -/
theorem out_group_speed {N : ℕ} (hN : 2 ≤ N) {T pad Cf cf K CR : ℝ}
    {m₀ m₁ : ℕ} {f : ℝ → Phase → ℝ} (D : S3.Block N) (H : S3.Entries N)
    (hR : D.Ready T pad Cf cf m₀ m₁ K CR f) (hH : H.IsHistory D) (hp : D.tf < pad)
    {i : Fin N} (hi : i ∉ D.O) {u : ℝ} (hu : u ∈ Icc 0 D.tf) (he : u ≤ H.entry D i) :
    ‖(D.γ u i).2‖ ≤ logScale N ^ 2 + 4 * S3.sc S3.eds N + 2 * Cf * S3.sc S3.eH N := by
  have hchange := rg_vel_change D H hH hR.physical hp hR.data hu he
  have hguard := rg_guard_le_eds N (by omega) (D.kind i)
  have htime := mul_le_mul_of_nonneg_left (hu.2.trans hR.physical.range.2) hR.data.C_pos.le
  have hlaunch := (hR.ref.speed i hi).1
  have htri := norm_add_le ((D.γ u i).2 - (D.γ 0 i).2) (D.γ 0 i).2
  rw [sub_add_cancel] at htri
  linarith

/-- A label outside the final set is regular throughout the block. -/
theorem out_group_never_enters {N : ℕ} (D : S3.Block N) (H : S3.Entries N)
    {i : Fin N} (hi : i ∉ H.before D H.len) :
    i ∉ D.O ∧ H.entry D i = D.tf + 1 := by
  classical
  have ho : i ∉ D.O := fun hm => hi (Finset.mem_union_left _ hm)
  have hnone : {t : ℝ | ∃ j < H.len, i ∈ D.grp (H.rep j) ∧ t = H.time j} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨j, hj, hgroup, _⟩
    apply hi
    exact Finset.mem_union_right _ <| Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_range.mpr (by simpa using hj), hgroup⟩
  exact ⟨ho, by simp [S3.Entries.entry, ho, hnone]⟩

/-- The uniform bound applies for the whole block to labels outside the final set. -/
theorem out_group_speed_final {N : ℕ} (hN : 2 ≤ N) {T pad Cf cf K CR : ℝ}
    {m₀ m₁ : ℕ} {f : ℝ → Phase → ℝ} (D : S3.Block N) (H : S3.Entries N)
    (hR : D.Ready T pad Cf cf m₀ m₁ K CR f) (hH : H.IsHistory D) (hp : D.tf < pad)
    {i : Fin N} (hi : i ∉ H.before D H.len) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    ‖(D.γ u i).2‖ ≤ logScale N ^ 2 + 4 * S3.sc S3.eds N + 2 * Cf * S3.sc S3.eH N := by
  obtain ⟨ho, he⟩ := out_group_never_enters D H hi
  apply out_group_speed hN D H hR hH hp ho hu
  rw [he]
  linarith [hu.2]

end ChaosF.Proofs
