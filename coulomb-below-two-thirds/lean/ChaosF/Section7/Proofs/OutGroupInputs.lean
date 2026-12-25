module

public import ChaosF.Section7.Proofs.OutGroupSpeed

/-! # Size, speed, and position estimates for a final regular group -/

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- A group outside the final entry set obeys the regular speed bound and
stays within its launch box enlarged by the corresponding travel distance. -/
theorem out_group_inputs {N : ℕ} (hN : 2 ≤ N) {T pad Cf cf K CR : ℝ}
    {m₀ m₁ : ℕ} {f : ℝ → Phase → ℝ} (D : S3.Block N) (H : S3.Entries N)
    (hR : D.Ready T pad Cf cf m₀ m₁ K CR f) (hH : H.IsHistory D) (hp : D.tf < pad)
    (j : Fin N) (hj : j ∉ H.before D H.len) :
    (D.grp j ⊆ (H.before D H.len)ᶜ ∧ (D.grp j).card ≤ m₀ ∧ j ∈ D.grp j) ∧
      ∀ i ∈ D.grp j, ∀ u ∈ Icc 0 D.tf,
        ‖(D.γ u i).2‖ ≤ logScale N ^ 2 + 4 * S3.sc S3.eds N + 2 * Cf * S3.sc S3.eH N ∧
        ‖(D.γ u i).1‖ ≤ (N : ℝ) ^ 2 +
          (logScale N ^ 2 + 4 * S3.sc S3.eds N + 2 * Cf * S3.sc S3.eH N) * D.tf := by
  have hgrp : D.grp j ⊆ (H.before D H.len)ᶜ := by
    intro i hi
    exact Finset.mem_compl.mpr (grp_before_disj D H hR.physical.omitted hj hi)
  have hsize : (D.grp j).card ≤ m₀ := hR.ref.size j (out_group_never_enters D H hj).1
  refine ⟨⟨hgrp, hsize, grp_self D j⟩, ?_⟩
  intro i hi u hu
  have hi' := Finset.mem_compl.mp (hgrp hi)
  let V := logScale N ^ 2 + 4 * S3.sc S3.eds N + 2 * Cf * S3.sc S3.eH N
  have hspeed (t : ℝ) (ht : t ∈ Icc 0 D.tf) : ‖(D.γ t i).2‖ ≤ V :=
    out_group_speed_final hN D H hR hH hp hi' ht
  have hV : 0 ≤ V := (norm_nonneg _).trans (hspeed u hu)
  have hder (t : ℝ) (ht : t ∈ Icc 0 D.tf) :
      HasDerivWithinAt (fun s => (D.γ s i).1) (D.γ t i).2 (Icc 0 D.tf) t :=
    hR.physical.system.position i (Finset.mem_univ i) t ht
  have hmove := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hspeed
    (convex_Icc 0 D.tf) ⟨le_rfl, hR.physical.range.1⟩ hu
  rw [sub_zero, Real.norm_of_nonneg hu.1] at hmove
  have hlaunch : ‖(D.γ 0 i).1‖ ≤ (N : ℝ) ^ 2 := (norm_fst_le _).trans (hR.box i)
  refine ⟨hspeed u hu, ?_⟩
  calc
    ‖(D.γ u i).1‖ ≤ ‖(D.γ u i).1 - (D.γ 0 i).1‖ + ‖(D.γ 0 i).1‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((D.γ u i).1 - (D.γ 0 i).1) (D.γ 0 i).1
    _ ≤ V * D.tf + (N : ℝ) ^ 2 :=
      add_le_add (hmove.trans (mul_le_mul_of_nonneg_left hu.2 hV)) hlaunch
    _ = _ := add_comm _ _

end ChaosF.Proofs
