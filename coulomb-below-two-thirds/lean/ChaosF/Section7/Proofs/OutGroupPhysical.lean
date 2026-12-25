module

public import ChaosF.Section7.Proofs.OutGroupInputs
public import ChaosF.Section7.Proofs.OutGroupRadius
public import ChaosF.Section7.Proofs.OutGroupTime

/-! # Group size, diameter, and speed in physical time -/

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- Transfer the bounds for a final regular group from block time to
the physical interval used for the tube cover. -/
theorem out_group_physical {N : ℕ} (hN : 2 ≤ N) (R : Run N) (E : Env)
    (Z : ℝ → Config N) (te : ℝ) {pad Cf cf : ℝ} {r : RunConst}
    (hv : R.Valid E Z te pad Cf cf r) (l : ℕ) (hl : l < nSteps (blockLen E.T N) te)
    (a b d : ℝ) (hd : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 6 * d) :
    let D := R.block E Z te l
    let H := R.H l
    let V := logScale N ^ 2 + 4 * S3.sc S3.eds N + 2 * Cf * S3.sc S3.eH N
    D.tf < pad → 0 ≤ a - D.t₀ → b - D.t₀ ≤ D.tf →
      2 * ((N : ℝ) ^ 2 + V * D.tf) ≤ (N : ℝ) ^ 3 →
      ∀ j ∉ R.U E Z te l,
        (D.grp j ⊆ (H.before D H.len)ᶜ ∧ (D.grp j).card ≤ r.m₀ ∧ j ∈ D.grp j) ∧
          (∀ u ∈ Icc a b, ∀ i ∈ D.grp j, ∀ k ∈ D.grp j,
            ‖(Z u i).1 - (Z u k).1‖ ≤ (N : ℝ) ^ 6 * d) ∧
          ∀ i ∈ D.grp j, ∀ u ∈ Icc a b, ‖(Z u i).2‖ ≤ V := by
  intro D H V hp ha hb hsize j hj
  obtain ⟨hR, hH, _, _, _⟩ := hv l hl
  obtain ⟨hgrp, hlocal⟩ := out_group_inputs hN D H hR hH hp j hj
  have htime (u : ℝ) (hu : u ∈ Icc a b) : u - D.t₀ ∈ Icc 0 D.tf :=
    ⟨ha.trans (sub_le_sub_right hu.1 _), (sub_le_sub_right hu.2 _).trans hb⟩
  have hshift (u : ℝ) : D.γ (u - D.t₀) = Z u := by
    change Z (D.t₀ + (u - D.t₀)) = Z u
    rw [show D.t₀ + (u - D.t₀) = u by ring]
  have hphys i (hi : i ∈ D.grp j) u (hu : u ∈ Icc a b) :
      ‖(Z u i).2‖ ≤ V ∧ ‖(Z u i).1‖ ≤ (N : ℝ) ^ 2 + V * D.tf := by
    simpa only [hshift u] using hlocal i hi (u - D.t₀) (htime u hu)
  refine ⟨hgrp, ?_, fun i hi u hu => (hphys i hi u hu).1⟩
  intro u hu i hi k hk
  calc
    _ ≤ ‖(Z u i).1‖ + ‖(Z u k).1‖ := norm_sub_le _ _
    _ ≤ ((N : ℝ) ^ 2 + V * D.tf) + ((N : ℝ) ^ 2 + V * D.tf) :=
      add_le_add (hphys i hi u hu).2 (hphys k hk u hu).2
    _ ≤ (N : ℝ) ^ 3 := by simpa only [two_mul] using hsize
    _ ≤ _ := hd

end ChaosF.Proofs
