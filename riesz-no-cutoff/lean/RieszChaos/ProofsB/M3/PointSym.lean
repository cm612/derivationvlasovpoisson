module

public import RieszChaos.ProofsB.M3.PointShell

@[expose] public section

namespace RieszChaos.ProofsB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise jets of the symmetrised shell kernel along two phase maps.
The position jets of both maps carry the short-time factor `u`. -/
theorem mthree_point_shell_jets {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r u t : ℝ, 0 < r → 0 ≤ u → t ∈ profileTimeInterval T →
      ∀ (a b : E → Phase) (q : E), ContDiff ℝ 3 a → ContDiff ℝ 3 b →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j a q‖ ≤ C) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j b q‖ ≤ C) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (a y).1) q‖ ≤ C * u) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (b y).1) q‖ ≤ C * u) →
      ContDiff ℝ 3 (fun y => shellSymmetrisedKernel α χ r f t (a y) (b y)) ∧
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y => shellSymmetrisedKernel α χ r f t (a y) (b y)) q‖ ≤
        D * ((r + u) / r) ^ k *
          (r ^ (-α) * (if ‖(a q).1 - (b q).1‖ ≤ 2 * r then 1 else 0) + r ^ (3 - α)) := by
  obtain ⟨D, hD, h⟩ := mthree_linearised_shell_jets (E := E) hf hχ hC
  refine ⟨2 * D, by positivity, ?_⟩
  intro r u t hr hu ht a b q ha hb haJ hbJ hxa hxb
  obtain ⟨hab, habJ⟩ := h r u t hr hu ht a b q ha hb haJ hxa hxb
  obtain ⟨hba, hbaJ⟩ := h r u t hr hu ht b a q hb ha hbJ hxb hxa
  let p := fun y => shellLinearisedKernel α χ r f t (a y) (b y)
  let p' := fun y => shellLinearisedKernel α χ r f t (b y) (a y)
  change ContDiff ℝ 3 (fun y => p y + p' y) ∧ _
  refine ⟨hab.add hba, fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun y => p y + p' y) q‖ ≤ _
  rw [fun_iteratedFDeriv_add_apply (hab.of_le (by exact_mod_cast hk)).contDiffAt
    (hba.of_le (by exact_mod_cast hk)).contDiffAt]
  have h₁ := habJ k hk
  have h₂ := hbaJ k hk
  rw [norm_sub_rev (b q).1 (a q).1] at h₂
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end RieszChaos.ProofsB
