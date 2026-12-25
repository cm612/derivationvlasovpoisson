module

public import ChaosF.Section7.Proofs.MltSFib
public import ChaosF.Section7.RestartDefs

/-! # Job C2 (second part): `mlt_chgE` is the changing-factor condition `Chg` on the labels, and it is symmetric.

* `mlt_chg_iff`: `Chg F L back Z Λ i k ↔ mlt_chgE F N (L.I.from' back) Λ (Z i) (Z k)` (unfolding only).
* `mlt_chgE_symm`: `mlt_chgE F N s Λ w₀ w₁ ↔ mlt_chgE F N s Λ w₁ w₀` (the norms of differences are symmetric).
-/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

/-- Symmetry of the changing-factor condition: one direction. -/
theorem mlt_chgE_comm {F : Pred} {N : ℕ} {s Λ : ℝ} {w₀ w₁ : Phase} (h : mlt_chgE F N s Λ w₀ w₁) :
    mlt_chgE F N s Λ w₁ w₀ := by
  obtain ⟨t, ht, hyu, hu⟩ := h
  refine ⟨t, ht, ?_⟩
  dsimp only
  have e1 : ‖(F.E.φ t s w₁ - F.E.φ t s w₀).1‖ = ‖(F.E.φ t s w₀ - F.E.φ t s w₁).1‖ := by
    rw [Prod.fst_sub, Prod.fst_sub, norm_sub_rev]
  have e2 : ‖(F.E.φ F.α s w₁ - F.E.φ F.α s w₀).2‖ = ‖(F.E.φ F.α s w₀ - F.E.φ F.α s w₁).2‖ := by
    rw [Prod.snd_sub, Prod.snd_sub, norm_sub_rev]
  rw [e1, e2]
  exact ⟨hyu, hu⟩

/-- Symmetry of the changing-factor condition. -/
theorem mlt_chgE_symm (F : Pred) (N : ℕ) (s Λ : ℝ) (w₀ w₁ : Phase) :
    mlt_chgE F N s Λ w₀ w₁ ↔ mlt_chgE F N s Λ w₁ w₀ :=
  ⟨fun h => mlt_chgE_comm h, fun h => mlt_chgE_comm h⟩

/-- The labelled changing-factor condition `Chg` is the phase-pair condition `mlt_chgE` on the labels. -/
theorem mlt_chg_iff {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (Λ : ℝ)
    (i k : Fin N) :
    Chg F L back Z Λ i k ↔ mlt_chgE F N (L.I.from' back) Λ (Z i) (Z k) :=
  Iff.rfl

end ChaosF.Proofs
