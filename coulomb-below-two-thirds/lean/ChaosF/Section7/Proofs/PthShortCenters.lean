module

public import ChaosF.Section7.Proofs.PthShortReference
public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.ArrStepPhysical

/-! # Covering the omitted physical and reference trajectories -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

theorem pth_short_centers {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (_hN : 2 ≤ N)
    (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    {χ : ℝ → ℝ} {κ c₀ c Λ₀ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    {U : Fin N → ℝ → Pos} (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1) :
    ∃ C : Finset Pos, (C.card : ℝ) ≤ (3 + 2 * |Cf|) * (Λ₁ * L.I.P) ∧
      ∀ k ∈ Sᶜ, ∀ u ∈ Icc L.I.a L.I.b,
        (∃ v ∈ C, ‖(Z u k).1 - v‖ ≤ L.I.h) ∧
          ∀ b, ∃ v ∈ C, ‖(L.I.ref F.E Z b u k).1 - v‖ ≤ L.I.h := by
  choose A hA hAc using fun k =>
    arr_step_physical F.E Z h.sol L.I.a L.I.b L.I.h ht.order hh k
  choose R hR hRc using fun b k =>
    pth_short_reference L.I F.E Z (hF b).env ht hh hh₁ b k
  let Q : Fin N → Finset Pos := fun k => (A k ∪ R false k) ∪ R true k
  let C := (Sᶜ).biUnion Q
  let w := fun (b : Bool) (k : Fin N) =>
    1 + ‖(Z (L.I.from' b) k).2‖ + L.I.h⁻¹ * ∫ u in L.I.a..L.I.b, ‖(Z u k).2‖
  have hw (b : Bool) : ∑ k ∈ Sᶜ, w b k ≤ Λ₁ * L.I.P := h.omitted b
  have hq (k : Fin N) :
      (Q k).card ≤ (A k).card + (R false k).card + (R true k).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hrow (k : Fin N) : ((Q k).card : ℝ) ≤ w false k + w true k + (1 + 2 * |Cf|) := by
    have hcard : ((Q k).card : ℝ) ≤ (A k).card + (R false k).card + (R true k).card := by
      exact_mod_cast hq k
    have hphys : 0 ≤ L.I.h⁻¹ * ∫ u in L.I.a..L.I.b, ‖(Z u k).2‖ :=
      mul_nonneg (inv_nonneg.mpr hh.le) (intervalIntegral.integral_nonneg ht.order fun _ _ => norm_nonneg _)
    dsimp only [w]
    linarith [hA k, hR false k, hR true k]
  refine ⟨C, ?_, ?_⟩
  · calc
      _ ≤ ∑ k ∈ Sᶜ, ((Q k).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := Sᶜ) (t := Q))
      _ ≤ ∑ k ∈ Sᶜ, (w false k + w true k + (1 + 2 * |Cf|)) := Finset.sum_le_sum fun k _ => hrow k
      _ = (∑ k ∈ Sᶜ, w false k) + (∑ k ∈ Sᶜ, w true k) + (Sᶜ.card : ℝ) * (1 + 2 * |Cf|) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ (Λ₁ * L.I.P) + (Λ₁ * L.I.P) + (Λ₁ * L.I.P) * (1 + 2 * |Cf|) :=
        add_le_add (add_le_add (hw false) (hw true)) (mul_le_mul_of_nonneg_right h.missing (by positivity))
      _ = _ := by ring
  · intro k hk u hu
    constructor
    · obtain ⟨v, hv, hvu⟩ := hAc k u hu
      exact ⟨v, Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_union_left _ (Finset.mem_union_left _ hv)⟩, hvu⟩
    · intro b
      obtain ⟨v, hv, hvu⟩ := hRc b k u hu
      refine ⟨v, Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩, hvu⟩
      cases b
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
      · exact Finset.mem_union_right _ hv

end ChaosF.Proofs
