module

public import ChaosF.Section6.Proofs.CoarseTests
public import ChaosF.Section7.RestartDefs

/-! # The coarse event on either array -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set MeasureTheory

theorem arr_coarse (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ _ S =>
      ∃ S' : Finset (Fin L.nn), S ⊆ S' ∧ F.Coarse (L.I.from' back) Z 20 Λ₁ S' := by
  intro Cl ml Ct mt
  obtain ⟨m₀,h₀⟩ := coarse_tests_proof P hP Bs T pad Cf cf 20 le_rfl
  obtain ⟨C,hC,m,N₀,h⟩ := h₀ m₀ le_rfl a ha
  refine ⟨C,1,hC,one_pos,m,N₀,?_⟩
  intro F N L back hn hsetup _
  obtain ⟨G,hG,hgood⟩ := h F N _ hn hsetup _ (Or.inr rfl)
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ _ _
  obtain ⟨_,S',_,hs⟩ := hgood Z hZ
  refine ⟨S'ᶜ,hs.missing,?_⟩
  intro S hS
  refine ⟨S',?_,hs⟩
  intro i hi
  by_contra h
  exact (Finset.mem_sdiff.mp (hS hi)).2 (Finset.mem_compl.mpr h)

end ChaosF.Proofs
