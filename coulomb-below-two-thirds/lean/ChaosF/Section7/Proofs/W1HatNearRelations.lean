module
public import ChaosF.Section7.Proofs.W1NearRelations
@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical
def w1HatNearFine {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (Y : Fin N→Fin N→ℝ→Pos)
    (κ z : ℝ) (S : Finset (Fin N)) (i j : Fin N) : Prop :=
  i∈S ∧ j∈S ∧ Fine F L back Z Y κ z (Icc L.I.b L.T') i j


/-- A translated fine pair has the same degree as the coarse graph
once the deterministic coarse-precursor implication is supplied. -/
theorem w1_hat_fine_degree {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (Y : Fin N→Fin N→ℝ→Pos) (κ z Λ : ℝ) (S₀ S S' : Finset (Fin N)) (hSS' : S⊆S')
    (hCo : F.Coarse (L.I.from' back) Z 20 Λ S')
    (henc : ∀ i j,i∈S→j∈S→Fine F L back Z Y κ z (Icc L.I.b L.T') i j→
      ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i j t).1‖ ≤ 20*scRf N) :
    (∀ i,(mkt_nf (w1HatNearFine F L back Z Y κ z S) S₀ i).card≤⌈Λ⌉₊) ∧
    (∀ i,(mkt_nb (w1HatNearFine F L back Z Y κ z S) S₀ i).card≤⌈Λ⌉₊) := by
  obtain ⟨hf,hb⟩ := mkt_R1_bd F (L.I.from' back) Z S' Λ hCo S₀
  refine w1_near_restrict_deg S₀ _ _ ⌈Λ⌉₊ (fun i j h=>?_ ) hf hb
  exact mkt_R1_of_enc F (L.I.from' back) Z S' i j (hSS' h.1) h.2.2.1 (henc i j h.1 h.2.1 h.2.2)

end ChaosF.Proofs
