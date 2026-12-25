module
public import ChaosF.Section7.Proofs.W1NearClasses
public import ChaosF.Section7.Proofs.MktFourDeg

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

/-- The actual fine pair, restricted to the two retained receivers. -/
def w1NearFine {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (κ z : ℝ) (S : Finset (Fin N)) (i j : Fin N) : Prop :=
  i∈S ∧ j∈S ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j

/-- One past class, including the lower price used in the dense-target
regime and the upper price used for the summand. -/
def w1NearPastRel {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (S₀ : Finset (Fin N)) (s v w : ℝ) (i l : Fin N) : Prop :=
  Ne F L back Z S₀ i l ∧ w1NearPast F (L.I.from' back) s (s+L.I.h) v w (Z i) (Z l) ∧
  charge N/(v*w)≤bn F L back Z S₀ i l ∧ bn F L back Z S₀ i l≤32*charge N/(v*w)

theorem w1_near_restrict_deg {V : Type*} [DecidableEq V] (A : Finset V)
    (R Q : V→V→Prop) (D : ℕ) (hRQ : ∀ i j,R i j→Q i j)
    (hf : ∀ i,(mkt_nf Q A i).card≤D) (hb : ∀ i,(mkt_nb Q A i).card≤D) :
    (∀ i,(mkt_nf R A i).card≤D) ∧ (∀ i,(mkt_nb R A i).card≤D) := by
  constructor
  · intro i
    exact (Finset.card_le_card (fun j hj=>mkt_mem_nf.mpr ⟨(mkt_mem_nf.mp hj).1,hRQ _ _ (mkt_mem_nf.mp hj).2⟩)).trans (hf i)
  · intro j
    exact (Finset.card_le_card (fun i hi=>mkt_mem_nb.mpr ⟨(mkt_mem_nb.mp hi).1,hRQ _ _ (mkt_mem_nb.mp hi).2⟩)).trans (hb j)

theorem w1_near_fine_degree {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ z Λ : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hκ : 0≤κ) (hκρ : κ*scRho N≤scRf N) (hz : z≤scRho N)
    (ha : L.I.a∈Icc F.α F.θ) (hab : L.I.a≤L.I.b) (hsb : L.I.from' back≤L.I.b)
    (hbl : L.I.b≤L.T') (hT : L.T'≤F.θ)
    (S₀ S S' : Finset (Fin N)) (hSS' : S⊆S')
    (hCo : F.Coarse (L.I.from' back) Z 20 Λ S') :
    (∀ i,(mkt_nf (w1NearFine F L back Z κ z S) S₀ i).card≤⌈Λ⌉₊) ∧
    (∀ i,(mkt_nb (w1NearFine F L back Z κ z S) S₀ i).card≤⌈Λ⌉₊) := by
  obtain ⟨hf,hb⟩ := mkt_R1_bd F (L.I.from' back) Z S' Λ hCo S₀
  refine w1_near_restrict_deg S₀ _ _ ⌈Λ⌉₊ (fun i j h=>?_ ) hf hb
  exact mkt_R1_of_enc F (L.I.from' back) Z S' i j (hSS' h.1) h.2.2.1
    (tcl_fine_near F L back Z P Bs T pad Cf cf κ z hF hκ hκρ hz ha hab hsb hbl hT i j h.2.2)

theorem w1_near_past_degree {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (S₀ : Finset (Fin N)) (s v w Λ : ℝ) (hP : L.I.Prices F.E back Λ S₀ Z) :
    (∀ i,(mkt_nf (w1NearPastRel F L back Z S₀ s v w) S₀ i).card≤⌈Λ⌉₊) ∧
    (∀ i,(mkt_nb (w1NearPastRel F L back Z S₀ s v w) S₀ i).card≤⌈Λ⌉₊) := by
  obtain ⟨hf,hb⟩ := mkt_Ne_bd F L back Z S₀ S₀ Λ hP.degree
  exact w1_near_restrict_deg S₀ _ _ ⌈Λ⌉₊ (fun _ _ h=>h.1) hf hb

end ChaosF.Proofs
