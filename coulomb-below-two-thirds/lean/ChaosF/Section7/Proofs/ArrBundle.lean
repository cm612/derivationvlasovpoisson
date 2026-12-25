module

public import ChaosF.Section7.Proofs.ArrJoin

/-! # Combining simultaneous array estimates at a common confidence -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set

structure arr_Bundle (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (Q : arr_Query) : Prop where
  good : ∀ a : ℝ, 0 < a → OnArray P Bs T pad Cf cf a Q
  mono : ∀ {N : ℕ}, 2 ≤ N → ∀ (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (Λ A B c d : ℝ) (S₀ S : Finset (Fin N)), 0 ≤ L.I.h → 0 ≤ L.I.d → 0 ≤ L.h' → 0 ≤ L.ℓ →
      A ≤ B → d ≤ c → Q F L back Z Λ A c S₀ S → Q F L back Z Λ B d S₀ S

variable {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ} {Q R : arr_Query}

theorem arr_bundle_join (hq : arr_Bundle P Bs T pad Cf cf Q) (hr : arr_Bundle P Bs T pad Cf cf R) :
    arr_Bundle P Bs T pad Cf cf (fun F L b Z Λ A c S₀ S =>
      Q F L b Z Λ A c S₀ S ∧ R F L b Z Λ A c S₀ S) := by
  constructor
  · intro a ha
    refine arr_join (hq.good (a+1) (by linarith)) (hr.good (a+1) (by linarith)) ?_
    intro N hn F L b Z Λ A B C c d S₀ S _ hh hd hh' hl _ _ _ _ hA hB h₁ h₂
    exact ⟨hq.mono hn F L b Z Λ _ _ _ _ S₀ S hh hd hh' hl hA (min_le_left _ _) h₁,
      hr.mono hn F L b Z Λ _ _ _ _ S₀ S hh hd hh' hl hB (min_le_right _ _) h₂⟩
  · intro N hn F L b Z Λ A B c d S₀ S hh hd hh' hl hA hc h
    exact ⟨hq.mono hn F L b Z Λ A B c d S₀ S hh hd hh' hl hA hc h.1,
      hr.mono hn F L b Z Λ A B c d S₀ S hh hd hh' hl hA hc h.2⟩

theorem arr_bundle_map (hq : arr_Bundle P Bs T pad Cf cf Q)
    (h : ∀ {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
      (Λ A c : ℝ) (S₀ S : Finset (Fin N)), S ⊆ S₀ →
      Q F L back Z Λ A c S₀ S → R F L back Z Λ A c S₀ S)
    (a : ℝ) (ha : 0 < a) : OnArray P Bs T pad Cf cf a R := by
  intro Cl ml Ct mt
  obtain ⟨C,c,hC,hc,m,N₀,h₀⟩ := hq.good a ha Cl ml Ct mt
  refine ⟨C,c,hC,hc,m,N₀,?_⟩
  intro F N L back hn hF hL
  obtain ⟨G,hG,hg⟩ := h₀ F N L back hn hF hL
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ hp hr
  obtain ⟨O,hO,ho⟩ := hg Z hZ S₀ hp hr
  refine ⟨O,hO,?_⟩
  intro S hS
  exact h _ _ _ _ _ _ _ S₀ S (fun i hi => (Finset.mem_sdiff.mp (hS hi)).1) (ho S hS)

end ChaosF.Proofs
