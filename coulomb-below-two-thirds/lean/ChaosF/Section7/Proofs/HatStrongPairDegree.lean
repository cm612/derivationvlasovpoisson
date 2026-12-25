module

public import ChaosF.Section7.Proofs.StgPartner
public import ChaosF.Section7.Proofs.ArrHatAdjProof
public import ChaosF.Section7.Proofs.ArrHatJoin

/-! # Exact translated boundary input and the deterministic partner budget -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical
open scoped ENNReal

/-- The translated boundary test; notably the two occurrences of the
smaller radius are not enlarged to the coarse control radius. -/
def w2_hat_StrongBoundary (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ Λl : ℝ, OutRestart P F L Λl) →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        let Y := arr_hat_y F L χ Zh Z
         ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * (Real.log N) ^ m * likelihoodScale N ∧
          ∀ y ∈ Icc (scRdir N) (scRf N), ∀ u ∈ Icc (scBf N / 4) (4 * Real.log N ^ 2),
          ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ 𝒮 : Finset (Fin 2 → Fin N),
            (∀ τ ∈ 𝒮, Function.Injective τ ∧ (∀ i, τ i ∉ O) ∧
              u ≤ spd F L false Z (τ 0) (τ 1) ∧ spd F L false Z (τ 0) (τ 1) ≤ 2 * u ∧
              L.I.pr F.E false (Z (τ 0)) (Z (τ 1)) ≤ y ∧
              Fine F L false Z Y κ z (Icc L.I.b L.T') (τ 0) (τ 1)) →
            (∃ (Λ' : ℝ) (S' : Finset (Fin N)), F.Coarse L.I.a Z 20 Λ' S' ∧ ∀ τ ∈ 𝒮, ∀ i, τ i ∈ S') →
            ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) →
              (𝒮.card : ℝ) ≤ C * (N : ℝ) ^ 2 * y * z * min y z * u ^ 3 * D

theorem w2_hat_strong_pair_degree {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos)
    (κ z C₀ : ℝ) (m₀ : ℕ) (S S' : Finset (Fin N)) (hSS : S ⊆ S')
    (hCo : F.Coarse (L.I.from' back) Z 20 (C₀ * logScale N ^ m₀) S') (𝒮 : Finset (Fin 2 → Fin N))
    (h𝒮 : ∀ τ ∈ 𝒮, τ 0 ∈ S ∧ τ 1 ∈ S ∧ Fine F L back Z Y κ z (Icc L.I.b L.T') (τ 0) (τ 1))
    (hAdj : ∀ i ∈ S, ∀ j ∈ S, Fine F L back Z Y κ z (Icc L.I.b L.T') i j →
      j ∈ F.ccomp (L.I.from' back) Z 20 i ∧ i ∈ F.ccomp (L.I.from' back) Z 20 j)
    (v : Fin N) : (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 2 * ⌈C₀ * logScale N ^ m₀⌉₊ := by
  have hc : ∀ x ∈ S, (F.ccomp (L.I.from' back) Z 20 x).card ≤ ⌈C₀ * logScale N ^ m₀⌉₊ := fun x hx => by
    have : ((F.ccomp (L.I.from' back) Z 20 x).card : ℝ) ≤ (⌈C₀ * logScale N ^ m₀⌉₊ : ℝ) :=
      (hCo.comp x (hSS hx)).trans (Nat.le_ceil _)
    exact_mod_cast this
  have hadj := fun τ (hτ : τ ∈ 𝒮) =>
    hAdj _ (h𝒮 τ hτ).1 _ (h𝒮 τ hτ).2.1 (h𝒮 τ hτ).2.2
  have h1 : ∀ k k' : Fin 2, (∀ τ ∈ 𝒮, τ k = v → τ k' ∈ F.ccomp (L.I.from' back) Z 20 v ∧ v ∈ S) →
      (∀ a b : Fin 2 → Fin N, a k = v → b k = v → a k' = b k' → a = b) →
      (𝒮.filter fun τ => τ k = v).card ≤ ⌈C₀ * logScale N ^ m₀⌉₊ := by
    intro k k' hm hinj
    by_cases hv : v ∈ S
    · refine le_trans (Finset.card_le_card_of_injOn (fun τ => τ k') (fun τ hτ => ?_) (fun a ha b hb hab => ?_))
        (hc v hv)
      · have := Finset.mem_filter.1 hτ
        exact (hm τ this.1 this.2).1
      · exact hinj a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 hab
    · have : (𝒮.filter fun τ => τ k = v) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun τ hτ h => hv (hm τ hτ h).2
      rw [this]; simp
  have h0 := h1 0 1 (fun τ hτ h => ⟨h ▸ (hadj τ hτ).1, h ▸ (h𝒮 τ hτ).1⟩) (fun a b ha hb hab => by
    funext i
    fin_cases i
    exacts [ha.trans hb.symm, hab])
  have h2 := h1 1 0 (fun τ hτ h => ⟨h ▸ (hadj τ hτ).2, h ▸ (h𝒮 τ hτ).2.1⟩) (fun a b ha hb hab => by
    funext i
    fin_cases i
    exacts [hab, ha.trans hb.symm])
  have hsub : (𝒮.filter fun τ => ∃ i, τ i = v) ⊆ (𝒮.filter fun τ => τ 0 = v) ∪ (𝒮.filter fun τ => τ 1 = v) := by
    intro τ hτ
    obtain ⟨hτ, i, hi⟩ := Finset.mem_filter.1 hτ
    refine Finset.mem_union.2 ?_
    fin_cases i
    · exact Or.inl (Finset.mem_filter.2 ⟨hτ, hi⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hτ, hi⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega


end ChaosF.Proofs
