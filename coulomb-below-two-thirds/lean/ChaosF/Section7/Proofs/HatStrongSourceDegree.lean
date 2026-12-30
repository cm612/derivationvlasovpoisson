module

public import ChaosF.Section7.Proofs.HatStrongSourceTube

public import ChaosF.Section7.Proofs.StgSrcK
public import ChaosF.Section7.Proofs.StgSrcJ
public import ChaosF.Section7.Proofs.StgSrcF
public import ChaosF.Section7.Proofs.MktDeg

/-! # Source clause, part L: the conflict degree of one class (prefix `sts_`)

`sts_fam_D`: for the fine pairs `B` of one class (with witnesses `kk, ll` and visit radius `Y`), the quadruples
`![i, j, kk, ll]` have conflict degree `≤ D` with `D ≤ sts_KD · (1 + N² τ² Y² z'²)`. The degree comes from
`sts_family_block` (V3), the adjacency from `tasm_fine_adj`, the coarse and near degrees from `Coarse.comp` and
`Prices.degree`, and the visit count from `w2_hat_source_tube_count` (U4).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical Finset

set_option maxHeartbeats 800000 in
/-- **Conflict degree of one class** (`sts_fam_D`). -/
theorem w2_hat_source_degree {N : ℕ} (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (Xpos : Fin N → Fin N → ℝ → Pos) (S S₀ S' : Finset (Fin N)) (B : Finset (Fin N × Fin N))
    (kk ll : Fin N × Fin N → Fin N) (Λ₀ Λc Λ₁ Y z' : ℝ) (hP : P.Ok) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hL : L.Ok F Λ₀) (hκ : 0 ≤ κ) (hκρ : κ * scRho N ≤ scRf N) (hz0 : 0 < z') (hz' : z' ∈ Icc (F.E.ε N) (scRho N))
    (hpr : L.I.Prices F.E back Λ₀ S₀ Z) (hCo : F.Coarse (L.I.from' back) Z 20 Λc S') (hΛc : 0 ≤ Λc)
    (hΛ₁ : 0 ≤ Λ₁) (hT : stg_tubes_weighted F L back Z Xpos κ Λ₁ S)
    (h3 : 3 ≤ N) (hαθ : F.α ≤ F.θ) (hτpad : scTau N ≤ pad / 2) (hC4 : Cf * scTau N ≤ 1 / 4)
    (hY1 : scRf N ≤ Y) (hY2 : Y ≤ scTau N) (hSS' : S ⊆ S') (hSS₀ : S ⊆ S₀)
    (hAdj : ∀ i j, Fine F L back Z Xpos κ z' (Icc L.I.b L.T') i j → i ∈ S → j ∈ S →
      j ∈ F.ccomp (L.I.from' back) Z 20 i ∧ i ∈ F.ccomp (L.I.from' back) Z 20 j)
    (hB : ∀ p ∈ B, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ Fine F L back Z Xpos κ z' (Icc L.I.b L.T') p.1 p.2 ∧
      S7.Ne F L back Z S₀ (kk p) (ll p) ∧ kk p ≠ p.1 ∧ kk p ≠ p.2 ∧ ll p ≠ p.1 ∧ ll p ≠ p.2 ∧ kk p ≠ ll p ∧
      ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z p.1 (kk p) t).1‖ ≤ Y) :
    ∃ D : ℕ, (D : ℝ) ≤ sts_KD Λc Λ₁ Λ₀ (logScale N) * (1 + (N : ℝ) ^ 2 * scTau N ^ 2 * Y ^ 2 * z' ^ 2) ∧
      ∀ τ ∈ B.image (fun e : Fin N × Fin N => ![e.1, e.2, kk e, ll e]),
        ((B.image fun e : Fin N × Fin N => ![e.1, e.2, kk e, ll e]).filter fun σ => ∃ a b, σ a = τ b).card ≤ D := by
  obtain ⟨hL1, -, -⟩ := tasm_logScale N h3
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hX : 1 ≤ 1 + (N : ℝ) ^ 2 * scTau N ^ 2 * Y ^ 2 * z' ^ 2 := by
    have : 0 ≤ (N : ℝ) ^ 2 * scTau N ^ 2 * Y ^ 2 * z' ^ 2 := by positivity
    linarith
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 1 + (N : ℝ) ^ 2 * scTau N ^ 2 * Y ^ 2 * z' ^ 2 := ⟨_, rfl⟩
  rw [← hXdef] at hX
  have hspd : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2 := fun i hi => hCo.speed i (hSS' hi)
  obtain ⟨T3, hT3⟩ : ∃ T : ℝ, T = Λ₁ * (6 * logScale N ^ 2) * X := ⟨_, rfl⟩
  have hT3nn : 0 ≤ T3 := by
    have : 0 ≤ logScale N := zero_le_one.trans hL1
    rw [hT3]; have : 0 ≤ X := by linarith
    positivity
  obtain ⟨d₁, hd₁⟩ : ∃ d : ℕ, d = ⌈Λc⌉₊ := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d : ℕ, d = ⌈|Λ₀|⌉₊ := ⟨_, rfl⟩
  obtain ⟨d₃, hd₃⟩ : ∃ d : ℕ, d = ⌈T3⌉₊ := ⟨_, rfl⟩
  -- the adjacency of fine pairs
  have hadj : ∀ p ∈ B, p.2 ∈ F.ccomp (L.I.from' back) Z 20 p.1 ∧ p.1 ∈ F.ccomp (L.I.from' back) Z 20 p.2 := by
    intro p hp
    exact hAdj p.1 p.2 (hB p hp).2.2.2.1 (hB p hp).1 (hB p hp).2.1
  have hd1 : ∀ x ∈ S, (F.ccomp (L.I.from' back) Z 20 x).card ≤ d₁ := by
    intro x hx
    have h1 : ((F.ccomp (L.I.from' back) Z 20 x).card : ℝ) ≤ Λc := hCo.comp x (hSS' hx)
    have h2 : ((F.ccomp (L.I.from' back) Z 20 x).card : ℝ) ≤ (⌈Λc⌉₊ : ℝ) := h1.trans (Nat.le_ceil Λc)
    rw [hd₁]; exact_mod_cast h2
  have hd2 : ∀ x ∈ S₀, (S₀.filter fun i => S7.Ne F L back Z S₀ i x).card ≤ d₂ := by
    intro x hx
    have hdeg : ∀ l ∈ S₀, (((S₀.erase l).filter fun i => L.I.near F.E back (Z l) (Z i)).card : ℝ) ≤ |Λ₀| :=
      fun l hl => (hpr.degree l hl).trans (le_abs_self _)
    have h1 := mkt_ne_card_le F L back Z S₀ |Λ₀| hdeg x hx
    have h2 : ((S₀.filter fun i => S7.Ne F L back Z S₀ i x).card : ℝ) ≤ (⌈|Λ₀|⌉₊ : ℝ) := h1.trans (Nat.le_ceil _)
    rw [hd₂]; exact_mod_cast h2
  have hd3 : ∀ m ∈ S₀, (B.filter fun p => ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z p.1 m t).1‖ ≤ Y).card ≤ d₃ := by
    intro m hm
    have hw : ‖(Z m).2‖ ≤ logScale N ^ 2 := hpr.speed m hm
    have hsub : (B.filter fun p => ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z p.1 m t).1‖ ≤ Y) ⊆
        (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ Fine F L back Z Xpos κ z' (Icc L.I.b L.T') p.1 p.2 ∧
          ∃ t ∈ Icc F.α F.θ, ‖(F.path (L.I.from' back) Z p.1 t).1 - (F.E.φ t (L.I.from' back) (Z m)).1‖ ≤ Y := by
      intro p hp
      rw [mem_filter] at hp
      obtain ⟨hpB, t, ht, hle⟩ := hp
      obtain ⟨h1, h2, h3', hf, -⟩ := hB p hpB
      rw [mem_filter, mem_product]
      refine ⟨⟨h1, h2⟩, h3', hf, t, ht, ?_⟩
      have e : (F.rel (L.I.from' back) Z p.1 m t).1 =
          (F.path (L.I.from' back) Z p.1 t).1 - (F.E.φ t (L.I.from' back) (Z m)).1 := rfl
      rw [← e]; exact hle
    have hcount := w2_hat_source_tube_count P Bs T pad Cf cf κ Λ₁ F N L back Z Xpos S hΛ₁ hT h3 hS hαθ hτpad hC4 hspd z' hz0 hz'
      (Z m) hw Y hY1 hY2
    rw [← hXdef, ← hT3] at hcount
    have hcard : ((B.filter fun p => ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z p.1 m t).1‖ ≤ Y).card : ℝ) ≤ T3 :=
      (Nat.cast_le.2 (Finset.card_le_card hsub)).trans hcount
    rw [hd₃]
    exact Nat.cast_le.1 (hcard.trans (Nat.le_ceil T3))
  have e1 : (d₁ : ℝ) ≤ (Λc + 1) * X := by
    have h1 : (d₁ : ℝ) ≤ Λc + 1 := by
      rw [hd₁]; have := Nat.ceil_lt_add_one hΛc; linarith
    exact h1.trans (le_mul_of_one_le_right (by linarith) hX)
  have e2 : (d₂ : ℝ) ≤ |Λ₀| + 1 := by
    rw [hd₂]; have := Nat.ceil_lt_add_one (abs_nonneg Λ₀); linarith
  have e3 : (d₃ : ℝ) ≤ (6 * Λ₁ * logScale N ^ 2 + 1) * X := by
    have h1 : (d₃ : ℝ) ≤ T3 + 1 := by
      rw [hd₃]; have := Nat.ceil_lt_add_one hT3nn; linarith
    have h2 : (6 * Λ₁ * logScale N ^ 2 + 1) * X = T3 + X := by rw [hT3]; ring
    linarith
  refine ⟨4 * (2 * d₁ + d₃ + d₂ * d₃), ?_, ?_⟩
  · have key : sts_KD Λc Λ₁ Λ₀ (logScale N) * X =
        4 * (2 * ((Λc + 1) * X) + (6 * Λ₁ * logScale N ^ 2 + 1) * X + (|Λ₀| + 1) * ((6 * Λ₁ * logScale N ^ 2 + 1) * X)) := by
      unfold sts_KD; ring
    rw [← hXdef, key]
    have f3 : (d₂ : ℝ) * d₃ ≤ (|Λ₀| + 1) * ((6 * Λ₁ * logScale N ^ 2 + 1) * X) :=
      mul_le_mul e2 e3 (Nat.cast_nonneg _) (by positivity)
    push_cast
    linarith
  · intro τ hτ
    exact sts_family_block F L back Z Xpos κ z' Y S S₀ B kk ll d₁ d₂ d₃ hB hadj hd1 hd2 hd3 τ hτ

end ChaosF.Proofs
