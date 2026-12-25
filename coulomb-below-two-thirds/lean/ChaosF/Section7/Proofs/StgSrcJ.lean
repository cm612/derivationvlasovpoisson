module

public import ChaosF.Section7.Proofs.StgSrcI

/-! # Source clause, part J: the blocking number of one class (prefix `sts_`)

`sts_family_block` (V3): the quadruples `![i, j, kk, ll]` of a set `B` of fine pairs, with witnesses `kk, ll`
in `S₀`, have conflict degree at most `4 (2 d₁ + d₃ + d₂ d₃)`, where
* `d₁` bounds the coarse neighbourhoods `ccomp` (pairs containing `m` are adjacent to `m`),
* `d₂` bounds the number of `i` with `Ne i m` (Prices degree),
* `d₃` bounds the pairs of `B` whose first label visits `m` within `Y` (tube count, `sts_tube_count`).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical Finset

/-- **V3, blocking of one class** (`sts_family_block`). -/
theorem sts_family_block {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ z' Y : ℝ) (S S₀ : Finset (Fin N)) (B : Finset (Fin N × Fin N))
    (kk ll : Fin N × Fin N → Fin N) (d₁ d₂ d₃ : ℕ)
    (hB : ∀ p ∈ B, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ Fine F L back Z y κ z' (Icc L.I.b L.T') p.1 p.2 ∧
      Ne F L back Z S₀ (kk p) (ll p) ∧ kk p ≠ p.1 ∧ kk p ≠ p.2 ∧ ll p ≠ p.1 ∧ ll p ≠ p.2 ∧ kk p ≠ ll p ∧
      ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z p.1 (kk p) t).1‖ ≤ Y)
    (hadj : ∀ p ∈ B, p.2 ∈ F.ccomp (L.I.from' back) Z 20 p.1 ∧ p.1 ∈ F.ccomp (L.I.from' back) Z 20 p.2)
    (hd₁ : ∀ x ∈ S, (F.ccomp (L.I.from' back) Z 20 x).card ≤ d₁)
    (hd₂ : ∀ x ∈ S₀, (S₀.filter fun i => Ne F L back Z S₀ i x).card ≤ d₂)
    (hd₃ : ∀ m ∈ S₀, (B.filter fun p => ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z p.1 m t).1‖ ≤ Y).card ≤ d₃) :
    ∀ τ ∈ B.image (fun e : Fin N × Fin N => ![e.1, e.2, kk e, ll e]),
      ((B.image fun e : Fin N × Fin N => ![e.1, e.2, kk e, ll e]).filter fun σ => ∃ a b, σ a = τ b).card ≤
        4 * (2 * d₁ + d₃ + d₂ * d₃) := by
  intro τ hτ
  have hV : ∀ e ∈ B, (fun (i m : Fin N) => m ∈ S₀ ∧ ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i m t).1‖ ≤ Y)
      e.1 (kk e) := by
    intro e he
    obtain ⟨-, -, -, -, hn, -, -, -, -, -, hv⟩ := hB e he
    exact ⟨hn.1, hv⟩
  have hNb : ∀ e ∈ B, (fun (k l : Fin N) => Ne F L back Z S₀ k l) (kk e) (ll e) := by
    intro e he
    obtain ⟨-, -, -, -, hn, -⟩ := hB e he
    exact hn
  have h1 : ∀ m, (B.filter fun e => e.1 = m ∨ e.2 = m).card ≤ 2 * d₁ := by
    intro m
    by_cases hm : m ∈ S
    · have hc1 : (B.filter fun e => e.1 = m).card ≤ d₁ := by
        refine (Finset.card_le_card_of_injOn (fun e : Fin N × Fin N => e.2) ?_ ?_).trans (hd₁ m hm)
        · intro e he
          rw [coe_filter] at he
          have h := (hadj e he.1).1
          rw [he.2] at h
          exact h
        · intro e he e' he' h
          rw [coe_filter] at he he'
          exact Prod.ext (he.2.trans he'.2.symm) h
      have hc2 : (B.filter fun e => e.2 = m).card ≤ d₁ := by
        refine (Finset.card_le_card_of_injOn (fun e : Fin N × Fin N => e.1) ?_ ?_).trans (hd₁ m hm)
        · intro e he
          rw [coe_filter] at he
          have h := (hadj e he.1).2
          rw [he.2] at h
          exact h
        · intro e he e' he' h
          rw [coe_filter] at he he'
          exact Prod.ext h (he.2.trans he'.2.symm)
      rw [filter_or]
      exact (Finset.card_union_le _ _).trans (by omega)
    · have hempty : B.filter (fun e => e.1 = m ∨ e.2 = m) = ∅ := by
        refine filter_eq_empty_iff.2 fun e he h => ?_
        rcases h with h | h
        · exact hm (h ▸ (hB e he).1)
        · exact hm (h ▸ (hB e he).2.1)
      rw [hempty]
      simp
  have h2 : ∀ m, (univ.filter fun k => Ne F L back Z S₀ k m).card ≤ d₂ := by
    intro m
    by_cases hm : m ∈ S₀
    · have hset : univ.filter (fun k => Ne F L back Z S₀ k m) = S₀.filter (fun i => Ne F L back Z S₀ i m) := by
        ext k
        rw [mem_filter, mem_filter]
        exact ⟨fun h => ⟨h.2.1, h.2⟩, fun h => ⟨Finset.mem_univ _, h.2⟩⟩
      rw [hset]
      exact hd₂ m hm
    · have hempty : univ.filter (fun k => Ne F L back Z S₀ k m) = ∅ :=
        filter_eq_empty_iff.2 fun k _ h => hm h.2.1
      rw [hempty]
      simp
  have h3 : ∀ m, (B.filter fun e => (fun (i m : Fin N) => m ∈ S₀ ∧
      ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i m t).1‖ ≤ Y) e.1 m).card ≤ d₃ := by
    intro m
    by_cases hm : m ∈ S₀
    · have hset : B.filter (fun e => (fun (i m : Fin N) => m ∈ S₀ ∧
          ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i m t).1‖ ≤ Y) e.1 m) =
          B.filter (fun p => ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z p.1 m t).1‖ ≤ Y) :=
        filter_congr fun e _ => ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩
      rw [hset]
      exact hd₃ m hm
    · have hempty : B.filter (fun e => (fun (i m : Fin N) => m ∈ S₀ ∧
          ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i m t).1‖ ≤ Y) e.1 m) = ∅ :=
        filter_eq_empty_iff.2 fun e _ h => hm h.1
      rw [hempty]
      simp
  exact sts_block B kk ll (fun (i m : Fin N) => m ∈ S₀ ∧
      ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i m t).1‖ ≤ Y) (fun k l => Ne F L back Z S₀ k l)
    (2 * d₁) d₂ d₃ hV hNb h1 h2 (fun m => by
      refine le_trans (le_of_eq ?_) (h3 m)
      congr 1
      ext x
      simp only [Finset.mem_filter]) τ hτ

end ChaosF.Proofs
