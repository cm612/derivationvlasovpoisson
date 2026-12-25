module

public import ChaosF.Section3.Proofs.PeFinA
public import ChaosF.Section3.Proofs.PeSlow

/-! # Part F, Section 3: the primary groups of `push_entries` and two bookkeeping lemmas (prefix `pe_`), file B

* `pe_bd_sized`: `pe_bd` with the additional fact that the bad groups `Bd` have at most `m₀` labels each (filter
  of `Bd`; the groups of non-omitted labels have at most `m₀` labels by `RefTests.size`) (proved).
* `pe_entry_primary`: one entry `i` whose group contains a primary label `j` with `E_*`-maximum above `D_{E*}` and
  which is not bad (`pe_bdAlt`): the group is in the fast family `pe_famSet` (by `pe_P_of`), or it qualifies (proved).
* `pe_term_absorb`: a single term `A L^m N^{-δ}` is at most `N^{-δ/4}` for large `N` (proved).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

theorem pe_bd_sized (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∃ c : ℝ, 0 < c ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ∃ Bd : Finset (Finset (Fin N)), (Bd.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (∀ S ∈ Bd, S.card ≤ m₀) ∧
        ∀ j, D.kind j = .primary → j ∉ D.O → sc (eD EStar) N ≤ H.Amax D t j → D.grp j ∉ Bd →
          ((∃ j₂ ∈ D.grp j, rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - EStar) * eP) N ≤
                rch_cr D H t (sc (eD EStar) N) j ∧ rch_cr D H t (sc (eD EStar) N) j ≤ t ∧
              rch_cr D H t (sc (eD EStar) N) j ≤ H.entry D j₂ ∧
              ∃ l : ℕ, (l : ℝ) ≤ C₁ * logScale N ∧ (2 : ℝ) ^ l * (Uc N false EStar / 2) ≤ (N : ℝ) ^ 5 ∧
                sc (eD EStar) N / (C₁ * logScale N) ≤
                  H.shellImpulse D ((2 : ℝ) ^ l * (Uc N false EStar / 2))
                    (rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - EStar) * eP) N)
                    (rch_cr D H t (sc (eD EStar) N) j) j₂)) ∧
          ((∃ j₁ ∈ D.grp j, ∃ l : ℕ, (l : ℝ) ≤ C₁ * logScale N ∧
              (2 : ℝ) ^ l * (Uc N true EStar / 2) ≤ (N : ℝ) ^ 5 ∧
              sc (eD cStar) N / (C₁ * logScale N) ≤
                H.shellImpulse D ((2 : ℝ) ^ l * (Uc N true EStar / 2)) 0
                  (rch_cr D H t (sc (eD cStar) N) j) j₁) ∨
           (∃ j₁ ∈ D.grp j, ∃ u ∈ Ico 0 (rch_cr D H t (sc (eD cStar) N) j), u ≤ H.entry D j₁ ∧
              ∃ i ∈ H.cur D u, ‖(D.γ u i).2 - (D.bar u j₁).2‖ ≤ Uc N true EStar))
  := by
  obtain ⟨C₁, hC₁, c, hc, m, N₀, hbd⟩ := pe_bd ζ hζ T pad Cf cf m₀ m₁ hpadpos hM K CR hK hCR
  refine ⟨C₁, hC₁, c, hc, m, N₀, fun f N hN hN2 D hζD hR H hH n t hP => ?_⟩
  obtain ⟨Bd, hBc, hBj⟩ := hbd f N hN hN2 D hζD hR H hH n t hP
  refine ⟨Bd.filter (fun S => S.card ≤ m₀), ?_, fun S hS => (Finset.mem_filter.1 hS).2, ?_⟩
  · refine le_trans ?_ hBc
    exact_mod_cast Finset.card_filter_le _ _
  · intro j hpr hjO hA hBdG
    apply hBj j hpr hA
    intro hmem
    exact hBdG (Finset.mem_filter.2 ⟨hmem, hR.ref.size j hjO⟩)

/-- The primary alternative of the entry decomposition (`rch_tri` at `E_*`, `pe_fast`, `pe_slow_one`, `pe_lists`). -/
theorem pe_entry_primary {T pad Cf cf : ℝ} {m₀ m₁ : ℕ} {K CR : ℝ} {f : ℝ → Phase → ℝ} (D : Block N)
    (hR : D.Ready T pad Cf cf m₀ m₁ K CR f) (H : Entries N) (hH : H.IsHistory D)
    {n : ℕ} {t : ℝ} (hP : H.Prefix D n t) {i : ℕ} (hi : i < H.len) (hin : i ≤ n) (hτ : H.time i ≤ t)
    (hN2 : 2 ≤ N) (C₁ Ks Ks₁ : ℝ) (hKs : Ks₁ ≤ Ks) (lists : ℕ → Finset VisitTest) (Q : Finset Pos)
    (j : Fin N) (hj : j ∈ D.grp (H.rep i)) (hpr : D.kind j = .primary)
    (hA : sc (eD EStar) N ≤ H.Amax D t j) (hBd : pe_bdAlt D H t C₁ j)
    (hL : ∀ j' : Fin N, D.kind j' = .primary → ∀ a : ℕ, pe_Acond D H t C₁ j' a →
      ∃ j₂ ∈ D.grp j', ∃ τ ∈ lists a, ∃ u ∈ Icc (pl_t1 N D H t j') (pl_t2 N D H t j'),
        τ.Hit D.φ D.t₀ Ks u (D.γ 0 j₂))
    (hS : ∀ j' : Fin N, rch_cr D H t (sc (eD cStar) N) j' ≤ t → ∀ j₁ ∈ D.grp j',
      ∀ u ∈ Ico 0 (rch_cr D H t (sc (eD cStar) N) j'), u ≤ H.entry D j₁ →
      ∀ i' ∈ H.cur D u, ‖(D.γ u i').2 - (D.bar u j₁).2‖ ≤ Uc N true EStar →
      ∃ v : Pos, ‖(D.γ 0 j₁).2 - v‖ ≤ Ks₁ * sc (-(v1 EStar) * eP) N ∧
        (v ∈ Q ∨ ∃ l ∈ H.before D n, H.entry D l ≤ u ∧ v = (D.γ 0 l).2)) :
    D.grp j ∈ pe_famSet D H t C₁ ∨ ∃ a : ℕ, ∃ v : Pos,
      Qualifies D.φ D.t₀ (D.γ 0) EStar Ks (lists a) (D.grp j) v ∧
        (v ∈ Q ∨ ∃ l ∈ H.before D i, v = (D.γ 0 l).2) := by
  have hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O := hR.physical.omitted
  have hgrp : D.grp j = D.grp (H.rep i) := pe_grp_eq_of_mem D hj
  have hpos := rch_sc_pos N hN2 (eH + (cStar - EStar) * eP)
  obtain ⟨hA_alt, hB_alt⟩ := hBd
  -- the (A) alternative as `pe_Acond` for some index `a`
  obtain ⟨a, hAc⟩ : ∃ a : ℕ, pe_Acond D H t C₁ j a := by
    obtain ⟨j₂, hj₂, h1, h2, h3, l, p1, p2, p3⟩ := hA_alt
    exact ⟨l, by unfold pe_Acond; exact ⟨j₂, hj₂, h1, h2, h3, p1, p2, p3⟩⟩
  have hAc' := hAc
  unfold pe_Acond at hAc'
  obtain ⟨j₂, hj₂, h1, h2, h3, ha1, -, -⟩ := hAc'
  rcases hB_alt with ⟨j₁, hj₁, b, pb1, pb2, pb3⟩ | ⟨j₁, hj₁, u, hu, hue, i', hi', hnorm⟩
  · -- (A) and (B): the group is in the family `pe_famSet`
    left
    have hBc : pe_Bcond D H t C₁ j b := by unfold pe_Bcond; exact ⟨j₁, hj₁, pb1, pb2, pb3⟩
    have hP' := pe_P_of D H t C₁ hO hN2 j hpr hA b a hAc hBc
    unfold pe_famSet
    exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩, b, a, pb1, ha1, hP'⟩
  · -- (A) and (C): the group qualifies, with the velocity of `hS`
    right
    have hcr_t : rch_cr D H t (sc (eD cStar) N) j ≤ t := by linarith
    obtain ⟨v, hvn, hvQ⟩ := hS j hcr_t j₁ hj₁ u hu hue i' hi' hnorm
    have hsc_nn : 0 ≤ sc (-(v1 EStar) * eP) N := by unfold sc; positivity
    have hQual : Qualifies D.φ D.t₀ (D.γ 0) EStar Ks (lists a) (D.grp j) v := by
      unfold Qualifies
      refine ⟨⟨j₁, hj₁, le_trans hvn (mul_le_mul_of_nonneg_right hKs hsc_nn)⟩, ?_⟩
      obtain ⟨j₃, hj₃, τ, hτ', u', -, hH'⟩ := hL j hpr a hAc
      exact ⟨j₃, hj₃, τ, hτ', u', hH'⟩
    refine ⟨a, v, hQual, ?_⟩
    rcases hvQ with hvQ | ⟨l, hl, hle, hveq⟩
    · exact Or.inl hvQ
    · right
      have hj₂' : j₂ ∈ D.grp (H.rep i) := by rw [← hgrp]; exact hj₂
      have hent : H.entry D j₂ = H.time i := pe_entry_eq D hR.physical H hH hi hj₂'
      have hlt : H.entry D l < H.time i := by
        have hu' : u < rch_cr D H t (sc (eD cStar) N) j := (Set.mem_Ico.1 hu).2
        linarith
      exact ⟨l, pe_before D H hH i hi l hlt, hveq⟩

/-- A single term `A L^m N^{-δ}` is at most `N^{-δ/4}` for large `N`. -/
lemma pe_term_absorb (A : ℝ) (hA : 0 ≤ A) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
      A * logScale N ^ m * (N : ℝ) ^ (-δ) ≤ (N : ℝ) ^ (-(δ / 4)) := by
  obtain ⟨C, hC, hL⟩ := pe_logpow_le m hδ
  obtain ⟨N₁, hN₁⟩ := pe_absorb (A * C) (a := δ / 2) (b := δ / 4) (by linarith)
  refine ⟨N₁, fun N hN hN2 => ?_⟩
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have h1 : A * logScale N ^ m * (N : ℝ) ^ (-δ) ≤ A * (C * (N : ℝ) ^ (δ / 2)) * (N : ℝ) ^ (-δ) := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNpos.le _)
    exact mul_le_mul_of_nonneg_left (hL N hN2) hA
  have h2 : A * (C * (N : ℝ) ^ (δ / 2)) * (N : ℝ) ^ (-δ) = (A * C) * (N : ℝ) ^ (-(δ / 2)) := by
    have hm : (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (-δ) = (N : ℝ) ^ (-(δ / 2)) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    calc A * (C * (N : ℝ) ^ (δ / 2)) * (N : ℝ) ^ (-δ)
        = (A * C) * ((N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (-δ)) := by ring
      _ = (A * C) * (N : ℝ) ^ (-(δ / 2)) := by rw [hm]
  calc A * logScale N ^ m * (N : ℝ) ^ (-δ) ≤ A * (C * (N : ℝ) ^ (δ / 2)) * (N : ℝ) ^ (-δ) := h1
    _ = (A * C) * (N : ℝ) ^ (-(δ / 2)) := h2
    _ ≤ (N : ℝ) ^ (-(δ / 4)) := hN₁ N hN hN2

end ChaosF.Proofs
