module

public import ChaosF.Section3.Proofs.PeCount
public import ChaosF.Section3.Proofs.RbFaster
public import ChaosF.Section3.Proofs.RegBasic

/-! # Part F, Section 3: the fast primary groups of `push_entries` (prefix `pe_`)

* `pe_union_card`: a finite family of groups, each indexed by a pair of list indices below `K₁`,
  is bounded by `K₁² B` when each subfamily of one pair is bounded by `B`.
* `pe_P`: the condition on a group `S` of `rch_faster` at the level `E_*`, in the form of the
  alternatives (A) and (B) of `rch_tri`; `pe_P_of` derives it from the separate alternatives,
  using that all members of a primary group share the entry time (`rg_entry_eq_of_mem`).
* `pe_fast`: the groups satisfying `pe_P` for some indices are at most
  `(C₁ L + 1)² · Cs · likelihoodScale N · N^{-P/10000}` (from `rch_faster`).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

/-- A family of sets indexed by pairs below `K₁`, each subfamily of bound `B`, has at most `K₁² B` members. -/
lemma pe_union_card {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (K₁ : ℕ)
    (P : ℕ → ℕ → Finset α → Prop) (B : ℝ)
    (hF : ∀ S ∈ F, ∃ a < K₁, ∃ b < K₁, P a b S)
    (hB : ∀ a < K₁, ∀ b < K₁, ∀ 𝒯 : Finset (Finset α), (∀ S ∈ 𝒯, P a b S) → (𝒯.card : ℝ) ≤ B) :
    (F.card : ℝ) ≤ (K₁ : ℝ) * K₁ * B := by
  classical
  have hsub : F ⊆ (Finset.range K₁ ×ˢ Finset.range K₁).biUnion
      (fun p => F.filter (fun S => P p.1 p.2 S)) := by
    intro S hS
    obtain ⟨a, ha, b, hb, hP⟩ := hF S hS
    rw [Finset.mem_biUnion]
    refine ⟨(a, b), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨ha, hb⟩
    · rw [Finset.mem_filter]
      exact ⟨hS, hP⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Finset.range K₁ ×ˢ Finset.range K₁)
    (t := fun p => F.filter (fun S => P p.1 p.2 S))
  have h3 : ∑ p ∈ Finset.range K₁ ×ˢ Finset.range K₁,
      (((F.filter (fun S => P p.1 p.2 S)).card : ℕ) : ℝ) ≤
        ∑ _p ∈ Finset.range K₁ ×ˢ Finset.range K₁, B := by
    apply Finset.sum_le_sum
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact hB p.1 hp.1 p.2 hp.2 _ (fun S hS => (Finset.mem_filter.1 hS).2)
  have h4 : (F.card : ℝ) ≤ ∑ p ∈ Finset.range K₁ ×ˢ Finset.range K₁,
      (((F.filter (fun S => P p.1 p.2 S)).card : ℕ) : ℝ) := by
    exact_mod_cast h1.trans h2
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul] at h3
  have h5 : ((K₁ * K₁ : ℕ) : ℝ) * B = (K₁ : ℝ) * K₁ * B := by push_cast; ring
  linarith

/-- The shell condition (A) of `rch_tri` at the level `E_*`, for the list index `a` and the group of `j`. -/
def pe_Acond (D : Block N) (H : Entries N) (t C₁ : ℝ) (j : Fin N) (a : ℕ) : Prop :=
  ∃ j₂ ∈ D.grp j, rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - EStar) * eP) N ≤
      rch_cr D H t (sc (eD EStar) N) j ∧
    rch_cr D H t (sc (eD EStar) N) j ≤ t ∧ rch_cr D H t (sc (eD EStar) N) j ≤ H.entry D j₂ ∧
    (a : ℝ) ≤ C₁ * logScale N ∧ (2 : ℝ) ^ a * (Uc N false EStar / 2) ≤ (N : ℝ) ^ 5 ∧
    sc (eD EStar) N / (C₁ * logScale N) ≤
      H.shellImpulse D ((2 : ℝ) ^ a * (Uc N false EStar / 2))
        (rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - EStar) * eP) N)
        (rch_cr D H t (sc (eD EStar) N) j) j₂

/-- The impulse condition (B) of `rch_tri` at the level `E_*`, for the list index `b` and the group of `j`. -/
def pe_Bcond (D : Block N) (H : Entries N) (t C₁ : ℝ) (j : Fin N) (b : ℕ) : Prop :=
  ∃ j₁ ∈ D.grp j, (b : ℝ) ≤ C₁ * logScale N ∧ (2 : ℝ) ^ b * (Uc N true EStar / 2) ≤ (N : ℝ) ^ 5 ∧
    sc (eD cStar) N / (C₁ * logScale N) ≤
      H.shellImpulse D ((2 : ℝ) ^ b * (Uc N true EStar / 2)) 0
        (rch_cr D H t (sc (eD cStar) N) j) j₁

/-- The per-group hypothesis of `rch_faster` at the level `E_*`, for the list indices `lb` (B) and `la` (A). -/
def pe_P (D : Block N) (H : Entries N) (t C₁ : ℝ) (lb la : ℕ) (S : Finset (Fin N)) : Prop :=
  ((2 : ℝ) ^ lb * (Uc N true EStar / 2) ≤ (N : ℝ) ^ 5 ∧
    (2 : ℝ) ^ la * (Uc N false EStar / 2) ≤ (N : ℝ) ^ 5) ∧
  ∃ j, S = D.grp j ∧ D.kind j = .primary ∧ sc (eD EStar) N ≤ H.Amax D t j ∧
    rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - EStar) * eP) N ≤ rch_cr D H t (sc (eD EStar) N) j ∧
    rch_cr D H t (sc (eD EStar) N) j ≤ t ∧
    (∃ j₁ ∈ S, rch_cr D H t (sc (eD cStar) N) j ≤ H.entry D j₁ ∧
      sc (eD cStar) N / (C₁ * logScale N) ≤
        H.shellImpulse D ((2 : ℝ) ^ lb * (Uc N true EStar / 2)) 0 (rch_cr D H t (sc (eD cStar) N) j) j₁) ∧
    ∃ j₂ ∈ S, rch_cr D H t (sc (eD EStar) N) j ≤ H.entry D j₂ ∧
      sc (eD EStar) N / (C₁ * logScale N) ≤
        H.shellImpulse D ((2 : ℝ) ^ la * (Uc N false EStar / 2))
          (rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - EStar) * eP) N)
          (rch_cr D H t (sc (eD EStar) N) j) j₂

/-- The conditions (A) and (B) of a primary group give `pe_P` for its group (the entry times of the
members of the group agree, `rg_entry_eq_of_mem`). -/
lemma pe_P_of (D : Block N) (H : Entries N) (t C₁ : ℝ) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O)
    (hN : 2 ≤ N) (j : Fin N) (hj : D.kind j = .primary) (hA : sc (eD EStar) N ≤ H.Amax D t j)
    (lb la : ℕ) (hAc : pe_Acond D H t C₁ j la) (hBc : pe_Bcond D H t C₁ j lb) :
    pe_P D H t C₁ lb la (D.grp j) := by
  obtain ⟨j₂, hj₂, h1, h2, h3, -, h5, h6⟩ := hAc
  obtain ⟨j₁, hj₁, -, hb2, himp⟩ := hBc
  have hent : ∀ k ∈ D.grp j, H.entry D k = H.entry D j := fun k hk => rg_entry_eq_of_mem D H hO hk
  have hcc : rch_cr D H t (sc (eD cStar) N) j ≤ H.entry D j := by
    have hpos := rch_sc_pos N hN (eH + (cStar - EStar) * eP)
    have hle : rch_cr D H t (sc (eD cStar) N) j ≤ rch_cr D H t (sc (eD EStar) N) j := by
      linarith
    rw [← hent j₂ hj₂]
    linarith
  refine ⟨⟨hb2, h5⟩, j, rfl, hj, hA, h1, h2, ⟨j₁, hj₁, ?_, himp⟩, j₂, hj₂, ?_, h6⟩
  · rw [hent j₁ hj₁]
    exact hcc
  · exact h3

lemma pe_isLevel_EStar (N : ℕ) : IsLevel N EStar :=
  ⟨⟨by unfold EStar; norm_num, le_rfl⟩, Or.inl (by simp)⟩

lemma pe_cStar_le_EStar : cStar ≤ EStar := by unfold cStar EStar; norm_num

/-- **The fast groups** (`pe_fast`): the groups of primary labels satisfying (A) and (B) at the level
`E_*` (with the list indices bounded by `C₁ L`) are at most `(C₁ L + 1)²·Cs·p·sc(−eP/10000)` in number,
for the list estimate `ListOK` of `rch_faster`. -/
theorem pe_fast (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ)
    (hW : rch_WeightedStmt ζ hζ T pad Cf cf m₀ m₁) :
    ∃ m₂ : ℕ, 5 ≤ m₂ ∧ ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∀ C₁ : ℝ, 1 ≤ C₁ →
      ∃ Ks₀ : ℝ, 0 < Ks₀ ∧ ∀ m : ℕ, m₂ ≤ m → ∀ Ks : ℝ, Ks₀ ≤ Ks → ∀ Cs : ℝ, 0 < Cs →
      ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ListOK D.φ D.t₀ (D.γ 0) D.O m m₀ Ks (1 / 10000) rch_delta Cs →
      ((Finset.univ.image fun j => D.grp j).filter fun S => ∃ lb la : ℕ,
          (lb : ℝ) ≤ C₁ * logScale N ∧ (la : ℝ) ≤ C₁ * logScale N ∧ pe_P D H t C₁ lb la S).card ≤
        ((C₁ * logScale N + 1) ^ 2) * (Cs * likelihoodScale N * sc (-(1 / 10000) * eP) N) := by
  classical
  obtain ⟨m₂, hm₂, hF⟩ := rch_faster ζ hζ T pad Cf cf m₀ m₁ hW
  refine ⟨m₂, hm₂, fun K CR hK hCR C₁ hC₁ => ?_⟩
  obtain ⟨Ks₀, hKs₀, hK'⟩ := hF K CR hK hCR C₁ hC₁
  refine ⟨Ks₀, hKs₀, fun m hm Ks hKs Cs hCs => ?_⟩
  obtain ⟨N₀, hN⟩ := hK' m hm Ks hKs Cs
  refine ⟨N₀, fun f N hN₀ hN2 D hζD hR H hH n t hP hL => ?_⟩
  have hI := hN f N hN₀ hN2 D hζD hR H hH n t hP hL EStar (pe_isLevel_EStar N) pe_cStar_le_EStar
  have hLpos : 1 ≤ logScale N := ro_logScale_ge hN2
  have hCL : 0 ≤ C₁ * logScale N := by nlinarith
  have hBpos : 0 ≤ Cs * likelihoodScale N * sc (-(1 / 10000) * eP) N := by
    have h1 : 0 < likelihoodScale N := by unfold likelihoodScale; positivity
    exact mul_nonneg (mul_nonneg hCs.le h1.le) (rch_sc_pos N hN2 _).le
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, K₁ = ⌊C₁ * logScale N⌋₊ + 1 := ⟨_, rfl⟩
  have hK1 : (K₁ : ℝ) ≤ C₁ * logScale N + 1 := by
    rw [hK₁]; push_cast; linarith [Nat.floor_le hCL]
  have hsq : ((C₁ * logScale N + 1) ^ 2) * (Cs * likelihoodScale N * sc (-(1 / 10000) * eP) N)
      = (C₁ * logScale N + 1) * (C₁ * logScale N + 1) *
        (Cs * likelihoodScale N * sc (-(1 / 10000) * eP) N) := by ring
  rw [hsq]
  refine le_trans (pe_union_card _ K₁ (pe_P D H t C₁)
    (Cs * likelihoodScale N * sc (-(1 / 10000) * eP) N) ?_ ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul hK1 hK1 (Nat.cast_nonneg _) (by linarith)) hBpos)
  · intro S hS
    obtain ⟨-, lb, la, hlb, hla, hP'⟩ := Finset.mem_filter.1 hS
    refine ⟨lb, ?_, la, ?_, hP'⟩
    · have := Nat.le_floor hlb
      rw [hK₁]; omega
    · have := Nat.le_floor hla
      rw [hK₁]; omega
  · intro a _ b _ 𝒯 h𝒯
    rcases 𝒯.eq_empty_or_nonempty with h | ⟨S, hS⟩
    · rw [h, Finset.card_empty, Nat.cast_zero]
      exact hBpos
    · exact hI a b (h𝒯 S hS).1.1 (h𝒯 S hS).1.2 𝒯 (fun S' hS' => (h𝒯 S' hS').2)

end ChaosF.Proofs
