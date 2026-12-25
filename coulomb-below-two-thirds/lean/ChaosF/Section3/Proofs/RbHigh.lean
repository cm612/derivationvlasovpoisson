module

public import ChaosF.Section3.Proofs.RbTri
public import ChaosF.Section3.Proofs.RbFaster

/-! # Part F, Section 3: the primary labels of `reach_bound` at the high levels (prefix `rch_`)

`rch_high`: for a level `g ≥ c`, the primary labels with `D_g ≤ 𝒜_j(t)` are at most `C L^{m'} k D_g^{-1}`-free:
their groups are either in the bad set `Bd` of `rch_tri` (counted by `m₀` labels each), or in one of the
slow classes `rch_slower` (indexed by `l`) or the fast classes `rch_faster` (indexed by `(l₁, l)`).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

/-- The slow class of `rch_slower` at the level `g` and the index `l` (with its dyadic bound). -/
def rch_PS (D : Block N) (H : Entries N) (t g C₁ : ℝ) (l : ℕ) (S : Finset (Fin N)) : Prop :=
  (2 : ℝ) ^ l * (Uc N false g / 2) ≤ (N : ℝ) ^ 5 ∧ ∃ j, S = D.grp j ∧ D.kind j = .primary ∧
    sc (eD g) N ≤ H.Amax D t j ∧
    (∃ j₂ ∈ S, ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t ∧ t₂ ≤ H.entry D j₂ ∧
      sc (eD g) N / (C₁ * logScale N) ≤ H.shellImpulse D ((2 : ℝ) ^ l * (Uc N false g / 2)) t₁ t₂ j₂) ∧
    ∃ j₁ ∈ S, ∃ u ∈ Ico 0 t, u ≤ H.entry D j₁ ∧
      ∃ i ∈ H.cur D u, ‖(D.γ u i).2 - (D.bar u j₁).2‖ ≤ Uc N true g

/-- The fast class of `rch_faster` at the level `g` and the indices `(l₁, l)`. -/
def rch_PF (D : Block N) (H : Entries N) (t g C₁ : ℝ) (l₁ l : ℕ) (S : Finset (Fin N)) : Prop :=
  ((2 : ℝ) ^ l₁ * (Uc N true g / 2) ≤ (N : ℝ) ^ 5 ∧ (2 : ℝ) ^ l * (Uc N false g / 2) ≤ (N : ℝ) ^ 5) ∧
  ∃ j, S = D.grp j ∧ D.kind j = .primary ∧ sc (eD g) N ≤ H.Amax D t j ∧
    rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - g) * eP) N ≤ rch_cr D H t (sc (eD g) N) j ∧
    rch_cr D H t (sc (eD g) N) j ≤ t ∧
    (∃ j₁ ∈ S, rch_cr D H t (sc (eD cStar) N) j ≤ H.entry D j₁ ∧
      sc (eD cStar) N / (C₁ * logScale N) ≤
        H.shellImpulse D ((2 : ℝ) ^ l₁ * (Uc N true g / 2)) 0 (rch_cr D H t (sc (eD cStar) N) j) j₁) ∧
    ∃ j₂ ∈ S, rch_cr D H t (sc (eD g) N) j ≤ H.entry D j₂ ∧
      sc (eD g) N / (C₁ * logScale N) ≤
        H.shellImpulse D ((2 : ℝ) ^ l * (Uc N false g / 2))
          (rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - g) * eP) N)
          (rch_cr D H t (sc (eD g) N) j) j₂

lemma rch_logScale_one_le (N : ℕ) (hN : 2 ≤ N) : 1 ≤ logScale N := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hh
    linarith
  unfold logScale RepulsiveChaos.logScale
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn]

lemma rch_one_le_sc (N : ℕ) (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ sc x N := by
  unfold sc
  exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) hx

/-- The first crossing time is at most the entry time, and at most `t`, once the level is reached. -/
lemma rch_cr_le {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (t x : ℝ) (ht : 0 ≤ t) (j : Fin N)
    (hx : x ≤ H.Amax D t j) : rch_cr D H t x j ≤ min t (H.entry D j) := by
  have hgrp : H.Amax D t j = H.Amax D (min t (H.entry D j)) j := by
    unfold Entries.Amax
    congr 1
    refine Set.image_congr fun i hi => ?_
    have he := (rh_grp D hD H (Finset.mem_coe.1 hi)).2.2.2
    show H.A D t i = H.A D (min t (H.entry D j)) i
    rw [← he]
    exact (rch_A_min D H t i).symm
  have hv0 : min t (H.entry D j) ∈ Icc 0 t :=
    ⟨le_min ht (entry_nonneg D hD.range.1 H hrange j), min_le_left _ _⟩
  have hx' : x ≤ H.Amax D (min t (H.entry D j)) j := by
    rw [← hgrp]
    exact hx
  unfold rch_cr
  split_ifs with h
  · exact csInf_le ⟨0, fun v hv => hv.1.1⟩ ⟨hv0, hx'⟩
  · exact absurd ⟨_, hv0, hx'⟩ h

/-- A group in reach at a positive level avoids the omitted set. -/
lemma rch_grp_avoid (D : Block N) (H : Entries N) (t g : ℝ) (ht : 0 ≤ t) (j : Fin N)
    (hpos : 0 < sc (eD g) N) (hx : sc (eD g) N ≤ H.Amax D t j) : ∃ k ∈ D.grp j, k ∉ D.O := by
  by_contra h
  push Not at h
  have hle : H.Amax D t j ≤ 0 := by
    unfold Entries.Amax
    apply csSup_le
    · exact ⟨H.A D t j, j, Finset.mem_coe.2 (grp_self D j), rfl⟩
    · rintro _ ⟨i, hi, rfl⟩
      show H.A D t i ≤ 0
      rw [rg_A_omit D H ht (h i (Finset.mem_coe.1 hi))]
  linarith

set_option maxHeartbeats 790000 in
/-- **The primary labels at the high levels** (`rch_high`). -/
theorem rch_high (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (hV : rch_VelStmt ζ hζ T pad Cf cf m₀ m₁)
    (hW : rch_WeightedStmt ζ hζ T pad Cf cf m₀ m₁) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks Λ₀ : ℝ, 0 < Ks ∧ 0 < Λ₀ ∧
      ∀ Cs : ℝ, 0 < Cs → ∃ C : ℝ, 0 < C ∧ ∃ m' N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ForestOK₁ D.φ D.t₀ D.β D.k (D.γ 0) m m₀ Ks (Λ₀ * logScale N ^ m) Cs →
      ListOK D.φ D.t₀ (D.γ 0) D.O m m₀ Ks (1 / 10000) rch_delta Cs →
      ∀ g : ℝ, IsLevel N g → cStar ≤ g →
      ((Finset.univ.filter fun j => D.kind j = .primary ∧ sc (eD g) N ≤ H.Amax D t j).card : ℝ) ≤
        C * logScale N ^ m' * D.k * sc (max (2 * cStar - g) 0 * eP) N := by
  obtain ⟨m₂s, hm₂s, hS⟩ := rch_slower ζ hζ T pad Cf cf m₀ m₁ hpadpos hV hW
  obtain ⟨m₂f, hm₂f, hF⟩ := rch_faster ζ hζ T pad Cf cf m₀ m₁ hW
  refine ⟨max m₂s m₂f, fun K CR hK hCR => ?_⟩
  obtain ⟨C₁, hC₁, Ct, hCt, mt, N₀t, hTri⟩ := rch_tri ζ hζ T pad Cf cf m₀ m₁ hpadpos hM K CR hK hCR
  obtain ⟨Ks₀, Λ₀, hKs₀, hΛ₀, hS'⟩ := hS K CR hK hCR C₁ hC₁
  obtain ⟨Ks₁, hKs₁, hF'⟩ := hF K CR hK hCR C₁ hC₁
  refine ⟨max Ks₀ Ks₁, Λ₀, lt_max_of_lt_left hKs₀, hΛ₀, fun Cs hCs => ?_⟩
  obtain ⟨N₀s, hN₀s⟩ := hS' (max m₂s m₂f) (le_max_left _ _) (max Ks₀ Ks₁) (le_max_left _ _) Cs
  obtain ⟨N₀f, hN₀f⟩ := hF' (max m₂s m₂f) (le_max_right _ _) (max Ks₀ Ks₁) (le_max_right _ _) Cs
  have hA : 0 < Ct + (C₁ + 1) * Cs + (C₁ + 1) ^ 2 * Cs := by
    have h1 : 0 ≤ (C₁ + 1) * Cs := mul_nonneg (by linarith) hCs.le
    have h2 : 0 ≤ (C₁ + 1) ^ 2 * Cs := mul_nonneg (by positivity) hCs.le
    linarith
  refine ⟨((m₀ : ℝ) + 1) * (Ct + (C₁ + 1) * Cs + (C₁ + 1) ^ 2 * Cs), mul_pos (by positivity) hA,
    max mt 2, max N₀t (max N₀s N₀f), fun f N hN hN2 D hζD hR H hH n t hP hFo hLo g hg hgc => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNt : N₀t ≤ N := le_trans (le_max_left _ _) hN
  have hNs : N₀s ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNf : N₀f ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hD := hR.physical
  have hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf := hH.range
  have ht : 0 ≤ t := hP.1.2.1
  have hk0 : 0 ≤ D.k := by
    have : 0 < likelihoodScale N := by
      unfold likelihoodScale
      exact Real.rpow_pos_of_pos (by linarith) _
    linarith [hR.k_low]
  have hL : 1 ≤ logScale N := rch_logScale_one_le N hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have heP : 0 ≤ eP := by unfold eP eta; norm_num
  have hC₁L : 0 ≤ C₁ * logScale N := mul_nonneg (by linarith) hL0
  have hgl : IsLevel N cStar := ⟨⟨by unfold cStar; norm_num, by unfold cStar EStar; norm_num⟩, Or.inl (by simp)⟩
  -- the bad groups of `rch_tri`
  obtain ⟨Bd, hBd, hBdP⟩ := hTri f N hNt hN2 D hζD hR H hH n t hP g hg hgc
  set S₀ := sc (max (2 * cStar - g) 0 * eP) N with hS₀
  set L := logScale N with hLdef
  set k := D.k with hkdef
  set M : ℕ := ⌊C₁ * L⌋₊ + 1 with hMdef
  have hS₀1 : 1 ≤ S₀ := rch_one_le_sc N hN2 (mul_nonneg (le_max_right _ _) heP)
  have hS₀0 : 0 ≤ S₀ := by linarith
  have hkls : likelihoodScale N ≤ k := hR.k_low
  have hBd' : (Bd.card : ℝ) ≤ Ct * L ^ mt * k * S₀ := by
    have hp := rch_sc_pos N hN2 (eD g)
    have hsplit : sc (ed0 + 2 * cStar * eP) N = sc (eD g) N * sc ((2 * cStar - g) * eP) N := by
      rw [rch_sc_mul N hN2]; congr 1; unfold eD; ring
    rw [hsplit] at hBd
    have e : Ct * L ^ mt * k * (sc (eD g) N * sc ((2 * cStar - g) * eP) N)
        = (Ct * L ^ mt * k * sc ((2 * cStar - g) * eP) N) * sc (eD g) N := by ring
    rw [e] at hBd
    have hBd2 := le_of_mul_le_mul_right hBd hp
    have hS0' : sc ((2 * cStar - g) * eP) N ≤ S₀ :=
      rch_sc_mono N hN1 (mul_le_mul_of_nonneg_right (le_max_left _ _) heP)
    exact hBd2.trans (mul_le_mul_of_nonneg_left hS0' (mul_nonneg (mul_nonneg hCt.le (pow_nonneg hL0 _)) hk0))
  -- the groups of the primary labels in reach, and the three classes
  set P := (Finset.univ.filter fun j => D.kind j = .primary ∧ sc (eD g) N ≤ H.Amax D t j) with hPdef
  set G := P.image D.grp with hGdef
  set IS := (Finset.range M).filter (fun l : ℕ => (2 : ℝ) ^ l * (Uc N false g / 2) ≤ (N : ℝ) ^ 5) with hISdef
  set IF := (Finset.range M ×ˢ Finset.range M).filter (fun p : ℕ × ℕ =>
    (2 : ℝ) ^ p.1 * (Uc N true g / 2) ≤ (N : ℝ) ^ 5 ∧ (2 : ℝ) ^ p.2 * (Uc N false g / 2) ≤ (N : ℝ) ^ 5)
    with hIFdef
  have hMr : (M : ℝ) ≤ (C₁ + 1) * L := by
    have h1 : ((⌊C₁ * L⌋₊ : ℕ) : ℝ) ≤ C₁ * L := Nat.floor_le hC₁L
    rw [hMdef]
    push_cast
    linarith
  have hmemM : ∀ l : ℕ, (l : ℝ) ≤ C₁ * L → l ∈ Finset.range M := fun l hl => by
    rw [Finset.mem_range]
    have := Nat.le_floor hl
    omega
  have hIScard : (IS.card : ℝ) ≤ M := by
    have : IS.card ≤ M := by
      calc IS.card ≤ (Finset.range M).card := Finset.card_filter_le _ _
        _ = M := Finset.card_range M
    exact_mod_cast this
  have hIFcard : (IF.card : ℝ) ≤ (M : ℝ) * M := by
    have : IF.card ≤ M * M := by
      calc IF.card ≤ (Finset.range M ×ˢ Finset.range M).card := Finset.card_filter_le _ _
        _ = M * M := by rw [Finset.card_product, Finset.card_range]
    exact_mod_cast this
  -- every group in reach is bad, slow, or fast
  have hcov : G ⊆ (Bd ∪ IS.biUnion (fun l => G.filter (rch_PS D H t g C₁ l))) ∪
      IF.biUnion (fun p => G.filter (rch_PF D H t g C₁ p.1 p.2)) := by
    intro S hS
    obtain ⟨j, hjP, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨hkind, hamax⟩ := (Finset.mem_filter.1 hjP).2
    by_cases hBdj : D.grp j ∈ Bd
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hBdj)
    obtain ⟨hA, hBC⟩ := hBdP j hkind hamax hBdj
    obtain ⟨j₂, hj₂, hc1, hc2, hc3, l, hl, hlb, hsh⟩ := hA
    have hlM : l ∈ Finset.range M := hmemM l hl
    have hcg : sc (eD cStar) N ≤ sc (eD g) N :=
      rch_sc_mono N hN1 (by unfold eD; linarith [mul_le_mul_of_nonneg_right hgc heP])
    have hcrt : rch_cr D H t (sc (eD cStar) N) j ≤ min t (H.entry D j) :=
      rch_cr_le D hD H hrange t _ ht j (hcg.trans hamax)
    have hcrc0 : 0 ≤ rch_cr D H t (sc (eD cStar) N) j := rch_cr_nonneg D H t _ ht j
    have hcrt' : rch_cr D H t (sc (eD cStar) N) j ≤ t := hcrt.trans (min_le_left _ _)
    have hD' : 0 < sc (eH + (cStar - g) * eP) N := rch_sc_pos N hN2 _
    have hmemG : D.grp j ∈ G := Finset.mem_image.2 ⟨j, hjP, rfl⟩
    rcases hBC with ⟨j₁, hj₁, l₁, hl₁, hl₁b, hshB⟩ | ⟨j₁, hj₁, u, hu, hu1, i, hi, hiV⟩
    · have hmemF : rch_PF D H t g C₁ l₁ l (D.grp j) := by
        refine ⟨⟨hl₁b, hlb⟩, j, rfl, hkind, hamax, hc1, hc2, ⟨j₁, hj₁, ?_, hshB⟩, ⟨j₂, hj₂, hc3, hsh⟩⟩
        rw [(rh_grp D hD H hj₁).2.2.2]
        exact hcrt.trans (min_le_right _ _)
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(l₁, l), ?_, ?_⟩)
      · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hmemM l₁ hl₁, hlM⟩, ⟨hl₁b, hlb⟩⟩
      · exact Finset.mem_filter.2 ⟨hmemG, hmemF⟩
    · have hmemS : rch_PS D H t g C₁ l (D.grp j) :=
        ⟨hlb, j, rfl, hkind, hamax, ⟨j₂, hj₂, _, _, add_nonneg hcrc0 hD'.le, hc1, hc2, hc3, hsh⟩,
          ⟨j₁, hj₁, u, ⟨hu.1, lt_of_lt_of_le hu.2 hcrt'⟩, hu1, i, hi, hiV⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_filter.2 ⟨hlM, hlb⟩, Finset.mem_filter.2 ⟨hmemG, hmemS⟩⟩))
  have hGcard : (G.card : ℝ) ≤ Bd.card + (∑ l ∈ IS, ((G.filter (rch_PS D H t g C₁ l)).card : ℝ))
      + ∑ p ∈ IF, ((G.filter (rch_PF D H t g C₁ p.1 p.2)).card : ℝ) := by
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le (Bd ∪ IS.biUnion (fun l => G.filter (rch_PS D H t g C₁ l)))
      (IF.biUnion (fun p => G.filter (rch_PF D H t g C₁ p.1 p.2)))
    have h3 := Finset.card_union_le Bd (IS.biUnion (fun l => G.filter (rch_PS D H t g C₁ l)))
    have h4 := Finset.card_biUnion_le (s := IS) (t := fun l => G.filter (rch_PS D H t g C₁ l))
    have h5 := Finset.card_biUnion_le (s := IF) (t := fun p => G.filter (rch_PF D H t g C₁ p.1 p.2))
    have : G.card ≤ Bd.card + (∑ l ∈ IS, (G.filter (rch_PS D H t g C₁ l)).card)
        + ∑ p ∈ IF, (G.filter (rch_PF D H t g C₁ p.1 p.2)).card := by omega
    exact_mod_cast this
  -- the class bounds, from `rch_slower` and `rch_faster` at the constants of the sample
  have hslow : ∀ l ∈ IS, ((G.filter (rch_PS D H t g C₁ l)).card : ℝ) ≤ Cs * k * S₀ := by
    intro l hl
    have hlb := (Finset.mem_filter.1 hl).2
    exact hN₀s f N hNs hN2 D hζD hR H hH n t hP hFo g hg hgc l hlb (G.filter (rch_PS D H t g C₁ l))
      (fun S hS => ((Finset.mem_filter.1 hS).2).2)
  have hfast : ∀ p ∈ IF, ((G.filter (rch_PF D H t g C₁ p.1 p.2)).card : ℝ) ≤ Cs * k := by
    rintro ⟨l₁, l⟩ hp
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.1 hp).2
    have hfb := hN₀f f N hNf hN2 D hζD hR H hH n t hP hLo g hg hgc l₁ l hb1 hb2
      (G.filter (rch_PF D H t g C₁ l₁ l)) (fun S hS => ((Finset.mem_filter.1 hS).2).2)
    have hs1 : sc (-(1 / 10000) * eP) N ≤ 1 := by
      unfold sc
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
    have hls0 : 0 ≤ likelihoodScale N := by
      unfold likelihoodScale
      exact Real.rpow_nonneg (by linarith) _
    calc _ ≤ Cs * likelihoodScale N * sc (-(1 / 10000) * eP) N := hfb
      _ ≤ Cs * likelihoodScale N := mul_le_of_le_one_right (mul_nonneg hCs.le hls0) hs1
      _ ≤ Cs * k := mul_le_mul_of_nonneg_left hkls hCs.le
  have hslowsum : (∑ l ∈ IS, ((G.filter (rch_PS D H t g C₁ l)).card : ℝ)) ≤ M * (Cs * k * S₀) := by
    calc _ ≤ ∑ l ∈ IS, Cs * k * S₀ := Finset.sum_le_sum hslow
      _ = IS.card * (Cs * k * S₀) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M * (Cs * k * S₀) := mul_le_mul_of_nonneg_right hIScard
          (mul_nonneg (mul_nonneg hCs.le hk0) hS₀0)
  have hfastsum : (∑ p ∈ IF, ((G.filter (rch_PF D H t g C₁ p.1 p.2)).card : ℝ)) ≤ M * M * (Cs * k) := by
    calc _ ≤ ∑ p ∈ IF, Cs * k := Finset.sum_le_sum hfast
      _ = IF.card * (Cs * k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * M * (Cs * k) := mul_le_mul_of_nonneg_right hIFcard (mul_nonneg hCs.le hk0)
  -- labels to groups: each group in reach has at most `m₀` labels
  have hPG : (P.card : ℝ) ≤ m₀ * G.card := by
    have : P.card ≤ m₀ * G.card := by
      apply Finset.card_le_mul_card_image P m₀
      intro S hS
      obtain ⟨a, haP, rfl⟩ := Finset.mem_image.1 hS
      have hamax := (Finset.mem_filter.1 haP).2
      obtain ⟨k', hk', hk'O⟩ := rch_grp_avoid D H t g ht a (rch_sc_pos N hN2 _) hamax.2
      have hc : (D.grp k').card ≤ m₀ := hR.ref.size k' hk'O
      rw [rh_grp_eq D hk'] at hc
      refine (Finset.card_le_card ?_).trans hc
      intro x hx
      have hx' := Finset.mem_filter.1 hx
      have hself := grp_self D x
      rw [hx'.2] at hself
      exact hself
    exact_mod_cast this
  -- the final estimate
  set Q := L ^ (max mt 2) with hQdef
  have hQ1 : L ^ mt ≤ Q := pow_le_pow_right₀ hL (le_max_left _ _)
  have hQL : L ≤ Q := by
    have := pow_le_pow_right₀ hL (show 1 ≤ max mt 2 by omega)
    rwa [pow_one] at this
  have hQ2 : L ^ 2 ≤ Q := pow_le_pow_right₀ hL (le_max_right _ _)
  have hQ0 : 0 ≤ Q := by linarith
  have hMQ : (M : ℝ) ≤ (C₁ + 1) * Q := by
    nlinarith [mul_le_mul_of_nonneg_left hQL (show (0 : ℝ) ≤ C₁ + 1 by linarith)]
  have hM2 : (M : ℝ) * M ≤ (C₁ + 1) ^ 2 * Q := by
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have h2 : (C₁ + 1) ^ 2 * L ^ 2 ≤ (C₁ + 1) ^ 2 * Q := mul_le_mul_of_nonneg_left hQ2 (by positivity)
    have h3 : (M : ℝ) * M ≤ ((C₁ + 1) * L) * ((C₁ + 1) * L) :=
      mul_le_mul hMr hMr hM0 (mul_nonneg (by linarith) hL0)
    nlinarith [h2, h3]
  have hBdQ : (Bd.card : ℝ) ≤ Ct * Q * k * S₀ := by
    nlinarith [mul_le_mul_of_nonneg_right hQ1 (mul_nonneg (mul_nonneg hCt.le hk0) hS₀0), hBd']
  have hGb : (G.card : ℝ) ≤ Q * k * S₀ * (Ct + (C₁ + 1) * Cs + (C₁ + 1) ^ 2 * Cs) := by
    have e2 : (M : ℝ) * (Cs * k * S₀) ≤ (C₁ + 1) * Q * (Cs * k * S₀) :=
      mul_le_mul_of_nonneg_right hMQ (mul_nonneg (mul_nonneg hCs.le hk0) hS₀0)
    have e3 : (M : ℝ) * M * (Cs * k) ≤ (C₁ + 1) ^ 2 * Q * (Cs * k) :=
      mul_le_mul_of_nonneg_right hM2 (mul_nonneg hCs.le hk0)
    have e4 : (C₁ + 1) ^ 2 * Q * (Cs * k) ≤ (C₁ + 1) ^ 2 * Q * (Cs * k) * S₀ :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by positivity) hQ0) (mul_nonneg hCs.le hk0)) hS₀1
    nlinarith [hGcard, hBdQ, hslowsum, hfastsum, e2, e3, e4]
  calc (P.card : ℝ) ≤ m₀ * G.card := hPG
    _ ≤ m₀ * (Q * k * S₀ * (Ct + (C₁ + 1) * Cs + (C₁ + 1) ^ 2 * Cs)) :=
        mul_le_mul_of_nonneg_left hGb (Nat.cast_nonneg _)
    _ ≤ ((m₀ : ℝ) + 1) * (Q * k * S₀ * (Ct + (C₁ + 1) * Cs + (C₁ + 1) ^ 2 * Cs)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg (mul_nonneg hQ0 hk0) hS₀0) hA.le)
    _ = ((m₀ : ℝ) + 1) * (Ct + (C₁ + 1) * Cs + (C₁ + 1) ^ 2 * Cs) * Q * k * S₀ := by ring

end ChaosF.Proofs
