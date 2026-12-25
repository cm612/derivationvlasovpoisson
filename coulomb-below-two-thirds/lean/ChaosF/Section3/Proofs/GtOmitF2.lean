module

public import ChaosF.Section3.Proofs.GtAllField
public import ChaosF.Section3.Proofs.GtEdgeCost

/-! # Deterministic counting for the omitted classes (`GtOmitF2`)

Given the conclusions of the four applications of `gg_omit_chain`, `gg_omit_pair` and `gg_omit_vel`
for one configuration `Z` and one omitted set `O'`, the counts of the secondary, direct medium and
additional medium labels are bounded. No probability and no exponent appears here. -/

@[expose] public section

open MeasureTheory Set Classical Finset
open scoped ENNReal NNReal

namespace ChaosF.Proofs

open ChaosF S3

variable {N : ℕ}

/-- The conclusion of `gg_omit_chain` for the relation `D`, at the set `O'`. -/
def gf_ChainH (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O' : Finset (Fin N)) (m₀ : ℕ)
    (D : Set (Phase × Phase)) (C₀ e : ℝ) (b : ℕ) : Prop :=
  ∀ g : GTest, GtBox N g → (N : ℝ) * gt_mq g ≤ C₀ * (N : ℝ) ^ e →
    (univ.filter fun i => i ∉ O' ∧ (group φ t₀ Z i).card ≤ m₀ ∧ Z i ∈ gS φ t₀ g 16 ∧
      ∃ j ∈ group φ t₀ Z i, ∃ k ∈ group φ t₀ Z i, j ≠ k ∧ (Z j, Z k) ∈ D).card ≤ b

/-- The conclusion of `gg_omit_pair` for the relations `Rc` and `D`, at the set `O'`. -/
def gf_PairH (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O' : Finset (Fin N)) (m₀ : ℕ)
    (Rc D : Set (Phase × Phase)) (C₀ e : ℝ) (b : ℕ) : Prop :=
  ∀ g : GTest, GtBox N g → (N : ℝ) * gt_mq g ≤ C₀ * (N : ℝ) ^ e →
    ∃ Ks : Finset (Fin N), Ks.card ≤ b ∧ ∀ i, i ∉ O' → (group φ t₀ Z i).card ≤ m₀ → Z i ∈ gS φ t₀ g 16 →
      (¬ ∃ j ∈ group φ t₀ Z i, ∃ k ∈ group φ t₀ Z i, j ≠ k ∧ (Z j, Z k) ∈ D) →
      (∃ j ∈ group φ t₀ Z i, ∃ k, k ∉ O' ∧ (group φ t₀ Z k).card ≤ m₀ ∧
        (∃ j' ∈ group φ t₀ Z k, ∃ k' ∈ group φ t₀ Z k, j' ≠ k' ∧ (Z j', Z k') ∈ D) ∧ (Z j, Z k) ∈ Rc) →
      ∃ j ∈ group φ t₀ Z i, ∃ k ∈ Ks, k ∉ O' ∧ (Z j, Z k) ∈ Rc

/-- The conclusion of `gg_omit_vel` at the set `O'`. -/
def gf_VelH (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O' : Finset (Fin N)) (C₀ e : ℝ) (b : ℕ) :
    Prop :=
  ∀ g : GTest, GtBox N g → ∀ v : Pos, ‖v‖ ≤ (N : ℝ) ^ 8 → ∀ R : ℝ, g.B ≤ R → R ≤ (N : ℝ) ^ 8 →
    (N : ℝ) * ((g.l * g.U / g.B + 1) * g.B ^ 3 * (min (min 1 g.U) R) ^ 3) ≤ C₀ * (N : ℝ) ^ e →
    (univ.filter fun i => i ∉ O' ∧ Z i ∈ gV φ t₀ g 16 v R).card ≤ b

/-- A secondary label has a pair of its group in `gt_RDs`. -/
lemma gf_sec_pair {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {Z : Config N} {i : Fin N}
    (h : Secondary φ t₀ Z i) :
    ∃ j ∈ group φ t₀ Z i, ∃ k ∈ group φ t₀ Z i, j ≠ k ∧ (Z j, Z k) ∈ gt_RDs φ N t₀ := by
  obtain ⟨g, hg, hl, ha, j, hj, k, hk, hjk, hm⟩ := h
  exact ⟨j, hj, k, hk, hjk, by exact ⟨g, hg, hl, ha, hm⟩⟩

/-- A pair of the group of `i` in `gt_RDs` makes `i` secondary. -/
lemma gf_pair_sec {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {Z : Config N} {i : Fin N}
    (h : ∃ j ∈ group φ t₀ Z i, ∃ k ∈ group φ t₀ Z i, j ≠ k ∧ (Z j, Z k) ∈ gt_RDs φ N t₀) :
    Secondary φ t₀ Z i := by
  obtain ⟨j, hj, k, hk, hjk, hm⟩ := h
  obtain ⟨g, hg, hl, ha, hm'⟩ := hm
  exact ⟨g, hg, hl, ha, j, hj, k, hk, hjk, hm'⟩

/-- A direct medium label has a pair of its group in `gt_RDm`. -/
lemma gf_dir_pair {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {Z : Config N} {i : Fin N}
    (h : DirectMedium φ t₀ Z i) :
    ∃ j ∈ group φ t₀ Z i, ∃ k ∈ group φ t₀ Z i, j ≠ k ∧ (Z j, Z k) ∈ gt_RDm φ N t₀ := by
  obtain ⟨_, g, hg, j, hj, k, hk, hjk, hm⟩ := h
  exact ⟨j, hj, k, hk, hjk, by exact ⟨g, hg, hm⟩⟩

/-- The secondary labels of a test: the chain count for `gt_RDs`. -/
lemma gf_count_sec (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O' : Finset (Fin N)) (m₀ : ℕ)
    (C₀ es : ℝ) (bs : ℕ) (h : gf_ChainH φ t₀ Z O' m₀ (gt_RDs φ N t₀) C₀ es bs) :
    ∀ g : GTest, GtBox N g → (N : ℝ) * gt_mq g ≤ C₀ * (N : ℝ) ^ es →
      (univ.filter fun i => i ∉ O' ∧ (group φ t₀ Z i).card ≤ m₀ ∧ Secondary φ t₀ Z i ∧
        Z i ∈ gS φ t₀ g 16).card ≤ bs := by
  intro g hg hmq
  refine le_trans (Finset.card_le_card ?_) (h g hg hmq)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1, hi.2.1, hi.2.2.2, gf_sec_pair hi.2.2.1⟩

/-- The direct medium labels of a test: the chain count for `gt_RDm`. -/
lemma gf_count_dir (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O' : Finset (Fin N)) (m₀ : ℕ)
    (C₀ em : ℝ) (bm : ℕ) (h : gf_ChainH φ t₀ Z O' m₀ (gt_RDm φ N t₀) C₀ em bm) :
    ∀ g : GTest, GtBox N g → (N : ℝ) * gt_mq g ≤ C₀ * (N : ℝ) ^ em →
      (univ.filter fun i => i ∉ O' ∧ (group φ t₀ Z i).card ≤ m₀ ∧ DirectMedium φ t₀ Z i ∧
        Z i ∈ gS φ t₀ g 16).card ≤ bm := by
  intro g hg hmq
  refine le_trans (Finset.card_le_card ?_) (h g hg hmq)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1, hi.2.1, hi.2.2.2, gf_dir_pair hi.2.2.1⟩

/-- The additional medium labels of a test: a surviving secondary group of size at most `m₀` is
touched by a witness `Ks` of `gt_RC`, and each witness has at most `bc` labels with the velocity
ball of `gg_group_vel`. -/
lemma gf_count_add (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O' : Finset (Fin N)) (m₀ : ℕ)
    (C₀ em ec : ℝ) (bp bc : ℕ) (R0 : ℝ)
    (hP : gf_PairH φ t₀ Z O' m₀ (gt_RC φ N t₀) (gt_RDs φ N t₀) C₀ em bp)
    (hV : gf_VelH φ t₀ Z O' C₀ ec bc)
    (hgv : ∀ i j k : Fin N, j ∈ group φ t₀ Z i → (group φ t₀ Z i).card ≤ m₀ →
      (Z j, Z k) ∈ gt_RC φ N t₀ → ‖(Z i).2 - (Z k).2‖ ≤ R0)
    (hsp : ∀ k, k ∉ O' → ‖(Z k).2‖ ≤ (N : ℝ) ^ 8)
    (hR0 : R0 ≤ (N : ℝ) ^ 8) (g : GTest) (hg : GtBox N g)
    (hmq : (N : ℝ) * gt_mq g ≤ C₀ * (N : ℝ) ^ em) (hBR : g.B ≤ R0)
    (hvel : (N : ℝ) * ((g.l * g.U / g.B + 1) * g.B ^ 3 * (min (min 1 g.U) R0) ^ 3) ≤ C₀ * (N : ℝ) ^ ec) :
    (univ.filter fun i => i ∉ O' ∧ (group φ t₀ Z i).card ≤ m₀ ∧ AddMedium φ t₀ Z m₀ O' i ∧
      Z i ∈ gS φ t₀ g 16).card ≤ bp * bc := by
  obtain ⟨Ks, hKs, hK⟩ := hP g hg hmq
  have hsub : (univ.filter fun i => i ∉ O' ∧ (group φ t₀ Z i).card ≤ m₀ ∧ AddMedium φ t₀ Z m₀ O' i ∧
      Z i ∈ gS φ t₀ g 16) ⊆
      (Ks.filter fun k => k ∉ O').biUnion fun k => univ.filter fun i => i ∉ O' ∧ Z i ∈ gV φ t₀ g 16 (Z k).2 R0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hi1, hi2, ⟨hns, hnd, j, hj, k, hkO, hsk, hkc, hmeet⟩, hZ⟩ := hi
    have hnp : ¬ ∃ j ∈ group φ t₀ Z i, ∃ k ∈ group φ t₀ Z i, j ≠ k ∧ (Z j, Z k) ∈ gt_RDs φ N t₀ :=
      fun h => hns (gf_pair_sec h)
    obtain ⟨j2, hj2, k2, hk2, hkK, hrc⟩ := hK i hi1 hi2 hZ hnp
      ⟨j, hj, k, hkO, hkc, gf_sec_pair hsk, hmeet⟩
    rw [Finset.mem_biUnion]
    refine ⟨k2, Finset.mem_filter.2 ⟨hk2, hkK⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, ?_⟩⟩
    exact ⟨hZ, hgv i j2 k2 hj2 hi2 hrc⟩
  calc (univ.filter fun i => i ∉ O' ∧ (group φ t₀ Z i).card ≤ m₀ ∧ AddMedium φ t₀ Z m₀ O' i ∧
          Z i ∈ gS φ t₀ g 16).card
      ≤ ((Ks.filter fun k => k ∉ O').biUnion fun k =>
          univ.filter fun i => i ∉ O' ∧ Z i ∈ gV φ t₀ g 16 (Z k).2 R0).card := Finset.card_le_card hsub
    _ ≤ (Ks.filter fun k => k ∉ O').card * bc :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun k hk =>
          hV g hg (Z k).2 (hsp k (Finset.mem_filter.1 hk).2) R0 hBR hR0 hvel)
    _ ≤ bp * bc := Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hKs)

end ChaosF.Proofs
