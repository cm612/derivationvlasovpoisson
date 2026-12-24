module

public import ChaosF.Section3.Proofs.GtEdgeCost
public import ChaosF.Section3.Proofs.SparseIter

/-! # Fields for the classes (`GtOmitF1`): edge relations, masses and exponents

The relations `D_m = gt_RDm` and `D_s = gt_RDs` of the groups are measurable, symmetric, contained
in `Linked`, and have mass bounds of the form `N^(ρ-1)` with `ρ = eRhoM + 10⁻⁴`, `ρ = eRhoS + 10⁻⁴`
(the hypotheses of `gg_omit_chain` and `gg_omit_pair`). -/

@[expose] public section

open MeasureTheory Set Classical Filter Topology
open scoped ENNReal NNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- `Meet` is monotone in its two parameters. -/
lemma gf_meet_mono {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ r r' V V' : ℝ) (z z' : Phase)
    (hr : r ≤ r') (hV : V ≤ V') (h : Meet φ N t₀ r V z z') : Meet φ N t₀ r' V' z z' := by
  obtain ⟨u, hu, h1, h2⟩ := h
  exact ⟨u, hu, h1.trans (by linarith), h2.trans (by linarith)⟩

/-- The level exponents of a level `g ∈ [0, E_*]` are dominated by those of `E_*`. -/
lemma gf_level_le (N : ℕ) (hN : 1 ≤ N) (g : ℝ) (h0 : 0 ≤ g) (hE : g ≤ EStar) :
    sc (eB g) N ≤ sc (eB EStar) N ∧ sc (eU - g * eP) N ≤ sc eU N := by
  have hm := mul_le_mul_of_nonneg_right hE gt_eP_pos.le
  have hn := mul_nonneg h0 gt_eP_pos.le
  constructor
  · apply gt_sc_le _ _ N hN
    unfold eB
    linarith
  · apply gt_sc_le _ _ N hN
    linarith

/-- The secondary edges are links. -/
lemma gf_RDs_linked {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (hN : 1 ≤ N) (z z' : Phase)
    (h : (z, z') ∈ gt_RDs φ N t₀) : Linked φ N t₀ z z' := by
  simp only [gt_RDs, Set.mem_setOf_eq] at h
  obtain ⟨g, hg, _, _, hM⟩ := h
  obtain ⟨hl0, hlE⟩ := hg.1
  obtain ⟨h1, h2⟩ := gf_level_le N hN g hl0 hlE
  exact Or.inr (Or.inr (gf_meet_mono φ t₀ _ _ _ _ z z' h1 h2 hM))

/-- The medium direct edges are links. -/
lemma gf_RDm_linked {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (hN : 1 ≤ N) (z z' : Phase)
    (h : (z, z') ∈ gt_RDm φ N t₀) : Linked φ N t₀ z z' := by
  simp only [gt_RDm, Set.mem_setOf_eq] at h
  obtain ⟨g, hg, hM⟩ := h
  obtain ⟨hl0, hlE⟩ := hg.1
  obtain ⟨h1, h2⟩ := gf_level_le N hN g hl0 hlE
  exact Or.inr (Or.inr (gf_meet_mono φ t₀ _ _ _ _ z z' h1 h2 hM))

/-- The secondary edges are symmetric. -/
lemma gf_RDs_symm {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (z z' : Phase)
    (h : (z, z') ∈ gt_RDs φ N t₀) : (z', z) ∈ gt_RDs φ N t₀ := by
  simp only [gt_RDs, Set.mem_setOf_eq] at h ⊢
  obtain ⟨g, hg, h1, h2, hM⟩ := h
  exact ⟨g, hg, h1, h2, (gt_meet_comm φ N t₀ _ _ z z').1 hM⟩

/-- The medium direct edges are symmetric. -/
lemma gf_RDm_symm {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (z z' : Phase)
    (h : (z, z') ∈ gt_RDm φ N t₀) : (z', z) ∈ gt_RDm φ N t₀ := by
  simp only [gt_RDm, Set.mem_setOf_eq] at h ⊢
  obtain ⟨g, hg, hM⟩ := h
  exact ⟨g, hg, (gt_meet_comm φ N t₀ _ _ z z').1 hM⟩

/-- The secondary edges form a finite union of Meet sets over the levels. -/
lemma gf_RDs_key {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (hN : 2 ≤ N) :
    gt_RDs φ N t₀ = ⋃ g ∈ gt_levelFin N, {p : Phase × Phase | IsLevel N g ∧ lStar ≤ g ∧ g ≤ aStar ∧
      Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) p.1 p.2} := by
  ext p
  constructor
  · rintro ⟨g, hg, h1, h2, hM⟩
    exact Set.mem_iUnion₂.2 ⟨g, gt_isLevel_mem N hN g hg, hg, h1, h2, hM⟩
  · intro h
    obtain ⟨g, _, hp⟩ := Set.mem_iUnion₂.1 h
    simp only [Set.mem_setOf_eq] at hp
    exact ⟨g, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩

/-- The medium direct edges form a finite union of Meet sets over the levels. -/
lemma gf_RDm_key {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (hN : 2 ≤ N) :
    gt_RDm φ N t₀ = ⋃ g ∈ gt_levelFin N, {p : Phase × Phase | IsLevel N g ∧
      Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) p.1 p.2} := by
  ext p
  constructor
  · rintro ⟨g, hg, hM⟩
    exact Set.mem_iUnion₂.2 ⟨g, gt_isLevel_mem N hN g hg, hg, hM⟩
  · intro h
    obtain ⟨g, _, hp⟩ := Set.mem_iUnion₂.1 h
    simp only [Set.mem_setOf_eq] at hp
    exact ⟨g, hp.1, hp.2⟩

/-- Measurability of the secondary edges. -/
lemma gf_RDs_meas (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (N : ℕ) (hN : 2 ≤ N) (hH : 2 * sc eH N < pad) :
    MeasurableSet (gt_RDs φ N t₀) := by
  rw [gf_RDs_key φ t₀ hN]
  refine MeasurableSet.biUnion (Set.toFinite _).countable fun g _ => ?_
  by_cases hc : IsLevel N g ∧ lStar ≤ g ∧ g ≤ aStar
  · have e : {p : Phase × Phase | IsLevel N g ∧ lStar ≤ g ∧ g ≤ aStar ∧
        Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) p.1 p.2} =
        {p : Phase × Phase | Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) p.1 p.2} := by
      ext p
      simp only [Set.mem_setOf_eq]
      exact ⟨fun h => h.2.2.2, fun h => ⟨hc.1, hc.2.1, hc.2.2, h⟩⟩
    rw [e]
    exact gt_meet_measurable T pad f φ hφ hpad hT t₀ ht₀ N hH _ _
  · have e : {p : Phase × Phase | IsLevel N g ∧ lStar ≤ g ∧ g ≤ aStar ∧
        Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) p.1 p.2} = ∅ := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
    rw [e]
    exact MeasurableSet.empty

/-- Measurability of the medium direct edges. -/
lemma gf_RDm_meas (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (N : ℕ) (hN : 2 ≤ N) (hH : 2 * sc eH N < pad) :
    MeasurableSet (gt_RDm φ N t₀) := by
  rw [gf_RDm_key φ t₀ hN]
  refine MeasurableSet.biUnion (Set.toFinite _).countable fun g _ => ?_
  by_cases hc : IsLevel N g
  · have e : {p : Phase × Phase | IsLevel N g ∧
        Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) p.1 p.2} =
        {p : Phase × Phase | Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) p.1 p.2} := by
      ext p
      simp only [Set.mem_setOf_eq]
      exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
    rw [e]
    exact gt_meet_measurable T pad f φ hφ hpad hT t₀ ht₀ N hH _ _
  · have e : {p : Phase × Phase | IsLevel N g ∧
        Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) p.1 p.2} = ∅ := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hc h.1
    rw [e]
    exact MeasurableSet.empty

/-- Exponent identity for the secondary cost: `eH + 2 b_{ℓ*} + 4 (U_* - ℓ* P)` is `eRhoS - 1`. -/
lemma gf_expo_s : eH + 2 * eB lStar + 4 * (eU - lStar * eP) = eRhoS - 1 := by
  unfold eRhoS eRhoM eB; ring

/-- Exponent identity for the medium direct cost: `eH + 2 eb + 4 eU` is `eRhoM - 1`. -/
lemma gf_expo_m : eH + 2 * eb + 4 * eU = eRhoM - 1 := by
  unfold eRhoM; ring

/-- Mass bound of the secondary edges, in the form `N^(ρ-1)` with `ρ = eRhoS + 10⁻⁴`. -/
lemma gf_mass_s (T pad Cf cf : ℝ) : ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
    ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ t₀ ∈ Icc 0 T, ∀ z : Phase,
      markLaw f t₀ {y | (z, y) ∈ gt_RDs φ N t₀} ≤ ENNReal.ofReal ((N : ℝ) ^ (eRhoS + 1 / 10000 - 1)) := by
  obtain ⟨C, hC, N₁, hm⟩ := gt_RDs_cost T pad Cf cf
  obtain ⟨N₂, hN₂⟩ := si_growth 1 (δ := 1 / 10000) (by norm_num) C hC
  refine ⟨max N₁ N₂, fun f hf φ hφ N hN hN2 t₀ ht z => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hgrow := hN₂ N hN2'
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine le_trans (hm f hf φ hφ N hN1 hN2 t₀ ht z) (ENNReal.ofReal_le_ofReal ?_)
  unfold sc
  rw [gf_expo_s]
  rw [pow_one] at hgrow
  rw [show eRhoS + 1 / 10000 - 1 = (eRhoS - 1) + 1 / 10000 by ring, Real.rpow_add hpos]
  have hx : 0 ≤ (N : ℝ) ^ (eRhoS - 1) := Real.rpow_nonneg hpos.le _
  calc C * logScale N * (N : ℝ) ^ (eRhoS - 1) = (C * logScale N) * (N : ℝ) ^ (eRhoS - 1) := by ring
    _ ≤ (N : ℝ) ^ (1 / 10000 : ℝ) * (N : ℝ) ^ (eRhoS - 1) := mul_le_mul_of_nonneg_right hgrow hx
    _ = (N : ℝ) ^ (eRhoS - 1) * (N : ℝ) ^ (1 / 10000 : ℝ) := by ring

/-- Mass bound of the medium direct edges, with `ρ = eRhoM + 10⁻⁴`. -/
lemma gf_mass_m (T pad Cf cf : ℝ) : ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
    ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ t₀ ∈ Icc 0 T, ∀ z : Phase,
      markLaw f t₀ {y | (z, y) ∈ gt_RDm φ N t₀} ≤ ENNReal.ofReal ((N : ℝ) ^ (eRhoM + 1 / 10000 - 1)) := by
  obtain ⟨C, hC, N₁, hm⟩ := gt_RDm_cost T pad Cf cf
  obtain ⟨N₂, hN₂⟩ := si_growth 1 (δ := 1 / 10000) (by norm_num) C hC
  refine ⟨max N₁ N₂, fun f hf φ hφ N hN hN2 t₀ ht z => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hgrow := hN₂ N hN2'
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine le_trans (hm f hf φ hφ N hN1 hN2 t₀ ht z) (ENNReal.ofReal_le_ofReal ?_)
  unfold sc
  rw [gf_expo_m]
  rw [pow_one] at hgrow
  rw [show eRhoM + 1 / 10000 - 1 = (eRhoM - 1) + 1 / 10000 by ring, Real.rpow_add hpos]
  have hx : 0 ≤ (N : ℝ) ^ (eRhoM - 1) := Real.rpow_nonneg hpos.le _
  calc C * logScale N * (N : ℝ) ^ (eRhoM - 1) = (C * logScale N) * (N : ℝ) ^ (eRhoM - 1) := by ring
    _ ≤ (N : ℝ) ^ (1 / 10000 : ℝ) * (N : ℝ) ^ (eRhoM - 1) := mul_le_mul_of_nonneg_right hgrow hx
    _ = (N : ℝ) ^ (eRhoM - 1) * (N : ℝ) ^ (1 / 10000 : ℝ) := by ring

/-- The exponent of the secondary track test: `e + ρ < 0` with `e = 1 + eh0 + 2 ebs`, `ρ = eRhoS + 10⁻⁴`. -/
lemma gf_exp_sec : (1 + eh0 + 2 * ebs) + (eRhoS + 1 / 10000) < 0 := by
  unfold eRhoS eRhoM eh0 ebs eb eU eH lStar eP eta
  norm_num

/-- The exponent of the medium direct track test: `e = 1 + eh0 + 2 eB_{ℓ*}`, `ρ = eRhoM + 10⁻⁴`. -/
lemma gf_exp_med : (1 + eh0 + 2 * eB lStar) + (eRhoM + 1 / 10000) < 0 := by
  unfold eRhoM eh0 eB eb eU eH lStar eP eta
  norm_num

end ChaosF.Proofs
