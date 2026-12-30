module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.SignedTubeMass
public import ChaosF.Section6.Proofs.PairCapScales
public import ChaosF.Section3.Proofs.SparseCells
public import Mathlib.Topology.Maps.Proper.Basic

/-! A jointly measurable phase-space tube test at the predictor time scale. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

lemma arr_tube_hit_meas {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s a b y u : ℝ} (hs : s ∈ paddedWindow T pad) (hab : Icc a b ⊆ paddedWindow T pad) :
    MeasurableSet {p : Phase × Phase | ∃ t ∈ Icc a b,
      ‖(φ t s p.1 - φ t s p.2).1‖ ≤ y ∧ ‖(φ t s p.1 - φ t s p.2).2‖ ≤ u} := by
  let J := ↥(Icc a b)
  have : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  have hleft : Continuous (fun q : J × (Phase × Phase) => φ q.1.val s q.2.1) :=
    hφ.joint_continuous.comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_const.prodMk (continuous_fst.comp continuous_snd)))
      (fun q => ⟨hab q.1.property, hs, mem_univ _⟩)
  have hright : Continuous (fun q : J × (Phase × Phase) => φ q.1.val s q.2.2) :=
    hφ.joint_continuous.comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
      (fun q => ⟨hab q.1.property, hs, mem_univ _⟩)
  let H : Set (J × (Phase × Phase)) :=
    {q | ‖(φ q.1.val s q.2.1 - φ q.1.val s q.2.2).1‖ ≤ y ∧
      ‖(φ q.1.val s q.2.1 - φ q.1.val s q.2.2).2‖ ≤ u}
  have hH : IsClosed H :=
    (isClosed_le (hleft.sub hright).fst.norm continuous_const).inter
      (isClosed_le (hleft.sub hright).snd.norm continuous_const)
  have he : Prod.snd '' H = {p : Phase × Phase | ∃ t ∈ Icc a b,
      ‖(φ t s p.1 - φ t s p.2).1‖ ≤ y ∧ ‖(φ t s p.1 - φ t s p.2).2‖ ≤ u} := by
    ext p
    constructor
    · rintro ⟨⟨t, q⟩, hq, rfl⟩
      exact ⟨t.val, t.property, hq⟩
    · rintro ⟨t, ht, hq⟩
      exact ⟨(⟨t, ht⟩, p), hq, rfl⟩
  rw [← he]
  exact (isClosedMap_snd_of_compactSpace H hH).measurableSet

theorem arr_tube_mass (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ y u : ℝ, 0 < y → y ≤ scTau N → y / scTau N ≤ u → u ≤ 16 * logScale N ^ 2 →
        ∃ G : Set (Phase × Phase), MeasurableSet G ∧
          (∀ w z, (∃ t ∈ Icc F.α F.θ,
            ‖(F.E.φ t s w - F.E.φ t s z).1‖ ≤ y ∧ ‖(F.E.φ t s w - F.E.φ t s z).2‖ ≤ u) →
            (w,z) ∈ G) ∧
          ∀ w, RepulsiveChaos.markLaw F.E.f s {z | (w,z) ∈ G} ≤
            ENNReal.ofReal (C * logScale N ^ 2 * scTau N * y ^ 2 * min 1 (u ^ 4)) := by
  by_cases hpad : 0 < pad
  swap
  · exact ⟨1, one_pos, 0, fun F N s _ h => (hpad h.env.data.pad_pos).elim⟩
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, fun F N s _ h => (hCf h.env.data.C_pos).elim⟩
  let K := coarseMassK Cf cf + Cf * RepulsiveChaos.spatialBallConstant^2
  have hK : 0 ≤ K := add_nonneg (coarseMassK_nonneg Cf cf hCf.le) (by positivity)
  obtain ⟨N₀, hsmall⟩ := cap_small_power (100194 * eta)
    (min (pad / 2) (min 1 (1 / (4 * Cf)))) (by norm_num [eta])
    (lt_min (by positivity) (lt_min one_pos (by positivity)))
  refine ⟨216 * 16 * (K + 1), by positivity, N₀, ?_⟩
  intro F N s hN h y u hy _ hyu hu
  let τ := scTau N
  let t₁ := F.α + τ
  let J := Icc F.α t₁
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn _
  have hτcap : τ ≤ min (pad / 2) (min 1 (1 / (4 * Cf))) := by
    simpa only [τ, scTau, powScale, Int.cast_neg, Int.cast_ofNat, neg_mul] using hsmall N hN
  have hτp := hτcap.trans (min_le_left _ _)
  have hτmin := hτcap.trans (min_le_right _ _)
  have hτ₁ := hτmin.trans (min_le_left _ _)
  have hτC : Cf * τ ^ 2 ≤ 1 / 4 := by
    have h₁ := (le_div_iff₀ (show 0 < 4 * Cf by positivity)).mp (hτmin.trans (min_le_right _ _))
    have h₂ := mul_le_mul_of_nonneg_left hτ₁ (mul_nonneg hCf.le hτ.le)
    nlinarith only [h₁, h₂]
  have hsub : Icc F.α F.θ ⊆ J := Icc_subset_Icc le_rfl (by dsimp [t₁, τ]; linarith [h.ok.length])
  have hwin : J ⊆ paddedWindow F.E.T pad := by
    intro t ht
    change -pad < t ∧ t < F.E.T + pad
    have htop : t ≤ F.α + τ := ht.2
    constructor <;> linarith [ht.1, h.ok.start, h.ok.order, h.ok.stop]
  have hs := hwin (hsub h.mem)
  have hlen : t₁ - F.α = τ := by dsimp [t₁]; ring
  have hu₀ : 0 < u := (div_pos hy hτ).trans_le hyu
  have hyu' : y ≤ τ * u := by
    rw [mul_comm]
    exact (div_le_iff₀ hτ).mp hyu
  let G : Set (Phase × Phase) := {p | ∃ t ∈ J,
    ‖(F.E.φ t s p.1 - F.E.φ t s p.2).1‖ ≤ y ∧ ‖(F.E.φ t s p.1 - F.E.φ t s p.2).2‖ ≤ u}
  refine ⟨G, arr_tube_hit_meas h.env.flow hs hwin, ?_, ?_⟩
  · rintro w z ⟨t, ht, hx, hv⟩
    exact ⟨t, hsub ht, hx, hv⟩
  · intro w
    let μ := RepulsiveChaos.markLaw F.E.f s
    have : IsProbabilityMeasure μ := (dns_markLaw_facts h.env.data.toDensData s hs).1
    have hmass := signed_tube_mass h.env.data h.env.flow hs hwin
      (by rwa [hlen]) hy hu₀ (by rwa [hlen]) μ 1 zero_le_one (by simp [μ]) w
    change μ {z | (w,z) ∈ G} ≤ _ at hmass
    refine hmass.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hlen]
    have hL : 1 ≤ logScale N ^ 2 := one_le_pow₀ (st_logScale_one h.two)
    have hf : u * min 1 (u^3) ≤ (16 * logScale N ^ 2) * min 1 (u^4) := by
      by_cases hle : u ≤ 1
      · rw [min_eq_right (pow_le_one₀ hu₀.le hle), min_eq_right (pow_le_one₀ hu₀.le hle)]
        rw [show u * u^3 = u^4 by ring]
        exact le_mul_of_one_le_left (pow_nonneg hu₀.le _) (by linarith)
      · rw [min_eq_left (one_le_pow₀ (le_of_not_ge hle)), min_eq_left (one_le_pow₀ (le_of_not_ge hle)), mul_one, mul_one]
        exact hu
    change 216 * 1 * K * (τ * y^2 * u * min 1 (u^3)) ≤ _
    calc
      _ = (216 * K * (τ * y^2)) * (u * min 1 (u^3)) := by ring
      _ ≤ (216 * K * (τ * y^2)) * ((16 * logScale N ^ 2) * min 1 (u^4)) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ ≤ _ := by
        have hm : 0 ≤ min 1 (u^4) := le_min zero_le_one (by positivity)
        dsimp only [τ]
        nlinarith only [mul_nonneg (show 0 ≤ logScale N ^ 2 * scTau N * y^2 by positivity) hm]

end ChaosF.Proofs
