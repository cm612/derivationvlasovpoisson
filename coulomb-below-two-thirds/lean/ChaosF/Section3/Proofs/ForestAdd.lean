module

public import ChaosF.Section3.Proofs.GroupVisitFinal
public import ChaosF.Section3.Proofs.ForestRate

/-! # Adding one forest test (`fo_add`)

A union bound over the tests of a list, with the second conjunct of `group_visit_mean_proof`
(the one-mark estimate for the tree event), and the forest rate `forest_rate_proof`. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- A forest test: the parameters of a grid test, with the length, the width and the speed bounded. -/
structure FoTest (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m' : ℕ) (g K₁ U₂ : ℝ) (τ : VisitTest) : Prop where
  ok : τ.Ok φ t₀ N m'
  len : τ.len ≤ 2 * (theta2 N g / max 1 U₂)
  B : τ.B ≤ K₁ * (theta2 N g * sc eW N / J2 N g)
  U : τ.U = U₂

theorem fo_add : ∃ κ : ℝ, 0 < κ ∧ ∀ (T pad Cf cf K K₁ : ℝ), 0 < K → 0 < K₁ → ∀ m' m₀ : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ ∈ Icc 0 T, ∀ β : ℝ, BetaRange β → ∀ n : ℕ, n < m₀ →
      ∀ parent : Fin n → Fin (n + 1), (∀ u, (parent u).val < u.val + 1) →
      ∀ i₁ i₂ : Fin (n + 1), ∀ g ∈ Icc cStar EStar, ∀ U₂ k Λ : ℝ, 0 < U₂ → 0 ≤ k → 0 ≤ Λ →
      ∀ Lst : Finset VisitTest, (∀ τ ∈ Lst, FoTest φ t₀ N m' g K₁ U₂ τ) →
        (Lst.card : ℝ) ≤ forestListSize β N k g U₂ Λ → ∀ v : Pos,
        (N : ℝ≥0∞) ^ (n + 1) * (Measure.pi fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
            ({y : Fin (n + 1) → Phase | ∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)} ∩
              {y : Fin (n + 1) → Phase | ‖(y i₁).2 - v‖ ≤ K * sc (-(v1 g) * eP) N ∧
                ∃ τ ∈ Lst, ∃ u, τ.Hit φ t₀ K u (y i₂)}) ≤
          ENNReal.ofReal (C * Λ * (k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N) := by
  obtain ⟨κ, hκ, hrate⟩ := forest_rate_proof
  refine ⟨κ, hκ, fun T pad Cf cf K K₁ hK hK₁ m' m₀ => ?_⟩
  obtain ⟨Cg, cg, hCg, hcg, N₀, hN₀⟩ := group_visit_mean_proof T pad Cf cf K 1 hK one_pos m' m₀
  refine ⟨2 * K₁ ^ 2 * K ^ 3 * Cg, mul_pos (mul_pos (mul_pos two_pos (pow_pos hK₁ 2)) (pow_pos hK 3)) hCg,
    N₀, fun f hf φ hφ N hN hN2 t₀ ht β hβ n hn parent hpar i₁ i₂ g hg U₂ k Λ hU₂ hk hΛ Lst hLst hcard v => ?_⟩
  have hgrp := hN₀ f hf φ hφ N hN hN2 t₀ ht n hn parent hpar i₁ i₂
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hs : 0 < sc (-(v1 g) * eP) N := by unfold sc; exact Real.rpow_pos_of_pos hNr _
  have hR : 0 < K * sc (-(v1 g) * eP) N := mul_pos hK hs
  have hθ : 0 ≤ theta2 N g := by unfold theta2 sc; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hW : 0 ≤ sc eW N := by unfold sc; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hJ : 0 ≤ J2 N g := by unfold J2 sc; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hM : 0 < max 1 U₂ := lt_max_of_lt_left one_pos
  have h1 : 0 ≤ theta2 N g / max 1 U₂ := div_nonneg hθ hM.le
  have h2 : 0 ≤ K₁ * (theta2 N g * sc eW N / J2 N g) :=
    mul_nonneg hK₁.le (div_nonneg (mul_nonneg hθ hW) hJ)
  have hXmax : 0 ≤ 2 * (theta2 N g / max 1 U₂) * (K₁ * (theta2 N g * sc eW N / J2 N g)) ^ 2 * U₂ *
      (K * sc (-(v1 g) * eP) N) ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) (pow_nonneg h2 2)) hU₂.le)
      (pow_nonneg hR.le 3)
  -- the per-test bound
  have hpt : ∀ τ ∈ Lst, 0 ≤ τ.len * τ.B ^ 2 * τ.U * (K * sc (-(v1 g) * eP) N) ^ 3 ∧
      τ.len * τ.B ^ 2 * τ.U * (K * sc (-(v1 g) * eP) N) ^ 3 ≤
        2 * (theta2 N g / max 1 U₂) * (K₁ * (theta2 N g * sc eW N / J2 N g)) ^ 2 * U₂ *
          (K * sc (-(v1 g) * eP) N) ^ 3 := by
    intro τ hτ
    have hf := hLst τ hτ
    have hBpos : 0 < τ.B := lt_of_lt_of_le (Real.rpow_pos_of_pos hNr _)
      ((hf.ok.poly τ.B (Set.mem_insert _ _)).1)
    have hUU : τ.U = U₂ := hf.U
    have hlen0 : 0 ≤ τ.len := (div_nonneg hBpos.le (by rw [hUU]; exact hU₂.le)).trans hf.ok.mesh
    have hB2 : τ.B ^ 2 ≤ (K₁ * (theta2 N g * sc eW N / J2 N g)) ^ 2 := pow_le_pow_left₀ hBpos.le hf.B 2
    have hab : τ.len * τ.B ^ 2 ≤ 2 * (theta2 N g / max 1 U₂) * (K₁ * (theta2 N g * sc eW N / J2 N g)) ^ 2 :=
      mul_le_mul hf.len hB2 (sq_nonneg _) (mul_nonneg (by norm_num) h1)
    rw [hUU]
    constructor
    · exact mul_nonneg (mul_nonneg (mul_nonneg hlen0 (sq_nonneg _)) hU₂.le) (pow_nonneg hR.le 3)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hU₂.le) (pow_nonneg hR.le 3)
  -- the union bound
  have hsub : {y : Fin (n + 1) → Phase | ∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)} ∩
      {y : Fin (n + 1) → Phase | ‖(y i₁).2 - v‖ ≤ K * sc (-(v1 g) * eP) N ∧
        ∃ τ ∈ Lst, ∃ u, τ.Hit φ t₀ K u (y i₂)} ⊆
      ⋃ τ ∈ Lst, ({y : Fin (n + 1) → Phase | ∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)} ∩
        {y : Fin (n + 1) → Phase | ‖(y i₁).2 - v‖ ≤ K * sc (-(v1 g) * eP) N ∧ ∃ u, τ.Hit φ t₀ K u (y i₂)}) := by
    rintro y ⟨htr, hnorm, τ, hτ, hH⟩
    exact Set.mem_iUnion₂.2 ⟨τ, hτ, ⟨htr, hnorm, hH⟩⟩
  have hA := (measure_mono (μ := Measure.pi fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀) hsub).trans
    (measure_biUnion_finset_le (μ := Measure.pi fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀) Lst _)
  have hper : ∀ τ ∈ Lst, (N : ℝ≥0∞) ^ (n + 1) * (Measure.pi fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
      ({y : Fin (n + 1) → Phase | ∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)} ∩
        {y : Fin (n + 1) → Phase | ‖(y i₁).2 - v‖ ≤ K * sc (-(v1 g) * eP) N ∧ ∃ u, τ.Hit φ t₀ K u (y i₂)}) ≤
      ENNReal.ofReal (Cg * N * (τ.len * τ.B ^ 2 * τ.U * (K * sc (-(v1 g) * eP) N) ^ 3)) := by
    intro τ hτ
    have hok := (hLst τ hτ).ok
    refine ((hgrp τ τ hok hok).2 v _ hR).trans (ENNReal.ofReal_le_ofReal ?_)
    have hr : (N : ℝ) ^ (-cg * (n : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hnn := (hpt τ hτ).1
    have hnn' : 0 ≤ Cg * N * (τ.len * τ.B ^ 2 * τ.U * (K * sc (-(v1 g) * eP) N) ^ 3) :=
      mul_nonneg (mul_nonneg hCg.le hNr.le) hnn
    have := mul_le_of_le_one_right hnn' hr
    simpa [mul_assoc] using this
  have hlin : forestListSize β N k g U₂ Λ = Λ * forestListSize β N k g U₂ 1 := by
    unfold forestListSize; ring
  have hcard' : (Lst.card : ℝ) ≤ Λ * forestListSize β N k g U₂ 1 := hlin ▸ hcard
  have hF := hrate β hβ N (by omega) g hg U₂ k hU₂ hk
  have hsumreal : ∑ τ ∈ Lst, Cg * N * (τ.len * τ.B ^ 2 * τ.U * (K * sc (-(v1 g) * eP) N) ^ 3) ≤
      (2 * K₁ ^ 2 * K ^ 3 * Cg) * Λ * (k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N := by
    have h1' : ∑ τ ∈ Lst, Cg * N * (τ.len * τ.B ^ 2 * τ.U * (K * sc (-(v1 g) * eP) N) ^ 3) ≤
        Lst.card • (Cg * N * (2 * (theta2 N g / max 1 U₂) * (K₁ * (theta2 N g * sc eW N / J2 N g)) ^ 2 * U₂ *
          (K * sc (-(v1 g) * eP) N) ^ 3)) :=
      Finset.sum_le_card_nsmul _ _ _ (fun τ hτ => mul_le_mul_of_nonneg_left (hpt τ hτ).2 (mul_nonneg hCg.le hNr.le))
    rw [nsmul_eq_mul] at h1'
    have hTm : 0 ≤ Cg * N * (2 * (theta2 N g / max 1 U₂) * (K₁ * (theta2 N g * sc eW N / J2 N g)) ^ 2 * U₂ *
          (K * sc (-(v1 g) * eP) N) ^ 3) := mul_nonneg (mul_nonneg hCg.le hNr.le) hXmax
    have hmul := mul_le_mul_of_nonneg_right hcard' hTm
    have hid : (Λ * forestListSize β N k g U₂ 1) * (Cg * N * (2 * (theta2 N g / max 1 U₂) *
          (K₁ * (theta2 N g * sc eW N / J2 N g)) ^ 2 * U₂ * (K * sc (-(v1 g) * eP) N) ^ 3)) =
        (2 * K₁ ^ 2 * K ^ 3 * Cg) * Λ * (N * (forestListSize β N k g U₂ 1 * (theta2 N g / max 1 U₂ *
          (theta2 N g * sc eW N / J2 N g) ^ 2 * U₂ * sc (-(v1 g) * eP) N ^ 3))) := by ring
    have hCΛ : 0 ≤ (2 * K₁ ^ 2 * K ^ 3 * Cg) * Λ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (sq_nonneg _)) (pow_nonneg hK.le 3)) hCg.le) hΛ
    have hfin := mul_le_mul_of_nonneg_left hF hCΛ
    calc ∑ τ ∈ Lst, Cg * N * (τ.len * τ.B ^ 2 * τ.U * (K * sc (-(v1 g) * eP) N) ^ 3)
        ≤ (Lst.card : ℝ) * (Cg * N * (2 * (theta2 N g / max 1 U₂) * (K₁ * (theta2 N g * sc eW N / J2 N g)) ^ 2 * U₂ *
          (K * sc (-(v1 g) * eP) N) ^ 3)) := h1'
      _ ≤ (Λ * forestListSize β N k g U₂ 1) * (Cg * N * (2 * (theta2 N g / max 1 U₂) *
          (K₁ * (theta2 N g * sc eW N / J2 N g)) ^ 2 * U₂ * (K * sc (-(v1 g) * eP) N) ^ 3)) := hmul
      _ = (2 * K₁ ^ 2 * K ^ 3 * Cg) * Λ * (N * (forestListSize β N k g U₂ 1 * (theta2 N g / max 1 U₂ *
          (theta2 N g * sc eW N / J2 N g) ^ 2 * U₂ * sc (-(v1 g) * eP) N ^ 3))) := hid
      _ ≤ (2 * K₁ ^ 2 * K ^ 3 * Cg) * Λ * ((k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N) := hfin
      _ = (2 * K₁ ^ 2 * K ^ 3 * Cg) * Λ * (k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N := by ring
  calc (N : ℝ≥0∞) ^ (n + 1) * (Measure.pi fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
        ({y : Fin (n + 1) → Phase | ∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)} ∩
          {y : Fin (n + 1) → Phase | ‖(y i₁).2 - v‖ ≤ K * sc (-(v1 g) * eP) N ∧
            ∃ τ ∈ Lst, ∃ u, τ.Hit φ t₀ K u (y i₂)})
      ≤ (N : ℝ≥0∞) ^ (n + 1) * ∑ τ ∈ Lst, (Measure.pi fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
          ({y : Fin (n + 1) → Phase | ∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)} ∩
            {y : Fin (n + 1) → Phase | ‖(y i₁).2 - v‖ ≤ K * sc (-(v1 g) * eP) N ∧ ∃ u, τ.Hit φ t₀ K u (y i₂)}) :=
        by gcongr
    _ = ∑ τ ∈ Lst, (N : ℝ≥0∞) ^ (n + 1) * (Measure.pi fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
          ({y : Fin (n + 1) → Phase | ∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)} ∩
            {y : Fin (n + 1) → Phase | ‖(y i₁).2 - v‖ ≤ K * sc (-(v1 g) * eP) N ∧ ∃ u, τ.Hit φ t₀ K u (y i₂)}) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ τ ∈ Lst, ENNReal.ofReal (Cg * N * (τ.len * τ.B ^ 2 * τ.U * (K * sc (-(v1 g) * eP) N) ^ 3)) :=
        Finset.sum_le_sum fun τ hτ => hper τ hτ
    _ = ENNReal.ofReal (∑ τ ∈ Lst, Cg * N * (τ.len * τ.B ^ 2 * τ.U * (K * sc (-(v1 g) * eP) N) ^ 3)) :=
        (ENNReal.ofReal_sum_of_nonneg fun τ hτ =>
          mul_nonneg (mul_nonneg hCg.le hNr.le) (hpt τ hτ).1).symm
    _ ≤ ENNReal.ofReal ((2 * K₁ ^ 2 * K ^ 3 * Cg) * Λ * (k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N) :=
        ENNReal.ofReal_le_ofReal hsumreal

end ChaosF.Proofs
