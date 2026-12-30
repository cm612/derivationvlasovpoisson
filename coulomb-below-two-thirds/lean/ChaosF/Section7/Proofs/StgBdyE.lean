module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.StgBdyD2

/-! # Point B4 (K2), the case `y < z` of `stg_boundary` (Job STG, bdybrief B4)

The class of a pair is the reference visit `|Δx| ≤ 2 y₀`, `|Δv| ≤ 4 u₀` during a window of length
`ℓ = (22 + 6κ) z₀/u₀` (phase-level event, so `tcl_class_ref` applies); its mass is `N² · C ℓ y₀² u₀⁴`
(`stg_bdy_mass_fibre` and `stg_fubini_two`), i.e. `M = C N² z₀ y₀² u₀³`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical MeasureTheory
open scoped ENNReal

/-- The admissible classes for `y < z`: `y₀ ≤ 2 z₀`, `z₀ ≤ ρ`. -/
def K2Valid (F : Pred) (N : ℕ) (e : K1Idx F N) : Prop :=
  k1Y N e.1.val ≤ 2 * (e.2.2 : ℝ) ∧ (e.2.2 : ℝ) ≤ scRho N

theorem stg_rel_phi (F : Pred) {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) (t : ℝ) :
    F.rel s Z i j t = F.E.φ t s (Z i) - F.E.φ t s (Z j) := by
  simp only [Pred.rel, Pred.path]

/-- The window of a K2 class is at most `τ` long. -/
theorem stg_len_le_tau (κ : ℝ) (hκ : 0 < κ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z0 u0 : ℝ, 0 < z0 →
    z0 ≤ scRho N → scBf N / 4 ≤ u0 → 0 < u0 → (22 + 6 * κ) * z0 / u0 ≤ scTau N := by
  obtain ⟨N₀, h⟩ := tasm_pow_le (4 * (22 + 6 * κ)) (-475751) (-100194) (by norm_num)
  refine ⟨max N₀ 1, fun N hN z0 u0 hz0 hzρ hu hu0 => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN' : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hB : 0 < scBf N := stg_bf_pos N hN1
  have hratio : scRho N / scBf N = powScale (-475751) N := by
    have := stg_powScale_div (-565751) (-90000) N hN1
    rw [show scRho N = powScale (-565751) N from rfl, show scBf N = powScale (-90000) N from rfl, this]
    norm_num
  have hρ : scRho N = powScale (-475751) N * scBf N := by
    rw [← hratio, div_mul_cancel₀ _ hB.ne']
  have hρ0 : 0 ≤ scRho N := le_trans hz0.le hzρ
  have h1 : (22 + 6 * κ) * z0 / u0 ≤ (22 + 6 * κ) * scRho N / (scBf N / 4) := by
    rw [div_le_div_iff₀ hu0 (by positivity)]
    have a1 : z0 * (scBf N / 4) ≤ scRho N * u0 := mul_le_mul hzρ hu (by positivity) hρ0
    nlinarith
  have h2 : (22 + 6 * κ) * scRho N / (scBf N / 4) = (4 * (22 + 6 * κ)) * powScale (-475751) N := by
    rw [hρ]; field_simp
  have h3 := h N hN'
  have hτ : scTau N = powScale (-100194) N := rfl
  rw [hτ]
  linarith [h1, h2, h3]

/-- The arithmetic of a K2 pair: `(11 y + 3 κ z)/u ≤ (22 + 6κ) z₀/u₀` when `y < z ≤ z₀`, `u ≤ u₀ ≤ 2u`. -/
theorem stg_k2_arith (κ y z z0 u u0 : ℝ) (hκ : 0 < κ) (hy : 0 < y) (hyz : y < z) (hz0 : z ≤ z0) (hu : 0 < u)
    (_huu : u ≤ u0) (hu2 : u0 ≤ 2 * u) (hu0 : 0 < u0) :
    (11 * y + 3 * κ * z) / u ≤ (22 + 6 * κ) * z0 / u0 := by
  rw [div_le_div_iff₀ hu hu0]
  have hA0 : 0 ≤ 11 * y + 3 * κ * z := by nlinarith [mul_nonneg hκ.le (by linarith : (0:ℝ) ≤ z)]
  have s1 := mul_le_mul_of_nonneg_left hu2 hA0
  have hκz : κ * z ≤ κ * z0 := mul_le_mul_of_nonneg_left hz0 hκ.le
  have s2 : (11 * y + 3 * κ * z) * (2 * u) ≤ (22 + 6 * κ) * z0 * u := by
    nlinarith [mul_le_mul_of_nonneg_right (show 11 * y + 3 * κ * z ≤ (11 + 3 * κ) * z0 by nlinarith)
      hu.le]
  nlinarith

/-- The reference visit event of a K2 class (radii `y₀, u₀, z₀`), a set of phase pairs. -/
def k2Set {F : Pred} {N : ℕ} (κ : ℝ) (L : Restart N) (back : Bool) (y0 u0 z0 : ℝ) :
    Set (Fin (0 + 2) → Phase) :=
  {w | ∃ t ∈ Icc (max F.α (L.I.b - (22 + 6 * κ) * z0 / u0))
      (max F.α (L.I.b - (22 + 6 * κ) * z0 / u0) + (22 + 6 * κ) * z0 / u0),
    ‖(F.E.φ t (L.I.from' back) (w 0)).1 - (F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 2 * y0 ∧
    ‖(F.E.φ t (L.I.from' back) (w 0)).2 - (F.E.φ t (L.I.from' back) (w 1)).2‖ ≤ 4 * u0}

set_option maxHeartbeats 800000 in
/-- The mass of a K2 class: `N² · pi(k2Set) ≤ C N² z₀ y₀² u₀³` (from `stg_bdy_mass_fibre`, `stg_fubini_two`). -/
theorem stg_k2_mass_bound {F : Pred} {N : ℕ} (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (hκ : 0 < κ) (L : Restart N) (back : Bool) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hN : 1 ≤ N) (hsP : L.I.from' back ∈ paddedWindow F.E.T pad) (hbθ : L.I.b ≤ F.θ) (y0 u0 z0 : ℝ) (hy0 : 0 < y0) (hu0 : 0 < u0) (hz0 : 0 < z0) (hy2 : y0 ≤ 2 * z0)
    (hlτ : (22 + 6 * κ) * z0 / u0 ≤ scTau N) (hwin : ∀ t, t ∈ Icc (max F.α (L.I.b - (22 + 6 * κ) * z0 / u0))
      (max F.α (L.I.b - (22 + 6 * κ) * z0 / u0) + (22 + 6 * κ) * z0 / u0) → t ∈ paddedWindow F.E.T pad)
    (Cm : ℝ) (hCm : ∀ (s t₁ t₂ y u : ℝ) (w₀ : Phase), F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.α + scTau N → 0 < y → 0 < u →
      2 * y ≤ (t₂ - t₁) * (4 * u) →
      RepulsiveChaos.markLaw F.E.f s
        {w : Phase | ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s w₀).1 - (F.E.φ t s w).1‖ ≤ 2 * y ∧
          ‖(F.E.φ t s w₀).2 - (F.E.φ t s w).2‖ ≤ 4 * u} ≤
        ENNReal.ofReal (Cm * (t₂ - t₁) * y ^ 2 * u ^ 4)) :
    (N : ℝ≥0∞) ^ (0 + 2) * (Measure.pi fun _ : Fin (0 + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
      (k2Set (F := F) κ L back y0 u0 z0) ≤ ENNReal.ofReal ((N : ℝ) ^ 2 * (Cm * (22 + 6 * κ) * z0 * y0 ^ 2 * u0 ^ 3)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl0 : 0 ≤ (22 + 6 * κ) * z0 / u0 := div_nonneg (mul_nonneg (by linarith) hz0.le) hu0.le
  have hlu' : (22 + 6 * κ) * z0 / u0 * u0 = (22 + 6 * κ) * z0 := div_mul_cancel₀ _ hu0.ne'
  unfold k2Set
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (22 + 6 * κ) * z0 / u0 := ⟨_, rfl⟩
  rw [← hl] at hlτ hwin ⊢
  obtain ⟨wa, hwa⟩ : ∃ wa : ℝ, wa = max F.α (L.I.b - l) := ⟨_, rfl⟩
  rw [← hwa]
  have hwa1 : F.α ≤ wa := by rw [hwa]; exact le_max_left _ _
  have hb : L.I.b ≤ F.α + scTau N := by linarith [hS.ok.length, hbθ]
  have hwa2 : wa + l ≤ F.α + scTau N := by
    rcases le_total F.α (L.I.b - l) with h | h
    · rw [hwa, max_eq_right h]; linarith
    · rw [hwa, max_eq_left h]; linarith
  have hlu : l * u0 = (22 + 6 * κ) * z0 := by rw [hl]; exact hlu'
  have hgap : 2 * y0 ≤ (wa + l - wa) * (4 * u0) := by
    rw [show wa + l - wa = l by ring]
    nlinarith
  have hI : Icc wa (wa + l) ⊆ paddedWindow F.E.T pad := fun t ht => hwin t ⟨by rw [← hwa]; exact ht.1, by rw [← hwa]; exact ht.2⟩
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' back)) :=
    (dns_markLaw_facts hS.env.data.toDensData _ hsP).1
  have hmeas : MeasurableSet {w : Fin (0 + 2) → Phase | ∃ t ∈ Icc wa (wa + l),
      ‖(F.E.φ t (L.I.from' back) (w 0)).1 - (F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 2 * y0 ∧
      ‖(F.E.φ t (L.I.from' back) (w 0)).2 - (F.E.φ t (L.I.from' back) (w 1)).2‖ ≤ 4 * u0} := by
    have hvis := tcl_visit_meas hS.env.flow hsP wa (wa + l) (2 * y0) (4 * u0) hI
    have hf : Measurable (fun w : Fin (0 + 2) → Phase => (w (0 : Fin (0 + 2)), w (1 : Fin (0 + 2)))) :=
      (measurable_pi_apply (0 : Fin (0 + 2))).prodMk (measurable_pi_apply (1 : Fin (0 + 2)))
    refine (congrArg MeasurableSet ?_).mp (hvis.preimage hf)
    ext w
    rfl
  have hX : ∀ x : Phase, (RepulsiveChaos.markLaw F.E.f (L.I.from' back))
      {y | (MeasurableEquiv.piFinTwo fun _ : Fin 2 => Phase).symm (x, y) ∈
        {w : Fin (0 + 2) → Phase | ∃ t ∈ Icc wa (wa + l),
          ‖(F.E.φ t (L.I.from' back) (w 0)).1 - (F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 2 * y0 ∧
          ‖(F.E.φ t (L.I.from' back) (w 0)).2 - (F.E.φ t (L.I.from' back) (w 1)).2‖ ≤ 4 * u0}} ≤
      ENNReal.ofReal (Cm * l * y0 ^ 2 * u0 ^ 4) := by
    intro x
    have hC := hCm (L.I.from' back) wa (wa + l) y0 u0 x hwa1
      (le_add_of_nonneg_right (by rw [hl]; exact hl0)) hwa2 hy0 hu0 hgap
    rw [show wa + l - wa = l by ring] at hC
    refine le_trans (measure_mono ?_) hC
    rintro y' ⟨t, ht, h1, h2⟩
    exact ⟨t, ht, by simpa using h1, by simpa using h2⟩
  have hfub := stg_fubini_two (RepulsiveChaos.markLaw F.E.f (L.I.from' back)) _ _ hmeas hX
  have hNN : (N : ℝ≥0∞) ^ (0 + 2) = ENNReal.ofReal ((N : ℝ) ^ 2) := by
    rw [zero_add, ENNReal.ofReal_pow hN0.le, ENNReal.ofReal_natCast]
  rw [hNN]
  refine (mul_le_mul' le_rfl hfub).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [hl]
  apply le_of_eq
  field_simp

end ChaosF.Proofs
