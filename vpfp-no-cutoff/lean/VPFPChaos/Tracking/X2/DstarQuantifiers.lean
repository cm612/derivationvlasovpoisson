module

public import VPFPChaos.Tracking.X2.ZStarInterface
public import VPFPChaos.Tracking.X2.OmegaTail

/-!
# X2: quantifier order and scale bookkeeping for `trkX2Shared`

This file audits the exact quantifier order of `Interface.trkX2Shared` and
`Interface.trkX2Dstar` by splitting off the `c` and `L0` witnesses into
scale-parameterised predicates `trkX2OmegaTailAt`, `trkX2ZMomentsAt` and
`trkX2DstarAt`.

It proves:

* monotonicity in `L0` (larger `L0` is a stronger `InRange` hypothesis);
* equivalence of the interface propositions with their `At` forms;
* the `omega` tail and the `Z_*` moment estimates hold at arbitrary scales
  (the `Z_*` bound directly for every `c > 0` from
  `trkX2_Zstar_lpNorm_sampleLaw_le`, the `omega` tail above any fixed scale
  from `trkX2_omega_tail_proved` and monotonicity);
* consequently `trkX2All` is equivalent to `trkX2Dstar`, and the shared-scale
  theorem follows from any proof of `trkX2Dstar`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `InRange L0` is antitone in `L0`: increasing `L0` strengthens the lower bound. -/
lemma trkX2_InRange_mono {L0 L0' ν : ℝ} {N : ℕ} (h : L0 ≤ L0')
    (hR : InRange L0' ν N) : InRange L0 ν N := by
  unfold InRange at hR ⊢
  obtain ⟨hlow, hup⟩ := hR
  refine ⟨?_, hup⟩
  have hL1 : 1 ≤ Real.log (Real.exp 1 + (N : ℝ)) := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h1 : Real.exp 1 ≤ Real.exp 1 + (N : ℝ) := by linarith [Real.exp_pos 1]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlog : 0 ≤ Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (by linarith) _
  have hle : Real.exp (L0 * Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ))
      ≤ Real.exp (L0' * Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hlog)
  have hNpow : 0 ≤ (N : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  exact le_trans (mul_le_mul_of_nonneg_left hle hNpow) hlow

/-- The omega union bound at fixed scale `L0`, with the same quantifier order as
the first conjunct of `trkX2Shared`. -/
def trkX2OmegaTailAt (T C0 m κ L0 : ℝ) : Prop :=
  0 < T → 3 < m → 0 < κ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          IsData T C0 m κ ν fIn W E γ →
          ∀ w : ℝ, 1 < w →
            (sampleLaw N fIn W)
                {ω : Config N × Noise N | ENNReal.ofReal w < trkX2_omega (trkX2_initX ω)}
              ≤ ENNReal.ofReal (C * (N : ℝ)⁻¹ * (w ^ 3)⁻¹)

/-- The `Z_*` moment bound at fixed scales `c, L0`, with the same quantifier order
as the second conjunct of `trkX2Shared`. -/
def trkX2ZMomentsAt (T C0 m κ c L0 : ℝ) : Prop :=
  0 < T → 3 < m → 0 < κ → ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
        (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        IsData T C0 m κ ν fIn W E γ →
          lpNorm (sampleLaw N fIn W) r
              (fun ω => trkX2_Zstar c N (trkX2_initX ω))
            ≤ ENNReal.ofReal C

/-- The `D_*` moment bound at fixed scales `c, L0`, with the same quantifier order
as the third conjunct of `trkX2Shared`. -/
def trkX2DstarAt (T C0 m κ c L0 : ℝ) : Prop :=
  0 < T → 3 < m → 0 < κ → ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
        (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        IsData T C0 m κ ν fIn W E γ →
        ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
          lpNorm (sampleLaw N fIn W) r (trkX2_D c T N ν γ Z)
            ≤ ENNReal.ofReal (C * trkX2_L N)

/-- Monotonicity of the omega tail in `L0`. -/
lemma trkX2OmegaTailAt_mono {T C0 m κ L0 L0' : ℝ} (h : L0 ≤ L0')
    (hAt : trkX2OmegaTailAt T C0 m κ L0) : trkX2OmegaTailAt T C0 m κ L0' := by
  intro hT hm hκ
  obtain ⟨C, hC, hprop⟩ := hAt hT hm hκ
  refine ⟨C, hC, ?_⟩
  intro N ν hN hRange fIn W E γ hData w hw
  exact hprop N ν hN (trkX2_InRange_mono h hRange) fIn W E γ hData w hw

/-- Monotonicity of the `Z_*` moment bound in `L0`. -/
lemma trkX2ZMomentsAt_mono {T C0 m κ c L0 L0' : ℝ} (h : L0 ≤ L0')
    (hAt : trkX2ZMomentsAt T C0 m κ c L0) : trkX2ZMomentsAt T C0 m κ c L0' := by
  intro hT hm hκ r hr
  obtain ⟨C, hC, hprop⟩ := hAt hT hm hκ r hr
  refine ⟨C, hC, ?_⟩
  intro N ν hN hRange fIn W E γ hData
  exact hprop N ν hN (trkX2_InRange_mono h hRange) fIn W E γ hData

/-- Monotonicity of the `D_*` moment bound in `L0`. -/
lemma trkX2DstarAt_mono {T C0 m κ c L0 L0' : ℝ} (h : L0 ≤ L0')
    (hAt : trkX2DstarAt T C0 m κ c L0) : trkX2DstarAt T C0 m κ c L0' := by
  intro hT hm hκ r hr
  obtain ⟨C, hC, hprop⟩ := hAt hT hm hκ r hr
  refine ⟨C, hC, ?_⟩
  intro N ν hN hRange fIn W E γ hData Z hSol
  exact hprop N ν hN (trkX2_InRange_mono h hRange) fIn W E γ hData Z hSol

/-- Exact quantifier form of `trkX2OmegaTail` (the `c` witness is unused). -/
lemma trkX2OmegaTail_iff :
    trkX2OmegaTail ↔
      ∀ T C0 m κ : ℝ, 0 < T → 3 < m → 0 < κ →
        ∃ L0 : ℝ, 0 < L0 ∧ trkX2OmegaTailAt T C0 m κ L0 := by
  constructor
  · intro h T C0 m κ hT hm hκ
    obtain ⟨c, hc, L0, hL0, C, hC, hprop⟩ := h T C0 m κ hT hm hκ
    exact ⟨L0, hL0, fun _ _ _ => ⟨C, hC, hprop⟩⟩
  · intro h T C0 m κ hT hm hκ
    obtain ⟨L0, hL0, hAt⟩ := h T C0 m κ hT hm hκ
    obtain ⟨C, hC, hprop⟩ := hAt hT hm hκ
    exact ⟨1, one_pos, L0, hL0, C, hC, hprop⟩

/-- Exact quantifier form of `trkX2ZMoments`. -/
lemma trkX2ZMoments_iff :
    trkX2ZMoments ↔
      ∀ T C0 m κ : ℝ, 0 < T → 3 < m → 0 < κ →
        ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧ trkX2ZMomentsAt T C0 m κ c L0 := by
  constructor
  · intro h T C0 m κ hT hm hκ
    obtain ⟨c, hc, L0, hL0, hrest⟩ := h T C0 m κ hT hm hκ
    exact ⟨c, hc, L0, hL0, fun _ _ _ => hrest⟩
  · intro h T C0 m κ hT hm hκ
    obtain ⟨c, hc, L0, hL0, hAt⟩ := h T C0 m κ hT hm hκ
    exact ⟨c, hc, L0, hL0, hAt hT hm hκ⟩

/-- Exact quantifier form of `trkX2Dstar`. -/
lemma trkX2Dstar_iff :
    trkX2Dstar ↔
      ∀ T C0 m κ : ℝ, 0 < T → 3 < m → 0 < κ →
        ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧ trkX2DstarAt T C0 m κ c L0 := by
  constructor
  · intro h T C0 m κ hT hm hκ
    obtain ⟨c, hc, L0, hL0, hrest⟩ := h T C0 m κ hT hm hκ
    exact ⟨c, hc, L0, hL0, fun _ _ _ => hrest⟩
  · intro h T C0 m κ hT hm hκ
    obtain ⟨c, hc, L0, hL0, hAt⟩ := h T C0 m κ hT hm hκ
    exact ⟨c, hc, L0, hL0, hAt hT hm hκ⟩

/-- Exact quantifier form of `trkX2Shared`: the same `c` and `L0` serve all three
conjuncts, and no conjunct may pick its own scale. -/
lemma trkX2Shared_iff :
    trkX2Shared ↔
      ∀ T C0 m κ : ℝ, 0 < T → 3 < m → 0 < κ →
        ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧
          trkX2OmegaTailAt T C0 m κ L0 ∧
          trkX2ZMomentsAt T C0 m κ c L0 ∧
          trkX2DstarAt T C0 m κ c L0 := by
  constructor
  · intro h T C0 m κ hT hm hκ
    obtain ⟨c, hc, L0, hL0, hω, hZ, hD⟩ := h T C0 m κ hT hm hκ
    exact ⟨c, hc, L0, hL0, fun _ _ _ => hω, fun _ _ _ => hZ, fun _ _ _ => hD⟩
  · intro h T C0 m κ hT hm hκ
    obtain ⟨c, hc, L0, hL0, hωAt, hZAt, hDAt⟩ := h T C0 m κ hT hm hκ
    exact ⟨c, hc, L0, hL0, hωAt hT hm hκ, hZAt hT hm hκ, hDAt hT hm hκ⟩

/-- The omega union bound is available at the scale `L0` supplied by any proof of
`trkX2OmegaTail`. -/
lemma trkX2OmegaTailAt_exists {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) :
    ∃ L0 : ℝ, 0 < L0 ∧ trkX2OmegaTailAt T C0 m κ L0 := by
  obtain ⟨c, hc, L0, hL0, C, hC, hprop⟩ := trkX2_omega_tail_proved T C0 m κ hT hm hκ
  exact ⟨L0, hL0, fun _ _ _ => ⟨C, hC, hprop⟩⟩

/-- **`Z_*` moment bound at arbitrary scales.** For every `c > 0` and every `L0`,
the `Z_*` moments are bounded with constants depending only on the data, `c` and
the order `r`.  `L0` is irrelevant here: the proof never uses `InRange`. -/
theorem trkX2ZMomentsAt_any (T C0 m κ c L0 : ℝ) (hc : 0 < c) :
    trkX2ZMomentsAt T C0 m κ c L0 := by
  intro hT hm hκ r hr
  let n : ℕ := Nat.ceil r
  let lam : ℝ := 216 * C0 * trkX2_velInt κ * c ^ (3 / 2 : ℝ)
  let A : ℝ := (max 1 lam) ^ ((2 * n + 1) ^ 2)
  let B : ℝ := A * (trkX2_tupleCountConst n : ℝ)
  let C : ℝ := (B + 1) ^ (1 / r)
  have hmax1 : (1 : ℝ) ≤ max 1 lam := le_max_left _ _
  have hA0 : 0 ≤ A := pow_nonneg (le_trans zero_le_one hmax1) _
  have hB0 : 0 ≤ B := mul_nonneg hA0 (Nat.cast_nonneg _)
  have hCpos : 0 < C := by
    apply Real.rpow_pos_of_pos
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro N ν hN hRange fIn W E γ hData
  have hWprob : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
  have hC0 : 0 < C0 := trkX2_C0_pos hData.nonneg hData.mass hData.bound
  have hbound := trkX2_Zstar_lpNorm_sampleLaw_le (fIn := fIn) (C0 := C0)
    (m := m) (κ := κ) (c := c) (N := N) (W := W)
    hc hN hData.measurable hData.nonneg hData.mass hC0 hm hκ
    hData.bound hr
  simpa [C, B, A, lam, n] using hbound

/-- **Shared-scale packaging.** Any proof of `trkX2Dstar` (with arbitrary `c, L0`)
yields `trkX2Shared`: raise `L0` to dominate the scale of the omega bound and use
the `Z_*` bound at the same `c`. -/
theorem trkX2Shared_of_DstarAt
    (hD : ∀ T C0 m κ : ℝ, 0 < T → 3 < m → 0 < κ →
      ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧ trkX2DstarAt T C0 m κ c L0) :
    trkX2Shared := by
  intro T C0 m κ hT hm hκ
  obtain ⟨c, hc, L0D, hL0D, hDAt⟩ := hD T C0 m κ hT hm hκ
  obtain ⟨L0ω, hL0ω, hωAt⟩ := trkX2OmegaTailAt_exists (C0 := C0) (m := m) (κ := κ) hT hm hκ
  let L0 : ℝ := max L0D L0ω
  have hL0 : 0 < L0 := lt_of_lt_of_le hL0D (le_max_left _ _)
  refine ⟨c, hc, L0, hL0, ?_, ?_, ?_⟩
  · exact trkX2OmegaTailAt_mono (le_max_right _ _) hωAt hT hm hκ
  · intro r hr
    exact trkX2ZMomentsAt_any T C0 m κ c L0 hc hT hm hκ r hr
  · exact trkX2DstarAt_mono (le_max_left _ _) hDAt hT hm hκ

/-- `trkX2All` follows from `trkX2Dstar`. -/
theorem trkX2All_of_Dstar (hD : trkX2Dstar) : trkX2All := by
  apply trkX2Shared_of_DstarAt
  intro T C0 m κ hT hm hκ
  exact trkX2Dstar_iff.mp hD T C0 m κ hT hm hκ

/-- `trkX2Dstar` is a conjunct of `trkX2All`. -/
theorem trkX2Dstar_of_all (hAll : trkX2All) : trkX2Dstar := by
  rw [trkX2Dstar_iff]
  intro T C0 m κ hT hm hκ
  obtain ⟨c, hc, L0, hL0, hω, hZ, hD⟩ := hAll T C0 m κ hT hm hκ
  exact ⟨c, hc, L0, hL0, fun _ _ _ => hD⟩

/-- **Quantifier audit conclusion:** `trkX2All` and `trkX2Dstar` are equivalent.
The omega union bound and the `Z_*` moments cost no additional scale choices. -/
theorem trkX2All_iff_Dstar : trkX2All ↔ trkX2Dstar :=
  ⟨trkX2Dstar_of_all, trkX2All_of_Dstar⟩

end VPFPChaos.Tracking.X2
