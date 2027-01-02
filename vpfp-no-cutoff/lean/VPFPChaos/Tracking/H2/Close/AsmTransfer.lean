module

public import VPFPChaos.Tracking.H2.Close.AsmDefs

/-!
# H2 closing, Asm5a: translation of the weighted expectations to the regularised process

For `q ∈ [0,t]`, the weighted integral `∫ weight(q) · H(Z_q)` against `sampleLaw` equals the
regularised expectation on `{q < ζ}` with the killing factor `exp(-A_q)`.
The proof uses only the almost-sure identities of `trkH2c_stopped_system`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2
open VPFPChaos.Tracking

/-- `trkH2_c` depends on the configuration only through its value at the time `t`. -/
lemma trkH2a_c_congr {φ : Pos → ℝ} {N n : ℕ} {E : ℝ → Pos → Pos}
    (Z1 Z2 : ℝ → Config n) (t : ℝ) (h : Z1 t = Z2 t) (i : Fin n) :
    trkH2_c φ (trkH2_a N) N E Z1 t i = trkH2_c φ (trkH2_a N) N E Z2 t i := by
  unfold trkH2_c trkH2_D
  rw [h]

/-- Clamped times: for `r ≤ H` the clamp `min r H` is `r`, at the level of `ℝ≥0`. -/
lemma trkH2a_min_toNNReal {q H : ℝ} (hqH : q ≤ H) :
    min (q.toNNReal) H.toNNReal = q.toNNReal :=
  min_eq_left (Real.toNNReal_le_toNNReal hqH)

/-- The rate coefficient `cQ` on the live set equals the unclamped rate (for `q ≤ H`). -/
lemma trkH2a_cQ_of_live {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} {E : ℝ → Pos → Pos} {n : ℕ}
    {hN0 : 0 < N} {hn : 0 < n} {ν : ℝ} {hν : 0 < ν} {Gfun : ℝ → Phase → Pos} {α H : ℝ}
    {r : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H) (p : Config n × Noise n)
    (hlive : (r.toNNReal : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p) :
    trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α H r.toNNReal p =
      α * ∑ j : Fin n, inner ℝ (trkH2_c φ (trkH2_a N) N E
          (fun _ => trkH2a_R N n hN0 hn ν hν p r.toNNReal) r j)
        (Gfun r (trkH2a_R N n hN0 hn ν hν p r.toNNReal j)) := by
  unfold trkH2a_cQ
  rw [if_pos hlive, trkH2a_min_toNNReal hrH]
  unfold trkH2_rate
  rw [Real.coe_toNNReal r hr]

/-- **Asm5a.** Translation of the weighted integral to the regularised process. -/
theorem trkH2a_transfer {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (htT : t ≤ T) {k : ℕ} (hk : k ≤ n) {α : ℝ} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hqt : q ≤ t)
    (H : (Fin n → Phase) → ℝ) :
    ∫ ω, trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t q ω * H (Z ω q)
        ∂(sampleLaw n fIn W)
      = ∫ p, (if ENNReal.ofReal q < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p then
          Real.exp (-(trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t q p)) *
            (Real.exp (α * trkH2_extPhi k u mfun t q
                (trkH2a_R N n hN0 hn ν hν p q.toNNReal)) *
              H (trkH2a_R N n hN0 hn ν hν p q.toNNReal))
        else 0) ∂(sampleLaw n fIn W) := by
  obtain ⟨-, hae⟩ := trkH2c_stopped_system hφ hN hE hN0 hn hν hT fIn W hW Z hsol
  apply integral_congr_ae
  filter_upwards [hae] with ω hω
  have hqT : q ∈ Icc (0 : ℝ) T := ⟨hq0, hqt.trans htT⟩
  by_cases hlt : ENNReal.ofReal q < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω
  · rw [if_pos hlt]
    have hchi : trkH2_chi φ m N b M0 T E (Z ω) q = 1 := ((hω q hqT).1).mpr hlt
    have hZq : Z ω q = trkH2a_R N n hN0 hn ν hν ω q.toNNReal := (hω q hqT).2 hlt
    have hA : trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t q ω
        = α * ∫ r in (0 : ℝ)..q, ∑ j : Fin n,
            inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) r j) (Gfun r (Z ω r j)) := by
      rw [← intervalIntegral.integral_const_mul]
      unfold trkH2a_A
      apply intervalIntegral.integral_congr
      intro r hr
      rw [Set.uIcc_of_le hq0] at hr
      obtain ⟨hr0, hrq⟩ := hr
      have hlive : (r.toNNReal : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω := by
        have hle : (r.toNNReal : ℝ≥0∞) ≤ ENNReal.ofReal q :=
          ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hrq)
        exact lt_of_le_of_lt hle hlt
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr0, hrq.trans (hqt.trans htT)⟩
      have hZr : Z ω r = trkH2a_R N n hN0 hn ν hν ω r.toNNReal := (hω r hrT).2 hlive
      have hc := fun j => trkH2a_c_congr (φ := φ) (N := N) (E := E) (Z ω)
        (fun _ => trkH2a_R N n hN0 hn ν hν ω r.toNNReal) r hZr j
      have hlive' : live (trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω) r := hlive
      show (if live (trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω) r then
          trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t r.toNNReal ω else 0)
        = α * ∑ j : Fin n, inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) r j)
            (Gfun r (Z ω r j))
      rw [if_pos hlive', trkH2a_cQ_of_live hr0 (hrq.trans hqt) ω hlive]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc j, hZr]
    unfold trkH2_weight
    rw [hchi, one_mul, hZq, hA]
    unfold trkH2_extPhi
    rw [Real.exp_sub, Real.exp_neg]
    ring
  · rw [if_neg hlt]
    have hchi0 : trkH2_chi φ m N b M0 T E (Z ω) q = 0 := by
      by_cases hτ : q < trkH2_tau φ m N b M0 T E (Z ω)
      · exact absurd (((hω q hqT).1).mp (by unfold trkH2_chi; rw [if_pos hτ])) hlt
      · unfold trkH2_chi; rw [if_neg hτ]
    unfold trkH2_weight
    rw [hchi0, zero_mul, zero_mul]

end VPFPChaos.Tracking.H2.Close
