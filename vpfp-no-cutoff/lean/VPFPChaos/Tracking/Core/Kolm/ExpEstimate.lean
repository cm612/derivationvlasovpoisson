module

public import VPFPChaos.Tracking.Core.Kolm.ExpPointwise
public import VPFPChaos.Tracking.Core.Kolm.ExpMaj
public import VPFPChaos.Tracking.Core.Kolm.ExpLop
public import VPFPChaos.Tracking.Core.Kolm.FlowMeas

/-!
# The one-step generator estimate, integrated over the Wiener measure

For `0 ≤ s`, `0 < h ≤ 1`, `s + h ≤ T` the expectation of `g(Φ_{s,s+h}(z))` differs from
`g z + h · Lop g z` by at most `Cb · h^{3/2}`, where `Cb` depends only on the bounds
`K, β, C₁, ν` (not on `s`, `h` or `g` beyond `K`).  The proof integrates the pointwise estimate
`trkCK_pointwise` and identifies the Gaussian mean of the kick polynomial (`trkCK_Fy_integral`).
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory ProbabilityTheory VPFPChaos.Dynkin VPFPChaos.Tracking.S2
open scoped NNReal
open Set

/-- The constant of the one-step estimate. -/
noncomputable def trkCK_Cb (ν K β C1 : ℝ) : ℝ :=
  trkCK_a1 K β C1 * (Real.sqrt (2 * ν) ^ 3 * trkCK_cstd 3)
    + trkCK_a2 K β C1 * (Real.sqrt (2 * ν) ^ 2 * trkCK_cstd 2)
    + trkCK_a3 K β C1 * (Real.sqrt (2 * ν) ^ 2 * trkCK_cstd 2)
    + trkCK_a4 K β C1 * (Real.sqrt (2 * ν) ^ 3 * trkCK_cstd 3)
    + trkCK_a5 K β C1 * (Real.sqrt (2 * ν) ^ 1 * trkCK_cstd 1)
    + trkCK_a6 K β C1 + K * β ^ 2 / 2

lemma trkCK_a_nonneg {K β C1 : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β) (hC1 : 0 ≤ C1) :
    0 ≤ trkCK_a1 K β C1 ∧ 0 ≤ trkCK_a2 K β C1 ∧ 0 ≤ trkCK_a3 K β C1 ∧
      0 ≤ trkCK_a4 K β C1 ∧ 0 ≤ trkCK_a5 K β C1 ∧ 0 ≤ trkCK_a6 K β C1 := by
  have hKC : 0 ≤ K * C1 := mul_nonneg hK hC1
  have hKCb : 0 ≤ K * C1 * β := mul_nonneg hKC hβ
  have hA : 0 ≤ 8 / 3 * K * (1 + β + C1) ^ 3 :=
    mul_nonneg (mul_nonneg (by norm_num) hK) (pow_nonneg (by linarith) 3)
  have h23 : 0 ≤ 2 / 3 * K * C1 := mul_nonneg (mul_nonneg (by norm_num) hK) hC1
  have hK2 : 0 ≤ K * C1 ^ 2 := mul_nonneg hK (sq_nonneg C1)
  refine ⟨add_nonneg hA (div_nonneg hKC (by norm_num)), div_nonneg hKC (by norm_num),
    add_nonneg (div_nonneg hKC (by norm_num)) hK2, hA, add_nonneg hKC hKCb, ?_⟩
  unfold trkCK_a6
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hA h23) hKCb) hKC) hK2

lemma trkCK_Cb_nonneg {ν K β C1 : ℝ} (hν : 0 ≤ ν) (hK : 0 ≤ K) (hβ : 0 ≤ β) (hC1 : 0 ≤ C1) :
    0 ≤ trkCK_Cb ν K β C1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := trkCK_a_nonneg hK hβ hC1
  have hs2 : ∀ q : ℝ, 0 ≤ Real.sqrt (2 * ν) ^ 2 * trkCK_cstd q := fun q =>
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg (2 * ν)) 2) (trkCK_cstd_nonneg q)
  have hs3 : 0 ≤ Real.sqrt (2 * ν) ^ 3 * trkCK_cstd 3 :=
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg (2 * ν)) 3) (trkCK_cstd_nonneg 3)
  have hs1 : 0 ≤ Real.sqrt (2 * ν) ^ 1 * trkCK_cstd 1 :=
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg (2 * ν)) 1) (trkCK_cstd_nonneg 1)
  have c6 : 0 ≤ K * β ^ 2 / 2 := div_nonneg (mul_nonneg hK (sq_nonneg β)) (by norm_num)
  unfold trkCK_Cb
  have c1 := mul_nonneg a1 hs3
  have c2 := mul_nonneg a2 (hs2 2)
  have c3 := mul_nonneg a3 (hs2 2)
  have c4 := mul_nonneg a4 hs3
  have c5 := mul_nonneg a5 hs1
  linarith

/-- Continuity of the one-step flow map in the Wiener path, for a fixed initial phase. -/
lemma trkCK_Phi_cont {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hField : trkS2_FieldData T C₀ E)
    (hT : 0 < T) (hν : 0 ≤ ν) (hν1 : ν ≤ 1) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hsT : s + h ≤ T) (z : Pos × Pos) :
    Continuous (fun w : C(ℝ≥0, Pos) => trkS2_flowMap hField hT.le hν w s (s + h) z) := by
  have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs, by linarith⟩
  have ht' : s + h ∈ Icc s T := ⟨by linarith, hsT⟩
  have hc := trkCK_flowMap_continuous hField hT hν hν1 hs' ht'
  have hpair : Continuous (fun w : C(ℝ≥0, Pos) => (w, z)) := continuous_id.prodMk continuous_const
  have key := Continuous.comp (g := fun q : C(ℝ≥0, Pos) × Phase =>
    trkS2_flowMap hField hT.le hν q.1 s (s + h) q.2) hc hpair
  exact key

/-- A bounded continuous function of the Wiener path is integrable. -/
lemma trkCK_comp_integrable {W : Measure C(ℝ≥0, Pos)} [IsFiniteMeasure W]
    {Φ : C(ℝ≥0, Pos) → Pos × Pos} (hΦ : Continuous Φ) {g : Pos × Pos → ℝ} (hg : Continuous g)
    {K : ℝ} (hK : ∀ y, |g y| ≤ K) : Integrable (fun w => g (Φ w)) W :=
  Integrable.of_bound (hg.comp hΦ).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hK _)

/-- Integral of a difference against a constant, for a probability measure. -/
lemma trkCK_split_integral {α : Type*} [MeasurableSpace α] {W : Measure α}
    [IsProbabilityMeasure W] {Ψ F : α → ℝ} (c : ℝ) (hΨ : Integrable Ψ W) (hF : Integrable F W) :
    ∫ w, (Ψ w - c - F w) ∂W = (∫ w, Ψ w ∂W) - c - ∫ w, F w ∂W := by
  have h1 : Integrable (fun w => Ψ w - c) W := hΨ.sub (integrable_const c)
  have e1 : ∫ w, (Ψ w - c - F w) ∂W = (∫ w, (Ψ w - c) ∂W) - ∫ w, F w ∂W := integral_sub h1 hF
  have e2 : ∫ w, (Ψ w - c) ∂W = (∫ w, Ψ w ∂W) - c := by
    rw [integral_sub hΨ (integrable_const c), integral_const, probReal_univ, one_smul]
  rw [e1, e2]

/-- Real-number bookkeeping for the one-step estimate. -/
lemma trkCK_combine {X gz hL Bt IG Mv Cp q : ℝ} (hsplit : IG = X - gz - (hL + Bt))
    (hG : ‖IG‖ ≤ Mv) (hM : Mv ≤ Cp - q) (hB : |Bt| ≤ q) : |X - gz - hL| ≤ Cp := by
  have e : X - gz - hL = IG + Bt := by rw [hsplit]; ring
  have hIG : |IG| ≤ Mv := by rw [← Real.norm_eq_abs]; exact hG
  rw [e]
  have := abs_add_le IG Bt
  linarith

/-- The one-step generator estimate, integrated against the Wiener measure. -/
theorem trkCK_estimate {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν : 0 ≤ ν)
    (hν1 : ν ≤ 1) {M : ℝ}
    (hM : ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ 1 (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    (hS : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) {K : ℝ} (hK : 0 ≤ K)
    {g : Pos × Pos → ℝ} (hg : ContDiff ℝ 3 g)
    (hg1 : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ y : Pos × Pos, ‖iteratedFDeriv ℝ j g y‖ ≤ K)
    (hg0 : ∀ y : Pos × Pos, |g y| ≤ K) (z : Pos × Pos) {β C1 : ℝ} (hβ0 : 0 ≤ β) (hC10 : 0 ≤ C1)
    (hC1 : C₀ + M * (1 + ‖z.2‖ + C₀) + (1 + M) ≤ C1) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (hh1 : h ≤ 1) (hsT : s + h ≤ T) (hβ : ‖((z.2 : Pos), E s z.1)‖ ≤ β) :
    |(∫ w : C(ℝ≥0, Pos), g (trkS2_flowMap hField hT.le hν w s (s + h) z) ∂W)
        - g z - h * trkCK_Lop E ν s g z| ≤ trkCK_Cb ν K β C1 * h ^ ((3 : ℝ) / 2) := by
  haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have hGphi : Integrable (fun w : C(ℝ≥0, Pos) => g (trkS2_flowMap hField hT.le hν w s (s + h) z)) W :=
    trkCK_comp_integrable (trkCK_Phi_cont hField hT hν hν1 hs hh.le hsT z) hg.continuous hg0
  have hFy_int : Integrable (fun w : C(ℝ≥0, Pos) => trkCK_Fy g z E ν s h (trkCK_incr s h w)) W :=
    trkCK_incr_integrable hW hs hh.le (trkCK_Fy_continuous g z E ν s h)
      (trkCK_Fy_integrable g z E ν s h hh.le)
  have hFyint : ∫ w : C(ℝ≥0, Pos), trkCK_Fy g z E ν s h (trkCK_incr s h w) ∂W =
      h * trkCK_Lop E ν s g z + (h ^ 2 / 2) *
        trkCK_bil (iteratedFDeriv ℝ 2 g z) (z.2, E s z.1) (z.2, E s z.1) := by
    rw [trkCK_incr_integral hW hs hh.le (trkCK_Fy_continuous g z E ν s h)]
    exact trkCK_Fy_integral hν hg z hh.le
  have hsplit := trkCK_split_integral (g z) hGphi hFy_int
  rw [hFyint] at hsplit
  have hMaj_int := trkCK_maj_integrable hν hW hs hh (trkCK_a1 K β C1) (trkCK_a2 K β C1)
    (trkCK_a3 K β C1) (trkCK_a4 K β C1) (trkCK_a5 K β C1) (trkCK_a6 K β C1)
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := trkCK_a_nonneg hK hβ0 hC10
  have hMajb := trkCK_maj_int hν hW hs hh hh1 (trkCK_a1 K β C1) (trkCK_a2 K β C1)
    (trkCK_a3 K β C1) (trkCK_a4 K β C1) (trkCK_a5 K β C1) (trkCK_a6 K β C1) n1 n2 n3 n4 n5 n6
  have hnorm := norm_integral_le_of_norm_le hMaj_int (Filter.Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs]
    exact trkCK_pointwise hField hT hν hM hS hK hg hg1 z w hs hh hh1 hsT hβ0 hC10 hβ hC1)
  have hM2 : ‖iteratedFDeriv ℝ 2 g z‖ ≤ K := hg1 2 (by norm_num) (by norm_num) z
  have hb0 : 0 ≤ ‖((z.2 : Pos), E s z.1)‖ := norm_nonneg _
  have hBb : ‖trkCK_bil (iteratedFDeriv ℝ 2 g z) (z.2, E s z.1) (z.2, E s z.1)‖ ≤ K * β ^ 2 := by
    have h1 := trkCK_bil_le hM2 (z.2, E s z.1) (z.2, E s z.1)
    calc _ ≤ K * ‖((z.2 : Pos), E s z.1)‖ * ‖((z.2 : Pos), E s z.1)‖ := h1
      _ ≤ K * β * β := mul_le_mul (mul_le_mul_of_nonneg_left hβ hK) hβ hb0 (mul_nonneg hK hβ0)
      _ = K * β ^ 2 := by ring
  have hh2 : h ^ 2 ≤ h ^ ((3 : ℝ) / 2) := by
    have := trkCK_pow_le_three_halves hh hh1 (by norm_num : (3 : ℝ) / 2 ≤ 2)
    rwa [trkCK_rp2] at this
  have hBt : |(h ^ 2 / 2) * trkCK_bil (iteratedFDeriv ℝ 2 g z) (z.2, E s z.1) (z.2, E s z.1)|
      ≤ (K * β ^ 2 / 2) * h ^ ((3 : ℝ) / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 2 / 2), ← Real.norm_eq_abs]
    have e1 := mul_le_mul_of_nonneg_left hBb (by positivity : (0 : ℝ) ≤ h ^ 2 / 2)
    have e3 : (K * β ^ 2 / 2) * h ^ 2 ≤ (K * β ^ 2 / 2) * h ^ ((3 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hh2 (div_nonneg (mul_nonneg hK (sq_nonneg β)) (by norm_num))
    have e2 : h ^ 2 / 2 * (K * β ^ 2) = (K * β ^ 2 / 2) * h ^ 2 := by ring
    rw [e2] at e1
    exact e1.trans e3
  exact trkCK_combine hsplit hnorm (hMajb.trans (le_of_eq (by unfold trkCK_Cb; ring))) hBt

end VPFPChaos.Tracking.Core
