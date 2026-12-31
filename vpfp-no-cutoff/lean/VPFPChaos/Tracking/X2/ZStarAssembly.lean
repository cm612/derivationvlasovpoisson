module

public import VPFPChaos.Tracking.X2.ZStarMoment

/-!
# X2 `Z_*`: reduction to the canonical sample law and real-order `L^r` bound

This file supplies the last bookkeeping steps between the initial-phase integral
estimate `trkX2_Zstar_pow_lintegral_le` and the interface form
`trkX2ZMoments`:

* `trkX2_lintegral_sampleLaw_init`: integrals of functions of the initial
  positions under `sampleLaw` reduce to the `N`-fold product of `initialMeasure`;
* `trkX2_Zstar_pow_lintegral_sampleLaw_le`: the integer-power estimate under
  `sampleLaw`;
* `trkX2_Zstar_lpNorm_sampleLaw_le`: for every real `r ≥ 1`, `||Z_*||_{L^r}`
  under `sampleLaw` is bounded by an explicit constant depending only on the
  data and `r` (via `Nat.ceil r`).

Combining this with `IsData` closes the `Z_*` part of `trkX2ZMoments`; the
statement below keeps every density hypothesis explicit.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `Z_*` is measurable as a function of the initial positions. -/
lemma trkX2_measurable_Zstar {N : ℕ} (c : ℝ) :
    Measurable fun X : Fin N → Pos => trkX2_Zstar c N X := by
  classical
  have hfun : (fun X : Fin N → Pos => trkX2_Zstar c N X)
      = fun X : Fin N → Pos =>
          ∑ p : trkX2_Pairs N, trkX2_wpos c N (X p.1.1) (X p.1.2) := by
    funext X
    exact trkX2_Zstar_eq_sum_pairs c N X
  rw [hfun]
  apply Finset.measurable_sum
  intro p _
  exact trkX2_measurable_wpos_comp c N (measurable_pi_apply p.1.1) (measurable_pi_apply p.1.2)

/-- `Z_*^k` is measurable as a function of the initial positions. -/
lemma trkX2_measurable_Zstar_pow {N : ℕ} (c : ℝ) (k : ℕ) :
    Measurable fun X : Fin N → Pos => (trkX2_Zstar c N X) ^ k :=
  (trkX2_measurable_Zstar c).pow_const k

/-- Integrals depending only on initial positions under `sampleLaw` reduce to the
`N`-fold product of `initialMeasure`. -/
lemma trkX2_lintegral_sampleLaw_init {N : ℕ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W]
    {F : (Fin N → Pos) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω : Config N × Noise N, F (trkX2_initX ω) ∂(sampleLaw N fIn W)
      = ∫⁻ X : Config N, F (fun i => (X i).1)
          ∂(Measure.pi fun _ : Fin N => initialMeasure fIn) := by
  classical
  haveI hnoise : IsProbabilityMeasure (Measure.pi fun _ : Fin N => W) := inferInstance
  let g : Config N → ℝ≥0∞ := fun X => F (fun i => (X i).1)
  have hgm : Measurable g := by
    have hpos : Measurable fun X : Config N => (fun i : Fin N => (X i).1) := by
      apply measurable_pi_lambda
      intro i
      exact measurable_fst.comp (measurable_pi_apply i)
    exact hF.comp hpos
  have hfun : (fun ω : Config N × Noise N => F (trkX2_initX ω))
      = fun ω => g ω.1 := by
    funext ω
    rfl
  rw [hfun, sampleLaw]
  rw [lintegral_prod (fun p : Config N × Noise N => g p.1)
    (hgm.comp measurable_fst).aemeasurable]
  apply lintegral_congr
  intro X
  have hconst : (fun y : Noise N => g (X, y).1) = fun _ : Noise N => g X := by
    funext y
    rfl
  rw [hconst, lintegral_const]
  simp [g]

/-- Integer-power `Z_*` estimate under the canonical sample law. -/
theorem trkX2_Zstar_pow_lintegral_sampleLaw_le {fIn : Phase → ℝ} {C0 m κ c : ℝ}
    {N : ℕ} {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W]
    (hc : 0 < c) (hN : 2 ≤ N)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    (k : ℕ) :
    ∫⁻ ω : Config N × Noise N,
        (trkX2_Zstar c N (trkX2_initX ω)) ^ k
        ∂(sampleLaw N fIn W)
      ≤ ENNReal.ofReal
          ((max 1 (216 * C0 * trkX2_velInt κ * c ^ (3 / 2 : ℝ))) ^
            ((2 * k + 1) ^ 2)) *
        (trkX2_tupleCountConst k : ℝ≥0∞) := by
  classical
  rw [trkX2_lintegral_sampleLaw_init (fIn := fIn) (W := W)
    (F := fun X : Fin N → Pos => (trkX2_Zstar c N X) ^ k)
    (trkX2_measurable_Zstar_pow c k)]
  exact trkX2_Zstar_pow_lintegral_le hc hN hfm hnn hmass hC0 hm hκ hbound k

/-- Pointwise comparison of a real power with the next integer power. -/
lemma trkX2_rpow_le_one_add_nat_pow {r : ℝ} (hr : 1 ≤ r) (Z : ℝ≥0∞) :
    Z ^ r ≤ 1 + Z ^ (Nat.ceil r) := by
  by_cases hZ : Z ≤ 1
  · calc Z ^ r ≤ 1 := ENNReal.rpow_le_one hZ (by linarith)
      _ ≤ 1 + Z ^ (Nat.ceil r) := le_add_right le_rfl
  · push_neg at hZ
    have hceil : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
    calc Z ^ r ≤ Z ^ ((Nat.ceil r : ℕ) : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le hZ.le hceil
      _ = Z ^ (Nat.ceil r) := ENNReal.rpow_natCast Z (Nat.ceil r)
      _ ≤ 1 + Z ^ (Nat.ceil r) := le_add_left le_rfl

/-- **Real-order `L^r` bound for `Z_*` under `sampleLaw`.** For every real `r ≥ 1`,
`||Z_*||_{L^r}` is bounded by an explicit constant depending only on the data and
`r` (through `Nat.ceil r`). -/
theorem trkX2_Zstar_lpNorm_sampleLaw_le {fIn : Phase → ℝ} {C0 m κ c : ℝ}
    {N : ℕ} {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W]
    (hc : 0 < c) (hN : 2 ≤ N)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {r : ℝ} (hr : 1 ≤ r) :
    lpNorm (sampleLaw N fIn W) r
        (fun ω => trkX2_Zstar c N (trkX2_initX ω))
      ≤ ENNReal.ofReal
          ((((max 1 (216 * C0 * trkX2_velInt κ * c ^ (3 / 2 : ℝ))) ^
                ((2 * Nat.ceil r + 1) ^ 2)) *
              (trkX2_tupleCountConst (Nat.ceil r) : ℝ) + 1) ^
            (1 / r)) := by
  classical
  have hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hmass
  haveI hWprob : IsProbabilityMeasure (Measure.pi fun _ : Fin N => W) := inferInstance
  let P : Measure (Config N × Noise N) := sampleLaw N fIn W
  haveI hPprob : IsProbabilityMeasure P := by
    dsimp [P, sampleLaw]
    infer_instance
  let n : ℕ := Nat.ceil r
  let lam : ℝ := 216 * C0 * trkX2_velInt κ * c ^ (3 / 2 : ℝ)
  let A : ℝ := (max 1 lam) ^ ((2 * n + 1) ^ 2)
  let B : ℝ := A * (trkX2_tupleCountConst n : ℝ)
  have hlam : 0 ≤ lam := by
    have hv := trkX2_velInt_nonneg κ
    have hc32 : 0 ≤ c ^ (3 / 2 : ℝ) := Real.rpow_nonneg hc.le _
    have h216 : 0 ≤ 216 * C0 := by positivity
    positivity
  have hA0 : 0 ≤ A := by
    apply pow_nonneg
    exact le_trans zero_le_one (le_max_left _ _)
  have hB0 : 0 ≤ B := mul_nonneg hA0 (Nat.cast_nonneg _)
  have hn : ∀ ω : Config N × Noise N, 0 ≤ trkX2_Zstar c N (trkX2_initX ω) := fun _ => zero_le
  let Z : Config N × Noise N → ℝ≥0∞ := fun ω => trkX2_Zstar c N (trkX2_initX ω)
  have hpow_bound : ∫⁻ ω, (Z ω) ^ n ∂P ≤ ENNReal.ofReal B := by
    have h := trkX2_Zstar_pow_lintegral_sampleLaw_le (fIn := fIn) (C0 := C0)
      (m := m) (κ := κ) (c := c) (N := N) (W := W) hc hN hfm hnn hmass
      hC0 hm hκ hbound n
    have hB_eq : ENNReal.ofReal A * (trkX2_tupleCountConst n : ℝ≥0∞)
        = ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hA0]
    rw [hB_eq] at h
    simpa [Z, P] using h
  have hInt : ∫⁻ ω : Config N × Noise N, (Z ω) ^ r ∂P
      ≤ ENNReal.ofReal (B + 1) := by
    have hmono : ∫⁻ ω : Config N × Noise N, (Z ω) ^ r ∂P
        ≤ ∫⁻ ω : Config N × Noise N, (1 + (Z ω) ^ n) ∂P :=
      lintegral_mono fun ω => trkX2_rpow_le_one_add_nat_pow hr (Z ω)
    have hadd : ∫⁻ ω : Config N × Noise N, (1 + (Z ω) ^ n) ∂P
        = (1 : ℝ≥0∞) + ∫⁻ ω : Config N × Noise N, (Z ω) ^ n ∂P := by
      rw [lintegral_add_left (μ := P) (f := fun _ : Config N × Noise N => (1 : ℝ≥0∞))
        measurable_const]
      rw [lintegral_const]
      rw [measure_univ]
      simp
    calc ∫⁻ ω : Config N × Noise N, (Z ω) ^ r ∂P
        ≤ ∫⁻ ω : Config N × Noise N, (1 + (Z ω) ^ n) ∂P := hmono
      _ = (1 : ℝ≥0∞) + ∫⁻ ω : Config N × Noise N, (Z ω) ^ n ∂P := hadd
      _ ≤ 1 + ENNReal.ofReal B := by
          simpa [add_comm] using add_le_add_left hpow_bound 1
      _ = ENNReal.ofReal (B + 1) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hB0]
          congr 1
          ring
  unfold lpNorm
  calc (∫⁻ ω : Config N × Noise N, Z ω ^ r ∂P) ^ (1 / r)
      ≤ (ENNReal.ofReal (B + 1)) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hInt (by positivity)
    _ = ENNReal.ofReal ((B + 1) ^ (1 / r)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by positivity)]

end VPFPChaos.Tracking.X2
