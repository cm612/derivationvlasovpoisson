module

public import VPFPChaos.Tracking.X2.DstarParts
public import VPFPChaos.Tracking.X2.DstarQuantifiers
public import VPFPChaos.Tracking.X2.DRowEstimate

/-!
# X2: `D_*` assembly from six component bounds

This file defines the per-summand estimate contract `trkX2PartBound` and proves:

* `trkX2DstarAt_of_partBounds`: six component bounds at scales `c, L0` imply
  the `D_*` moment bound at the same scales.  The proof uses only the
  deterministic `lpNorm` assembly `trkX2_lpNorm_D_le_of_components` and keeps
  every speed/martingale hypothesis explicit inside the six part inputs;
* `trkX2Shared_of_partBounds`: shared-scale packaging into `trkX2Shared`;
* concrete instances for the two summands already proved elsewhere: summand 0
  (`1 + Z_*`) from `trkX2_Zstar_lpNorm_sampleLaw_le`, and summand 2 (maximal
  row) from `trkX2_maxRow_moment_le_L` under the explicit condition
  `1 ≤ N * R^2`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- Convert an `lpNorm` bound into the corresponding `r`-th moment bound. -/
lemma trkX2_lintegral_rpow_le_of_lpNorm_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {f : Ω → ℝ≥0∞} {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (h : lpNorm P r f ≤ ENNReal.ofReal B) :
    ∫⁻ ω, f ω ^ r ∂P ≤ ENNReal.ofReal (B ^ r) := by
  unfold lpNorm at h
  have hpow := ENNReal.rpow_le_rpow h hr.le
  have hleft : ((∫⁻ ω, f ω ^ r ∂P) ^ (1 / r)) ^ r = ∫⁻ ω, f ω ^ r ∂P := by
    rw [one_div]
    exact ENNReal.rpow_inv_rpow hr.ne' _
  have hright : (ENNReal.ofReal B) ^ r = ENNReal.ofReal (B ^ r) :=
    ENNReal.ofReal_rpow_of_nonneg hB hr.le
  rwa [hleft, hright] at hpow

/-- `r`-th moment bound for `1 + f` from an `r`-th moment bound for `f`
(probability measure, `r ≥ 1`, constant `4`). -/
lemma trkX2_lintegral_rpow_one_add_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} {r B : ℝ}
    (hr : 1 ≤ r) (hB : 0 ≤ B)
    (h : ∫⁻ ω, f ω ^ r ∂P ≤ ENNReal.ofReal (B ^ r)) :
    ∫⁻ ω, (1 + f ω) ^ r ∂P
      ≤ ENNReal.ofReal ((4 * max 1 B) ^ r) := by
  have hr0 : 0 ≤ r := by linarith
  have h2top : (2 : ℝ≥0∞) ^ r ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hr0 (by norm_num)
  have hpt : ∀ ω, (1 + f ω) ^ r
      ≤ (2 : ℝ≥0∞) ^ r * (1 + f ω ^ r) := by
    intro ω
    have h1 := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow (1 : ℝ≥0∞) (f ω) hr0
    simpa using h1
  have hint : ∫⁻ ω, (1 + f ω) ^ r ∂P
      ≤ (2 : ℝ≥0∞) ^ r * (1 + ∫⁻ ω, f ω ^ r ∂P) := by
    calc ∫⁻ ω, (1 + f ω) ^ r ∂P
        ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ r * (1 + f ω ^ r) ∂P := lintegral_mono hpt
      _ = (2 : ℝ≥0∞) ^ r * ∫⁻ ω, (1 + f ω ^ r) ∂P :=
          lintegral_const_mul' _ _ h2top
      _ = (2 : ℝ≥0∞) ^ r * (1 + ∫⁻ ω, f ω ^ r ∂P) := by
          rw [lintegral_add_left measurable_const (fun ω => f ω ^ r)]
          simp [measure_univ]
  set M : ℝ := max 1 B with hM
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hBM : B ≤ M := le_max_right _ _
  have h1M : 1 ≤ M ^ r := by
    have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hM1 hr0
    simpa using this
  have hBMpow : B ^ r ≤ M ^ r := Real.rpow_le_rpow hB hBM hr0
  have hsum : 1 + B ^ r ≤ 2 * M ^ r := by linarith
  have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr
    simpa using this
  have h2r2 : (2 : ℝ) ^ r * 2 ≤ (4 : ℝ) ^ r := by
    calc (2 : ℝ) ^ r * 2 ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left h2le (Real.rpow_nonneg (by norm_num) r)
      _ = ((2 : ℝ) * 2) ^ r := (Real.mul_rpow (by norm_num) (by norm_num)).symm
      _ = (4 : ℝ) ^ r := by norm_num
  have hmain : (2 : ℝ) ^ r * (1 + B ^ r) ≤ (4 * M) ^ r := by
    calc (2 : ℝ) ^ r * (1 + B ^ r)
        ≤ (2 : ℝ) ^ r * (2 * M ^ r) :=
          mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num) r)
      _ = ((2 : ℝ) ^ r * 2) * M ^ r := by ring
      _ ≤ (4 : ℝ) ^ r * M ^ r :=
          mul_le_mul_of_nonneg_right h2r2 (Real.rpow_nonneg hM0 r)
      _ = (4 * M) ^ r := (Real.mul_rpow (by norm_num) hM0).symm
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by
    simp
  have h2r_enn : (2 : ℝ≥0∞) ^ r = ENNReal.ofReal ((2 : ℝ) ^ r) := by
    rw [h2eq, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hr0]
  have hBpow_nn : 0 ≤ B ^ r := Real.rpow_nonneg hB r
  calc ∫⁻ ω, (1 + f ω) ^ r ∂P
      ≤ (2 : ℝ≥0∞) ^ r * (1 + ∫⁻ ω, f ω ^ r ∂P) := hint
    _ ≤ (2 : ℝ≥0∞) ^ r * (1 + ENNReal.ofReal (B ^ r)) := by
        gcongr
    _ = (2 : ℝ≥0∞) ^ r * ENNReal.ofReal (1 + B ^ r) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hBpow_nn]
    _ = ENNReal.ofReal ((2 : ℝ) ^ r * (1 + B ^ r)) := by
        rw [h2r_enn, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) r)]
    _ ≤ ENNReal.ofReal ((4 * max 1 B) ^ r) := by
        apply ENNReal.ofReal_le_ofReal
        simpa [hM] using hmain

/-- Per-summand estimate contract for the six summands of `trkX2_D`.  The constant
`C` may depend on `T, C0, m, κ, c, L0, r` but not on `N, ν` or the remaining data,
matching the quantifier order of `trkX2Dstar`. -/
def trkX2PartBound (T C0 m κ c L0 : ℝ) (i : Fin 6) : Prop :=
  0 < T → 3 < m → 0 < κ → ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
        (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        IsData T C0 m κ ν fIn W E γ →
        ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
          ∃ g : Config N × Noise N → ℝ≥0∞, Measurable g ∧
            (∀ᵐ ω ∂(sampleLaw N fIn W),
              trkX2_Dpart c T ν N γ Z i ω ≤ g ω) ∧
            ∫⁻ ω, (g ω) ^ r ∂(sampleLaw N fIn W)
              ≤ ENNReal.ofReal ((C * trkX2_L N) ^ r)

/-- Constructor for a part bound from a direct measurable moment estimate on the
summand itself (no separate majorant needed). -/
lemma trkX2PartBound_of_direct {T C0 m κ c L0 : ℝ} {i : Fin 6}
    (h : 0 < T → 3 < m → 0 < κ → ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          IsData T C0 m κ ν fIn W E γ →
          ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
            Measurable (fun ω => trkX2_Dpart c T ν N γ Z i ω) ∧
            ∫⁻ ω, (trkX2_Dpart c T ν N γ Z i ω) ^ r ∂(sampleLaw N fIn W)
              ≤ ENNReal.ofReal ((C * trkX2_L N) ^ r)) :
    trkX2PartBound T C0 m κ c L0 i := by
  intro hT hm hκ r hr
  obtain ⟨C, hC, hprop⟩ := h hT hm hκ r hr
  refine ⟨C, hC, ?_⟩
  intro N ν hN hRange fIn W E γ hData Z hSol
  obtain ⟨hmeas, hint⟩ := hprop N ν hN hRange fIn W E γ hData Z hSol
  exact ⟨fun ω => trkX2_Dpart c T ν N γ Z i ω, hmeas,
    Filter.Eventually.of_forall (fun _ => le_rfl), hint⟩

/-- **`D_*` assembly from six component bounds.** All six part bounds at the same
scales `c, L0` give `trkX2DstarAt` at those scales. -/
theorem trkX2DstarAt_of_partBounds {T C0 m κ c L0 : ℝ}
    (hparts : ∀ i : Fin 6, trkX2PartBound T C0 m κ c L0 i) :
    trkX2DstarAt T C0 m κ c L0 := by
  intro hT hm hκ r hr
  choose C hC using fun i : Fin 6 => hparts i hT hm hκ r hr
  have hCpos : ∀ i : Fin 6, 0 < C i := fun i => (hC i).1
  have hCprop : ∀ i : Fin 6, ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
        (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        IsData T C0 m κ ν fIn W E γ →
        ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
          ∃ g : Config N × Noise N → ℝ≥0∞, Measurable g ∧
            (∀ᵐ ω ∂(sampleLaw N fIn W),
              trkX2_Dpart c T ν N γ Z i ω ≤ g ω) ∧
            ∫⁻ ω, (g ω) ^ r ∂(sampleLaw N fIn W)
              ≤ ENNReal.ofReal ((C i * trkX2_L N) ^ r) :=
    fun i => (hC i).2
  have hsumpos : 0 < ∑ i : Fin 6, C i :=
    Finset.sum_pos (fun i _ => hCpos i) Finset.univ_nonempty
  refine ⟨6 * (∑ i : Fin 6, C i) + 1, by linarith, ?_⟩
  intro N ν hN hRange fIn W E γ hData Z hSol
  choose g hg using fun i : Fin 6 =>
    hCprop i N ν hN hRange fIn W E γ hData Z hSol
  have hgmeas : ∀ i : Fin 6, Measurable (g i) := fun i => (hg i).1
  have hgmaj : ∀ i : Fin 6, ∀ᵐ ω ∂(sampleLaw N fIn W),
      trkX2_Dpart c T ν N γ Z i ω ≤ g i ω := fun i => (hg i).2.1
  have hgint : ∀ i : Fin 6,
      ∫⁻ ω, (g i ω) ^ r ∂(sampleLaw N fIn W)
        ≤ ENNReal.ofReal ((C i * trkX2_L N) ^ r) := fun i => (hg i).2.2
  have hmaj : ∀ᵐ ω ∂(sampleLaw N fIn W),
      trkX2_D c T N ν γ Z ω ≤ ∑ i : Fin 6, g i ω := by
    have hall := Filter.eventually_all.mpr hgmaj
    filter_upwards [hall] with ω hω
    exact trkX2_D_le_sum_of_term_le hω
  have hbound := trkX2_lpNorm_D_le_of_components (N := N) (fIn := fIn)
    (W := W) (c := c) (T := T) (ν := ν) (γ := γ) (Z := Z) (r := r) hr
    hgmeas hmaj (fun i => (hCpos i).le) (trkX2_L_ge_one N) hgint
  refine hbound.trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hL : 1 ≤ trkX2_L N := trkX2_L_ge_one N
  nlinarith [hsumpos, hL]

/-- **Shared-scale packaging from six component bounds.** -/
theorem trkX2Shared_of_partBounds
    (hparts : ∀ T C0 m κ : ℝ, 0 < T → 3 < m → 0 < κ →
      ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧
        ∀ i : Fin 6, trkX2PartBound T C0 m κ c L0 i) :
    trkX2Shared := by
  apply trkX2Shared_of_DstarAt
  intro T C0 m κ hT hm hκ
  obtain ⟨c, hc, L0, hL0, hp⟩ := hparts T C0 m κ hT hm hκ
  exact ⟨c, hc, L0, hL0, trkX2DstarAt_of_partBounds hp⟩

/-- **Shared-scale theorem from the six component bounds, in `trkX2All` form.** -/
theorem trkX2All_of_partBounds
    (hparts : ∀ T C0 m κ : ℝ, 0 < T → 3 < m → 0 < κ →
      ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧
        ∀ i : Fin 6, trkX2PartBound T C0 m κ c L0 i) :
    trkX2All :=
  trkX2Shared_of_partBounds hparts

/-- Summand 0 (`1 + Z_*`) satisfies the per-part contract at every `c > 0`. -/
theorem trkX2PartBound_zero (T C0 m κ c L0 : ℝ) (hc : 0 < c) :
    trkX2PartBound T C0 m κ c L0 (0 : Fin 6) := by
  intro hT hm hκ r hr
  let n : ℕ := Nat.ceil r
  let lam : ℝ := 216 * C0 * trkX2_velInt κ * c ^ (3 / 2 : ℝ)
  let A : ℝ := (max 1 lam) ^ ((2 * n + 1) ^ 2)
  let B : ℝ := A * (trkX2_tupleCountConst n : ℝ)
  let BZ : ℝ := (B + 1) ^ (1 / r)
  let C : ℝ := 4 * max 1 BZ
  have hmax1 : (1 : ℝ) ≤ max 1 lam := le_max_left _ _
  have hA0 : 0 ≤ A := pow_nonneg (le_trans zero_le_one hmax1) _
  have hB0 : 0 ≤ B := mul_nonneg hA0 (Nat.cast_nonneg _)
  have hBZpos : 0 < BZ := by
    apply Real.rpow_pos_of_pos
    linarith
  have hCpos : 0 < C := by
    have : 1 ≤ max 1 BZ := le_max_left _ _
    nlinarith
  refine ⟨C, hCpos, ?_⟩
  intro N ν hN hRange fIn W E γ hData Z hSol
  have hWprob : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
  have hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hData.mass
  have hsample : IsProbabilityMeasure (sampleLaw N fIn W) := by
    unfold sampleLaw
    infer_instance
  have hC0 : 0 < C0 := trkX2_C0_pos hData.nonneg hData.mass hData.bound
  let g : Config N × Noise N → ℝ≥0∞ :=
    fun ω => 1 + trkX2_Zstar c N (trkX2_initX ω)
  have hgmeas : Measurable g :=
    measurable_const.add ((trkX2_measurable_Zstar (N := N) c).comp
      trkX2_measurable_initX)
  have hgmaj : ∀ᵐ ω ∂(sampleLaw N fIn W),
      trkX2_Dpart c T ν N γ Z (0 : Fin 6) ω ≤ g ω := by
    apply Filter.Eventually.of_forall
    intro ω
    simp [trkX2_Dpart, trkX2_Dterm0, g]
  have hZlp := trkX2_Zstar_lpNorm_sampleLaw_le (fIn := fIn) (C0 := C0)
    (m := m) (κ := κ) (c := c) (N := N) (W := W)
    hc hN hData.measurable hData.nonneg hData.mass hC0 hm hκ
    hData.bound hr
  have hZlp' : lpNorm (sampleLaw N fIn W) r
      (fun ω => trkX2_Zstar c N (trkX2_initX ω)) ≤ ENNReal.ofReal BZ := by
    simpa [BZ, B, A, lam, n] using hZlp
  have hZint : ∫⁻ ω, (trkX2_Zstar c N (trkX2_initX ω)) ^ r
      ∂(sampleLaw N fIn W) ≤ ENNReal.ofReal (BZ ^ r) :=
    trkX2_lintegral_rpow_le_of_lpNorm_le _ (by linarith) (le_of_lt hBZpos) hZlp'
  have hgint := trkX2_lintegral_rpow_one_add_le (P := sampleLaw N fIn W)
    (f := fun ω => trkX2_Zstar c N (trkX2_initX ω)) hr (le_of_lt hBZpos) hZint
  refine ⟨g, hgmeas, hgmaj, ?_⟩
  refine hgint.trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hL : 1 ≤ trkX2_L N := trkX2_L_ge_one N
  have hC0' : 0 ≤ C := le_of_lt hCpos
  have hCL : C ≤ C * trkX2_L N := by nlinarith [hC0', hL]
  have hpowle : C ^ r ≤ (C * trkX2_L N) ^ r :=
    Real.rpow_le_rpow hC0' hCL (by linarith : 0 ≤ r)
  simpa [C] using hpowle

end VPFPChaos.Tracking.X2
