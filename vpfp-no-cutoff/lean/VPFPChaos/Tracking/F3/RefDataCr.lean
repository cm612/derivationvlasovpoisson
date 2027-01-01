module

public import VPFPChaos.Tracking.F3.CrBound
public import VPFPChaos.Tracking.RefData
public import VPFPChaos.Tracking.Kit.KitMisc

/-!
# Block F3: `RefData` versions of the `C_r` bound and conditional `cosh` iteration

The existing lemmas `trkF3_Cr_le_B` and `trkF3_Cr_iterate_cosh_of_volterra` in
`F3/CrBound.lean` are stated for `IsData`; their only use of the data hypothesis is
through `trkKit_sampleLaw_isProbability_of_isData`.  This file supplies the probability
bridge for `trkP3_RefData` and restates both lemmas for the repaired interface, without
touching the frozen proposition or the `C_r` definition.

Main declarations: `trkF3_sampleLaw_isProbability_of_refdata`,
`trkF3_Cr_le_B_ref`, `trkF3_Cr_iterate_cosh_of_volterra_ref`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal BigOperators

/-- `sampleLaw n fIn W` is a probability measure under `trkP3_RefData`. -/
lemma trkF3_sampleLaw_isProbability_of_refdata
    {T C0 m κ ν C₀' : ℝ} {N : ℕ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (h : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ) (n : ℕ) :
    IsProbabilityMeasure (sampleLaw n fIn W) :=
  trkKit_sampleLaw_isProbability h.measurable h.nonneg h.mass h.wiener.isProbabilityMeasure

/-- `C_r(t) ≤ B` for every `t ∈ [0,T]`, under the stopped-solution assumption. -/
lemma trkF3_Cr_le_B_ref
    {T C0 m κ ν b M0 : ℝ} {N n : ℕ} {φ : Pos → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hN : 2 ≤ N) (hnN : (n : ℝ) ≤ (N : ℝ))
    {C₀' : ℝ} (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t ≤
        ENNReal.ofReal (trkF1_B b N) := by
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  haveI : IsProbabilityMeasure P := trkF3_sampleLaw_isProbability_of_refdata hData n
  let B : ℝ := trkF1_B b N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL1 : 1 ≤ trkF1_L N := trkF3_L_ge_one N
  have hLpos : 0 < trkF1_L N := lt_of_lt_of_le zero_lt_one hL1
  have hapos : 0 < trkF1_a N := trkF3_a_pos N hN
  have hrpos : 0 < trkF3_r N := by
    unfold trkF3_r
    exact Real.rpow_pos_of_pos hLpos _
  have hBpos : 0 < B := by
    dsimp [B]
    unfold trkF1_B
    positivity
  intro t ht
  let g : Config n × Noise n → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (trkF1_chi φ m N b M0 T E (Z ω) t) *
      trkF3_ellNorm N (trkF3_r N) (fun i : Fin n =>
        ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t i‖)
  have hg_le : ∀ᵐ ω ∂P, (g ω) ^ (trkF3_r N) ≤ ENNReal.ofReal (B ^ (trkF3_r N)) := by
    filter_upwards [hZ] with ω hsol
    have hbound : t < trkF1_tau φ m N b M0 T E (Z ω) →
        ∀ i : Fin n, ‖trkF1_c φ (trkF1_a N) N E (Z ω) t i‖ < B := by
      intro htτ
      have hnot := trkF3_bad_false_of_lt_tau (φ := φ) (m := m) (N := N) (b := b)
        (M0 := M0) (T := T) (E := E) (Z := Z ω) htτ ht.1 ht.2
      unfold trkF1_bad at hnot
      push_neg at hnot
      exact fun i => hnot.1 i
    have hle := trkF3_Cr_integrand_le_B (φ := φ) (m := m) (N := N) (n := n)
      (b := b) (M0 := M0) (T := T) (E := E) (Z := Z ω) (t := t) (B := B)
      hN hnN hBpos.le hbound
    calc (g ω) ^ (trkF3_r N)
        ≤ (ENNReal.ofReal B) ^ (trkF3_r N) := ENNReal.rpow_le_rpow hle hrpos.le
      _ = ENNReal.ofReal (B ^ (trkF3_r N)) :=
          ENNReal.ofReal_rpow_of_nonneg hBpos.le hrpos.le
  have hlint_le : ∫⁻ ω, (g ω) ^ (trkF3_r N) ∂P ≤
      ∫⁻ _ω : Config n × Noise n, ENNReal.ofReal (B ^ (trkF3_r N)) ∂P :=
    lintegral_mono_ae hg_le
  have hconst : ∫⁻ _ω : Config n × Noise n, ENNReal.ofReal (B ^ (trkF3_r N)) ∂P =
      ENNReal.ofReal (B ^ (trkF3_r N)) := by
    rw [lintegral_const, measure_univ]
    simp
  unfold trkF3_Cr
  calc (∫⁻ ω, (ENNReal.ofReal (trkF1_chi φ m N b M0 T E (Z ω) t) *
          trkF3_ellNorm N (trkF3_r N) (fun i : Fin n =>
            ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t i‖)) ^
          (trkF3_r N) ∂P) ^ (1 / trkF3_r N)
      = (∫⁻ ω, (g ω) ^ (trkF3_r N) ∂P) ^ (1 / trkF3_r N) := rfl
    _ ≤ (ENNReal.ofReal (B ^ (trkF3_r N))) ^ (1 / trkF3_r N) := by
        rw [← hconst]
        exact ENNReal.rpow_le_rpow hlint_le (one_div_pos.mpr hrpos).le
    _ = ENNReal.ofReal B := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hBpos.le hrpos.le]
        simpa [one_div] using ENNReal.rpow_rpow_inv hrpos.ne' (ENNReal.ofReal B)

/-- Conditional iteration conjunct: the Volterra inequality implies the
`cosh` bound for `C_r`, with the exact constant `A = C a L` and exponent
`CT √r` provided `CT ≥ √C T`. -/
theorem trkF3_Cr_iterate_cosh_of_volterra_ref
    {T C0 m κ ν b M0 C CT : ℝ} {N n : ℕ} {φ : Pos → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hN : 2 ≤ N) (hnN : (n : ℝ) ≤ (N : ℝ))
    {C₀' : ℝ} (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω))
    (hC : 0 < C) (hCT : 0 < CT) (hCTge : Real.sqrt C * T ≤ CT)
    (hvol : ∀ t ∈ Set.Icc (0 : ℝ) T,
      trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t ≤
        ENNReal.ofReal (C * trkF1_a N * trkF1_L N) +
          ENNReal.ofReal (C * trkF3_r N) *
            trkF3_op (fun s => trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) s) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t ≤
        ENNReal.ofReal (C * trkF1_a N * trkF1_L N *
          Real.cosh (CT * Real.sqrt (trkF3_r N))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL1 : 1 ≤ trkF1_L N := trkF3_L_ge_one N
  have hLpos : 0 < trkF1_L N := lt_of_lt_of_le zero_lt_one hL1
  have hapos : 0 < trkF1_a N := trkF3_a_pos N hN
  have hrpos : 0 < trkF3_r N := by
    unfold trkF3_r
    exact Real.rpow_pos_of_pos hLpos _
  have hBpos : 0 < trkF1_B b N := by
    unfold trkF1_B
    positivity
  let A : ℝ := C * trkF1_a N * trkF1_L N
  let K : ℝ := C * trkF3_r N
  let M : ℝ := trkF1_B b N
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hM : 0 ≤ M := hBpos.le
  have hfin : ∀ s ∈ Set.Icc (0 : ℝ) T,
      trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) s ≤ ENNReal.ofReal M := by
    intro s hs
    exact trkF3_Cr_le_B_ref (φ := φ) (m := m) (N := N) (n := n) (b := b) (M0 := M0)
      (T := T) (E := E) hN hnN hData hZ s hs
  have hiter := trkF3_volterra_cosh_bound (T := T) (A := A) (K := K) (M := M)
    hA hK hM hfin (by
      intro s hs
      simpa [A, K] using hvol s hs)
  intro t ht
  refine (hiter t ht).trans ?_
  have hsqrtr : 0 ≤ Real.sqrt (trkF3_r N) := Real.sqrt_nonneg _
  have hsqrtC : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
  have harg_nonneg : 0 ≤ Real.sqrt K * t :=
    mul_nonneg (Real.sqrt_nonneg K) ht.1
  have htarget_nonneg : 0 ≤ CT * Real.sqrt (trkF3_r N) :=
    mul_nonneg hCT.le hsqrtr
  have harg_le : Real.sqrt K * t ≤ CT * Real.sqrt (trkF3_r N) := by
    dsimp [K]
    rw [Real.sqrt_mul hC.le]
    calc Real.sqrt C * Real.sqrt (trkF3_r N) * t
        = (Real.sqrt C * t) * Real.sqrt (trkF3_r N) := by ring
      _ ≤ CT * Real.sqrt (trkF3_r N) := by
          refine mul_le_mul_of_nonneg_right ?_ hsqrtr
          exact le_trans (mul_le_mul_of_nonneg_left ht.2 hsqrtC) hCTge
  have hcosh_le : Real.cosh (Real.sqrt K * t) ≤
      Real.cosh (CT * Real.sqrt (trkF3_r N)) := by
    exact trkF3_cosh_le_cosh_of_nonneg harg_nonneg harg_le
  have hAcosh := mul_le_mul_of_nonneg_left hcosh_le hA
  dsimp [A] at hAcosh ⊢
  exact ENNReal.ofReal_le_ofReal hAcosh



/-- Conditional iteration conjunct: the Volterra inequality implies the
`cosh` bound for `C_r`, with the exact constant `A = C a L` and exponent
`CT √r` provided `CT ≥ √C T`. -/
theorem trkF3_Cr_iterate_cosh_of_volterra_ref_add
    {T C0 m κ ν b M0 C CT D : ℝ} {N n : ℕ} {φ : Pos → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hN : 2 ≤ N) (hnN : (n : ℝ) ≤ (N : ℝ))
    {C₀' : ℝ} (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω))
    (hC : 0 < C) (hD : 0 ≤ D) (hCT : 0 < CT) (hCTge : Real.sqrt C * T ≤ CT)
    (hvol : ∀ t ∈ Set.Icc (0 : ℝ) T,
      trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t ≤
        ENNReal.ofReal (C * trkF1_a N * trkF1_L N + D) +
          ENNReal.ofReal (C * trkF3_r N) *
            trkF3_op (fun s => trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) s) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t ≤
        ENNReal.ofReal ((C * trkF1_a N * trkF1_L N + D) *
          Real.cosh (CT * Real.sqrt (trkF3_r N))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL1 : 1 ≤ trkF1_L N := trkF3_L_ge_one N
  have hLpos : 0 < trkF1_L N := lt_of_lt_of_le zero_lt_one hL1
  have hapos : 0 < trkF1_a N := trkF3_a_pos N hN
  have hrpos : 0 < trkF3_r N := by
    unfold trkF3_r
    exact Real.rpow_pos_of_pos hLpos _
  have hBpos : 0 < trkF1_B b N := by
    unfold trkF1_B
    positivity
  let A : ℝ := C * trkF1_a N * trkF1_L N + D
  let K : ℝ := C * trkF3_r N
  let M : ℝ := trkF1_B b N
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hM : 0 ≤ M := hBpos.le
  have hfin : ∀ s ∈ Set.Icc (0 : ℝ) T,
      trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) s ≤ ENNReal.ofReal M := by
    intro s hs
    exact trkF3_Cr_le_B_ref (φ := φ) (m := m) (N := N) (n := n) (b := b) (M0 := M0)
      (T := T) (E := E) hN hnN hData hZ s hs
  have hiter := trkF3_volterra_cosh_bound (T := T) (A := A) (K := K) (M := M)
    hA hK hM hfin (by
      intro s hs
      simpa [A, K] using hvol s hs)
  intro t ht
  refine (hiter t ht).trans ?_
  have hsqrtr : 0 ≤ Real.sqrt (trkF3_r N) := Real.sqrt_nonneg _
  have hsqrtC : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
  have harg_nonneg : 0 ≤ Real.sqrt K * t :=
    mul_nonneg (Real.sqrt_nonneg K) ht.1
  have htarget_nonneg : 0 ≤ CT * Real.sqrt (trkF3_r N) :=
    mul_nonneg hCT.le hsqrtr
  have harg_le : Real.sqrt K * t ≤ CT * Real.sqrt (trkF3_r N) := by
    dsimp [K]
    rw [Real.sqrt_mul hC.le]
    calc Real.sqrt C * Real.sqrt (trkF3_r N) * t
        = (Real.sqrt C * t) * Real.sqrt (trkF3_r N) := by ring
      _ ≤ CT * Real.sqrt (trkF3_r N) := by
          refine mul_le_mul_of_nonneg_right ?_ hsqrtr
          exact le_trans (mul_le_mul_of_nonneg_left ht.2 hsqrtC) hCTge
  have hcosh_le : Real.cosh (Real.sqrt K * t) ≤
      Real.cosh (CT * Real.sqrt (trkF3_r N)) := by
    exact trkF3_cosh_le_cosh_of_nonneg harg_nonneg harg_le
  have hAcosh := mul_le_mul_of_nonneg_left hcosh_le hA
  dsimp [A] at hAcosh ⊢
  exact ENNReal.ofReal_le_ofReal hAcosh



end VPFPChaos.Tracking.F3
