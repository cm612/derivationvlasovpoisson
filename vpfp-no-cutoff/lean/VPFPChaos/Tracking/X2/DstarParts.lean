module

public import VPFPChaos.Tracking.X2.DstarAlgebra

/-!
# X2: the six summands of `D_*` and generic `lpNorm` comparisons

This file splits the definition of `trkX2_D` into its six named summands:

0. `1 + Z_*`;
1. the maximal initial component size;
2. the maximal row `N^{-1} ∑_{j : a_ij > R} a_ij^{-2}`;
3. the maximal reference speed;
4. the maximal absolute martingale of `sqrt (H_J)` before the `R/4` stop;
5. the maximal absolute martingale of `sqrt (1 + E)` up to `T`.

It proves the pointwise sum identity, the `Fin 6`-indexed form used by the
assembly theorem, and generic finite sum/max `lpNorm` comparisons in
`[0, ∞]`:
* `(∑ f_i)^r ≤ card^r ∑ f_i^r` for `r ≥ 1`;
* `(max f g)^r ≤ f^r + g^r` for `r ≥ 0`, and the corresponding `lpNorm`
  triangle inequalities;
* the sharper finite-sup bound `(s.sup' f)^r ≤ ∑ f_i^r`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- Summand 0 of `trkX2_D`: `1 + Z_*`. -/
noncomputable def trkX2_Dterm0 (c : ℝ) (N : ℕ) (ω : Config N × Noise N) : ℝ≥0∞ :=
  1 + trkX2_Zstar c N (trkX2_initX ω)

/-- Summand 1 of `trkX2_D`: the maximal initial component size. -/
noncomputable def trkX2_Dterm1 (c : ℝ) (N : ℕ) (ω : Config N × Noise N) : ℝ≥0∞ :=
  trkX2_maxCompSize (trkX2_R c N) (trkX2_initX ω)

/-- Summand 2 of `trkX2_D`: the maximal row. -/
noncomputable def trkX2_Dterm2 (c : ℝ) (N : ℕ) (ω : Config N × Noise N) : ℝ≥0∞ :=
  trkX2_maxRow (trkX2_R c N) N (trkX2_initX ω)

/-- Summand 3 of `trkX2_D`: the maximal reference speed. -/
noncomputable def trkX2_Dterm3 {N : ℕ} (T : ℝ)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (ω : Config N × Noise N) : ℝ≥0∞ :=
  trkX2_refSpeed T γ ω

/-- Summand 4 of `trkX2_D`: the maximal absolute martingale of `sqrt H_J` before
the `R/4` stop. -/
noncomputable def trkX2_Dterm4 (c T ν : ℝ) (N : ℕ)
    (Z : Config N × Noise N → ℝ → Config N) (ω : Config N × Noise N) : ℝ≥0∞ :=
  ⨆ i : Fin N, ⨆ t ∈ Icc (0 : ℝ) (trkX2_stop c T N Z ω),
    ENNReal.ofReal
      |trkX2_mart ν
        (fun z : Config N => Real.sqrt (trkX2_H N
          (trkX2_component (trkX2_R c N) (trkX2_initX ω) i) z)) (Z ω) t|

/-- Summand 5 of `trkX2_D`: the maximal absolute martingale of `sqrt (1 + E)`
up to `T`. -/
noncomputable def trkX2_Dterm5 (T ν : ℝ) (N : ℕ)
    (Z : Config N × Noise N → ℝ → Config N) (ω : Config N × Noise N) : ℝ≥0∞ :=
  ⨆ t ∈ Icc (0 : ℝ) T,
    ENNReal.ofReal
      |trkX2_mart ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) (Z ω) t|

/-- `trkX2_D` is the sum of its six named summands. -/
lemma trkX2_D_eq_sum_terms (c T ν : ℝ) (N : ℕ)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config N × Noise N → ℝ → Config N) (ω : Config N × Noise N) :
    trkX2_D c T N ν γ Z ω =
      trkX2_Dterm0 c N ω + trkX2_Dterm1 c N ω + trkX2_Dterm2 c N ω
        + trkX2_Dterm3 T γ ω + trkX2_Dterm4 c T ν N Z ω
        + trkX2_Dterm5 T ν N Z ω := by
  simp only [trkX2_D, trkX2_Dterm0, trkX2_Dterm1, trkX2_Dterm2, trkX2_Dterm3,
    trkX2_Dterm4, trkX2_Dterm5]

/-- The six summands indexed by `Fin 6`. -/
noncomputable def trkX2_Dpart (c T ν : ℝ) (N : ℕ)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config N × Noise N → ℝ → Config N) :
    Fin 6 → Config N × Noise N → ℝ≥0∞ :=
  ![trkX2_Dterm0 c N, trkX2_Dterm1 c N, trkX2_Dterm2 c N,
    trkX2_Dterm3 T γ, trkX2_Dterm4 c T ν N Z, trkX2_Dterm5 T ν N Z]

/-- `trkX2_D` as a `Fin 6` sum of the named summands. -/
lemma trkX2_D_eq_fin_sum (c T ν : ℝ) (N : ℕ)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config N × Noise N → ℝ → Config N) (ω : Config N × Noise N) :
    trkX2_D c T N ν γ Z ω = ∑ i : Fin 6, trkX2_Dpart c T ν N γ Z i ω := by
  rw [trkX2_D_eq_sum_terms]
  simp [trkX2_Dpart, Fin.sum_univ_six, add_assoc]

/-- Termwise domination of the six summands gives a.e. domination of `trkX2_D`. -/
lemma trkX2_D_le_sum_of_term_le {c T ν : ℝ} {N : ℕ}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {Z : Config N × Noise N → ℝ → Config N} {ω : Config N × Noise N}
    {g : Fin 6 → Config N × Noise N → ℝ≥0∞}
    (h : ∀ i : Fin 6, trkX2_Dpart c T ν N γ Z i ω ≤ g i ω) :
    trkX2_D c T N ν γ Z ω ≤ ∑ i : Fin 6, g i ω := by
  rw [trkX2_D_eq_fin_sum]
  exact Finset.sum_le_sum fun i _ => h i

/-- For `r ≥ 0`, the maximum of two nonnegative extended reals satisfies
`(max x y)^r ≤ x^r + y^r`. -/
lemma trkX2_rpow_max_le_add (x y : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (max x y) ^ r ≤ x ^ r + y ^ r := by
  rw [ENNReal.max_rpow hr]
  exact max_le (le_add_right le_rfl) (le_add_left le_rfl)

/-- Integrable form of `trkX2_rpow_max_le_add`. -/
lemma trkX2_lintegral_rpow_max_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    (hf : AEMeasurable f P) (_hg : AEMeasurable g P) :
    ∫⁻ ω, (max (f ω) (g ω)) ^ r ∂P
      ≤ ∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P := by
  calc ∫⁻ ω, (max (f ω) (g ω)) ^ r ∂P
      ≤ ∫⁻ ω, (f ω ^ r + g ω ^ r) ∂P :=
        lintegral_mono fun ω => trkX2_rpow_max_le_add (f ω) (g ω) hr
    _ = ∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P :=
        lintegral_add_left' (hf.pow_const r) (fun ω => g ω ^ r)

/-- `lpNorm` comparison for a pointwise maximum. -/
lemma trkX2_lpNorm_max_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ≥0∞} {r : ℝ} (hr : 1 ≤ r)
    (hf : AEMeasurable f P) (_hg : AEMeasurable g P) :
    lpNorm P r (fun ω => max (f ω) (g ω))
      ≤ lpNorm P r f + lpNorm P r g := by
  have hr0 : 0 ≤ r := by linarith
  have hint := trkX2_lintegral_rpow_max_le P hr0 hf _hg
  have hsub := ENNReal.rpow_add_le_add_rpow
    (∫⁻ ω, f ω ^ r ∂P) (∫⁻ ω, g ω ^ r ∂P)
    (by positivity : (0 : ℝ) ≤ 1 / r)
    (by
      rw [one_div]
      exact inv_le_one_of_one_le₀ hr)
  calc lpNorm P r (fun ω => max (f ω) (g ω))
      = (∫⁻ ω, (max (f ω) (g ω)) ^ r ∂P) ^ (1 / r) := rfl
    _ ≤ (∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ ≤ (∫⁻ ω, f ω ^ r ∂P) ^ (1 / r) + (∫⁻ ω, g ω ^ r ∂P) ^ (1 / r) := hsub
    _ = lpNorm P r f + lpNorm P r g := rfl

/-- `lpNorm` comparison for a pointwise sum (constant `2`). -/
lemma trkX2_lpNorm_add_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ≥0∞} {r : ℝ} (hr : 1 ≤ r)
    (hf : AEMeasurable f P) (_hg : AEMeasurable g P) :
    lpNorm P r (fun ω => f ω + g ω)
      ≤ 2 * (lpNorm P r f + lpNorm P r g) := by
  have hr0 : 0 ≤ r := by linarith
  have h2top : (2 : ℝ≥0∞) ^ r ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hr0 (by norm_num)
  have hpt : ∀ ω, (f ω + g ω) ^ r
      ≤ (2 : ℝ≥0∞) ^ r * (f ω ^ r + g ω ^ r) :=
    fun ω => ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow (f ω) (g ω) hr0
  have hint : ∫⁻ ω, (f ω + g ω) ^ r ∂P
      ≤ (2 : ℝ≥0∞) ^ r * (∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P) := by
    calc ∫⁻ ω, (f ω + g ω) ^ r ∂P
        ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ r * (f ω ^ r + g ω ^ r) ∂P := lintegral_mono hpt
      _ = (2 : ℝ≥0∞) ^ r * ∫⁻ ω, (f ω ^ r + g ω ^ r) ∂P :=
          lintegral_const_mul' _ _ h2top
      _ = (2 : ℝ≥0∞) ^ r * (∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P) := by
          rw [lintegral_add_left' (hf.pow_const r) (fun ω => g ω ^ r)]
  have h2inv : ((2 : ℝ≥0∞) ^ r) ^ (1 / r) = 2 := by
    rw [← ENNReal.rpow_mul]
    have hmul : r * (1 / r) = 1 := by field_simp
    rw [hmul, ENNReal.rpow_one]
  calc lpNorm P r (fun ω => f ω + g ω)
      = (∫⁻ ω, (f ω + g ω) ^ r ∂P) ^ (1 / r) := rfl
    _ ≤ ((2 : ℝ≥0∞) ^ r * (∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P)) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ((2 : ℝ≥0∞) ^ r) ^ (1 / r)
          * (∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P) ^ (1 / r) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = 2 * ((∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P) ^ (1 / r)) := by rw [h2inv]
    _ ≤ 2 * ((∫⁻ ω, f ω ^ r ∂P) ^ (1 / r) + (∫⁻ ω, g ω ^ r ∂P) ^ (1 / r)) := by
        gcongr
        exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity)
          (by rw [one_div]; exact inv_le_one_of_one_le₀ hr)
    _ = 2 * (lpNorm P r f + lpNorm P r g) := rfl

/-- Finite sum power comparison at the level of `lintegral`. -/
lemma trkX2_lintegral_rpow_finset_sum_le_card {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞)
    (hf : ∀ i ∈ s, AEMeasurable (f i) P) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ ω, (∑ i ∈ s, f i ω) ^ r ∂P
      ≤ (s.card : ℝ≥0∞) ^ r * ∑ i ∈ s, ∫⁻ ω, f i ω ^ r ∂P := by
  have hr0 : 0 ≤ r := by linarith
  have hcardtop : (s.card : ℝ≥0∞) ^ r ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hr0 (ENNReal.natCast_ne_top _)
  calc ∫⁻ ω, (∑ i ∈ s, f i ω) ^ r ∂P
      ≤ ∫⁻ ω, (s.card : ℝ≥0∞) ^ r * (∑ i ∈ s, f i ω ^ r) ∂P :=
        lintegral_mono fun ω => trkX2_rpow_sum_le_card s (fun i => f i ω) hr
    _ = (s.card : ℝ≥0∞) ^ r * ∫⁻ ω, (∑ i ∈ s, f i ω ^ r) ∂P :=
        lintegral_const_mul' _ _ hcardtop
    _ = (s.card : ℝ≥0∞) ^ r * ∑ i ∈ s, ∫⁻ ω, f i ω ^ r ∂P := by
        rw [lintegral_finsetSum' s (fun i hi => (hf i hi).pow_const r)]

/-- Finite supremum power comparison in `[0, ∞]`. -/
lemma trkX2_rpow_sup'_le_sum {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    (f : ι → ℝ≥0∞) {r : ℝ} (_hr : 0 ≤ r) :
    (s.sup' hne f) ^ r ≤ ∑ i ∈ s, (f i) ^ r := by
  obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_sup' hne f
  rw [hEq]
  exact Finset.single_le_sum (fun j _ => (zero_le : (0 : ℝ≥0∞) ≤ f j ^ r)) hi

/-- Finite supremum power comparison at the level of `lintegral`. -/
lemma trkX2_lintegral_rpow_sup'_le {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset ι) (hne : s.Nonempty) (f : ι → Ω → ℝ≥0∞)
    (hf : ∀ i ∈ s, AEMeasurable (f i) P) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ω, (s.sup' hne (fun i => f i ω)) ^ r ∂P
      ≤ ∑ i ∈ s, ∫⁻ ω, (f i ω) ^ r ∂P := by
  calc ∫⁻ ω, (s.sup' hne (fun i => f i ω)) ^ r ∂P
      ≤ ∫⁻ ω, (∑ i ∈ s, (f i ω) ^ r) ∂P :=
        lintegral_mono fun ω => trkX2_rpow_sup'_le_sum s hne (fun i => f i ω) hr
    _ = ∑ i ∈ s, ∫⁻ ω, (f i ω) ^ r ∂P :=
        lintegral_finsetSum' s (fun i hi => (hf i hi).pow_const r)

end VPFPChaos.Tracking.X2
