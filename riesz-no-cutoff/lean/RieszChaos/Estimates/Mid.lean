module

public import RieszChaos.Estimates.Micro
public import RieszChaos.Infra.Asymptotics

/-!
# Velocity translation at intermediate scales (`lem:mid`)

This module states Lemma 8 (`lem:mid`, `eq:mid0`–`eq:mid3`) of
`Coulomb-subcritical-rev1.tex`, TeX 983–1028 and the quantities defined at
1042–1044, 1145–1152 and 1221–1225.  `MidScaleData` has one field for every
power-scale and smallness relation, and the loss `H` is an explicit sequence.

The source is the actual separately centred shell kernel `b_{s,r}` built from
`K_r = K(χ(|·|/r)-χ(2|·|/r))`.  The correction is permutation symmetric,
measurable and differentiable along the true particle flow.  All estimates
are uniform in `s ∈ [0,T]`, expressed by eventual inequalities rather than
by a real supremum that could totalize an unbounded value.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos

/-! ## Power scales and their derived quantities -/

/-- A sequence which is a power of `N` up to bounded factors, eventually. -/
def IsPowerScale (A : ℕ → ℝ) : Prop :=
  ∃ (p C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ N : ℕ in atTop,
    C₁ * lengthScale p N ≤ A N ∧ A N ≤ C₂ * lengthScale p N

/-- Every exact `lengthScale` is a power scale, with unit comparison
constants. -/
theorem isPowerScale_lengthScale (p : ℝ) : IsPowerScale (lengthScale p) := by
  refine ⟨p, 1, 1, zero_lt_one, zero_lt_one, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp

/-- The raw sequences in the translation lemma. -/
structure MidScales where
  d : ℝ
  r : ℕ → ℝ
  h : ℕ → ℝ
  c : ℕ → ℝ
  B : ℕ → ℝ
  L : ℕ → ℝ
  e : ℕ → ℝ
  nu : ℕ → ℝ
  H : ℕ → ℝ

/-- `D = h²r^d`. -/
noncomputable def midD (sc : MidScales) (N : ℕ) : ℝ :=
  sc.h N ^ 2 * sc.r N ^ sc.d

/-- `G = h^{3/2}r^{-1+d}`. -/
noncomputable def midG (sc : MidScales) (N : ℕ) : ℝ :=
  sc.h N ^ ((3 : ℝ) / 2) * sc.r N ^ (-1 + sc.d)

/-- `M₁ = (h/r)D`. -/
noncomputable def midM1 (sc : MidScales) (N : ℕ) : ℝ :=
  (sc.h N / sc.r N) * midD sc N

/-- `M₂ = (h/r)G`. -/
noncomputable def midM2 (sc : MidScales) (N : ℕ) : ℝ :=
  (sc.h N / sc.r N) * midG sc N

/-- `C₁ = LB^{1+d}`. -/
noncomputable def midC1 (sc : MidScales) (N : ℕ) : ℝ :=
  sc.L N * sc.B N ^ (1 + sc.d)

/-- `C₂ = √L B^d`. -/
noncomputable def midC2 (sc : MidScales) (N : ℕ) : ℝ :=
  Real.sqrt (sc.L N) * sc.B N ^ sc.d

/-- `X = C₂²h/(Nr)`. -/
noncomputable def midX (sc : MidScales) (N : ℕ) : ℝ :=
  midC2 sc N ^ 2 * sc.h N / ((N : ℝ) * sc.r N)

/-- `κ = e^{-1/2+d}`. -/
noncomputable def midKappa (sc : MidScales) (N : ℕ) : ℝ :=
  sc.e N ^ (-(1 : ℝ) / 2 + sc.d)

/-- The quantity `U` defined at TeX 1145–1152. -/
noncomputable def midU (sc : MidScales) (N : ℕ) : ℝ :=
  midG sc N * midC2 sc N / (Real.sqrt (N : ℝ) * sc.L N) +
    Real.sqrt (sc.h N) * sc.r N ^ sc.d * sc.L N * sc.B N ^ sc.d +
    (midM2 sc N / (N : ℝ) + midM1 sc N / Real.sqrt (N : ℝ)) *
      sc.B N ^ (2 * sc.d)

/-- The two entries of `eq:mid1` (TeX 1042–1044). -/
noncomputable def mid1First (sc : MidScales) (N : ℕ) : ℝ :=
  (N : ℝ) * midD sc N *
    (sc.c N ^ (1 + sc.d) + sc.B N ^ (1 + sc.d) * sc.nu N ^ 3)

noncomputable def mid1Second (sc : MidScales) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(1 : ℝ) / 2) * midG sc N * sc.B N ^ (-(1 : ℝ) / 2 + sc.d)

/-- The first entry of `eq:mid2` (TeX 1195–1201). -/
noncomputable def mid2First (sc : MidScales) (N : ℕ) : ℝ :=
  midU sc N + (sc.L N / sc.h N) * midG sc N * sc.B N ^ (1 + sc.d) +
    (N : ℝ) * sc.e N ^ (1 + sc.d) * midM1 sc N *
      (midC2 sc N / Real.sqrt (N : ℝ) + midX sc N)

/-- The second entry of `eq:mid2` (TeX 1195–1201). -/
noncomputable def mid2Second (sc : MidScales) (N : ℕ) : ℝ :=
  (midKappa sc N / (N : ℝ)) *
    (midC2 sc N * midM2 sc N + Real.sqrt (N : ℝ) *
      (sc.L N ^ 2 * sc.B N ^ sc.d * midG sc N + midX sc N * midM2 sc N +
        midC2 sc N * midD sc N) +
      (N : ℝ) * (midX sc N * midM1 sc N + midC1 sc N * midD sc N) +
      (N : ℝ) ^ ((3 : ℝ) / 2) * midX sc N * midD sc N)

/-- The entry of `eq:mid3` (TeX 1221–1225). -/
noncomputable def mid3 (sc : MidScales) (N : ℕ) : ℝ :=
  midC1 sc N * sc.h N * sc.r N ^ (-1 + sc.d) +
    (N : ℝ) ^ (-(3 : ℝ) / 2) * midM2 sc N * midC2 sc N *
      sc.B N ^ (-2 + sc.d) +
    (N : ℝ) ^ ((2 - sc.d) / 3) * midD sc N * sc.L N ^ 2 * sc.B N ^ sc.d +
    midD sc N * (sc.nu N)⁻¹ * sc.B N ^ (2 * sc.d)

/-- The first entry of `eq:mid0` (TeX 1005–1010). -/
noncomputable def mid0First (sc : MidScales) (N : ℕ) : ℝ :=
  (sc.c N ^ (-1 + sc.d) + sc.L N ^ 3 * sc.c N ^ (-2 + sc.d)) /
    ((N : ℝ) * sc.nu N)

/-- The second entry of `eq:mid0` (TeX 1005–1010). -/
noncomputable def mid0Second (sc : MidScales) (N : ℕ) : ℝ :=
  sc.L N * min (sc.r N ^ (-(1 : ℝ) / 2 + sc.d))
    ((N : ℝ) ^ (-(1 : ℝ) / 2) * midG sc N * sc.c N ^ (-(1 : ℝ) / 2 + sc.d))

/-- All hypotheses on the scales, with one field per relation of the prose
and of `eq:mid0`–`eq:mid3`. -/
structure MidScaleData extends MidScales where
  d_nonneg : 0 ≤ d
  d_lt_half : d < 1 / 2
  r_power : IsPowerScale r
  h_power : IsPowerScale h
  c_power : IsPowerScale c
  B_power : IsPowerScale B
  L_power : IsPowerScale L
  e_power : IsPowerScale e
  nu_power : IsPowerScale nu
  positive_lengths : ∀ᶠ N : ℕ in atTop,
    0 < r N ∧ 0 < h N ∧ 0 < c N ∧ 0 < B N ∧ 0 < L N ∧ 0 < e N ∧ 0 < nu N
  r_le_h : ∀ᶠ N : ℕ in atTop, r N ≤ h N
  h_little : IsLittlePower h (fun _ => 1)
  c_little_B : IsLittlePower c B
  B_little_L : IsLittlePower B L
  L_little_h : IsLittlePower L h
  B_little_nu : IsLittlePower B nu
  nu_little_one : IsLittlePower nu (fun _ => 1)
  e_little_one : IsLittlePower e (fun _ => 1)
  H_ge_one : ∀ᶠ N : ℕ in atTop, 1 ≤ H N
  inverse_moment_little : IsLittlePower
    (fun N : ℕ => (N : ℝ)⁻¹ * r N ^ (-1 + d)) (fun _ => 1)
  mid0_first : IsLittlePower (mid0First toMidScales) (fun _ => 1)
  mid0_second : IsLittlePower (mid0Second toMidScales) (fun _ => 1)
  mid1_first : IsLittlePower (mid1First toMidScales) H
  mid1_second : IsLittlePower (mid1Second toMidScales) H
  mid2_first : IsLittlePower (mid2First toMidScales) H
  mid2_second : IsLittlePower (mid2Second toMidScales) H
  mid3_little : IsLittlePower (mid3 toMidScales) H

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## Helper lemmas for explicit power scales -/

lemma lengthScale_rpow' (p r : ℝ) {N : ℕ} :
    lengthScale p N ^ r = lengthScale (p * r) N := by
  unfold lengthScale
  have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast (Nat.zero_le N)
  rw [← Real.rpow_mul hN0]
  congr 1
  ring

lemma lengthScale_natPow' (p : ℝ) (n : ℕ) {N : ℕ} :
    lengthScale p N ^ n = lengthScale (p * (n : ℝ)) N := by
  rw [← Real.rpow_natCast]
  exact lengthScale_rpow' p (n : ℝ)

lemma lengthScale_sqrt' (p : ℝ) {N : ℕ} :
    Real.sqrt (lengthScale p N) = lengthScale (p / 2) N := by
  rw [Real.sqrt_eq_rpow, lengthScale_rpow']
  congr 1
  ring

lemma lengthScale_inv' (p : ℝ) {N : ℕ} :
    (lengthScale p N)⁻¹ = lengthScale (-p) N := by
  unfold lengthScale
  have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast (Nat.zero_le N)
  rw [← Real.rpow_neg hN0]

lemma lengthScale_sqrtN' {N : ℕ} : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ) / 2) N := by
  rw [Real.sqrt_eq_rpow]
  have h : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  rw [h, lengthScale_rpow']
  congr 1
  ring

lemma lengthScale_pos' (p : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < lengthScale p N := by
  unfold lengthScale
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

@[gcongr] lemma lengthScale_le_lengthScale_of_le {p q : ℝ} (h : q ≤ p) {N : ℕ} (hN : 1 ≤ N) :
    lengthScale p N ≤ lengthScale q N := by
  unfold lengthScale
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

lemma lengthScale_neg_ge_one {b : ℝ} (hb : 0 ≤ b) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ lengthScale (-b) N := by
  unfold lengthScale
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  simpa using Real.one_le_rpow hN1 hb

lemma lengthScale_one_le_of_le_one {p : ℝ} (hp : p ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (-(1 : ℝ)) ≤ lengthScale p N := by
  have h := lengthScale_le_lengthScale_of_le (p := 1) (q := p) hp hN
  simpa [lengthScale] using h

lemma lengthScale_zero_eventually_eq_one :
    (lengthScale 0 : ℕ → ℝ) =ᶠ[atTop] fun _ => 1 := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp [lengthScale]

lemma IsLittlePower.congr_all {A A' B B' : ℕ → ℝ} (h : IsLittlePower A B)
    (hA : A =ᶠ[atTop] A') (hB : B =ᶠ[atTop] B') : IsLittlePower A' B' := by
  rcases h with ⟨c, hc, hO⟩
  refine ⟨c, hc, ?_⟩
  have hdiv : (A' / B') =ᶠ[atTop] (A / B) := by
    filter_upwards [hA, hB] with N hAN hBN
    simp [hAN, hBN]
  exact hdiv.trans_isBigO hO

lemma isLittlePower_lengthScale_one {p : ℝ} (hp : 0 < p) :
    IsLittlePower (lengthScale p) (fun _ => 1) :=
  (isLittlePower_lengthScale (p := p) (q := 0) hp).congr_all
    (Filter.EventuallyEq.refl _ _) lengthScale_zero_eventually_eq_one

lemma isLittlePower_of_eventually_bound {A B : ℕ → ℝ} {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hB : ∀ᶠ N : ℕ in atTop, 0 < B N)
    (hA : ∀ᶠ N : ℕ in atTop, 0 ≤ A N)
    (hbound : ∀ᶠ N : ℕ in atTop, A N ≤ C * (N : ℝ) ^ (-δ) * B N) :
    IsLittlePower A B := by
  rw [isLittlePower_iff_eventually_le hA hB]
  refine ⟨δ, hδ, C, hC, ?_⟩
  filter_upwards [hbound] with N hN
  simpa [mul_assoc] using hN

lemma isLittlePower_one_of_eventually_bound {A : ℕ → ℝ} {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hA : ∀ᶠ N : ℕ in atTop, 0 ≤ A N)
    (hbound : ∀ᶠ N : ℕ in atTop, A N ≤ C * (N : ℝ) ^ (-δ)) :
    IsLittlePower A (fun _ => 1) := by
  apply isLittlePower_of_eventually_bound (B := fun _ : ℕ => (1 : ℝ))
    hδ hC (Filter.Eventually.of_forall (by norm_num : ∀ _ : ℕ, (0 : ℝ) < 1)) hA
  filter_upwards [hbound] with N hN
  simpa using hN

lemma mul_eq_sum1 (x : ℝ) : (1 : ℝ) * x = x := by ring
lemma mul_eq_sum2 (x : ℝ) : (2 : ℝ) * x = x + x := by ring
lemma mul_eq_sum3 (x : ℝ) : (3 : ℝ) * x = x + x + x := by ring
lemma mul_eq_sum4 (x : ℝ) : (4 : ℝ) * x = x + x + x + x := by ring
lemma mul_eq_sum7 (x : ℝ) : (7 : ℝ) * x = x + x + x + x + x + x + x := by ring

/-! ## Explicit affine table exponents -/

/-- The exponent `ξ = x/z_* = 203/1403` of the subcritical row. -/
noncomputable def midSubXi : ℝ := 203 / 1403

/-- Affine interpolants of the first two rows of `eq:midtable`. -/
noncomputable def midSubC (z : ℝ) : ℝ := (-57 : ℝ) / 163 * z + 15313 / 16300
noncomputable def midSubB (z : ℝ) : ℝ := (-1713 : ℝ) / 1304 * z + 126921 / 130400
noncomputable def midSubL (z : ℝ) : ℝ := (-4147 : ℝ) / 3912 * z + 324779 / 391200
noncomputable def midSubE (z : ℝ) : ℝ := (-31 : ℝ) / 1956 * z + 23773 / 39120
noncomputable def midSubNu (z : ℝ) : ℝ := (107 : ℝ) / 1956 * z + 29477 / 195600

/-- The exponent tuple of `eq:scales`/`eq:midtable` at a shell `r = N^{-z}`. -/
noncomputable def expScales (d xr xh xc xB xL xe xnu beta : ℝ) : MidScales where
  d := d
  r := lengthScale xr
  h := lengthScale xh
  c := lengthScale xc
  B := lengthScale xB
  L := lengthScale xL
  e := lengthScale xe
  nu := lengthScale xnu
  H := lengthScale (-beta)

noncomputable def expScalesSubcritical (z : ℝ) : MidScales :=
  expScales (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z)
    (midSubL z) (midSubE z) (midSubNu z) 0

noncomputable def expScalesCoulomb (z : ℝ) : MidScales :=
  expScales 0 z (95 / 1000) (7635 / 10000) (2868 / 10000)
    (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400)

/-- Bound exponent used uniformly for all explicit rows. -/
noncomputable def midDelta : ℝ := 1 / 10000

/-! ### Endpoint values of the affine interpolants -/

theorem midSubXi_eq : midSubXi = (812 / 10000 : ℝ) / (5612 / 10000) := by
  norm_num [midSubXi]

theorem midSubC_low : midSubC (17 / 100) = 88 / 100 := by norm_num [midSubC]
theorem midSubB_low : midSubB (17 / 100) = 75 / 100 := by norm_num [midSubB]
theorem midSubL_low : midSubL (17 / 100) = 65 / 100 := by norm_num [midSubL]
theorem midSubE_low : midSubE (17 / 100) = 605 / 1000 := by norm_num [midSubE]
theorem midSubNu_low : midSubNu (17 / 100) = 16 / 100 := by norm_num [midSubNu]
theorem midSubC_high : midSubC (5612 / 10000) = 7432 / 10000 := by norm_num [midSubC]
theorem midSubB_high : midSubB (5612 / 10000) = 2361 / 10000 := by norm_num [midSubB]
theorem midSubL_high : midSubL (5612 / 10000) = 2353 / 10000 := by norm_num [midSubL]
theorem midSubE_high : midSubE (5612 / 10000) = 5988 / 10000 := by norm_num [midSubE]
theorem midSubNu_high : midSubNu (5612 / 10000) = 1814 / 10000 := by norm_num [midSubNu]

lemma expScales_positive_lengths (d xr xh xc xB xL xe xnu beta : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    0 < (expScales d xr xh xc xB xL xe xnu beta).r N ∧
    0 < (expScales d xr xh xc xB xL xe xnu beta).h N ∧
    0 < (expScales d xr xh xc xB xL xe xnu beta).c N ∧
    0 < (expScales d xr xh xc xB xL xe xnu beta).B N ∧
    0 < (expScales d xr xh xc xB xL xe xnu beta).L N ∧
    0 < (expScales d xr xh xc xB xL xe xnu beta).e N ∧
    0 < (expScales d xr xh xc xB xL xe xnu beta).nu N := by
  simp only [expScales]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact lengthScale_pos' _ hN

lemma expScales_mid_nonneg (d xr xh xc xB xL xe xnu beta : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ mid0First (expScales d xr xh xc xB xL xe xnu beta) N ∧
    0 ≤ mid0Second (expScales d xr xh xc xB xL xe xnu beta) N ∧
    0 ≤ mid1First (expScales d xr xh xc xB xL xe xnu beta) N ∧
    0 ≤ mid1Second (expScales d xr xh xc xB xL xe xnu beta) N ∧
    0 ≤ mid2First (expScales d xr xh xc xB xL xe xnu beta) N ∧
    0 ≤ mid2Second (expScales d xr xh xc xB xL xe xnu beta) N ∧
    0 ≤ mid3 (expScales d xr xh xc xB xL xe xnu beta) N ∧
    0 ≤ (N : ℝ)⁻¹ * (expScales d xr xh xc xB xL xe xnu beta).r N ^
      (-1 + (expScales d xr xh xc xB xL xe xnu beta).d) := by
  simp only [mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
    mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa, expScales]
  have hr : 0 < lengthScale xr N := lengthScale_pos' xr hN
  have hh : 0 < lengthScale xh N := lengthScale_pos' xh hN
  have hc : 0 < lengthScale xc N := lengthScale_pos' xc hN
  have hB : 0 < lengthScale xB N := lengthScale_pos' xB hN
  have hL : 0 < lengthScale xL N := lengthScale_pos' xL hN
  have he : 0 < lengthScale xe N := lengthScale_pos' xe hN
  have hnu : 0 < lengthScale xnu N := lengthScale_pos' xnu hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

/-! ## Explicit bounds for the Subcritical row -/

lemma sub_mid0First_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid0First (expScalesSubcritical z) N ≤ 2 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid0First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma sub_mid0First (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (mid0First (expScalesSubcritical z)) (fun _ => 1) := by
  apply isLittlePower_one_of_eventually_bound (δ := midDelta) (C := 2)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).1
  · exact sub_mid0First_bound z hz
lemma sub_mid1First_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid1First (expScalesSubcritical z) N ≤ 2 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid1First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma sub_mid1First (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (mid1First (expScalesSubcritical z)) ((expScalesSubcritical z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesSubcritical z).H) (δ := midDelta) (C := 2)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(0 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).2.2.1
  · exact sub_mid1First_bound z hz
lemma sub_mid1Second_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid1Second (expScalesSubcritical z) N ≤ 1 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid1Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma sub_mid1Second (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (mid1Second (expScalesSubcritical z)) ((expScalesSubcritical z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesSubcritical z).H) (δ := midDelta) (C := 1)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(0 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).2.2.2.1
  · exact sub_mid1Second_bound z hz
lemma sub_mid2First_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid2First (expScalesSubcritical z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid2First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma sub_mid2First (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (mid2First (expScalesSubcritical z)) ((expScalesSubcritical z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesSubcritical z).H) (δ := midDelta) (C := 7)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(0 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).2.2.2.2.1
  · exact sub_mid2First_bound z hz
lemma sub_mid2Second_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid2Second (expScalesSubcritical z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid2Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma sub_mid2Second (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (mid2Second (expScalesSubcritical z)) ((expScalesSubcritical z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesSubcritical z).H) (δ := midDelta) (C := 7)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(0 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).2.2.2.2.2.1
  · exact sub_mid2Second_bound z hz
lemma sub_mid3_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid3 (expScalesSubcritical z) N ≤ 4 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid3, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma sub_mid3 (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (mid3 (expScalesSubcritical z)) ((expScalesSubcritical z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesSubcritical z).H) (δ := midDelta) (C := 4)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(0 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).2.2.2.2.2.2.1
  · exact sub_mid3_bound z hz
lemma sub_inverse_moment_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * (expScalesSubcritical z).r N ^ (-1 + (expScalesSubcritical z).d) ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [expScalesSubcritical, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma sub_inverse_moment (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (fun N => (N : ℝ)⁻¹ * (expScalesSubcritical z).r N ^ (-1 + (expScalesSubcritical z).d))
      (fun _ => 1) := by
  apply isLittlePower_one_of_eventually_bound (δ := midDelta) (C := 1)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).2.2.2.2.2.2.2
  · exact sub_inverse_moment_bound z hz
lemma sub_mid0Second_bound (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid0Second (expScalesSubcritical z) N ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid0Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (le_of_lt (lengthScale_pos' (midSubL z) hN))).trans ?_
  try simp only [expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma sub_mid0Second (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    IsLittlePower (mid0Second (expScalesSubcritical z)) (fun _ => 1) := by
  apply isLittlePower_one_of_eventually_bound (δ := midDelta) (C := 1)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN).2.1
  · exact sub_mid0Second_bound z hz
/-! ## Explicit bounds for the Coulomb row -/

lemma coul_mid0First_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid0First (expScalesCoulomb z) N ≤ 2 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid0First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma coul_mid0First (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (mid0First (expScalesCoulomb z)) (fun _ => 1) := by
  apply isLittlePower_one_of_eventually_bound (δ := midDelta) (C := 2)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).1
  · exact coul_mid0First_bound z hz
lemma coul_mid1First_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid1First (expScalesCoulomb z) N ≤ 2 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid1First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma coul_mid1First (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (mid1First (expScalesCoulomb z)) ((expScalesCoulomb z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesCoulomb z).H) (δ := midDelta) (C := 2)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(19 / 400 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).2.2.1
  · exact coul_mid1First_bound z hz
lemma coul_mid1Second_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid1Second (expScalesCoulomb z) N ≤ 1 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid1Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma coul_mid1Second (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (mid1Second (expScalesCoulomb z)) ((expScalesCoulomb z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesCoulomb z).H) (δ := midDelta) (C := 1)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(19 / 400 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).2.2.2.1
  · exact coul_mid1Second_bound z hz
lemma coul_mid2First_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid2First (expScalesCoulomb z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid2First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma coul_mid2First (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (mid2First (expScalesCoulomb z)) ((expScalesCoulomb z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesCoulomb z).H) (δ := midDelta) (C := 7)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(19 / 400 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).2.2.2.2.1
  · exact coul_mid2First_bound z hz
lemma coul_mid2Second_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid2Second (expScalesCoulomb z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid2Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma coul_mid2Second (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (mid2Second (expScalesCoulomb z)) ((expScalesCoulomb z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesCoulomb z).H) (δ := midDelta) (C := 7)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(19 / 400 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).2.2.2.2.2.1
  · exact coul_mid2Second_bound z hz
lemma coul_mid3_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid3 (expScalesCoulomb z) N ≤ 4 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid3, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma coul_mid3 (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (mid3 (expScalesCoulomb z)) ((expScalesCoulomb z).H) := by
  apply isLittlePower_of_eventually_bound (B := (expScalesCoulomb z).H) (δ := midDelta) (C := 4)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    change 0 < lengthScale (-(19 / 400 : ℝ)) N
    exact lengthScale_pos' _ hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).2.2.2.2.2.2.1
  · exact coul_mid3_bound z hz
lemma coul_inverse_moment_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * (expScalesCoulomb z).r N ^ (-1 + (expScalesCoulomb z).d) ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [expScalesCoulomb, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma coul_inverse_moment (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (fun N => (N : ℝ)⁻¹ * (expScalesCoulomb z).r N ^ (-1 + (expScalesCoulomb z).d))
      (fun _ => 1) := by
  apply isLittlePower_one_of_eventually_bound (δ := midDelta) (C := 1)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).2.2.2.2.2.2.2
  · exact coul_inverse_moment_bound z hz
lemma coul_mid0Second_bound (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, mid0Second (expScalesCoulomb z) N ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [mid0Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (le_of_lt (lengthScale_pos' ((2858 / 10000 : ℝ)) hN))).trans ?_
  try simp only [expScalesCoulomb, expScales]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]


lemma coul_mid0Second (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    IsLittlePower (mid0Second (expScalesCoulomb z)) (fun _ => 1) := by
  apply isLittlePower_one_of_eventually_bound (δ := midDelta) (C := 1)
  · norm_num [midDelta]
  · norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (expScales_mid_nonneg 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN).2.1
  · exact coul_mid0Second_bound z hz

noncomputable def midScaleDataSubcritical (z : ℝ) (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ)) :
    MidScaleData where
  toMidScales := expScalesSubcritical z
  d_nonneg := by norm_num [expScalesSubcritical, expScales]
  d_lt_half := by norm_num [expScalesSubcritical, expScales]
  r_power := isPowerScale_lengthScale (z)
  h_power := isPowerScale_lengthScale (midSubXi * z)
  c_power := isPowerScale_lengthScale (midSubC z)
  B_power := isPowerScale_lengthScale (midSubB z)
  L_power := isPowerScale_lengthScale (midSubL z)
  e_power := isPowerScale_lengthScale (midSubE z)
  nu_power := isPowerScale_lengthScale (midSubNu z)
  positive_lengths := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact expScales_positive_lengths (73 / 1000) z (midSubXi * z) (midSubC z) (midSubB z) (midSubL z) (midSubE z) (midSubNu z) 0 N hN
  r_le_h := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    try simp only [expScalesSubcritical, expScales, midSubXi]
    linarith [hz.1]
  h_little := by
    show IsLittlePower (lengthScale (midSubXi * z)) (fun _ => 1)
    apply isLittlePower_lengthScale_one
    simp only [midSubXi]
    linarith [hz.1]
  c_little_B := by
    show IsLittlePower (lengthScale (midSubC z)) (lengthScale (midSubB z))
    apply isLittlePower_lengthScale
    simp only [midSubC, midSubB]
    linarith [hz.1, hz.2]
  B_little_L := by
    show IsLittlePower (lengthScale (midSubB z)) (lengthScale (midSubL z))
    apply isLittlePower_lengthScale
    simp only [midSubB, midSubL]
    linarith [hz.1, hz.2]
  L_little_h := by
    show IsLittlePower (lengthScale (midSubL z)) (lengthScale (midSubXi * z))
    apply isLittlePower_lengthScale
    simp only [midSubL, midSubXi]
    linarith [hz.1, hz.2]
  B_little_nu := by
    show IsLittlePower (lengthScale (midSubB z)) (lengthScale (midSubNu z))
    apply isLittlePower_lengthScale
    simp only [midSubB, midSubNu]
    linarith [hz.1, hz.2]
  nu_little_one := by
    show IsLittlePower (lengthScale (midSubNu z)) (fun _ => 1)
    apply isLittlePower_lengthScale_one
    simp only [midSubNu]
    linarith [hz.1, hz.2]
  e_little_one := by
    show IsLittlePower (lengthScale (midSubE z)) (fun _ => 1)
    apply isLittlePower_lengthScale_one
    simp only [midSubE]
    linarith [hz.1, hz.2]
  H_ge_one := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    change 1 ≤ lengthScale (-(0 : ℝ)) N
    exact lengthScale_neg_ge_one (by norm_num) hN
  inverse_moment_little := sub_inverse_moment z hz
  mid0_first := sub_mid0First z hz
  mid0_second := sub_mid0Second z hz
  mid1_first := sub_mid1First z hz
  mid1_second := sub_mid1Second z hz
  mid2_first := sub_mid2First z hz
  mid2_second := sub_mid2Second z hz
  mid3_little := sub_mid3 z hz

noncomputable def midScaleDataCoulomb (z : ℝ) (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ)) :
    MidScaleData where
  toMidScales := expScalesCoulomb z
  d_nonneg := by norm_num [expScalesCoulomb, expScales]
  d_lt_half := by norm_num [expScalesCoulomb, expScales]
  r_power := isPowerScale_lengthScale (z)
  h_power := isPowerScale_lengthScale (95 / 1000)
  c_power := isPowerScale_lengthScale (7635 / 10000)
  B_power := isPowerScale_lengthScale (2868 / 10000)
  L_power := isPowerScale_lengthScale (2858 / 10000)
  e_power := isPowerScale_lengthScale (5712 / 10000)
  nu_power := isPowerScale_lengthScale (159 / 1000)
  positive_lengths := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact expScales_positive_lengths 0 z (95 / 1000) (7635 / 10000) (2868 / 10000) (2858 / 10000) (5712 / 10000) (159 / 1000) (19 / 400) N hN
  r_le_h := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    try simp only [expScalesCoulomb, expScales]
    linarith [hz.1]
  h_little := by
    show IsLittlePower (lengthScale (95 / 1000)) (fun _ => 1)
    apply isLittlePower_lengthScale_one
    norm_num
  c_little_B := by
    show IsLittlePower (lengthScale (7635 / 10000)) (lengthScale (2868 / 10000))
    apply isLittlePower_lengthScale
    norm_num
  B_little_L := by
    show IsLittlePower (lengthScale (2868 / 10000)) (lengthScale (2858 / 10000))
    apply isLittlePower_lengthScale
    norm_num
  L_little_h := by
    show IsLittlePower (lengthScale (2858 / 10000)) (lengthScale (95 / 1000))
    apply isLittlePower_lengthScale
    norm_num
  B_little_nu := by
    show IsLittlePower (lengthScale (2868 / 10000)) (lengthScale (159 / 1000))
    apply isLittlePower_lengthScale
    norm_num
  nu_little_one := by
    show IsLittlePower (lengthScale (159 / 1000)) (fun _ => 1)
    apply isLittlePower_lengthScale_one
    norm_num
  e_little_one := by
    show IsLittlePower (lengthScale (5712 / 10000)) (fun _ => 1)
    apply isLittlePower_lengthScale_one
    norm_num
  H_ge_one := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    change 1 ≤ lengthScale (-(19 / 400 : ℝ)) N
    exact lengthScale_neg_ge_one (by norm_num) hN
  inverse_moment_little := coul_inverse_moment z hz
  mid0_first := coul_mid0First z hz
  mid0_second := coul_mid0Second z hz
  mid1_first := coul_mid1First z hz
  mid1_second := coul_mid1Second z hz
  mid2_first := coul_mid2First z hz
  mid2_second := coul_mid2Second z hz
  mid3_little := coul_mid3 z hz

theorem exists_midScaleData_explicit_subcritical : Nonempty MidScaleData :=
  ⟨midScaleDataSubcritical (17 / 100) (by constructor <;> norm_num)⟩

theorem exists_midScaleData_explicit_coulomb : Nonempty MidScaleData :=
  ⟨midScaleDataCoulomb (95 / 1000) (by constructor <;> norm_num)⟩

theorem exists_midScaleData_explicit : Nonempty MidScaleData :=
  exists_midScaleData_explicit_subcritical

/-! ## Uniform thresholds for the explicit shell families -/

lemma sub_mid0First_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ), mid0First (expScalesSubcritical z) N ≤ 2 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid0First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma sub_mid1First_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ), mid1First (expScalesSubcritical z) N ≤ 2 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid1First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma sub_mid1Second_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ), mid1Second (expScalesSubcritical z) N ≤ 1 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid1Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma sub_mid2First_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ), mid2First (expScalesSubcritical z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid2First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma sub_mid2Second_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ), mid2Second (expScalesSubcritical z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid2Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma sub_mid3_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ), mid3 (expScalesSubcritical z) N ≤ 4 * (N : ℝ) ^ (-midDelta) * (expScalesSubcritical z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid3, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma sub_inverse_moment_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ),
      (N : ℝ)⁻¹ * (expScalesSubcritical z).r N ^ (-1 + (expScalesSubcritical z).d) ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [expScalesSubcritical, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma sub_mid0Second_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000 : ℝ), mid0Second (expScalesSubcritical z) N ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid0Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu, midDelta]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (le_of_lt (lengthScale_pos' (midSubL z) hN))).trans ?_
  try simp only [expScalesSubcritical, expScales, midSubXi, midSubC, midSubB, midSubL, midSubE, midSubNu]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma coul_mid0First_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ), mid0First (expScalesCoulomb z) N ≤ 2 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid0First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma coul_mid1First_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ), mid1First (expScalesCoulomb z) N ≤ 2 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid1First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma coul_mid1Second_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ), mid1Second (expScalesCoulomb z) N ≤ 1 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid1Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma coul_mid2First_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ), mid2First (expScalesCoulomb z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid2First, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma coul_mid2Second_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ), mid2Second (expScalesCoulomb z) N ≤ 7 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid2Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma coul_mid3_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ), mid3 (expScalesCoulomb z) N ≤ 4 * (N : ℝ) ^ (-midDelta) * (expScalesCoulomb z).H N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid3, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma coul_inverse_moment_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ),
      (N : ℝ)⁻¹ * (expScalesCoulomb z).r N ^ (-1 + (expScalesCoulomb z).d) ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [expScalesCoulomb, expScales, midDelta]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



lemma coul_mid0Second_bound_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000 : ℝ), mid0Second (expScalesCoulomb z) N ≤ 1 * (N : ℝ) ^ (-midDelta) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  simp only [mid0Second, mid0First, mid0Second, mid1First, mid1Second, mid2First, mid2Second,
      mid3, midU, midG, midD, midM1, midM2, midC1, midC2, midX, midKappa,
    expScalesCoulomb, expScales, midDelta]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (le_of_lt (lengthScale_pos' ((2858 / 10000 : ℝ)) hN))).trans ?_
  try simp only [expScalesCoulomb, expScales]
  have hmul : ∀ p q : ℝ, lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
    fun p q => lengthScale_mul p q hN
  have hdiv : ∀ p q : ℝ, lengthScale p N / lengthScale q N = lengthScale (p - q) N :=
    fun p q => lengthScale_div p q hN
  have hrpow : ∀ p r : ℝ, lengthScale p N ^ r = lengthScale (p * r) N :=
    fun p r => lengthScale_rpow' p r
  have hnatpow : ∀ p : ℝ, ∀ n : ℕ, lengthScale p N ^ n = lengthScale (p * (n:ℝ)) N :=
    fun p n => lengthScale_natPow' p n
  have hsqrt : ∀ p : ℝ, Real.sqrt (lengthScale p N) = lengthScale (p/2) N :=
    fun p => lengthScale_sqrt' p
  have hsqrtN : Real.sqrt (N : ℝ) = lengthScale (-(1 : ℝ)/2) N := lengthScale_sqrtN'
  have hinv : ∀ p : ℝ, (lengthScale p N)⁻¹ = lengthScale (-p) N :=
    fun p => lengthScale_inv' p
  have hNscale : (N : ℝ) = lengthScale (-1) N := by unfold lengthScale; simp
  simp only [add_div, add_mul, mul_add, mul_assoc, add_assoc, mul_eq_sum1, mul_eq_sum2,
    mul_eq_sum3, mul_eq_sum4, mul_eq_sum7, hdiv, hmul, hrpow, hnatpow, hsqrt, hsqrtN,
    hNscale, hinv, mul_one, one_mul]
  repeat' apply add_le_add
  all_goals
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    ring_nf
    linarith [hz.1, hz.2]



def UniformLittlePowerWith (K : Set ℝ) (c : ℝ) (A B : ℝ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
    A z N ≤ C * (N : ℝ) ^ (-c) * B z N

lemma lengthScale_uniform_bound {K : Set ℝ} {p q : ℝ → ℝ} {c : ℝ}
    (h : ∀ z ∈ K, q z + c ≤ p z) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
      lengthScale (p z) N ≤ 1 * (N : ℝ) ^ (-c) * lengthScale (q z) N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  have hmul : lengthScale c N * lengthScale (q z) N = lengthScale (c + q z) N :=
    lengthScale_mul c (q z) hN
  have h1 : (1 : ℝ) * (N : ℝ) ^ (-c) * lengthScale (q z) N =
      lengthScale c N * lengthScale (q z) N := by simp [lengthScale]
  rw [h1, hmul]
  apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
  linarith [h z hz]

lemma lengthScale_uniform_bound_one {K : Set ℝ} {p : ℝ → ℝ} {c : ℝ}
    (h : ∀ z ∈ K, c ≤ p z) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
      lengthScale (p z) N ≤ 1 * (N : ℝ) ^ (-c) * 1 := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro z hz
  have h1 : (1 : ℝ) * (N : ℝ) ^ (-c) * 1 = lengthScale c N := by simp [lengthScale]
  rw [h1]
  apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
  linarith [h z hz]

structure UniformMidScaleRelations (K : Set ℝ) (sc : ℝ → MidScales) where
  delta : ℝ
  delta_pos : 0 < delta
  h_little : UniformLittlePowerWith K delta
    (fun z N => (sc z).h N) (fun _ _ => 1)
  c_little_B : UniformLittlePowerWith K delta
    (fun z N => (sc z).c N) (fun z N => (sc z).B N)
  B_little_L : UniformLittlePowerWith K delta
    (fun z N => (sc z).B N) (fun z N => (sc z).L N)
  L_little_h : UniformLittlePowerWith K delta
    (fun z N => (sc z).L N) (fun z N => (sc z).h N)
  B_little_nu : UniformLittlePowerWith K delta
    (fun z N => (sc z).B N) (fun z N => (sc z).nu N)
  nu_little_one : UniformLittlePowerWith K delta
    (fun z N => (sc z).nu N) (fun _ _ => 1)
  e_little_one : UniformLittlePowerWith K delta
    (fun z N => (sc z).e N) (fun _ _ => 1)
  inverse_moment_little : UniformLittlePowerWith K delta
    (fun z N => (N : ℝ)⁻¹ * (sc z).r N ^ (-1 + (sc z).d)) (fun _ _ => 1)
  mid0_first : UniformLittlePowerWith K delta
    (fun z N => mid0First (sc z) N) (fun _ _ => 1)
  mid0_second : UniformLittlePowerWith K delta
    (fun z N => mid0Second (sc z) N) (fun _ _ => 1)
  mid1_first : UniformLittlePowerWith K delta
    (fun z N => mid1First (sc z) N) (fun z N => (sc z).H N)
  mid1_second : UniformLittlePowerWith K delta
    (fun z N => mid1Second (sc z) N) (fun z N => (sc z).H N)
  mid2_first : UniformLittlePowerWith K delta
    (fun z N => mid2First (sc z) N) (fun z N => (sc z).H N)
  mid2_second : UniformLittlePowerWith K delta
    (fun z N => mid2Second (sc z) N) (fun z N => (sc z).H N)
  mid3_little : UniformLittlePowerWith K delta
    (fun z N => mid3 (sc z) N) (fun z N => (sc z).H N)

/-- A compact shell-exponent family with all fixed-scale hypotheses and the
stronger uniform-threshold `≪` relations. -/
structure ShellMidScaleData (K : Set ℝ) (sc : ℝ → MidScales)
    extends UniformMidScaleRelations K sc where
  compact : IsCompact K
  d_nonneg : ∀ z ∈ K, 0 ≤ (sc z).d
  d_lt_half : ∀ z ∈ K, (sc z).d < 1 / 2
  r_power : ∀ z ∈ K, IsPowerScale (sc z).r
  h_power : ∀ z ∈ K, IsPowerScale (sc z).h
  c_power : ∀ z ∈ K, IsPowerScale (sc z).c
  B_power : ∀ z ∈ K, IsPowerScale (sc z).B
  L_power : ∀ z ∈ K, IsPowerScale (sc z).L
  e_power : ∀ z ∈ K, IsPowerScale (sc z).e
  nu_power : ∀ z ∈ K, IsPowerScale (sc z).nu
  positive_lengths : ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
    0 < (sc z).r N ∧ 0 < (sc z).h N ∧ 0 < (sc z).c N ∧
      0 < (sc z).B N ∧ 0 < (sc z).L N ∧ 0 < (sc z).e N ∧ 0 < (sc z).nu N
  r_le_h : ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, (sc z).r N ≤ (sc z).h N
  H_ge_one : ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, 1 ≤ (sc z).H N
  /-- A uniform polynomial lower bound for every length, used when summing
  dyadic shells independently of `z`. -/
  uniform_power_lower : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
    (N : ℝ) ^ (-C) ≤ (sc z).r N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).h N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).c N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).B N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).L N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).e N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).nu N

noncomputable def uniformRelationsSubcritical :
    UniformMidScaleRelations (Set.Icc (17 / 100 : ℝ) (5612 / 10000))
      expScalesSubcritical where
  delta := midDelta
  delta_pos := by unfold midDelta; norm_num
  h_little := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound_one (c := midDelta)
      (p := fun z => midSubXi * z) (by
        intro z hz; simp only [midDelta, midSubXi]; linarith [hz.1])⟩
  c_little_B := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := midSubC) (q := midSubB) (by
        intro z hz; simp only [midDelta, midSubC, midSubB]; linarith [hz.1, hz.2])⟩
  B_little_L := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := midSubB) (q := midSubL) (by
        intro z hz; simp only [midDelta, midSubB, midSubL]; linarith [hz.1, hz.2])⟩
  L_little_h := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := midSubL) (q := fun z => midSubXi * z) (by
        intro z hz; simp only [midDelta, midSubL, midSubXi]; linarith [hz.1, hz.2])⟩
  B_little_nu := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := midSubB) (q := midSubNu) (by
        intro z hz; simp only [midDelta, midSubB, midSubNu]; linarith [hz.1, hz.2])⟩
  nu_little_one := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound_one (c := midDelta)
      (p := midSubNu) (by
        intro z hz; simp only [midDelta, midSubNu]; linarith [hz.1, hz.2])⟩
  e_little_one := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound_one (c := midDelta)
      (p := midSubE) (by
        intro z hz; simp only [midDelta, midSubE]; linarith [hz.1, hz.2])⟩
  inverse_moment_little := ⟨1, by norm_num, by
    simpa using sub_inverse_moment_bound_uniform⟩
  mid0_first := ⟨2, by norm_num, by
    simpa using sub_mid0First_bound_uniform⟩
  mid0_second := ⟨1, by norm_num, by
    simpa using sub_mid0Second_bound_uniform⟩
  mid1_first := ⟨2, by norm_num, sub_mid1First_bound_uniform⟩
  mid1_second := ⟨1, by norm_num, sub_mid1Second_bound_uniform⟩
  mid2_first := ⟨7, by norm_num, sub_mid2First_bound_uniform⟩
  mid2_second := ⟨7, by norm_num, sub_mid2Second_bound_uniform⟩
  mid3_little := ⟨4, by norm_num, sub_mid3_bound_uniform⟩

noncomputable def uniformRelationsCoulomb :
    UniformMidScaleRelations (Set.Icc (95 / 1000 : ℝ) (5457 / 10000))
      expScalesCoulomb where
  delta := midDelta
  delta_pos := by unfold midDelta; norm_num
  h_little := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound_one (c := midDelta)
      (p := fun _ => (95 / 1000 : ℝ)) (by
        intro z hz; simp only [midDelta]; norm_num)⟩
  c_little_B := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := fun _ => (7635 / 10000 : ℝ)) (q := fun _ => (2868 / 10000 : ℝ)) (by
        intro z hz; simp only [midDelta]; norm_num)⟩
  B_little_L := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := fun _ => (2868 / 10000 : ℝ)) (q := fun _ => (2858 / 10000 : ℝ)) (by
        intro z hz; simp only [midDelta]; norm_num)⟩
  L_little_h := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := fun _ => (2858 / 10000 : ℝ)) (q := fun _ => (95 / 1000 : ℝ)) (by
        intro z hz; simp only [midDelta]; norm_num)⟩
  B_little_nu := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := fun _ => (2868 / 10000 : ℝ)) (q := fun _ => (159 / 1000 : ℝ)) (by
        intro z hz; simp only [midDelta]; norm_num)⟩
  nu_little_one := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound_one (c := midDelta)
      (p := fun _ => (159 / 1000 : ℝ)) (by
        intro z hz; simp only [midDelta]; norm_num)⟩
  e_little_one := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound_one (c := midDelta)
      (p := fun _ => (5712 / 10000 : ℝ)) (by
        intro z hz; simp only [midDelta]; norm_num)⟩
  inverse_moment_little := ⟨1, by norm_num, by
    simpa using coul_inverse_moment_bound_uniform⟩
  mid0_first := ⟨2, by norm_num, by
    simpa using coul_mid0First_bound_uniform⟩
  mid0_second := ⟨1, by norm_num, by
    simpa using coul_mid0Second_bound_uniform⟩
  mid1_first := ⟨2, by norm_num, coul_mid1First_bound_uniform⟩
  mid1_second := ⟨1, by norm_num, coul_mid1Second_bound_uniform⟩
  mid2_first := ⟨7, by norm_num, coul_mid2First_bound_uniform⟩
  mid2_second := ⟨7, by norm_num, coul_mid2Second_bound_uniform⟩
  mid3_little := ⟨4, by norm_num, coul_mid3_bound_uniform⟩

/-- The explicit subcritical table with compact-shell uniform hypotheses. -/
noncomputable def shellMidScaleDataSubcritical : ShellMidScaleData
    (Set.Icc (17 / 100 : ℝ) (5612 / 10000)) expScalesSubcritical where
  toUniformMidScaleRelations := uniformRelationsSubcritical
  compact := isCompact_Icc
  d_nonneg := by intro z hz; norm_num [expScalesSubcritical, expScales]
  d_lt_half := by intro z hz; norm_num [expScalesSubcritical, expScales]
  r_power := by intro z hz; exact isPowerScale_lengthScale _
  h_power := by intro z hz; exact isPowerScale_lengthScale _
  c_power := by intro z hz; exact isPowerScale_lengthScale _
  B_power := by intro z hz; exact isPowerScale_lengthScale _
  L_power := by intro z hz; exact isPowerScale_lengthScale _
  e_power := by intro z hz; exact isPowerScale_lengthScale _
  nu_power := by intro z hz; exact isPowerScale_lengthScale _
  positive_lengths := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    exact expScales_positive_lengths _ _ _ _ _ _ _ _ _ N hN
  r_le_h := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    have hxi : midSubXi < 1 := by norm_num [midSubXi]
    nlinarith [hz.1]
  H_ge_one := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    change 1 ≤ lengthScale (-(0 : ℝ)) N
    exact lengthScale_neg_ge_one (by norm_num) hN
  uniform_power_lower := by
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    have hxi : midSubXi < 1 := by norm_num [midSubXi]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      apply lengthScale_one_le_of_le_one (hN := hN)
    · linarith [hz.2]
    · nlinarith [hz.1, hz.2]
    · simp only [midSubC]
      linarith [hz.1, hz.2]
    · simp only [midSubB]
      linarith [hz.1, hz.2]
    · simp only [midSubL]
      linarith [hz.1, hz.2]
    · simp only [midSubE]
      linarith [hz.1, hz.2]
    · simp only [midSubNu]
      linarith [hz.1, hz.2]

/-- The explicit Coulomb table with compact-shell uniform hypotheses. -/
noncomputable def shellMidScaleDataCoulomb : ShellMidScaleData
    (Set.Icc (95 / 1000 : ℝ) (5457 / 10000)) expScalesCoulomb where
  toUniformMidScaleRelations := uniformRelationsCoulomb
  compact := isCompact_Icc
  d_nonneg := by intro z hz; norm_num [expScalesCoulomb, expScales]
  d_lt_half := by intro z hz; norm_num [expScalesCoulomb, expScales]
  r_power := by intro z hz; exact isPowerScale_lengthScale _
  h_power := by intro z hz; exact isPowerScale_lengthScale _
  c_power := by intro z hz; exact isPowerScale_lengthScale _
  B_power := by intro z hz; exact isPowerScale_lengthScale _
  L_power := by intro z hz; exact isPowerScale_lengthScale _
  e_power := by intro z hz; exact isPowerScale_lengthScale _
  nu_power := by intro z hz; exact isPowerScale_lengthScale _
  positive_lengths := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    exact expScales_positive_lengths _ _ _ _ _ _ _ _ _ N hN
  r_le_h := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    nlinarith [hz.1]
  H_ge_one := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    change 1 ≤ lengthScale (-(19 / 400 : ℝ)) N
    exact lengthScale_neg_ge_one (by norm_num) hN
  uniform_power_lower := by
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      apply lengthScale_one_le_of_le_one (hN := hN)
    · linarith [hz.2]
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num

theorem exists_midScaleData_and_uniform_subcritical :
    Nonempty MidScaleData ∧
      Nonempty (UniformMidScaleRelations (Set.Icc (17 / 100 : ℝ) (5612 / 10000))
        expScalesSubcritical) :=
  ⟨exists_midScaleData_explicit_subcritical, ⟨uniformRelationsSubcritical⟩⟩

theorem exists_midScaleData_and_uniform_coulomb :
    Nonempty MidScaleData ∧
      Nonempty (UniformMidScaleRelations (Set.Icc (95 / 1000 : ℝ) (5457 / 10000))
        expScalesCoulomb) :=
  ⟨exists_midScaleData_explicit_coulomb, ⟨uniformRelationsCoulomb⟩⟩

/-! ### Check against the rational rows of `eq:scales` and `eq:midtable` -/

theorem midSub_h_outer_eq_scalesRowSubcritical :
    midSubXi * (5612 / 10000 : ℝ) = (scalesRowSubcritical.h : ℝ) := by
  norm_num [midSubXi, scalesRowSubcritical]

theorem midSub_r_outer_eq_scalesRowSubcritical :
    (5612 / 10000 : ℝ) = (scalesRowSubcritical.Rstar : ℝ) := by
  norm_num [scalesRowSubcritical]

theorem coul_h_eq_scalesRowCoulomb :
    (95 / 1000 : ℝ) = (scalesRowCoulomb.h : ℝ) := by
  norm_num [scalesRowCoulomb]

theorem midSubC_low_eq_row : midSubC (17 / 100) = (midtableRowSubcriticalLow.c : ℝ) := by
  norm_num [midSubC, midtableRowSubcriticalLow]
theorem midSubB_low_eq_row : midSubB (17 / 100) = (midtableRowSubcriticalLow.B : ℝ) := by
  norm_num [midSubB, midtableRowSubcriticalLow]
theorem midSubL_low_eq_row : midSubL (17 / 100) = (midtableRowSubcriticalLow.L : ℝ) := by
  norm_num [midSubL, midtableRowSubcriticalLow]
theorem midSubE_low_eq_row : midSubE (17 / 100) = (midtableRowSubcriticalLow.e : ℝ) := by
  norm_num [midSubE, midtableRowSubcriticalLow]
theorem midSubNu_low_eq_row : midSubNu (17 / 100) = (midtableRowSubcriticalLow.nu : ℝ) := by
  norm_num [midSubNu, midtableRowSubcriticalLow]

theorem midSubC_high_eq_row : midSubC (5612 / 10000) = (midtableRowSubcriticalRstar.c : ℝ) := by
  norm_num [midSubC, midtableRowSubcriticalRstar]
theorem midSubB_high_eq_row : midSubB (5612 / 10000) = (midtableRowSubcriticalRstar.B : ℝ) := by
  norm_num [midSubB, midtableRowSubcriticalRstar]
theorem midSubL_high_eq_row : midSubL (5612 / 10000) = (midtableRowSubcriticalRstar.L : ℝ) := by
  norm_num [midSubL, midtableRowSubcriticalRstar]
theorem midSubE_high_eq_row : midSubE (5612 / 10000) = (midtableRowSubcriticalRstar.e : ℝ) := by
  norm_num [midSubE, midtableRowSubcriticalRstar]
theorem midSubNu_high_eq_row : midSubNu (5612 / 10000) = (midtableRowSubcriticalRstar.nu : ℝ) := by
  norm_num [midSubNu, midtableRowSubcriticalRstar]

theorem coulC_eq_row : (7635 / 10000 : ℝ) = (midtableRowCoulomb.c : ℝ) := by
  norm_num [midtableRowCoulomb]
theorem coulB_eq_row : (2868 / 10000 : ℝ) = (midtableRowCoulomb.B : ℝ) := by
  norm_num [midtableRowCoulomb]
theorem coulL_eq_row : (2858 / 10000 : ℝ) = (midtableRowCoulomb.L : ℝ) := by
  norm_num [midtableRowCoulomb]
theorem coulE_eq_row : (5712 / 10000 : ℝ) = (midtableRowCoulomb.e : ℝ) := by
  norm_num [midtableRowCoulomb]
theorem coulNu_eq_row : (159 / 1000 : ℝ) = (midtableRowCoulomb.nu : ℝ) := by
  norm_num [midtableRowCoulomb]

/-! ### The exponent condition `d ≤ 2 - α` -/

theorem midScaleDataSubcritical_d_eq (z : ℝ)
    (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000)) :
    (midScaleDataSubcritical z hz).d = 73 / 1000 := rfl

theorem midScaleDataCoulomb_d_eq (z : ℝ)
    (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000)) :
    (midScaleDataCoulomb z hz).d = 0 := rfl

theorem midScaleDataSubcritical_d_le_two_sub_alpha (z : ℝ)
    (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000)) {α : ℝ}
    (hα : α ≤ maxSubcriticalAlpha) :
    (midScaleDataSubcritical z hz).d ≤ 2 - α := by
  rw [midScaleDataSubcritical_d_eq]
  have hmax : maxSubcriticalAlpha = 2 - (73 / 1000 : ℝ) := by
    norm_num [maxSubcriticalAlpha]
  linarith

theorem midScaleDataCoulomb_d_le_two_sub_alpha (z : ℝ)
    (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000)) {α : ℝ}
    (hα : α ≤ 2) :
    (midScaleDataCoulomb z hz).d ≤ 2 - α := by
  rw [midScaleDataCoulomb_d_eq]
  linarith
/-- **Explicit non-vacuity node.**  The exact rows of `eq:scales` and
`eq:midtable`, and their affine interpolants, provide scale data satisfying
all the smallness relations (proved by rational arithmetic at the compact
interval endpoints). -/
theorem exists_midScaleData : Nonempty MidScaleData :=
  exists_midScaleData_explicit

/-! ## The actual shell source -/

/-- The shell force `K_r = K(χ(|·|/r)-χ(2|·|/r))`, totalized by zero for
`r ≤ 0` (TeX 831–837). -/
noncomputable def shellRieszKernel (α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (x : Pos) : Pos :=
  if 0 < r then (χ (‖x‖ / r) - χ (2 * ‖x‖ / r)) • rieszKernel α x else 0

/-- The centring field obtained by convolving the shell force with the
spatial density (TeX 831–843). -/
noncomputable def shellRieszField (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (s : ℝ) (x : Pos) : Pos :=
  ∫ y : Pos, spatialDensity f s y • shellRieszKernel α χ r (x - y)

/-- The physical shell linearised kernel `T_{s,r}`. -/
noncomputable def shellLinearisedKernel (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (s : ℝ) (z z' : Phase) : ℝ :=
  ⟪velocityScore f s z, shellRieszKernel α χ r (position z - position z') -
    shellRieszField α χ r f s (position z)⟫_ℝ

/-- The separately centred symmetric shell kernel `b_{s,r}`. -/
noncomputable def shellSymmetrisedKernel (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) : ℝ → Phase → Phase → ℝ :=
  bKernel (shellLinearisedKernel α χ r f)

/-! ## Uniform-in-time estimates -/

/-- `StarBound` uniformly for a family of real quantities indexed by time. -/
def UniformTimeStarBound (T : ℝ) (A : ℕ → ℝ → ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T, ‖A N s‖ ≤
      C * (N : ℝ) ^ η * ‖B N‖

/-- `StarBound` uniformly in time and in a compact shell parameter, with one
constant and one eventual threshold independent of that parameter. -/
def UniformShellTimeStarBound (K : Set ℝ) (T : ℝ)
    (A : ℝ → ℕ → ℝ → ℝ) (B : ℝ → ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ z ∈ K, ∀ s ∈ Set.Icc (0 : ℝ) T, ‖A z N s‖ ≤
      C * (N : ℝ) ^ η * ‖B z N‖

/-- The first norm of the transport residual for a shell source `Q`. -/
noncomputable def midResidualL1 {N : ℕ} (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N)
    (Q : ℝ → Phase → Phase → ℝ) (s : ℝ) : ℝ :=
  configL1Norm f s (fun Z => particleTransportDerivative T S P s Z +
    pairKernelAverage (Q s) Z)

/-! ## Lemma 8 -/

/-- Lemma 8 (`lem:mid`) of `Coulomb-subcritical-rev1.tex`, TeX 1001–1028,
in the compact-shell formulation needed for the `O(log N)` shells.

The scales depend on `z ∈ K`, with `K` compact. All scale relations and all
conclusions use one constant and one eventual threshold independent of `z`;
in particular, the residual margin `σ` is independent of `z`. The fixed-power
statement is the singleton special case. -/
theorem lemma_mid {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hf : StrongProfile α T f)
    (K : Set ℝ) (sc : ℝ → MidScales) (scData : ShellMidScaleData K sc)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2 - α) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) :
    ∃ P : ℝ → (N : ℕ) → ConfigObservable N,
      (∀ z ∈ K, ∀ N s (τ : Equiv.Perm (Fin N)) Z,
        P z N s (Z ∘ τ) = P z N s Z) ∧
      (∀ z ∈ K, ∀ N, Measurable (Function.uncurry (P z N))) ∧
      (∀ z ∈ K, ∀ N, TransportDifferentiable T (S N) (P z N)) ∧
      (∀ z ∈ K, ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P z N)
          (shellSymmetrisedKernel α χ ((sc z).r N) f) s) ∧
      (∃ B : ℝ → ℕ → ℝ,
        (∀ z ∈ K, ∀ N s, s ∈ Set.Icc (0 : ℝ) T → ∀ Z : Config N,
          |P z N s Z| ≤ B z N) ∧
        ∃ η : ℝ, 0 < η ∧ UniformLittlePowerWith K η B (fun _ _ => 1)) ∧
      UniformShellTimeStarBound K T
        (fun z N s => configL1Norm f s (P z N s))
        (fun z N => Real.sqrt ((sc z).h N) * (sc z).r N ^ (sc z).d +
          (sc z).L N * (sc z).H N) ∧
      ∃ σ : ℝ, 0 < σ ∧ UniformShellTimeStarBound K T
        (fun z N s => midResidualL1 T f (S N) (P z N)
          (shellSymmetrisedKernel α χ ((sc z).r N) f) s)
        (fun z N => (sc z).h N ^ (-(1 : ℝ) / 2) * (sc z).r N ^ (sc z).d +
          (N : ℝ) ^ (-σ) * (sc z).H N) := by
  sorry

end RieszChaos
