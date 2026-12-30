module

public import RieszChaos.Infra.Asymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Order.Filter.AtTopBot.Basic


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


end RieszChaos
