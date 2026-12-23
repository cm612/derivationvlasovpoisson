module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Group D0: a weighted Gronwall lemma (blueprint `LIMIT.md`, `weighted_gronwall`)

If `u : ℝ → [0,∞]` is bounded on `[0,T]` (`T ∈ (0,1]`) and satisfies the weakly singular inequality
`u t ≤ A + B ∫_{(0,t)} (t-s)^{-1/2} u s ds` on `[0,T]`, then `u t ≤ C(B) A` on `[0,T]`, with `C`
depending only on `B`.

Proof: with `λ = 4πB² + 1` the weight `r ↦ r^{-1/2} e^{-λ r}` has integral `√(π/λ)` on `(0,∞)`, and
`B √(π/λ) ≤ 1/2`. The supremum `U` of `e^{-λ t} u t` over `[0,T]` is finite and satisfies
`U ≤ A + U/2`, hence `U ≤ 2A`; then `u t ≤ e^{λ} U ≤ 2 e^{λ} A`.

Main declarations: `gronWeight`, `lintegral_gronWeight_le`, `weighted_gronwall`.
-/

@[expose] public section

namespace VPFPChaos

open MeasureTheory Set Filter
open scoped NNReal ENNReal

/-- The weight `r ↦ r^{-1/2} e^{-λ r}` of the weighted Gronwall lemma. -/
noncomputable def gronWeight (lam r : ℝ) : ℝ := r ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * r))

/-- The weighted integral of the kernel `(t-s)^{-1/2}` against the exponential weight, bounded by
its value on the whole half-line `(0,∞)`, which is `√(π/λ)`. -/
theorem lintegral_gronWeight_le {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (gronWeight lam (t - s)) ≤
      ENNReal.ofReal ((1 / lam) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi) := by
  have hval : ∫ r in Ioi (0 : ℝ), gronWeight lam r =
      (1 / lam) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := lam) (by norm_num) hlam
    have e : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
    rw [e, Real.Gamma_one_half_eq] at h
    exact h
  have hint : IntegrableOn (fun r => gronWeight lam r) (Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2)) (b := lam)
      (by norm_num) one_pos hlam
    simpa [gronWeight, neg_mul] using h
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun r => gronWeight lam r) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le)
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ≥0∞,
      H = (Ioi (0 : ℝ)).indicator (fun r => ENNReal.ofReal (gronWeight lam r)) := ⟨_, rfl⟩
  have hpt : ∀ s ∈ Ioc (0 : ℝ) t, ENNReal.ofReal (gronWeight lam (t - s)) ≤ H (t - s) := by
    intro s hs
    rw [hH]
    by_cases h : (0 : ℝ) < t - s
    · exact le_of_eq (Set.indicator_of_mem (Set.mem_Ioi.mpr h) (fun r => ENNReal.ofReal (gronWeight lam r))).symm
    · have h0 : t - s = 0 := le_antisymm (not_lt.mp h) (by linarith [hs.2])
      have hz : gronWeight lam 0 = 0 := by
        unfold gronWeight
        rw [Real.zero_rpow (by norm_num), zero_mul]
      rw [h0, hz, ENNReal.ofReal_zero]
      exact zero_le
  calc ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (gronWeight lam (t - s))
      ≤ ∫⁻ s in Ioc (0 : ℝ) t, H (t - s) := setLIntegral_mono' measurableSet_Ioc hpt
    _ ≤ ∫⁻ s, H (t - s) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ r, H r := lintegral_sub_left_eq_self H t
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (gronWeight lam r) := by
        rw [hH, lintegral_indicator measurableSet_Ioi]
    _ = ENNReal.ofReal (∫ r in Ioi (0 : ℝ), gronWeight lam r) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = ENNReal.ofReal ((1 / lam) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi) := by rw [hval]

/-- **Group D0 (`weighted_gronwall`).** Weighted Gronwall inequality for a weakly singular kernel
`(t-s)^{-1/2}` on `[0,T]`, `T ∈ (0,1]`, with `C` depending only on `B`. The hypothesis
`∃ K, ∀ t ∈ [0,T], u t ≤ K` (boundedness) is used to make the supremum `U` finite. -/
theorem weighted_gronwall (B : ℝ≥0) : ∃ C : ℝ≥0, ∀ T ∈ Ioc (0 : ℝ) 1, ∀ (u : ℝ → ℝ≥0∞) (A : ℝ≥0∞),
    Measurable u → (∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, u t ≤ K) →
    (∀ t ∈ Icc (0 : ℝ) T, u t ≤ A + B * ∫⁻ s in Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * u s) →
    ∀ t ∈ Icc (0 : ℝ) T, u t ≤ C * A := by
  obtain ⟨lam, hlamdef⟩ : ∃ l : ℝ, l = 4 * Real.pi * (B : ℝ) ^ 2 + 1 := ⟨_, rfl⟩
  have hlam : 0 < lam := by
    rw [hlamdef]
    positivity
  -- the choice of the weight: `B √(π/λ) ≤ 1/2`
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 / lam) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact Real.rpow_nonneg (one_div_nonneg.mpr hlam.le) _
  have hq2 : q ^ 2 = 1 / lam := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (one_div_nonneg.mpr hlam.le)]
    norm_num
  have hBc : (B : ℝ) * (q * Real.sqrt Real.pi) ≤ 1 / 2 := by
    have hx0 : 0 ≤ (B : ℝ) * (q * Real.sqrt Real.pi) :=
      mul_nonneg (by positivity) (mul_nonneg hq0 (Real.sqrt_nonneg _))
    have hx2 : ((B : ℝ) * (q * Real.sqrt Real.pi)) ^ 2 ≤ 1 / 4 := by
      have hs2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      have e : ((B : ℝ) * (q * Real.sqrt Real.pi)) ^ 2 = (B : ℝ) ^ 2 * Real.pi * (1 / lam) := by
        rw [mul_pow, mul_pow, hq2, hs2]
        ring
      rw [e, mul_one_div, div_le_iff₀ hlam, hlamdef]
      nlinarith [sq_nonneg (B : ℝ), Real.pi_pos]
    nlinarith [hx2, hx0]
  have hbc : (B : ℝ≥0∞) * ENNReal.ofReal ((1 / lam) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi) ≤
      ENNReal.ofReal (1 / 2) := by
    rw [← hq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (B : ℝ))]
    exact ENNReal.ofReal_le_ofReal hBc
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, c = (B : ℝ≥0∞) * ENNReal.ofReal ((1 / lam) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi) :=
    ⟨_, rfl⟩
  have hcle : c ≤ ENNReal.ofReal (1 / 2) := by
    rw [hc]
    exact hbc
  have hcne : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcle
  refine ⟨Real.toNNReal (2 * Real.exp lam), ?_⟩
  intro T hT u A _hu hKex hu_le
  obtain ⟨K, hK⟩ := hKex
  obtain ⟨hT0, hT1⟩ := hT
  have hexp_le : ∀ s ∈ Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (-(lam * s))) ≤ 1 := fun s hs =>
    ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le hs.1)))
  obtain ⟨U, hU⟩ : ∃ U : ℝ≥0∞, U = ⨆ s ∈ Icc (0 : ℝ) T,
      ENNReal.ofReal (Real.exp (-(lam * s))) * u s := ⟨_, rfl⟩
  have hpt : ∀ s ∈ Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (-(lam * s))) * u s ≤ U := by
    intro s hs
    rw [hU]
    exact le_iSup₂ (f := fun (s' : ℝ) (_ : s' ∈ Icc (0 : ℝ) T) =>
      ENNReal.ofReal (Real.exp (-(lam * s'))) * u s') s hs
  have hUK : U ≤ K := by
    rw [hU]
    refine iSup₂_le fun s hs => ?_
    exact (mul_le_of_le_one_left (zero_le) (hexp_le s hs)).trans (hK s hs)
  have hUtop : U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hUK
  have hmain : ∀ s ∈ Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (-(lam * s))) * u s ≤ A + c * U := by
    intro s hs
    have hpw : ∀ r ∈ Ioc (0 : ℝ) s,
        ENNReal.ofReal (Real.exp (-(lam * s))) * (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r)
          ≤ ENNReal.ofReal (gronWeight lam (s - r)) * U := by
      intro r hr
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, le_trans hr.2 hs.2⟩
      have hsplit : Real.exp (-(lam * s)) = Real.exp (-(lam * (s - r))) * Real.exp (-(lam * r)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have ha0 : 0 ≤ (s - r) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr hr.2) _
      have hex1 : 0 ≤ Real.exp (-(lam * (s - r))) := (Real.exp_pos _).le
      have eq : ENNReal.ofReal (Real.exp (-(lam * s))) *
          (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r)
          = ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * (s - r)))) *
            (ENNReal.ofReal (Real.exp (-(lam * r))) * u r) := by
        rw [hsplit, ENNReal.ofReal_mul hex1, ENNReal.ofReal_mul ha0]
        ring
      rw [eq]
      exact mul_le_mul_of_nonneg_left (hpt r hrT) (zero_le)
    have hI : ENNReal.ofReal (Real.exp (-(lam * s))) *
        ∫⁻ r in Ioc (0 : ℝ) s, ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r
        = ∫⁻ r in Ioc (0 : ℝ) s,
          ENNReal.ofReal (Real.exp (-(lam * s))) * (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r) :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    have hstep4 : ∫⁻ r in Ioc (0 : ℝ) s, ENNReal.ofReal (gronWeight lam (s - r)) * U ≤
        ENNReal.ofReal ((1 / lam) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi) * U := by
      rw [lintegral_mul_const' U _ hUtop]
      exact mul_le_mul_of_nonneg_right (lintegral_gronWeight_le hlam s) (zero_le)
    calc ENNReal.ofReal (Real.exp (-(lam * s))) * u s
        ≤ ENNReal.ofReal (Real.exp (-(lam * s))) *
            (A + (B : ℝ≥0∞) * ∫⁻ r in Ioc (0 : ℝ) s,
              ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r) :=
          mul_le_mul_of_nonneg_left (hu_le s hs) (zero_le)
      _ = ENNReal.ofReal (Real.exp (-(lam * s))) * A + (B : ℝ≥0∞) *
            ∫⁻ r in Ioc (0 : ℝ) s,
              ENNReal.ofReal (Real.exp (-(lam * s))) *
                (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r) := by
          rw [← hI]
          ring
      _ ≤ A + (B : ℝ≥0∞) * ∫⁻ r in Ioc (0 : ℝ) s, ENNReal.ofReal (gronWeight lam (s - r)) * U :=
          add_le_add (mul_le_of_le_one_left (zero_le) (hexp_le s hs))
            (mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc hpw) (zero_le))
      _ ≤ A + (B : ℝ≥0∞) *
            (ENNReal.ofReal ((1 / lam) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi) * U) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep4 (zero_le))
      _ = A + c * U := by
          rw [hc]
          ring
  have hU_le : U ≤ A + c * U := (le_of_eq hU).trans (iSup₂_le fun s hs => hmain s hs)
  have hcU : c * U ≠ ⊤ := ENNReal.mul_ne_top hcne hUtop
  have hU2 : U ≤ ENNReal.ofReal 2 * A := by
    by_cases hA : A = ⊤
    · rw [hA, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne']
      exact le_top
    · have hsum : A + c * U ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hA, hcU⟩
      have h1 := ENNReal.toReal_mono hsum hU_le
      rw [ENNReal.toReal_add hA hcU, ENNReal.toReal_mul] at h1
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcle
      rw [ENNReal.toReal_ofReal (by norm_num)] at h2
      have hx0 : 0 ≤ U.toReal := ENNReal.toReal_nonneg
      have hx2 : U.toReal ≤ 2 * A.toReal := by
        nlinarith [mul_le_mul_of_nonneg_right h2 hx0]
      calc U = ENNReal.ofReal U.toReal := (ENNReal.ofReal_toReal hUtop).symm
        _ ≤ ENNReal.ofReal (2 * A.toReal) := ENNReal.ofReal_le_ofReal hx2
        _ = ENNReal.ofReal 2 * A := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hA]
  have hone : ∀ t : ℝ, ENNReal.ofReal (Real.exp (lam * t)) *
      ENNReal.ofReal (Real.exp (-(lam * t))) = 1 := by
    intro t
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  intro t ht
  have hlt : lam * t ≤ lam := by
    have := mul_le_mul_of_nonneg_left (le_trans ht.2 hT1) hlam.le
    linarith
  have hut : u t ≤ ENNReal.ofReal (Real.exp lam) * U := by
    calc u t = ENNReal.ofReal (Real.exp (lam * t)) *
          (ENNReal.ofReal (Real.exp (-(lam * t))) * u t) := by
          rw [← mul_assoc, hone t, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (lam * t)) * U :=
          mul_le_mul_of_nonneg_left (hpt t ht) (zero_le)
      _ ≤ ENNReal.ofReal (Real.exp lam) * U :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hlt))
            (zero_le)
  show u t ≤ ENNReal.ofReal (2 * Real.exp lam) * A
  calc u t ≤ ENNReal.ofReal (Real.exp lam) * U := hut
    _ ≤ ENNReal.ofReal (Real.exp lam) * (ENNReal.ofReal 2 * A) :=
        mul_le_mul_of_nonneg_left hU2 (zero_le)
    _ = ENNReal.ofReal (2 * Real.exp lam) * A := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring

end VPFPChaos
