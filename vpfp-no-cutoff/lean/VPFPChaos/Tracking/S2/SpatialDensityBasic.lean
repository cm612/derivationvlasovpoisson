module

public import VPFPChaos.Tracking.Interface.S2
public import VPFPChaos.Tracking.S2.GlobalFlow
public import VPFPChaos.Tracking.S2.RefFlow
public import VPFPChaos.Tracking.S2.Variational
public import VPFPChaos.Tracking.S2.DerivativeBound
public import VPFPChaos.Tracking.X2.OmegaEstimates
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Block S2: spatial image densities and masses — basic weight bounds and solution conversions

This file is part of the proof of the spatial-image density and mass statements
`trkS2WeightDensity` and `trkS2FInDensity` of `VPFPChaos.Tracking.Interface.S2`.
The fixed-noise reference flow is used through its flow equation and through the
external regularity hypotheses (continuity and phase-volume preservation) supplied by
the `C^1`/volume part of block S2.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-! ## Elementary bounds for the reference weight -/

/-- The reference weight is positive. -/
lemma trkS2_weight_pos (m κ : ℝ) (z : Phase) : 0 < trkS2_weight m κ z := by
  unfold trkS2_weight
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- The reference weight is nonnegative. -/
lemma trkS2_weight_nonneg (m κ : ℝ) (z : Phase) : 0 ≤ trkS2_weight m κ z :=
  (trkS2_weight_pos m κ z).le

/-- For `m > 0`, the weight is dominated by the Gaussian factor alone. -/
lemma trkS2_weight_le_exp {m κ : ℝ} (hm : 0 < m) (z : Phase) :
    trkS2_weight m κ z ≤ Real.exp (-(κ * ‖z.2‖ ^ 2)) := by
  unfold trkS2_weight
  have hpoly : (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) ≤ 1 := trkX2_poly_le_one m hm z.1
  have hexp : 0 ≤ Real.exp (-(κ * ‖z.2‖ ^ 2)) := (Real.exp_pos _).le
  calc (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2))
      ≤ 1 * Real.exp (-(κ * ‖z.2‖ ^ 2)) := mul_le_mul_of_nonneg_right hpoly hexp
    _ = Real.exp (-(κ * ‖z.2‖ ^ 2)) := one_mul _

/-- The polynomial-Gaussian factor `(1+s²)e^{-λs²}` is bounded by
`(1+2/λ)e^{-(λ/2)s²}` for `λ > 0`. -/
lemma trkS2_one_add_sq_mul_exp_le {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    (1 + s ^ 2) * Real.exp (-(lam * s ^ 2)) ≤
      (1 + 2 / lam) * Real.exp (-(lam / 2 * s ^ 2)) := by
  set u : ℝ := s ^ 2 with hu_def
  have hu : 0 ≤ u := sq_nonneg s
  have hden : 0 < 1 + lam * u / 2 := by positivity
  have hexp_ge : 1 + lam * u / 2 ≤ Real.exp (lam * u / 2) := by
    have := Real.add_one_le_exp (lam * u / 2)
    linarith
  have hinv_le : Real.exp (-(lam * u / 2)) ≤ (1 + lam * u / 2)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hden hexp_ge
  have hle1 : (1 + u) * Real.exp (-(lam * u / 2)) ≤ (1 + u) * (1 + lam * u / 2)⁻¹ :=
    mul_le_mul_of_nonneg_left hinv_le (by positivity)
  have hle2 : (1 + u) * (1 + lam * u / 2)⁻¹ ≤ 1 + 2 / lam := by
    rw [← div_eq_mul_inv, div_le_iff₀ hden]
    have h2 : 0 ≤ 2 / lam := by positivity
    have hprod : (1 + 2 / lam) * (1 + lam * u / 2) =
        1 + u + (lam * u / 2 + 2 / lam) := by
      field_simp
      ring
    nlinarith [hprod, h2, hu]
  have hle3 : (1 + u) * Real.exp (-(lam * u / 2)) ≤ 1 + 2 / lam := hle1.trans hle2
  have hmul := mul_le_mul_of_nonneg_right hle3 (Real.exp_pos (-(lam * u / 2))).le
  have hexp_split : Real.exp (-(lam * u)) =
      Real.exp (-(lam * u / 2)) * Real.exp (-(lam * u / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (1 + s ^ 2) * Real.exp (-(lam * s ^ 2))
      = (1 + u) * (Real.exp (-(lam * u / 2)) * Real.exp (-(lam * u / 2))) := by
        rw [hu_def, hexp_split]
    _ = ((1 + u) * Real.exp (-(lam * u / 2))) * Real.exp (-(lam * u / 2)) := by ring
    _ ≤ (1 + 2 / lam) * Real.exp (-(lam * u / 2)) := hmul
    _ = (1 + 2 / lam) * Real.exp (-(lam / 2 * s ^ 2)) := by
        rw [hu_def]
        ring_nf

/-- A Gaussian shifted in the velocity variable has the same lower integral as the
unshifted Gaussian. -/
lemma trkS2_lintegral_exp_sub {κ : ℝ} (hκ : 0 < κ) (c : Pos) :
    ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(κ * ‖v - c‖ ^ 2))) ∂volume
      = ENNReal.ofReal (trkX2_velInt κ) := by
  let f0 : Pos → ℝ≥0∞ := fun w => ENNReal.ofReal (Real.exp (-(κ * ‖w‖ ^ 2)))
  have hfm : Measurable f0 :=
    ENNReal.measurable_ofReal.comp (by fun_prop : Measurable fun w : Pos => Real.exp (-(κ * ‖w‖ ^ 2)))
  have hmshift : Measurable (fun w : Pos => w + (-c)) := measurable_id.add measurable_const
  have hshift : Measure.map (fun w : Pos => w + (-c)) (volume : Measure Pos) = volume :=
    map_add_right_eq_self volume (-c)
  have key : ∫⁻ w : Pos, f0 (w + (-c)) ∂volume = ENNReal.ofReal (trkX2_velInt κ) := by
    rw [← lintegral_map hfm hmshift, hshift]
    exact trkX2_velInt_eq_lintegral κ hκ
  have hfun : (fun v : Pos => ENNReal.ofReal (Real.exp (-(κ * ‖v - c‖ ^ 2)))) =
      fun w : Pos => f0 (w + (-c)) := by
    funext v
    dsimp [f0]
    rw [sub_eq_add_neg]
  rw [hfun]
  exact key

/-- The lower integral of the reference weight. -/
lemma trkS2_weight_lintegral (m κ : ℝ) (hm : 3 < m) (hκ : 0 < κ) :
    ∫⁻ z : Phase, ENNReal.ofReal (trkS2_weight m κ z) ∂volume
      = ENNReal.ofReal (trkX2_posInt m * trkX2_velInt κ) := by
  let f : Pos → ℝ≥0∞ := fun x => ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2)))
  let g : Pos → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2)))
  have hf : AEMeasurable f (volume : Measure Pos) := by
    exact (ENNReal.measurable_ofReal.comp
      (by fun_prop : Measurable fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-(m / 2)))).aemeasurable
  have hg : AEMeasurable g (volume : Measure Pos) := by
    exact (ENNReal.measurable_ofReal.comp
      (by fun_prop : Measurable fun v : Pos => Real.exp (-(κ * ‖v‖ ^ 2)))).aemeasurable
  have hcongr : (fun z : Phase => ENNReal.ofReal (trkS2_weight m κ z)) =
      fun z : Phase => f z.1 * g z.2 := by
    funext z
    have hpoly_nn : 0 ≤ (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) :=
      Real.rpow_nonneg (by positivity) _
    dsimp [f, g]
    exact ENNReal.ofReal_mul hpoly_nn
  rw [hcongr, Measure.volume_eq_prod Pos Pos, lintegral_prod_mul hf hg]
  rw [trkX2_posInt_eq_lintegral m hm, trkX2_velInt_eq_lintegral κ hκ]
  rw [← ENNReal.ofReal_mul (trkX2_posInt_nonneg m)]

/-- The lower integral of `(1+|v|²) w`. -/
lemma trkS2_weighted_lintegral_le (m lam : ℝ) (hm : 3 < m) (hlam : 0 < lam) :
    ∫⁻ z : Phase,
        ENNReal.ofReal ((1 + ‖z.2‖ ^ 2) * trkS2_weight m lam z) ∂volume
      ≤ ENNReal.ofReal ((1 + 2 / lam) * trkX2_posInt m * trkX2_velInt (lam / 2)) := by
  have hpoint : ∀ z : Phase,
      (1 + ‖z.2‖ ^ 2) * trkS2_weight m lam z
        ≤ (1 + 2 / lam) * trkS2_weight m (lam / 2) z := by
    intro z
    unfold trkS2_weight
    have hpoly_nn : 0 ≤ (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) :=
      Real.rpow_nonneg (by positivity) _
    have h1 := trkS2_one_add_sq_mul_exp_le hlam ‖z.2‖
    calc (1 + ‖z.2‖ ^ 2) *
          ((1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(lam * ‖z.2‖ ^ 2)))
        = (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) *
            ((1 + ‖z.2‖ ^ 2) * Real.exp (-(lam * ‖z.2‖ ^ 2))) := by ring
      _ ≤ (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) *
            ((1 + 2 / lam) * Real.exp (-(lam / 2 * ‖z.2‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 hpoly_nn
      _ = (1 + 2 / lam) *
            ((1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(lam / 2 * ‖z.2‖ ^ 2))) := by ring
  have hmono := lintegral_mono (μ := volume) (fun z => ENNReal.ofReal_le_ofReal (hpoint z))
  refine hmono.trans ?_
  have hBnn : 0 ≤ 1 + 2 / lam := by positivity
  have hcongr : (fun z : Phase => ENNReal.ofReal ((1 + 2 / lam) * trkS2_weight m (lam / 2) z))
      = fun z : Phase => ENNReal.ofReal (1 + 2 / lam) *
          ENNReal.ofReal (trkS2_weight m (lam / 2) z) := by
    funext z
    exact ENNReal.ofReal_mul hBnn
  have hwmeas : AEMeasurable (fun z : Phase => ENNReal.ofReal (trkS2_weight m (lam / 2) z)) volume := by
    refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
    unfold trkS2_weight
    fun_prop
  rw [hcongr, lintegral_const_mul'' _ hwmeas]
  rw [trkS2_weight_lintegral m (lam / 2) hm (by positivity)]
  rw [← ENNReal.ofReal_mul hBnn]
  exact le_of_eq (by congr 1; ring)


/-! ## Solutions of the reference equation and of the transformed field -/

/-- Truncating the time horizon of a uniform field bound. -/
lemma trkS2_FieldBound.mono_right {F : ℝ → Phase → Phase} {T T' L M : ℝ}
    (h : trkS2_FieldBound F T L M) (hT' : T' ≤ T) :
    trkS2_FieldBound F T' L M := by
  refine ⟨h.carath, ?_, ?_, h.L_nonneg⟩
  · intro r hr
    exact h.lip r ⟨hr.1, hr.2.trans hT'⟩
  · intro r hr
    exact h.base r ⟨hr.1, hr.2.trans hT'⟩

/-- Uniqueness of solutions of an integral equation on a subinterval `[s,t]` of the
uniformity interval `[0,T]`. -/
lemma trkS2_sol_unique_on {F : ℝ → Phase → Phase} {T L M s t : ℝ}
    (hFB : trkS2_FieldBound F T L M) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {γ₁ γ₂ : ℝ → Phase} (h₁ : trkS2_IsSolOn F s t γ₁) (h₂ : trkS2_IsSolOn F s t γ₂)
    (z : Phase) (hinit₁ : γ₁ s = z) (hinit₂ : γ₂ s = z) :
    ∀ u ∈ Icc s t, γ₁ u = γ₂ u := by
  intro u hu
  have hFB' := hFB.mono_right htT
  have h := trkS2_sol_lip hFB' hs h₁ h₂ z z hinit₁ hinit₂ u hu
  rw [sub_self, norm_zero, zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- Pair-valued interval integrability from its two coordinates. -/
lemma trkS2_intervalIntegrable_pair {f g : ℝ → Pos} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun r => (f r, g r)) volume a b := by
  rw [intervalIntegrable_iff] at hf hg ⊢
  exact hf.prodMk hg

/-- A solution of the reference equation, written in the translated velocity variable
`η = (X, V - q)`, solves the transformed Carathéodory integral equation. -/
lemma trkS2_refFrom_to_solOn {ν : ℝ} {E : ℝ → Pos → Pos} {T s t : ℝ}
    {z : Phase} {p : C(ℝ≥0, Pos)} {γ : ℝ → Phase}
    (hT : 0 ≤ T) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hγ : trkS2IsRefFrom ν E s t z p γ) :
    trkS2_IsSolOn (trkS2_refField T ν E p s) s t
      (fun u => ((γ u).1, (γ u).2 - trkS2_noise ν p s u)) := by
  let η : ℝ → Phase := fun u => ((γ u).1, (γ u).2 - trkS2_noise ν p s u)
  have hqcont : Continuous (fun u => trkS2_noise ν p s u) := trkS2_noise_continuous ν p s
  have hγcont : ContinuousOn γ (Icc s t) := hγ.1
  have hintE : IntervalIntegrable (fun r => E r (γ r).1) volume s t := hγ.2.1
  have hγs : γ s = z := hγ.2.2.1
  have hpos : ∀ u ∈ Icc s t, (γ u).1 = z.1 + ∫ r in s..u, (γ r).2 :=
    hγ.2.2.2.1
  have hvel : ∀ u ∈ Icc s t, (γ u).2 =
      z.2 + (∫ r in s..u, E r (γ r).1) +
        Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s) := hγ.2.2.2.2
  have hηcont : ContinuousOn η (Icc s t) := by
    have h1 : ContinuousOn (fun u => (γ u).1) (Icc s t) :=
      continuous_fst.comp_continuousOn hγcont
    have h2 : ContinuousOn (fun u => (γ u).2 - trkS2_noise ν p s u) (Icc s t) :=
      (continuous_snd.comp_continuousOn hγcont).sub hqcont.continuousOn
    exact h1.prodMk h2
  have hγ2_int : IntervalIntegrable (fun r : ℝ => (γ r).2) volume s t :=
    (hγcont.snd).intervalIntegrable_of_Icc hst
  have hpair_int : IntervalIntegrable
      (fun r : ℝ => ((γ r).2, E r (γ r).1)) volume s t :=
    trkS2_intervalIntegrable_pair hγ2_int hintE
  have hInt : IntervalIntegrable
      (fun r : ℝ => trkS2_refField T ν E p s r (η r)) volume s t := by
    refine hpair_int.congr_ae ?_
    rw [uIoc_of_le hst]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrI : r ∈ Icc s t := ⟨hr.1.le, hr.2⟩
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hrI.1, hrI.2.trans htT⟩
    have hcl : trkS2_clamp 0 T r = r := trkS2_clamp_eq hT hrT
    simp only [trkS2_refField, hcl, η]
    apply Prod.ext
    · show (γ r).2 = ((γ r).2 - trkS2_noise ν p s r) + trkS2_noise ν p s r
      exact (sub_add_cancel _ _).symm
    · rfl
  refine ⟨hst, hηcont, hInt, ?_⟩
  intro u hu
  have hsub_uI : uIcc s u ⊆ uIcc s t := by
    rw [uIcc_of_le hu.1, uIcc_of_le hst]
    exact Icc_subset_Icc le_rfl hu.2
  have hInt_u : IntervalIntegrable
      (fun r : ℝ => trkS2_refField T ν E p s r (η r)) volume s u :=
    hInt.mono_set hsub_uI
  have hEqF : ∀ r ∈ uIcc s u,
      trkS2_refField T ν E p s r (η r) = ((γ r).2, E r (γ r).1) := by
    intro r hr
    rw [uIcc_of_le hu.1] at hr
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, (hr.2.trans hu.2).trans htT⟩
    have hcl : trkS2_clamp 0 T r = r := trkS2_clamp_eq hT hrT
    simp only [trkS2_refField, hcl, η]
    apply Prod.ext
    · show ((γ r).2 - trkS2_noise ν p s r) + trkS2_noise ν p s r = (γ r).2
      exact sub_add_cancel _ _
    · rfl
  have hInt_fst := trkS2_integral_fst hInt_u
  have hInt_snd := trkS2_integral_snd hInt_u
  have hInt_fst_eq : (∫ r in s..u, (trkS2_refField T ν E p s r (η r)).1) =
      ∫ r in s..u, (γ r).2 := by
    refine intervalIntegral.integral_congr ?_
    intro r hr
    have hF := hEqF r (by simpa [uIcc_of_le hu.1] using hr)
    exact congrArg Prod.fst hF
  have hInt_snd_eq : (∫ r in s..u, (trkS2_refField T ν E p s r (η r)).2) =
      ∫ r in s..u, E r (γ r).1 := by
    refine intervalIntegral.integral_congr ?_
    intro r hr
    have hF := hEqF r (by simpa [uIcc_of_le hu.1] using hr)
    exact congrArg Prod.snd hF
  apply Prod.ext
  · rw [Prod.fst_add]
    calc (η u).1 = (γ u).1 := rfl
      _ = z.1 + ∫ r in s..u, (γ r).2 := hpos u hu
      _ = (η s).1 + ∫ r in s..u, (γ r).2 := by
          rw [show (η s).1 = z.1 by simp [η, hγs]]
      _ = (η s).1 + (∫ r in s..u, (trkS2_refField T ν E p s r (η r)).1) := by
          rw [hInt_fst_eq]
      _ = (η s).1 + (∫ r in s..u, trkS2_refField T ν E p s r (η r)).1 := by
          rw [hInt_fst]
  · rw [Prod.snd_add]
    calc (η u).2 = (γ u).2 - trkS2_noise ν p s u := rfl
      _ = z.2 + ∫ r in s..u, E r (γ r).1 := by
          rw [hvel u hu]
          have hqval : trkS2_noise ν p s u =
              Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s) := rfl
          rw [hqval]
          abel
      _ = (η s).2 + ∫ r in s..u, E r (γ r).1 := by
          rw [show (η s).2 = z.2 by simp [η, hγs, trkS2_noise_zero]]
      _ = (η s).2 + (∫ r in s..u, (trkS2_refField T ν E p s r (η r)).2) := by
          rw [hInt_snd_eq]
      _ = (η s).2 + (∫ r in s..u, trkS2_refField T ν E p s r (η r)).2 := by
          rw [hInt_snd]

/-- A solution of the transformed integral equation gives a solution of the reference
equation on the same interval. -/
lemma trkS2_solOn_to_refFrom {ν : ℝ} {E : ℝ → Pos → Pos} {T s t : ℝ}
    {p : C(ℝ≥0, Pos)} {η : ℝ → Phase}
    (hT : 0 ≤ T) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hη : trkS2_IsSolOn (trkS2_refField T ν E p s) s t η) :
    trkS2IsRefFrom ν E s t (η s) p
      (fun u => ((η u).1, (η u).2 + trkS2_noise ν p s u)) := by
  let q : ℝ → Pos := fun u => trkS2_noise ν p s u
  let γ : ℝ → Phase := fun u => ((η u).1, (η u).2 + q u)
  have hqcont : Continuous q := trkS2_noise_continuous ν p s
  have hηcont : ContinuousOn η (Icc s t) := hη.continuousOn
  have hIntη : IntervalIntegrable
      (fun r : ℝ => trkS2_refField T ν E p s r (η r)) volume s t := hη.integrable
  have hγcont : ContinuousOn γ (Icc s t) := by
    have h1 : ContinuousOn (fun u => (η u).1) (Icc s t) :=
      continuous_fst.comp_continuousOn hηcont
    have h2 : ContinuousOn (fun u => (η u).2 + q u) (Icc s t) :=
      (continuous_snd.comp_continuousOn hηcont).add hqcont.continuousOn
    exact h1.prodMk h2
  have hIntF2 : IntervalIntegrable
      (fun r : ℝ => (trkS2_refField T ν E p s r (η r)).2) volume s t :=
    trkS2_intervals_snd hIntη
  have hintE : IntervalIntegrable (fun r => E r (γ r).1) volume s t := by
    refine hIntF2.congr_ae ?_
    rw [uIoc_of_le hst]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrI : r ∈ Icc s t := ⟨hr.1.le, hr.2⟩
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hrI.1, hrI.2.trans htT⟩
    have hcl : trkS2_clamp 0 T r = r := trkS2_clamp_eq hT hrT
    simp only [trkS2_refField, hcl, γ]
  refine ⟨hγcont, hintE, ?_, ?_, ?_⟩
  · apply Prod.ext
    · rfl
    · show (η s).2 + q s = (η s).2
      rw [show q s = 0 by simp [q, trkS2_noise_zero], add_zero]
  · intro u hu
    have hsub_uI : uIcc s u ⊆ uIcc s t := by
      rw [uIcc_of_le hu.1, uIcc_of_le hst]
      exact Icc_subset_Icc le_rfl hu.2
    have hInt_u : IntervalIntegrable
        (fun r : ℝ => trkS2_refField T ν E p s r (η r)) volume s u :=
      hIntη.mono_set hsub_uI
    have hEqF : ∀ r ∈ uIcc s u, (trkS2_refField T ν E p s r (η r)).1 = (γ r).2 := by
      intro r hr
      rw [uIcc_of_le hu.1] at hr
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, (hr.2.trans hu.2).trans htT⟩
      have hcl : trkS2_clamp 0 T r = r := trkS2_clamp_eq hT hrT
      simp only [trkS2_refField, hcl, γ]
      rfl
    have hInt1 := trkS2_integral_fst hInt_u
    have hEqU : (η u).1 = (η s).1 + (∫ r in s..u, trkS2_refField T ν E p s r (η r)).1 := by
      have h := congrArg Prod.fst (trkS2_IsSolOn.eq hη hu)
      simpa [Prod.fst_add] using h
    have hIntEq : (∫ r in s..u, (trkS2_refField T ν E p s r (η r)).1) =
        ∫ r in s..u, (γ r).2 := by
      refine intervalIntegral.integral_congr ?_
      intro r hr
      exact hEqF r (by simpa [uIcc_of_le hu.1] using hr)
    calc (γ u).1 = (η u).1 := rfl
      _ = (η s).1 + (∫ r in s..u, trkS2_refField T ν E p s r (η r)).1 := hEqU
      _ = (η s).1 + ∫ r in s..u, (trkS2_refField T ν E p s r (η r)).1 := by rw [hInt1]
      _ = (η s).1 + ∫ r in s..u, (γ r).2 := by rw [hIntEq]
      _ = (γ s).1 + ∫ r in s..u, (γ r).2 := rfl
  · intro u hu
    have hsub_uI : uIcc s u ⊆ uIcc s t := by
      rw [uIcc_of_le hu.1, uIcc_of_le hst]
      exact Icc_subset_Icc le_rfl hu.2
    have hInt_u : IntervalIntegrable
        (fun r : ℝ => trkS2_refField T ν E p s r (η r)) volume s u :=
      hIntη.mono_set hsub_uI
    have hEqF : ∀ r ∈ uIcc s u, (trkS2_refField T ν E p s r (η r)).2 = E r (γ r).1 := by
      intro r hr
      rw [uIcc_of_le hu.1] at hr
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, (hr.2.trans hu.2).trans htT⟩
      have hcl : trkS2_clamp 0 T r = r := trkS2_clamp_eq hT hrT
      simp only [trkS2_refField, hcl, γ]
    have hInt2 := trkS2_integral_snd hInt_u
    have hEqU : (η u).2 = (η s).2 + (∫ r in s..u, trkS2_refField T ν E p s r (η r)).2 := by
      have h := congrArg Prod.snd (trkS2_IsSolOn.eq hη hu)
      simpa [Prod.snd_add] using h
    have hIntEq : (∫ r in s..u, (trkS2_refField T ν E p s r (η r)).2) =
        ∫ r in s..u, E r (γ r).1 := by
      refine intervalIntegral.integral_congr ?_
      intro r hr
      exact hEqF r (by simpa [uIcc_of_le hu.1] using hr)
    calc (γ u).2 = (η u).2 + q u := rfl
      _ = ((η s).2 + (∫ r in s..u, trkS2_refField T ν E p s r (η r)).2) + q u := by
          rw [hEqU]
      _ = ((η s).2 + (∫ r in s..u, (trkS2_refField T ν E p s r (η r)).2)) + q u := by
          rw [hInt2]
      _ = ((η s).2 + ∫ r in s..u, E r (γ r).1) + q u := by
          rw [hIntEq]
      _ = ((η s).2 + ∫ r in s..u, E r (γ r).1) +
            Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s) := by
          have hqval : q u = Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s) := rfl
          rw [hqval]

/-- Uniqueness of reference solutions on `[s,t]` with the same initial phase. -/
lemma trkS2_refFrom_unique {ν : ℝ} {E : ℝ → Pos → Pos} {T L M s t : ℝ}
    {z : Phase} {p : C(ℝ≥0, Pos)} {γ₁ γ₂ : ℝ → Phase}
    (hFB : trkS2_FieldBound (trkS2_refField T ν E p s) T L M)
    (hT : 0 ≤ T) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (h₁ : trkS2IsRefFrom ν E s t z p γ₁) (h₂ : trkS2IsRefFrom ν E s t z p γ₂) :
    ∀ u ∈ Icc s t, γ₁ u = γ₂ u := by
  let η₁ : ℝ → Phase := fun u => ((γ₁ u).1, (γ₁ u).2 - trkS2_noise ν p s u)
  let η₂ : ℝ → Phase := fun u => ((γ₂ u).1, (γ₂ u).2 - trkS2_noise ν p s u)
  have hη₁ : trkS2_IsSolOn (trkS2_refField T ν E p s) s t η₁ :=
    trkS2_refFrom_to_solOn hT hs hst htT h₁
  have hη₂ : trkS2_IsSolOn (trkS2_refField T ν E p s) s t η₂ :=
    trkS2_refFrom_to_solOn hT hs hst htT h₂
  have hinit₁ : η₁ s = z := by
    apply Prod.ext
    · simp [η₁, h₁.2.2.1]
    · simp [η₁, h₁.2.2.1, trkS2_noise_zero]
  have hinit₂ : η₂ s = z := by
    apply Prod.ext
    · simp [η₂, h₂.2.2.1]
    · simp [η₂, h₂.2.2.1, trkS2_noise_zero]
  have heq := trkS2_sol_unique_on hFB hs hst htT hη₁ hη₂ z hinit₁ hinit₂
  intro u hu
  have h := heq u hu
  apply Prod.ext
  · have := congrArg Prod.fst h
    simpa [η₁, η₂] using this
  · have hsnd := congrArg Prod.snd h
    simp only [η₁, η₂] at hsnd
    have h' := congrArg (fun x : Pos => x + trkS2_noise ν p s u) hsnd
    simpa using h'

end VPFPChaos.Tracking.S2
