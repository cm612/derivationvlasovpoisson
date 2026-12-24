module

public import RieszChaos.Soft.Setup
public import CoulombCutoff.Infra.Flow.TimeDependent
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import RieszChaos.ProofsB.RieszFlowPotential
public import RieszChaos.Proofs.Centring

/-!
# Positivity transport for the regularised Coulomb profiles (B19, Direction A)

This module proves that the pointwise positivity of the initial datum
propagates to all times in `[0,T0]` along the characteristics of a bounded
Lipschitz time-continuous field.  It is used to derive
`SoftProfileCoulomb.positive_at` and `SoftRegularisedFamily.positive_at`
from initial-time positivity (TeX 2995–2996).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- The Vlasov vector field `(v, E_t(x))` associated with a time-dependent
spatial field `E`. -/
noncomputable def vlasovFieldOf (E : ℝ → Pos → Pos) (t : ℝ) (z : Phase) : Phase :=
  (velocity z, E t (position z))

lemma continuous_uncurry_vlasovFieldOf {E : ℝ → Pos → Pos}
    (hE : Continuous (Function.uncurry E)) :
    Continuous (Function.uncurry (vlasovFieldOf E)) := by
  have hpos : Continuous (fun p : ℝ × Phase => p.2.1) := continuous_snd.fst
  have hvel : Continuous (fun p : ℝ × Phase => p.2.2) := continuous_snd.snd
  have hE' : Continuous (fun p : ℝ × Phase => E p.1 p.2.1) :=
    hE.comp (continuous_fst.prodMk hpos)
  exact hvel.prodMk hE'

lemma lipschitzWith_vlasovFieldOf {E : ℝ → Pos → Pos} {L : ℝ} (_hL : 0 ≤ L)
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖) (t : ℝ) :
    LipschitzWith ⟨max 1 L, by positivity⟩ (vlasovFieldOf E t) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  have h1 : dist z.1 z'.1 = ‖z.1 - z'.1‖ := dist_eq_norm _ _
  have h2 : dist z.2 z'.2 = ‖z.2 - z'.2‖ := dist_eq_norm _ _
  have hF1 : dist (vlasovFieldOf E t z) (vlasovFieldOf E t z') =
      max (dist z.2 z'.2) (dist (E t z.1) (E t z'.1)) := by
    simp only [vlasovFieldOf, position, velocity]
    rw [Prod.dist_eq]
  rw [hF1, Prod.dist_eq, h1, h2]
  have hE : ‖E t z.1 - E t z'.1‖ ≤ L * ‖z.1 - z'.1‖ := hLip t z.1 z'.1
  have hK1 : (1 : ℝ) ≤ ((⟨max 1 L, by positivity⟩ : NNReal) : ℝ) := le_max_left _ _
  have hK2 : L ≤ ((⟨max 1 L, by positivity⟩ : NNReal) : ℝ) := le_max_right _ _
  have hdistE' : dist (E t z.1) (E t z'.1) =
      ‖E t z.1 - E t z'.1‖ := dist_eq_norm _ _
  have hdistE : dist (E t z.1) (E t z'.1) ≤
      ((⟨max 1 L, by positivity⟩ : NNReal) : ℝ) * max ‖z.1 - z'.1‖ ‖z.2 - z'.2‖ := by
    rw [hdistE']
    calc ‖E t z.1 - E t z'.1‖ ≤ L * ‖z.1 - z'.1‖ := hE
      _ ≤ ((⟨max 1 L, by positivity⟩ : NNReal) : ℝ) * ‖z.1 - z'.1‖ :=
          mul_le_mul_of_nonneg_right hK2 (norm_nonneg _)
      _ ≤ ((⟨max 1 L, by positivity⟩ : NNReal) : ℝ) *
            max ‖z.1 - z'.1‖ ‖z.2 - z'.2‖ :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hdistV : ‖z.2 - z'.2‖ ≤
      ((⟨max 1 L, by positivity⟩ : NNReal) : ℝ) * max ‖z.1 - z'.1‖ ‖z.2 - z'.2‖ := by
    have hle : ‖z.2 - z'.2‖ ≤ max ‖z.1 - z'.1‖ ‖z.2 - z'.2‖ := le_max_right _ _
    calc ‖z.2 - z'.2‖ ≤ max ‖z.1 - z'.1‖ ‖z.2 - z'.2‖ := hle
      _ ≤ ((⟨max 1 L, by positivity⟩ : NNReal) : ℝ) * max ‖z.1 - z'.1‖ ‖z.2 - z'.2‖ := by
          have hnn : 0 ≤ max ‖z.1 - z'.1‖ ‖z.2 - z'.2‖ := le_trans (norm_nonneg _) hle
          simpa using mul_le_mul_of_nonneg_right hK1 hnn
  exact max_le hdistV hdistE

/-- **Generic positivity transport.**  Let `f` solve the Vlasov equation
with the time-dependent field `E` classically on `[0,T0]`, where `E` is
jointly continuous and uniformly Lipschitz in the spatial variable.  If the
initial datum `f_0` is strictly positive, then `f_t` is strictly positive
for every `t ∈ [0,T0]`. -/
theorem positive_of_vlasov_field {T0 : ℝ} {f : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (hEcont : Continuous (Function.uncurry E))
    (hElip : ∃ L : ℝ, 0 ≤ L ∧ ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hfcont : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2)
      ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase)))
    (heq : ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
        ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase)) (t, z)
        (1, (velocity z, E t (position z))) = 0)
    (hpos0 : ∀ z : Phase, 0 < f 0 z) :
    ∀ t ∈ softTimeInterval T0, ∀ z : Phase, 0 < f t z := by
  obtain ⟨L, hL0, hLip⟩ := hElip
  let F : ℝ → Phase → Phase := vlasovFieldOf E
  have hFcont : Continuous (Function.uncurry F) := continuous_uncurry_vlasovFieldOf hEcont
  have hFlip : ∀ t : ℝ, LipschitzWith ⟨max 1 L, by positivity⟩ (F t) :=
    fun t => lipschitzWith_vlasovFieldOf hL0 hLip t
  obtain ⟨φ, hφ⟩ := CoulombCutoff.exists_flow_of_lipschitz_timedep hFcont hFlip
  intro t ht z
  -- define the function along the backward characteristic through `z`
  let g : ℝ → ℝ := fun r => f r (φ r t z)
  have hstrip : ∀ r ∈ softTimeInterval T0, (r, φ r t z) ∈
      (softTimeInterval T0) ×ˢ (Set.univ : Set Phase) := by
    intro r hr
    exact ⟨hr, Set.mem_univ _⟩
  have hgderiv : ∀ r ∈ softTimeInterval T0,
      HasDerivWithinAt g 0 (softTimeInterval T0) r := by
    intro r hr
    have hcurve : HasDerivWithinAt (fun s : ℝ => (s, φ s t z))
        (1, F r (φ r t z)) (softTimeInterval T0) r := by
      have htime : HasDerivWithinAt (fun s : ℝ => s) 1 (softTimeInterval T0) r :=
        hasDerivWithinAt_id r (softTimeInterval T0)
      have hphi : HasDerivWithinAt (fun s : ℝ => φ s t z) (F r (φ r t z))
          (softTimeInterval T0) r :=
        (hφ.deriv t z r).hasDerivWithinAt
      exact htime.prodMk hphi
    have hdiff : HasFDerivWithinAt (fun p : ℝ × Phase => f p.1 p.2)
        (fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
          ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase)) (r, φ r t z))
        ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase)) (r, φ r t z) :=
      ((hfcont.differentiableOn (by simp)) (r, φ r t z) (hstrip r hr)).hasFDerivWithinAt
    have hchain := hdiff.comp_hasDerivWithinAt r hcurve (fun s hs => hstrip s hs)
    have hval : fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
        ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase)) (r, φ r t z)
        (1, F r (φ r t z)) = 0 := by
      simpa [F, vlasovFieldOf, position, velocity] using heq r hr (φ r t z)
    simpa [g, Function.comp_def, hval] using hchain
  have hzero : (0 : ℝ) ∈ softTimeInterval T0 :=
    ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hconst : ‖g t - g 0‖ ≤ 0 := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun _ => (0 : ℝ)) (s := softTimeInterval T0) (C := 0)
      (fun r hr => by simpa using hgderiv r hr)
      (fun r hr => by simp)
      (convex_Icc (0 : ℝ) T0) (x := 0) (y := t) hzero ht
    simpa using h
  have hgt : g t = g 0 := by
    have := norm_le_zero_iff.mp hconst
    exact sub_eq_zero.mp this
  have hg0 : g t = f t z := by
    simp [g, hφ.self]
  have hg1 : g 0 = f 0 (φ 0 t z) := rfl
  rw [hg0, hg1] at hgt
  rw [hgt]
  exact hpos0 (φ 0 t z)


/-! ## Spatial-density bounds from the regularised rapid-decay package -/

/-- Pointwise decay of order `4` in the squared phase norm, obtained from
`SoftRegularity.rapid_decay` for derivative order `0` and weight `8`. -/
lemma soft_value_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hreg : SoftRegularity T0 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖f t z‖ ≤ C * (1 + phaseNormSq z) ^ (-4 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hreg.rapid_decay 0 (by norm_num) 8
  refine ⟨C, hC, ?_⟩
  intro t ht z
  have h := hbound t ht z
  rw [norm_iteratedFDeriv_zero] at h
  have hb : 0 < japaneseBracket z := japaneseBracket_pos z
  have hbr : japaneseBracket z ^ (8 : ℕ) = (1 + phaseNormSq z) ^ (4 : ℕ) := by
    have h2 : japaneseBracket z ^ 2 = 1 + phaseNormSq z := japaneseBracket_sq z
    calc japaneseBracket z ^ (8 : ℕ) = (japaneseBracket z ^ 2) ^ (4 : ℕ) := by ring
      _ = (1 + phaseNormSq z) ^ (4 : ℕ) := by rw [h2]
  have hpos : 0 < 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
  have h4 : 0 < (1 + phaseNormSq z) ^ (4 : ℕ) := by positivity
  have hle : (1 + phaseNormSq z) ^ (4 : ℕ) * ‖f t z‖ ≤ C := by
    rwa [hbr] at h
  have hup : ‖f t z‖ ≤ C / ((1 + phaseNormSq z) ^ (4 : ℕ)) := by
    rw [le_div_iff₀ h4]
    simpa [mul_comm] using hle
  have hinv : C / ((1 + phaseNormSq z) ^ (4 : ℕ)) =
      C * (1 + phaseNormSq z) ^ (-4 : ℝ) := by
    rw [div_eq_mul_inv]
    congr 1
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast]
  exact hup.trans_eq hinv

/-- Uniform spatial-density bound `|ρ_t(x)| ≤ C (1 + |x|²)^{-2}` from
`SoftRegularity`. -/
lemma soft_spatialDensity_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hreg : SoftRegularity T0 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      |spatialDensity f t x| ≤ C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := soft_value_bound hreg
  have h2 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) := integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  set I2 : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) with hI2
  have hI2_nonneg : 0 ≤ I2 := integral_nonneg fun v => by positivity
  refine ⟨C * I2, mul_nonneg hC hI2_nonneg, ?_⟩
  intro t ht x
  have hsliceInt : Integrable (fun v : Pos => f t (x, v)) (volume : Measure Pos) := by
    refine ((h2.const_mul (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)))).mono' ?_ ?_
    · exact ((hreg.slice_contDiff t ht).continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v => ?_
      have h := hbound t ht (x, v)
      have hle := one_add_phaseNormSq_rpow_neg_four_le x v
      calc ‖f t (x, v)‖
          ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) := h
        _ ≤ C * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle hC
        _ = (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by ring
  have hpt : ∀ v : Pos, ‖f t (x, v)‖ ≤
      (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
    intro v
    have h := hbound t ht (x, v)
    have hle := one_add_phaseNormSq_rpow_neg_four_le x v
    calc ‖f t (x, v)‖
        ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) := h
      _ ≤ C * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hle hC
      _ = (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by ring
  have hint2 : Integrable (fun v : Pos =>
      (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) :=
    h2.const_mul _
  have hmain : ‖spatialDensity f t x‖ ≤
      ∫ v : Pos, (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
    unfold spatialDensity
    calc ‖∫ v : Pos, f t (x, v)‖ ≤ ∫ v : Pos, ‖f t (x, v)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ _ := integral_mono hsliceInt.norm hint2 hpt
  rw [Real.norm_eq_abs] at hmain
  refine hmain.trans_eq ?_
  rw [integral_const_mul, ← hI2]
  ring

/-- Joint continuity of the spatial density `(t, x) ↦ ρ_t(x)` on `[0,T0]`. -/
lemma soft_spatialDensity_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hreg : SoftRegularity T0 f) :
    ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 p.2)
      ((softTimeInterval T0) ×ˢ (Set.univ : Set Pos)) := by
  obtain ⟨C, hC, hbound⟩ := soft_value_bound hreg
  have hb : Integrable (fun v : Pos => C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ))
      (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)).const_mul C
  have hcont : ContinuousOn
      (fun p : ℝ × Pos => spatialDensity f p.1 p.2)
      ((softTimeInterval T0) ×ˢ (Set.univ : Set Pos)) := by
    refine continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := ℝ)
      (s := (softTimeInterval T0) ×ˢ (Set.univ : Set Pos))
      (F := fun p v => f p.1 (p.2, v))
      (bound := fun v => C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)) ?_ ?_ hb ?_
    · intro p hp
      have h1 : Continuous (fun v : Pos => f p.1 (p.2, v)) :=
        (hreg.slice_contDiff p.1 hp.1).continuous.comp
          (continuous_const.prodMk continuous_id)
      exact h1.aestronglyMeasurable
    · intro p hp
      refine Filter.Eventually.of_forall fun v => ?_
      have h := hbound p.1 hp.1 (p.2, v)
      have hle := one_add_phaseNormSq_rpow_neg_le_velocity p.2 v (p := 4)
      calc ‖f p.1 (p.2, v)‖
          ≤ C * (1 + phaseNormSq ((p.2, v) : Phase)) ^ (-4 : ℝ) := h
        _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) :=
            mul_le_mul_of_nonneg_left hle hC
    · refine Filter.Eventually.of_forall fun v => ?_
      have hpath : ContinuousOn
          (fun p : ℝ × Pos => (p.1, (p.2, v)))
          ((softTimeInterval T0) ×ˢ (Set.univ : Set Pos)) := by fun_prop
      exact (hreg.joint_contDiff.continuousOn.comp hpath
        (fun p hp => ⟨hp.1, Set.mem_univ _⟩))
  simpa [spatialDensity] using hcont


/-! ## Weighted local integrability of the exact Coulomb kernel -/

/-- Elementary bound behind the local dominated convergence for the exact
Riesz field: the weight `(1 + |x₀ - z|²)⁻²` is bounded by a constant times
`(1 + |z|)⁻⁴`. -/
lemma one_add_sub_sq_rpow_neg_two_le (x0 z : Pos) :
    (1 + ‖x0 - z‖ ^ 2) ^ (-2 : ℝ) ≤
      16 * (1 + ‖x0‖) ^ 4 * (1 + ‖z‖) ^ (-4 : ℝ) := by
  have ha : 0 ≤ ‖x0‖ := norm_nonneg _
  have hr : 0 ≤ ‖z‖ := norm_nonneg _
  set a := ‖x0‖ with ha_def
  set r := ‖z‖ with hr_def
  have hcpos : 0 < 1 / (4 * (1 + a) ^ 2) := by positivity
  have key : 1 / (4 * (1 + a) ^ 2) * (1 + r) ^ 2 ≤ 1 + ‖x0 - z‖ ^ 2 := by
    by_cases hcases : r ≤ 2 * a + 1
    · have h1 : 1 / (4 * (1 + a) ^ 2) * (1 + r) ^ 2 ≤ 1 := by
        have h2 : 1 + r ≤ 2 * (1 + a) := by linarith
        have hsq : (1 + r) ^ 2 ≤ (2 * (1 + a)) ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) h2 2
        have hpos : 0 < 4 * (1 + a) ^ 2 := by positivity
        rw [div_mul_eq_mul_div, one_mul, div_le_one hpos]
        exact hsq.trans_eq (by ring)
      have hL : (1 : ℝ) ≤ 1 + ‖x0 - z‖ ^ 2 := by
        have := sq_nonneg ‖x0 - z‖
        linarith
      exact h1.trans hL
    · push Not at hcases
      have hdist : (1 + r) / 2 ≤ ‖x0 - z‖ := by
        have hz : z = (z - x0) + x0 := by abel
        have htri : r ≤ ‖x0 - z‖ + a := by
          calc r = ‖z‖ := rfl
            _ = ‖(z - x0) + x0‖ := congrArg norm hz
            _ ≤ ‖z - x0‖ + ‖x0‖ := norm_add_le (z - x0) x0
            _ = ‖x0 - z‖ + a := by rw [norm_sub_rev]
        nlinarith
      have hsq : (1 + r) ^ 2 / 4 ≤ ‖x0 - z‖ ^ 2 := by
        have hnn : 0 ≤ (1 + r) / 2 := by positivity
        have hsq' := sq_le_sq' (by linarith : -(‖x0 - z‖) ≤ (1 + r) / 2)
          hdist
        -- sq_le_sq' gives ...
        nlinarith [sq_nonneg (‖x0 - z‖ - (1 + r) / 2)]
      have hc : 1 / (4 * (1 + a) ^ 2) ≤ 1 / 4 := by
        apply one_div_le_one_div_of_le (by norm_num) ?_
        have : (1 : ℝ) ≤ (1 + a) ^ 2 := by
          have h1 : (1 : ℝ) ≤ 1 + a := by linarith
          nlinarith
        nlinarith
      have hL : (1 : ℝ) ≤ 1 + ‖x0 - z‖ ^ 2 := by
        have := sq_nonneg ‖x0 - z‖
        linarith
      calc 1 / (4 * (1 + a) ^ 2) * (1 + r) ^ 2
          ≤ 1 / 4 * (1 + r) ^ 2 := by
            exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (1 + r) ^ 2 / 4 := by ring
        _ ≤ ‖x0 - z‖ ^ 2 := hsq
        _ ≤ 1 + ‖x0 - z‖ ^ 2 := by linarith
  have hsmall_pos : 0 < 1 / (4 * (1 + a) ^ 2) * (1 + r) ^ 2 := by positivity
  have hpow := Real.rpow_le_rpow_of_nonpos hsmall_pos key (by norm_num : (-2 : ℝ) ≤ 0)
  have hDpos : 0 < 4 * (1 + a) ^ 2 := by positivity
  have hXpos : 0 < 1 + r := by positivity
  have hrhs : (1 / (4 * (1 + a) ^ 2) * (1 + r) ^ 2) ^ (-2 : ℝ) =
      16 * (1 + a) ^ 4 * (1 + r) ^ (-4 : ℝ) := by
    have hX4 : (1 + r) ^ (-4 : ℝ) = (((1 + r) ^ (4 : ℕ) : ℝ))⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hXpos.le,
        Real.rpow_natCast]
    rw [hX4]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hsmall_pos.le,
      Real.rpow_natCast]
    field_simp [hDpos.ne', hXpos.ne']
    ring
  rw [hrhs] at hpow
  simpa [ha_def, hr_def] using hpow

/-- Local comparison: when `x` is at distance at most one from `x₀`, the
weighted majorant at `x - z` is controlled by the weighted majorant at
`x₀ - z`. -/
lemma one_add_sub_sq_rpow_neg_two_le_of_dist_le_one {x x0 z : Pos}
    (h : ‖x - x0‖ ≤ 1) :
    (1 + ‖x - z‖ ^ 2) ^ (-2 : ℝ) ≤
      625 * (1 + ‖x0 - z‖ ^ 2) ^ (-2 : ℝ) := by
  have hb : 0 ≤ ‖x0 - z‖ := norm_nonneg _
  have key : 1 + ‖x - z‖ ^ 2 ≥ (1 / 25) * (1 + ‖x0 - z‖ ^ 2) := by
    by_cases hb2 : ‖x0 - z‖ < 2
    · have hL : (1 : ℝ) ≤ 1 + ‖x - z‖ ^ 2 := by
        have := sq_nonneg ‖x - z‖; linarith
      have hR : (1 / 25) * (1 + ‖x0 - z‖ ^ 2) ≤ 1 := by
        have hsq : ‖x0 - z‖ ^ 2 < 4 := by nlinarith
        nlinarith
      exact hR.trans hL
    · push Not at hb2
      have hdist : ‖x0 - z‖ / 2 ≤ ‖x - z‖ := by
        have htri : ‖x0 - z‖ ≤ ‖x - z‖ + ‖x - x0‖ := by
          have h1 : ‖x0 - z‖ = ‖(x0 - x) + (x - z)‖ := by congr 1; abel
          rw [h1]
          calc ‖(x0 - x) + (x - z)‖ ≤ ‖x0 - x‖ + ‖x - z‖ := norm_add_le _ _
            _ = ‖x - z‖ + ‖x - x0‖ := by rw [norm_sub_rev (x0) x, add_comm]
        nlinarith
      have hsq : ‖x0 - z‖ ^ 2 / 4 ≤ ‖x - z‖ ^ 2 := by
        have hnn : 0 ≤ ‖x0 - z‖ / 2 := by positivity
        nlinarith [sq_nonneg (‖x - z‖ - ‖x0 - z‖ / 2)]
      nlinarith
  have hsmall_pos : 0 < (1 / 25) * (1 + ‖x0 - z‖ ^ 2) := by positivity
  have hpow := Real.rpow_le_rpow_of_nonpos hsmall_pos key (by norm_num : (-2 : ℝ) ≤ 0)
  have hYpos : 0 < 1 + ‖x0 - z‖ ^ 2 := by positivity
  have hrhs : (1 / 25 * (1 + ‖x0 - z‖ ^ 2)) ^ (-2 : ℝ) =
      (625 : ℝ) * (1 + ‖x0 - z‖ ^ 2) ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hsmall_pos.le,
      Real.rpow_natCast]
    have hY : (1 + ‖x0 - z‖ ^ 2) ^ (-((2 : ℕ) : ℝ)) =
        (((1 + ‖x0 - z‖ ^ 2) ^ (2 : ℕ) : ℝ))⁻¹ := by
      rw [Real.rpow_neg hYpos.le, Real.rpow_natCast]
    rw [hY]
    field_simp [hYpos.ne']
    norm_num
  rw [hrhs] at hpow
  exact hpow

/-- Integrability of the shifted weighted Riesz kernel
`z ↦ (1 + |x₀ - z|²)⁻² |K(z)|` for `K = rieszKernel 2`. -/
lemma integrable_weighted_rieszKernel_two (x0 : Pos) :
    Integrable (fun z : Pos => (1 + ‖x0 - z‖ ^ 2) ^ (-2 : ℝ) * ‖rieszKernel 2 z‖)
      (volume : Measure Pos) := by
  have h2 : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have h0 := RieszChaos.Proofs.pr_kernel_weight_integrable h2 (0 : Pos)
  -- simplify the base kernel at w = 0
  have h0' : Integrable (fun z : Pos => ‖rieszKernel 2 z‖ * (1 + ‖z‖) ^ (-4 : ℝ))
      (volume : Measure Pos) := by
    simpa using h0
  have hC : 0 ≤ 16 * (1 + ‖x0‖) ^ 4 := by positivity
  have hbound_int : Integrable
      (fun z : Pos => (16 * (1 + ‖x0‖) ^ 4) * (‖rieszKernel 2 z‖ * (1 + ‖z‖) ^ (-4 : ℝ)))
      (volume : Measure Pos) := h0'.const_mul _
  refine hbound_int.mono' ?_ ?_
  · have hmeasK : Measurable (fun z : Pos => ‖rieszKernel 2 z‖) :=
      (RieszChaos.ProofsB.measurable_rieszKernel 2).norm
    have hmeasW : Measurable (fun z : Pos => (1 + ‖x0 - z‖ ^ 2) ^ (-2 : ℝ)) := by
      fun_prop
    exact (hmeasW.mul hmeasK).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    have hnn : 0 ≤ (1 + ‖x0 - z‖ ^ 2) ^ (-2 : ℝ) * ‖rieszKernel 2 z‖ := by positivity
    rw [abs_of_nonneg hnn]
    have hw := one_add_sub_sq_rpow_neg_two_le x0 z
    calc (1 + ‖x0 - z‖ ^ 2) ^ (-2 : ℝ) * ‖rieszKernel 2 z‖
        ≤ (16 * (1 + ‖x0‖) ^ 4 * (1 + ‖z‖) ^ (-4 : ℝ)) * ‖rieszKernel 2 z‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ = (16 * (1 + ‖x0‖) ^ 4) * (‖rieszKernel 2 z‖ * (1 + ‖z‖) ^ (-4 : ℝ)) := by ring


/-- Translation identity for the convolution field:
`(K * ρ)(x) = ∫ z, ρ(x - z) • K z`. -/
lemma kernelRieszField_eq_integral_sub {K : Pos → Pos} {f : ℝ → Phase → ℝ}
    (t : ℝ) (x : Pos) :
    kernelRieszField K f t x =
      ∫ z : Pos, spatialDensity f t (x - z) • K z := by
  unfold kernelRieszField
  rw [← integral_sub_left_eq_self
    (fun y : Pos => spatialDensity f t y • K (x - y)) (volume : Measure Pos) x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp

/-- Joint continuity of the exact Coulomb field
`(t, x) ↦ ∫ ρ_t(y) K(x - y) dy` on `[0,T0] × ℝ³` for a `SoftRegularity`
profile.  The proof translates the singularity to the origin and applies
dominated convergence with the locally integrable majorant
`(1 + |x₀ - z|²)⁻² |K(z)|`. -/
lemma continuousOn_kernelRieszField_rieszKernel_two {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hreg : SoftRegularity T0 f) :
    ContinuousOn (fun p : ℝ × Pos => kernelRieszField (rieszKernel 2) f p.1 p.2)
      ((softTimeInterval T0) ×ˢ (Set.univ : Set Pos)) := by
  obtain ⟨Cρ, hCρ0, hρbound⟩ := soft_spatialDensity_bound hreg
  have hρcont := soft_spatialDensity_continuousOn hreg
  let D : Set (ℝ × Pos) := (softTimeInterval T0) ×ˢ (Set.univ : Set Pos)
  let Efun : ℝ × Pos → Pos := fun p => kernelRieszField (rieszKernel 2) f p.1 p.2
  let Ifun : ℝ × Pos → Pos :=
    fun p => ∫ z : Pos, spatialDensity f p.1 (p.2 - z) • rieszKernel 2 z
  have hEq : Efun = Ifun := by
    funext p
    exact kernelRieszField_eq_integral_sub p.1 p.2
  intro p0 hp0
  rcases p0 with ⟨t0, x0⟩
  let U : Set (ℝ × Pos) := Set.Ioo (t0 - 1) (t0 + 1) ×ˢ Metric.ball x0 1
  let s : Set (ℝ × Pos) := D ∩ U
  have hUopen : IsOpen U := isOpen_Ioo.prod Metric.isOpen_ball
  have hp0U : (t0, x0) ∈ U :=
    ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self (by norm_num)⟩
  have hs_nhds : s ∈ 𝓝[D] (t0, x0) := by
    rw [mem_nhdsWithin]
    exact ⟨U, hUopen, hp0U, fun p hp => ⟨hp.2, hp.1⟩⟩
  have hs_cont : ContinuousOn Ifun s := by
    refine continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := Pos)
      (s := s)
      (F := fun p z => spatialDensity f p.1 (p.2 - z) • rieszKernel 2 z)
      (bound := fun z => Cρ * 625 *
        ((1 + ‖x0 - z‖ ^ 2) ^ (-2 : ℝ) * ‖rieszKernel 2 z‖)) ?_ ?_ ?_ ?_
    · intro p hp
      have hpD : p.1 ∈ softTimeInterval T0 := hp.1.1
      have hcont_slice : Continuous (fun y : Pos => spatialDensity f p.1 y) := by
        have hmap : Continuous (fun y : Pos => (p.1, y)) :=
          continuous_const.prodMk continuous_id
        have hcomp : ContinuousOn
            ((fun q : ℝ × Pos => spatialDensity f q.1 q.2) ∘ (fun y : Pos => (p.1, y)))
            (Set.univ : Set Pos) :=
          hρcont.comp (f := fun y : Pos => (p.1, y)) (s := Set.univ)
            (g := fun q : ℝ × Pos => spatialDensity f q.1 q.2) (t := D)
            hmap.continuousOn (fun y hy => ⟨hpD, Set.mem_univ y⟩)
        simpa [Function.comp_def] using continuousOn_univ.mp hcomp
      have hmeas_rho : Measurable (fun z : Pos => spatialDensity f p.1 (p.2 - z)) :=
        hcont_slice.measurable.comp (measurable_const.sub measurable_id)
      exact (hmeas_rho.smul (measurable_rieszKernel 2)).aestronglyMeasurable
    · intro p hp
      refine Filter.Eventually.of_forall fun z => ?_
      have hpD : p.1 ∈ softTimeInterval T0 := hp.1.1
      have hpx : ‖p.2 - x0‖ ≤ 1 := by
        have hmem := hp.2.2
        rw [Metric.mem_ball, dist_eq_norm] at hmem
        exact hmem.le
      have hρb := hρbound p.1 hpD (p.2 - z)
      have hw := one_add_sub_sq_rpow_neg_two_le_of_dist_le_one
        (x := p.2) (x0 := x0) (z := z) hpx
      have hnorm : ‖spatialDensity f p.1 (p.2 - z) • rieszKernel 2 z‖ =
          |spatialDensity f p.1 (p.2 - z)| * ‖rieszKernel 2 z‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      rw [hnorm]
      calc |spatialDensity f p.1 (p.2 - z)| * ‖rieszKernel 2 z‖
          ≤ (Cρ * (1 + ‖p.2 - z‖ ^ 2) ^ (-2 : ℝ)) * ‖rieszKernel 2 z‖ :=
            mul_le_mul_of_nonneg_right hρb (norm_nonneg _)
        _ ≤ (Cρ * (625 * (1 + ‖x0 - z‖ ^ 2) ^ (-2 : ℝ))) * ‖rieszKernel 2 z‖ := by
            gcongr
        _ = Cρ * 625 *
              ((1 + ‖x0 - z‖ ^ 2) ^ (-2 : ℝ) * ‖rieszKernel 2 z‖) := by ring
    · exact (integrable_weighted_rieszKernel_two x0).const_mul (Cρ * 625)
    · refine Filter.Eventually.of_forall fun z => ?_
      have hmap : ContinuousOn (fun p : ℝ × Pos => (p.1, p.2 - z)) s := by
        exact continuousOn_fst.prodMk (continuousOn_snd.sub continuousOn_const)
      have hcomp : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 (p.2 - z)) s :=
        hρcont.comp hmap (fun p hp => ⟨hp.1.1, Set.mem_univ _⟩)
      exact hcomp.smul continuousOn_const
  have hs_cont_E : ContinuousOn Efun s := by
    rw [hEq]
    exact hs_cont
  have hwithin : ContinuousWithinAt Efun s (t0, x0) :=
    hs_cont_E.continuousWithinAt ⟨hp0, hp0U⟩
  exact hwithin.mono_of_mem_nhdsWithin hs_nhds


/-! ## Continuity of the regularised kernel and field -/

/-- Continuity of the regularised Coulomb kernel `K^d = regularisedKernel 2 χ d`
for `d > 0` and `SmoothCutoff χ`. -/
lemma continuous_regularisedKernel_two {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {d : ℝ} (hd : 0 < d) :
    Continuous (regularisedKernel 2 χ d) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : ‖x‖ < d
  · have hev : regularisedKernel 2 χ d =ᶠ[𝓝 x] fun _ => (0 : Pos) := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
      exact regularisedKernel_eq_zero_of_norm_le hχ hd hy.le
    exact continuousAt_const.congr_of_eventuallyEq hev
  · push Not at hx
    have hx0 : x ≠ 0 := by
      intro h
      subst h
      simp at hx
      linarith
    have hfactor : ContinuousAt (fun y : Pos => 1 - χ (‖y‖ / d)) x := by
      have hnorm : Continuous (fun y : Pos => ‖y‖ / d) :=
        continuous_norm.div_const d
      have hrange : ∀ y : Pos, ‖y‖ / d ∈ Set.Ici (0 : ℝ) := fun y =>
        div_nonneg (norm_nonneg y) hd.le
      have hχcomp : Continuous (fun y : Pos => χ (‖y‖ / d)) :=
        hχ.contDiffOn.continuousOn.comp_continuous hnorm hrange
      exact (continuous_const.sub hχcomp).continuousAt
    have hK : ContinuousAt (rieszKernel 2) x :=
      (contDiffAt_rieszKernel_one (by norm_num : (1 : ℝ) < 2) hx0).continuousAt
    have hprod : ContinuousAt
        (fun y : Pos => (1 - χ (‖y‖ / d)) • rieszKernel 2 y) x :=
      hfactor.smul hK
    have heq : regularisedKernel 2 χ d =ᶠ[𝓝 x]
        fun y : Pos => (1 - χ (‖y‖ / d)) • rieszKernel 2 y :=
      Filter.Eventually.of_forall fun y => regularisedKernel_of_pos hd y
    exact hprod.congr_of_eventuallyEq heq

/-- Global bound for the regularised Coulomb kernel:
`‖K^d(z)‖ ≤ d⁻²` for `d ≥ 0` (with the Lean convention `0⁻² = 0`). -/
lemma norm_regularisedKernel_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {d : ℝ} (hd : 0 ≤ d) (z : Pos) :
    ‖regularisedKernel 2 χ d z‖ ≤ d ^ (-2 : ℝ) := by
  rcases eq_or_lt_of_le hd with h0 | hpos
  · subst h0
    rw [regularisedKernel_of_nonpos (by norm_num)]
    simp [Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
  · by_cases hzd : ‖z‖ ≤ d
    · rw [regularisedKernel_eq_zero_of_norm_le hχ hpos hzd]
      simpa using Real.rpow_nonneg hd (-2 : ℝ)
    · push Not at hzd
      rw [regularisedKernel_of_pos hpos z]
      have hχval := hχ.mem_Icc (div_nonneg (norm_nonneg z) hpos.le)
      have hcoef : |1 - χ (‖z‖ / d)| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [hχval.2])]
        linarith [hχval.1]
      have hKz : ‖rieszKernel 2 z‖ ≤ ‖z‖ ^ (-2 : ℝ) := by
        by_cases hz : z = 0
        · subst hz; simp [rieszKernel_zero, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
        · exact (norm_rieszKernel 2 hz).le
      calc ‖(1 - χ (‖z‖ / d)) • rieszKernel 2 z‖
          = |1 - χ (‖z‖ / d)| * ‖rieszKernel 2 z‖ := norm_smul _ _
        _ ≤ 1 * ‖z‖ ^ (-2 : ℝ) :=
            mul_le_mul hcoef hKz (norm_nonneg _) (by norm_num)
        _ ≤ d ^ (-2 : ℝ) := by
            rw [one_mul]
            exact Real.rpow_le_rpow_of_nonpos hpos hzd.le (by norm_num)

/-- Joint continuity of the regularised field `E_t^d` on `[0,T0] × ℝ³`. -/
lemma continuousOn_regularisedRieszField {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hreg : SoftRegularity T0 f) {d : ℝ} (hd : 0 ≤ d) :
    ContinuousOn (fun p : ℝ × Pos => regularisedRieszField 2 χ d f p.1 p.2)
      ((softTimeInterval T0) ×ˢ (Set.univ : Set Pos)) := by
  obtain ⟨Cρ, hCρ0, hρbound⟩ := soft_spatialDensity_bound hreg
  have hρcont := soft_spatialDensity_continuousOn hreg
  let D : Set (ℝ × Pos) := (softTimeInterval T0) ×ˢ (Set.univ : Set Pos)
  have hKbound : ∀ z : Pos, ‖regularisedKernel 2 χ d z‖ ≤ d ^ (-2 : ℝ) :=
    norm_regularisedKernel_le hχ hd
  have hKcont : Continuous (regularisedKernel 2 χ d) := by
    rcases eq_or_lt_of_le hd with h0 | hpos
    · subst h0
      have : regularisedKernel 2 χ 0 = fun _ => (0 : Pos) := by
        funext z
        rw [regularisedKernel_of_nonpos (by norm_num)]
      rw [this]
      exact continuous_const
    · exact continuous_regularisedKernel_two hχ hpos
  have h2 : Integrable (fun y : Pos => (1 + ‖y‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) := integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  have hdval : 0 ≤ d ^ (-2 : ℝ) := Real.rpow_nonneg hd _
  have hbound_int : Integrable
      (fun y : Pos => Cρ * d ^ (-2 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) := h2.const_mul (Cρ * d ^ (-2 : ℝ))
  refine continuousOn_of_dominated (μ := (volume : Measure Pos))
    (X := ℝ × Pos) (α := Pos) (G := Pos) (s := D)
    (F := fun p y => spatialDensity f p.1 y • regularisedKernel 2 χ d (p.2 - y))
    (bound := fun y => Cρ * d ^ (-2 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) ?_ ?_ hbound_int ?_
  · intro p hp
    have hpD : p.1 ∈ softTimeInterval T0 := hp.1
    have hcont_slice : Continuous (fun y : Pos => spatialDensity f p.1 y) := by
      have hmap : Continuous (fun y : Pos => (p.1, y)) :=
        continuous_const.prodMk continuous_id
      have hcomp : ContinuousOn
          ((fun q : ℝ × Pos => spatialDensity f q.1 q.2) ∘ (fun y : Pos => (p.1, y)))
          (Set.univ : Set Pos) :=
        hρcont.comp (f := fun y : Pos => (p.1, y)) (s := Set.univ)
          (g := fun q : ℝ × Pos => spatialDensity f q.1 q.2) (t := D)
          hmap.continuousOn (fun y hy => ⟨hpD, Set.mem_univ y⟩)
      simpa [Function.comp_def] using continuousOn_univ.mp hcomp
    have hmeas_rho : Measurable (fun y : Pos => spatialDensity f p.1 y) :=
      hcont_slice.measurable
    have hmeas_K : Measurable (fun y : Pos => regularisedKernel 2 χ d (p.2 - y)) :=
      hKcont.measurable.comp (measurable_const.sub measurable_id)
    exact (hmeas_rho.smul hmeas_K).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun y => ?_
    have hρb := hρbound p.1 hp.1 y
    have hnorm : ‖spatialDensity f p.1 y • regularisedKernel 2 χ d (p.2 - y)‖ =
        |spatialDensity f p.1 y| * ‖regularisedKernel 2 χ d (p.2 - y)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    rw [hnorm]
    calc |spatialDensity f p.1 y| * ‖regularisedKernel 2 χ d (p.2 - y)‖
        ≤ (Cρ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) * d ^ (-2 : ℝ) :=
          mul_le_mul hρb (hKbound (p.2 - y)) (norm_nonneg _)
            (mul_nonneg hCρ0 (Real.rpow_nonneg (by positivity) _))
      _ = Cρ * d ^ (-2 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by ring
  · refine Filter.Eventually.of_forall fun y => ?_
    have hρt : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y) D := by
      have hmap : ContinuousOn (fun p : ℝ × Pos => (p.1, y)) D :=
        continuousOn_fst.prodMk continuousOn_const
      exact hρcont.comp (f := fun p : ℝ × Pos => (p.1, y)) (s := D)
        (g := fun q : ℝ × Pos => spatialDensity f q.1 q.2) (t := D)
        hmap (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    have hKcomp : ContinuousOn (fun p : ℝ × Pos => regularisedKernel 2 χ d (p.2 - y)) D :=
      hKcont.comp_continuousOn (continuousOn_snd.sub continuousOn_const)
    exact hρt.smul hKcomp

/-- Extract the spatial Lipschitz constant from a `SoftBoundedLipschitz`
assumption on a field `(t,z) ↦ E_t(position z)`. -/
lemma lipschitz_field_of_softBoundedLipschitz {T0 : ℝ} {K : Pos → Pos}
    {f : ℝ → Phase → ℝ}
    (h : SoftBoundedLipschitz T0 (fun t z => kernelRieszField K f t (position z))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ softTimeInterval T0, ∀ x y : Pos,
      ‖kernelRieszField K f t x - kernelRieszField K f t y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL0, hL⟩ := h.lipschitz
  refine ⟨L, hL0, ?_⟩
  intro t ht x y
  have hxy := hL t ht (x, (0 : Pos)) (y, (0 : Pos))
  have hdist : phaseDist ((x, (0 : Pos)) : Phase) ((y, (0 : Pos)) : Phase) = ‖x - y‖ := by
    simp [phaseDist, phaseNorm, phaseNormSq]
  simpa [hdist, position, velocity] using hxy


/-! ## Initial-time positivity and its time transport -/

/-- Clamp a time to the interval `[0,T0]`. -/
noncomputable def softTimeClamp (T0 t : ℝ) : ℝ :=
  max 0 (min T0 t)

lemma softTimeClamp_mem {T0 : ℝ} (hT0 : 0 < T0) (t : ℝ) :
    softTimeClamp T0 t ∈ softTimeInterval T0 := by
  unfold softTimeClamp
  constructor
  · exact le_max_left _ _
  · have h1 : min T0 t ≤ T0 := min_le_left _ _
    exact max_le hT0.le h1

lemma softTimeClamp_eq_of_mem {T0 t : ℝ} (ht : t ∈ softTimeInterval T0) :
    softTimeClamp T0 t = t := by
  unfold softTimeClamp
  rw [min_eq_right ht.2, max_eq_right ht.1]

lemma continuous_softTimeClamp (T0 : ℝ) : Continuous (softTimeClamp T0) := by
  unfold softTimeClamp
  fun_prop

/-- **Positivity at later times for the limiting Coulomb profile.**
TeX 2995–2996 assumes only that the common initial datum is positive; the
Vlasov equation transports this positivity along the characteristics of
the bounded Lipschitz time-continuous Coulomb field. -/
theorem SoftProfileCoulomb.positive_at {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    ∀ z : Phase, 0 < f t z := by
  intro z
  by_cases hT0 : 0 < T0
  · let E : ℝ → Pos → Pos := fun s x =>
      kernelRieszField (rieszKernel 2) f (softTimeClamp T0 s) x
    have hmem : ∀ s : ℝ, softTimeClamp T0 s ∈ softTimeInterval T0 :=
      softTimeClamp_mem hT0
    have hcontD : ContinuousOn
        (fun q : ℝ × Pos => kernelRieszField (rieszKernel 2) f q.1 q.2)
        ((softTimeInterval T0) ×ˢ (Set.univ : Set Pos)) :=
      continuousOn_kernelRieszField_rieszKernel_two hf.regularity
    have hEcont : Continuous (Function.uncurry E) := by
      have hmap : Continuous (fun p : ℝ × Pos =>
          (softTimeClamp T0 p.1, p.2)) :=
        ((continuous_softTimeClamp T0).comp continuous_fst).prodMk continuous_snd
      have hcomp : ContinuousOn
          ((fun q : ℝ × Pos => kernelRieszField (rieszKernel 2) f q.1 q.2) ∘
            (fun p : ℝ × Pos => (softTimeClamp T0 p.1, p.2)))
          (Set.univ : Set (ℝ × Pos)) :=
        hcontD.comp (f := fun p : ℝ × Pos => (softTimeClamp T0 p.1, p.2))
          (s := Set.univ)
          (g := fun q : ℝ × Pos => kernelRieszField (rieszKernel 2) f q.1 q.2)
          (t := (softTimeInterval T0) ×ˢ (Set.univ : Set Pos))
          hmap.continuousOn (fun p hp => ⟨hmem p.1, Set.mem_univ p.2⟩)
      change Continuous (fun p : ℝ × Pos =>
        kernelRieszField (rieszKernel 2) f (softTimeClamp T0 p.1) p.2)
      exact continuousOn_univ.mp hcomp
    obtain ⟨L, hL0, hL⟩ :=
      lipschitz_field_of_softBoundedLipschitz hf.field_boundedLipschitz
    have hElip : ∃ L : ℝ, 0 ≤ L ∧
        ∀ (s : ℝ) (x y : Pos), ‖E s x - E s y‖ ≤ L * ‖x - y‖ := by
      refine ⟨L, hL0, fun s x y => ?_⟩
      exact hL (softTimeClamp T0 s) (hmem s) x y
    have heq : ∀ s ∈ softTimeInterval T0, ∀ z : Phase,
        fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
          ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase)) (s, z)
          (1, (velocity z, E s (position z))) = 0 := by
      intro s hs z
      have hEeq : E s (position z) =
          kernelRieszField (rieszKernel 2) f s (position z) := by
        simp [E, position, softTimeClamp_eq_of_mem hs]
      rw [hEeq]
      exact hf.classical.equation s hs z
    exact positive_of_vlasov_field hEcont hElip hf.classical.contDiffOn heq hf.positive t ht z
  · have ht0 : t = 0 := by
      have hle : t ≤ 0 := le_trans ht.2 (le_of_not_gt hT0)
      exact le_antisymm hle ht.1
    simpa [ht0] using hf.positive z

/-- **Positivity at later times for the regularised family.**
TeX 2995–2996 assumes only that the common initial datum is positive; for
each `N`, the regularised Vlasov equation transports this positivity along
the characteristics of its bounded Lipschitz time-continuous field
`E_t^{d_N}`. -/
theorem SoftRegularisedFamily.positive_at {σ T0 : ℝ} {χ : ℝ → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (hχ : SmoothCutoff χ)
    (hf : SoftRegularisedFamily σ T0 χ fd) (N : ℕ) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ∀ z : Phase, 0 < fd N t z := by
  intro z
  by_cases hT0 : 0 < T0
  · have hregN : SoftRegularity T0 (fd N) := by
      refine ⟨hf.regularity.joint_contDiff N, hf.regularity.slice_contDiff N, ?_⟩
      intro j hj k
      obtain ⟨C, hC, hbound⟩ := hf.regularity.rapid_decay j hj k
      exact ⟨C, hC, fun t ht z => hbound N t ht z⟩
    let d : ℝ := softCutoffScale σ N
    have hd : 0 ≤ d := softCutoffScale_nonneg σ N
    let E : ℝ → Pos → Pos := fun s x =>
      regularisedRieszField 2 χ d (fd N) (softTimeClamp T0 s) x
    have hmem : ∀ s : ℝ, softTimeClamp T0 s ∈ softTimeInterval T0 :=
      softTimeClamp_mem hT0
    have hcontD : ContinuousOn
        (fun q : ℝ × Pos => regularisedRieszField 2 χ d (fd N) q.1 q.2)
        ((softTimeInterval T0) ×ˢ (Set.univ : Set Pos)) :=
      continuousOn_regularisedRieszField hχ hregN hd
    have hEcont : Continuous (Function.uncurry E) := by
      have hmap : Continuous (fun p : ℝ × Pos =>
          (softTimeClamp T0 p.1, p.2)) :=
        ((continuous_softTimeClamp T0).comp continuous_fst).prodMk continuous_snd
      have hcomp : ContinuousOn
          ((fun q : ℝ × Pos => regularisedRieszField 2 χ d (fd N) q.1 q.2) ∘
            (fun p : ℝ × Pos => (softTimeClamp T0 p.1, p.2)))
          (Set.univ : Set (ℝ × Pos)) :=
        hcontD.comp (f := fun p : ℝ × Pos => (softTimeClamp T0 p.1, p.2))
          (s := Set.univ)
          (g := fun q : ℝ × Pos => regularisedRieszField 2 χ d (fd N) q.1 q.2)
          (t := (softTimeInterval T0) ×ˢ (Set.univ : Set Pos))
          hmap.continuousOn (fun p hp => ⟨hmem p.1, Set.mem_univ p.2⟩)
      change Continuous (fun p : ℝ × Pos =>
        regularisedRieszField 2 χ d (fd N) (softTimeClamp T0 p.1) p.2)
      exact continuousOn_univ.mp hcomp
    obtain ⟨L, hL0, hL⟩ := hf.field_boundedLipschitz.lipschitz
    have hElip : ∃ L : ℝ, 0 ≤ L ∧
        ∀ (s : ℝ) (x y : Pos), ‖E s x - E s y‖ ≤ L * ‖x - y‖ := by
      refine ⟨L, hL0, fun s x y => ?_⟩
      have hxy := hL N (softTimeClamp T0 s) (hmem s)
        ((x, (0 : Pos)) : Phase) ((y, (0 : Pos)) : Phase)
      have hdist : phaseDist ((x, (0 : Pos)) : Phase) ((y, (0 : Pos)) : Phase) =
          ‖x - y‖ := by
        simp [phaseDist, phaseNorm, phaseNormSq]
      simpa [E, softRegularisedFieldFamily, regularisedRieszField, position, hdist] using hxy
    have heq : ∀ s ∈ softTimeInterval T0, ∀ z : Phase,
        fderivWithin ℝ (fun p : ℝ × Phase => fd N p.1 p.2)
          ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase)) (s, z)
          (1, (velocity z, E s (position z))) = 0 := by
      intro s hs z
      have hEeq : E s (position z) =
          kernelRieszField (regularisedKernel 2 χ d) (fd N) s (position z) := by
        simp [E, kernelRieszField, regularisedRieszField, position,
          softTimeClamp_eq_of_mem hs]
      rw [hEeq]
      exact (hf.classical N).equation s hs z
    exact positive_of_vlasov_field hEcont hElip (hf.classical N).contDiffOn heq
      (fun z => hf.positive N z) t ht z
  · have ht0 : t = 0 := by
      have hle : t ≤ 0 := le_trans ht.2 (le_of_not_gt hT0)
      exact le_antisymm hle ht.1
    simpa [ht0] using hf.positive N z


/-- Positivity at later times for the `SoftBounds`-decorated limiting
profile (inherited from `SoftProfileCoulomb.positive_at`). -/
theorem SoftProfileCoulombBounded.positive_at {T0 : ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulombBounded T0 B f)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    ∀ z : Phase, 0 < f t z :=
  SoftProfileCoulomb.positive_at hf.toSoftProfileCoulomb ht

/-- Positivity at later times for the `SoftBounds`-decorated regularised
family (inherited from `SoftRegularisedFamily.positive_at`). -/
theorem SoftRegularisedFamilyBounded.positive_at {σ T0 : ℝ} {χ : ℝ → ℝ}
    {B : SoftBounds} {fd : ℕ → ℝ → Phase → ℝ} (hχ : SmoothCutoff χ)
    (hf : SoftRegularisedFamilyBounded σ T0 χ B fd) (N : ℕ) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ∀ z : Phase, 0 < fd N t z :=
  SoftRegularisedFamily.positive_at hχ hf.toSoftRegularisedFamily N ht

end RieszChaos.ProofsB
