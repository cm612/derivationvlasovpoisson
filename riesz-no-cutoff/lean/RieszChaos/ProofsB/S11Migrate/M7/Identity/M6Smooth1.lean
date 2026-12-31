module

public import RieszChaos.Setting.ProfileDefs
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import CoulombCutoff.Infra.Potential.LocalIntegrability

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos

namespace RieszChaos.ProofsB.S11Migrate.M7.M6Smooth

/-- Nonnegative classical Vlasov profile data needed for Riesz-field regularity:
positive time horizon, classical solution, uniform Schwartz bounds.  The
positivity and flatness fields of `FlatProfile` are not needed for the field
estimates below. -/
structure SgcSmooth (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  hT : 0 < T
  classical : IsClassicalVlasovOnInterval α T f
  schwartz : UniformSchwartz T f

lemma schwartz_value_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcSmooth α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖f t z‖ ≤ C * (1 + phaseNormSq z) ^ (-4 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hf.schwartz.bound 0 8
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

lemma schwartz_fderiv_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcSmooth α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (f t) z‖ ≤ C * (1 + phaseNormSq z) ^ (-5 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hf.schwartz.bound 1 10
  refine ⟨C, hC, ?_⟩
  intro t ht z
  have h := hbound t ht z
  rw [norm_iteratedFDeriv_one] at h
  have hbr : japaneseBracket z ^ (10 : ℕ) = (1 + phaseNormSq z) ^ (5 : ℕ) := by
    have h2 : japaneseBracket z ^ 2 = 1 + phaseNormSq z := japaneseBracket_sq z
    calc japaneseBracket z ^ (10 : ℕ) = (japaneseBracket z ^ 2) ^ (5 : ℕ) := by ring
      _ = (1 + phaseNormSq z) ^ (5 : ℕ) := by rw [h2]
  have hpos : 0 < 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
  have h5 : 0 < (1 + phaseNormSq z) ^ (5 : ℕ) := by positivity
  have hle : (1 + phaseNormSq z) ^ (5 : ℕ) * ‖fderiv ℝ (f t) z‖ ≤ C := by
    rwa [hbr] at h
  have hup : ‖fderiv ℝ (f t) z‖ ≤ C / ((1 + phaseNormSq z) ^ (5 : ℕ)) := by
    rw [le_div_iff₀ h5]
    simpa [mul_comm] using hle
  have hinv : C / ((1 + phaseNormSq z) ^ (5 : ℕ)) =
      C * (1 + phaseNormSq z) ^ (-5 : ℝ) := by
    rw [div_eq_mul_inv]
    congr 1
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast]
  exact hup.trans_eq hinv

lemma one_add_phaseNormSq_rpow_neg_four_le (x v : Pos) :
    (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) ≤
      (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
  simp only [phaseNormSq]
  set a := ‖x‖ ^ 2
  set b := ‖v‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hA : 0 < 1 + a := by positivity
  have hB : 0 < 1 + b := by positivity
  have hAB : 0 < 1 + (a + b) := by positivity
  have hsq : (1 + a) * (1 + b) ≤ (1 + (a + b)) ^ (2 : ℕ) := by
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
  have hprod : 0 < (1 + a) * (1 + b) := mul_pos hA hB
  have h1 : ((1 + (a + b)) ^ (2 : ℕ) : ℝ)⁻¹ ≤ ((1 + a) * (1 + b))⁻¹ :=
    inv_anti₀ hprod hsq
  have h2 : (((1 + (a + b)) ^ (2 : ℕ) : ℝ)⁻¹) ^ (2 : ℕ) ≤
      (((1 + a) * (1 + b))⁻¹) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hleft : (1 + (a + b)) ^ (-4 : ℝ) =
      (((1 + (a + b)) ^ (2 : ℕ) : ℝ)⁻¹) ^ (2 : ℕ) := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hAB.le,
      Real.rpow_natCast]
    rw [show (1 + (a + b)) ^ (4 : ℕ) = ((1 + (a + b)) ^ (2 : ℕ)) ^ (2 : ℕ) by ring]
    rw [inv_pow]
  have hR : (1 + a) ^ (-2 : ℝ) * (1 + b) ^ (-2 : ℝ) =
      (((1 + a) * (1 + b))⁻¹) ^ (2 : ℕ) := by
    have h1' : (1 + a) ^ (-2 : ℝ) = ((1 + a) ^ (2 : ℕ) : ℝ)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hA.le,
        Real.rpow_natCast]
    have h2' : (1 + b) ^ (-2 : ℝ) = ((1 + b) ^ (2 : ℕ) : ℝ)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hB.le,
        Real.rpow_natCast]
    rw [h1', h2', ← mul_inv, ← mul_pow, ← inv_pow]
  calc (1 + (a + b)) ^ (-4 : ℝ) = (((1 + (a + b)) ^ (2 : ℕ) : ℝ)⁻¹) ^ (2 : ℕ) := hleft
    _ ≤ (((1 + a) * (1 + b))⁻¹) ^ (2 : ℕ) := h2
    _ = (1 + a) ^ (-2 : ℝ) * (1 + b) ^ (-2 : ℝ) := hR.symm

lemma one_add_phaseNormSq_rpow_neg_le_velocity (x v : Pos) {p : ℕ} :
    (1 + phaseNormSq ((x, v) : Phase)) ^ (-(p : ℝ)) ≤
      (1 + ‖v‖ ^ 2) ^ (-(p : ℝ)) := by
  apply Real.rpow_le_rpow_of_nonpos (by positivity)
  · simp only [phaseNormSq]
    nlinarith [sq_nonneg ‖x‖]
  · exact neg_nonpos.mpr (Nat.cast_nonneg p)


lemma integrable_one_add_norm_sq_rpow_neg {p : ℝ} (hp : (3 : ℝ) < 2 * p) :
    Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-p : ℝ)) (volume : Measure Pos) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Pos) (μ := (volume : Measure Pos))
    (r := 2 * p) (by simpa using hp)
  simpa [show -(2 * p) / 2 = -p by ring] using h

lemma spatialDensity_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcSmooth α T f) :
    ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  obtain ⟨C, hC, hbound⟩ := schwartz_value_bound hf
  have hb : Integrable (fun v : Pos => C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ))
      (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)).const_mul C
  have hcont : ContinuousOn
      (fun p : ℝ × Pos => spatialDensity f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
    refine continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := ℝ)
      (s := profileTimeInterval T ×ˢ (univ : Set Pos))
      (F := fun p x => f p.1 (p.2, x))
      (bound := fun v => C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)) ?_ ?_ hb ?_
    · intro p hp
      have h1 : Continuous (fun v : Pos => f p.1 (p.2, v)) :=
        (hf.schwartz.contDiff p.1 hp.1).continuous.comp
          (continuous_const.prodMk continuous_id)
      exact h1.aestronglyMeasurable
    · intro p hp
      refine Filter.Eventually.of_forall fun v => ?_
      have h := hbound p.1 hp.1 (p.2, v)
      have hle := one_add_phaseNormSq_rpow_neg_le_velocity p.2 v (p := 4)
      calc ‖f p.1 (p.2, v)‖ ≤ C * (1 + phaseNormSq ((p.2, v) : Phase)) ^ (-4 : ℝ) := h
        _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) :=
            mul_le_mul_of_nonneg_left hle hC
    · refine Filter.Eventually.of_forall fun v => ?_
      have hpath : ContinuousOn
          (fun p : ℝ × Pos => (p.1, (p.2, v)))
          (profileTimeInterval T ×ˢ (univ : Set Pos)) := by fun_prop
      exact (hf.classical.contDiffOn.continuousOn.comp hpath
        (fun p hp => ⟨hp.1, mem_univ _⟩))
  simpa [spatialDensity] using hcont


lemma spatialDensity_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcSmooth α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun x : Pos => spatialDensity f t x) := by
  have hcont := spatialDensity_continuousOn (f := f) hf
  have hmap : Continuous (fun x : Pos => (t, x)) := continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn
      ((fun p : ℝ × Pos => spatialDensity f p.1 p.2) ∘ (fun x : Pos => (t, x)))
      (univ : Set Pos) :=
    hcont.comp hmap.continuousOn (fun x _ => ⟨ht, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)

lemma exists_spatialMajorant {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcSmooth α T f) :
    ∃ (W : Pos → ℝ) (C : ℝ), 0 ≤ C ∧ Integrable W ∧
      (∀ t ∈ profileTimeInterval T, ∀ x : Pos, |spatialDensity f t x| ≤ W x) ∧
      (∀ t ∈ profileTimeInterval T, Integrable (spatialDensity f t)) := by
  obtain ⟨C, hC, hbound⟩ := schwartz_value_bound hf
  have h2 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) := integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  have h4 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-4 : ℝ))
      (volume : Measure Pos) := integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)
  set I2 : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) with hI2
  have hI2_nonneg : 0 ≤ I2 := integral_nonneg fun v => by positivity
  let W : Pos → ℝ := fun x => C * I2 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)
  have hWint : Integrable W := h2.const_mul (C * I2)
  have hsliceInt : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun v : Pos => f t (x, v)) := by
    intro t ht x
    refine (h4.const_mul C).mono' ?_ ?_
    · exact ((hf.schwartz.contDiff t ht).continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v => ?_
      have h := hbound t ht (x, v)
      have hle := one_add_phaseNormSq_rpow_neg_le_velocity x v (p := 4)
      calc ‖f t (x, v)‖ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) := h
        _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left hle hC
  have hρ_bound : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ W x := by
    intro t ht x
    have hint := hsliceInt t ht x
    have hpt : ∀ v : Pos, ‖f t (x, v)‖ ≤
        (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
      intro v
      have h := hbound t ht (x, v)
      have hle := one_add_phaseNormSq_rpow_neg_four_le x v
      calc ‖f t (x, v)‖ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) := h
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
        _ ≤ _ := integral_mono hint.norm hint2 hpt
    rw [Real.norm_eq_abs] at hmain
    refine hmain.trans_eq ?_
    rw [integral_const_mul, ← hI2]
    simp only [W]
    ring
  refine ⟨W, C * I2, mul_nonneg hC hI2_nonneg, hWint, hρ_bound, ?_⟩
  intro t ht
  refine hWint.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (spatialDensity_continuous hf ht).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact hρ_bound t ht x



/-! ## Slice derivatives of a jointly `C¹` profile -/

lemma fderiv_slice_eq_fderivWithin {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVlasovOnInterval α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (z : Phase) :
    fderiv ℝ (f t) z =
      (fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
        (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) (t, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase) := by
  let S : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (Set.univ : Set Phase)
  have hdiff : DifferentiableWithinAt ℝ (fun p : ℝ × Phase => f p.1 p.2) S (t, z) :=
    (hf.contDiffOn.contDiffWithinAt (by exact ⟨ht, mem_univ z⟩)).differentiableWithinAt
      one_ne_zero
  have hF : HasFDerivWithinAt (fun p : ℝ × Phase => f p.1 p.2)
      (fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2) S (t, z)) S (t, z) :=
    hdiff.hasFDerivWithinAt
  have hg : HasFDerivAt (fun z' : Phase => (t, z'))
      (ContinuousLinearMap.inr ℝ ℝ Phase) z :=
    hasFDerivAt_prodMk_right t z
  have hcomp := hF.comp_hasFDerivAt z hg
    (Filter.Eventually.of_forall fun z' => by
      exact ⟨ht, mem_univ z'⟩)
  have hfun : ((fun p : ℝ × Phase => f p.1 p.2) ∘ (fun z' : Phase => (t, z'))) = f t := rfl
  rw [hfun] at hcomp
  exact hcomp.fderiv

lemma continuousOn_fderiv_slice {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVlasovOnInterval α T f) (hT : 0 < T) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (f p.1) p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
  let S : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (Set.univ : Set Phase)
  have hS : UniqueDiffOn ℝ S := by
    dsimp [S]
    exact UniqueDiffOn.prod (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1))
      uniqueDiffOn_univ
  have hcontL : ContinuousOn
      (fun p : ℝ × Phase =>
        fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2) S p) S :=
    hf.contDiffOn.continuousOn_fderivWithin hS (by simp)
  have hcomp : ContinuousOn
      (fun p : ℝ × Phase =>
        (fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2) S p).comp
          (ContinuousLinearMap.inr ℝ ℝ Phase)) S :=
    hcontL.clm_comp continuousOn_const
  refine hcomp.congr ?_
  intro p hp
  exact fderiv_slice_eq_fderivWithin hf hp.1 p.2

end RieszChaos.ProofsB.S11Migrate.M7.M6Smooth
