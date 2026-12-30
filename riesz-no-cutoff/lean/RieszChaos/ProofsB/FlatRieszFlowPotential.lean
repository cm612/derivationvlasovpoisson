module

public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.Variants.ZeroDensityDefs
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

/-!
# Riesz potential regularity for the Vlasov field

Auxiliary lemmas proving that the Riesz field `E_t = K_α * ρ_t` of a
`FlatProfile` is jointly `C¹` in `(t, x)` with uniformly bounded derivative,
and that the associated Vlasov vector field admits a global smooth
two-parameter flow.  Nothing here changes any statement of the paper.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos

namespace RieszChaos.FlatM4

/-! ## Schwartz bounds in explicit Japanese-bracket form -/

lemma schwartz_value_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) :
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
    (hf : FlatProfile α T f) :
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
    (hf : FlatProfile α T f) :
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
    (hf : FlatProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun x : Pos => spatialDensity f t x) := by
  have hcont := spatialDensity_continuousOn (f := f) hf
  have hmap : Continuous (fun x : Pos => (t, x)) := continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn
      ((fun p : ℝ × Pos => spatialDensity f p.1 p.2) ∘ (fun x : Pos => (t, x)))
      (univ : Set Pos) :=
    hcont.comp hmap.continuousOn (fun x _ => ⟨ht, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)

lemma exists_spatialMajorant {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) :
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



/-! ## Spatial density and its gradient -/

/-- Derivative in `x` of the spatial density `ρ_t(x) = ∫ v, f_t(x, v)`,
as an integral of the phase gradient in the position direction. -/
noncomputable def spatialDensityDeriv (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) :
    Pos →L[ℝ] ℝ :=
  ∫ v : Pos, (fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)

lemma spatialDensity_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    HasFDerivAt (fun x' : Pos => spatialDensity f t x') (spatialDensityDeriv f t x) x := by
  obtain ⟨C, hC, hbound⟩ := schwartz_fderiv_bound hf
  let F : Pos → Pos → ℝ := fun x' v => f t (x', v)
  let F' : Pos → Pos → Pos →L[ℝ] ℝ := fun x' v =>
    (fderiv ℝ (f t) (x', v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)
  let bound : Pos → ℝ := fun v => C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ)
  have hbound_int : Integrable bound (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 5) (by norm_num)).const_mul C
  have hderiv_cont : Continuous (fun z : Phase => fderiv ℝ (f t) z) :=
    (hf.schwartz.contDiff t ht).continuous_fderiv (by simp)
  have hF'_cont : Continuous (fun v : Pos => F' x v) := by
    have h1 : Continuous (fun v : Pos => fderiv ℝ (f t) (x, v)) :=
      hderiv_cont.comp (continuous_const.prodMk continuous_id)
    exact h1.clm_comp continuous_const
  have hF'_bound : ∀ x' v : Pos, ‖F' x' v‖ ≤ bound v := by
    intro x' v
    have h1 : ‖(fderiv ℝ (f t) (x', v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
        ‖fderiv ℝ (f t) (x', v)‖ := by
      calc ‖(fderiv ℝ (f t) (x', v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖
          ≤ ‖fderiv ℝ (f t) (x', v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (f t) (x', v)‖ * 1 :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
              (norm_nonneg _)
        _ = ‖fderiv ℝ (f t) (x', v)‖ := mul_one _
    have h2 := hbound t ht (x', v)
    have h3 := one_add_phaseNormSq_rpow_neg_le_velocity x' v (p := 5)
    calc ‖F' x' v‖ ≤ ‖fderiv ℝ (f t) (x', v)‖ := h1
      _ ≤ C * (1 + phaseNormSq ((x', v) : Phase)) ^ (-5 : ℝ) := h2
      _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ) := mul_le_mul_of_nonneg_left h3 hC
  have hD : HasFDerivAt (fun x' : Pos => ∫ v : Pos, F x' v)
      (∫ v : Pos, F' x v) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := (volume : Measure Pos)) (𝕜 := ℝ) (E := ℝ) (H := Pos) (α := Pos)
      (F := F) (F' := F') (bound := bound) (s := (univ : Set Pos))
      (x₀ := x) Filter.univ_mem ?_ ?_ ?_ ?_ hbound_int ?_
    · refine Filter.Eventually.of_forall fun x' => ?_
      exact (((hf.schwartz.contDiff t ht).continuous.comp
        ((continuous_const (y := x')).prodMk continuous_id))).aestronglyMeasurable
    · exact hf.classical.spatialDensity_integrable t ht x
    · exact hF'_cont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v x' _ => ?_
      simpa [bound] using hF'_bound x' v
    · refine Filter.Eventually.of_forall fun v x' _ => ?_
      have hd : Differentiable ℝ (f t) :=
        (hf.schwartz.contDiff t ht).differentiable (by norm_num)
      have hcomp := (hd (x', v)).hasFDerivAt.comp x' (hasFDerivAt_prodMk_left x' v)
      simpa [F, F', Function.comp_def] using hcomp
  simpa [spatialDensity, spatialDensityDeriv, F, F'] using hD

lemma spatialDensityDeriv_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) :
    ContinuousOn (fun p : ℝ × Pos => spatialDensityDeriv f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
  obtain ⟨C, hC, hbound⟩ := schwartz_fderiv_bound hf
  let F : (ℝ × Pos) → Pos → (Pos →L[ℝ] ℝ) := fun p v =>
    (fderiv ℝ (f p.1) (p.2, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)
  let bound : Pos → ℝ := fun v => C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ)
  have hbound_int : Integrable bound (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 5) (by norm_num)).const_mul C
  have h := continuousOn_of_dominated (μ := (volume : Measure Pos))
    (X := ℝ × Pos) (α := Pos) (G := Pos →L[ℝ] ℝ)
    (s := profileTimeInterval T ×ˢ (Set.univ : Set Pos))
    (F := F) (bound := bound) ?_ ?_ hbound_int ?_
  · simpa [spatialDensityDeriv, F] using h
  · intro p hp
    have h1 : Continuous (fun v : Pos => fderiv ℝ (f p.1) (p.2, v)) :=
      ((hf.schwartz.contDiff p.1 hp.1).continuous_fderiv (by simp)).comp
        (continuous_const.prodMk continuous_id)
    exact (h1.clm_comp continuous_const).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun v => ?_
    have h1 : ‖(fderiv ℝ (f p.1) (p.2, v)).comp
        (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤ ‖fderiv ℝ (f p.1) (p.2, v)‖ := by
      calc ‖(fderiv ℝ (f p.1) (p.2, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖
          ≤ ‖fderiv ℝ (f p.1) (p.2, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (f p.1) (p.2, v)‖ * 1 :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
              (norm_nonneg _)
        _ = ‖fderiv ℝ (f p.1) (p.2, v)‖ := mul_one _
    have h2 := hbound p.1 hp.1 (p.2, v)
    have h3 := one_add_phaseNormSq_rpow_neg_le_velocity p.2 v (p := 5)
    calc ‖F p v‖ ≤ ‖fderiv ℝ (f p.1) (p.2, v)‖ := h1
      _ ≤ C * (1 + phaseNormSq ((p.2, v) : Phase)) ^ (-5 : ℝ) := h2
      _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ) := mul_le_mul_of_nonneg_left h3 hC
  · refine Filter.Eventually.of_forall fun v => ?_
    have hslice := continuousOn_fderiv_slice hf.classical hf.hT
    have hmap' : ContinuousOn (fun p : ℝ × Pos => (p.1, (p.2, v)))
        (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
      exact (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
    have hcomp : ContinuousOn
        (fun p : ℝ × Pos => fderiv ℝ (f p.1) (p.2, v))
        (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) :=
      hslice.comp hmap' (fun p hp => ⟨hp.1, mem_univ _⟩)
    exact hcomp.clm_comp continuousOn_const

lemma spatialDensityDeriv_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun x : Pos => spatialDensityDeriv f t x) := by
  have hcont := spatialDensityDeriv_continuousOn (f := f) hf
  have hmap : Continuous (fun x : Pos => (t, x)) := continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn
      ((fun p : ℝ × Pos => spatialDensityDeriv f p.1 p.2) ∘ (fun x : Pos => (t, x)))
      (univ : Set Pos) :=
    hcont.comp hmap.continuousOn (fun x _ => ⟨ht, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)

lemma exists_spatialDensityDeriv_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖spatialDensityDeriv f t x‖ ≤ M := by
  obtain ⟨C, hC, hbound⟩ := schwartz_fderiv_bound hf
  have h5 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-5 : ℝ))
      (volume : Measure Pos) := integrable_one_add_norm_sq_rpow_neg (p := 5) (by norm_num)
  set I5 : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-5 : ℝ) with hI5
  have hI5_nonneg : 0 ≤ I5 := integral_nonneg fun v => by positivity
  refine ⟨C * I5, mul_nonneg hC hI5_nonneg, ?_⟩
  intro t ht x
  have hint : Integrable (fun v : Pos =>
      (fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos))
      (volume : Measure Pos) := by
    refine ((h5.const_mul C).mono' ?_ ?_)
    · have hderiv_cont : Continuous (fun z : Phase => fderiv ℝ (f t) z) :=
        (hf.schwartz.contDiff t ht).continuous_fderiv (by simp)
      exact ((hderiv_cont.comp (continuous_const.prodMk continuous_id)).clm_comp
        continuous_const).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v => ?_
      have h1 : ‖(fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
          ‖fderiv ℝ (f t) (x, v)‖ := by
        calc ‖(fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖
            ≤ ‖fderiv ℝ (f t) (x, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ (f t) (x, v)‖ * 1 :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
                (norm_nonneg _)
          _ = ‖fderiv ℝ (f t) (x, v)‖ := mul_one _
      have h2 := hbound t ht (x, v)
      have h3 := one_add_phaseNormSq_rpow_neg_le_velocity x v (p := 5)
      calc _ ≤ ‖fderiv ℝ (f t) (x, v)‖ := h1
        _ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-5 : ℝ) := h2
        _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ) := mul_le_mul_of_nonneg_left h3 hC
  have hmain : ‖spatialDensityDeriv f t x‖ ≤
      ∫ v : Pos, C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ) := by
    unfold spatialDensityDeriv
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono hint.norm (h5.const_mul C) ?_
    intro v
    have h1 : ‖(fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
        ‖fderiv ℝ (f t) (x, v)‖ := by
      calc ‖(fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖
          ≤ ‖fderiv ℝ (f t) (x, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (f t) (x, v)‖ * 1 :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
              (norm_nonneg _)
        _ = ‖fderiv ℝ (f t) (x, v)‖ := mul_one _
    have h2 := hbound t ht (x, v)
    have h3 := one_add_phaseNormSq_rpow_neg_le_velocity x v (p := 5)
    calc _ ≤ ‖fderiv ℝ (f t) (x, v)‖ := h1
      _ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-5 : ℝ) := h2
      _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ) := mul_le_mul_of_nonneg_left h3 hC
  refine hmain.trans_eq ?_
  rw [integral_const_mul, hI5]



/-! ## The Riesz kernel decomposition and its regularity -/

lemma measurable_rieszKernel (α : ℝ) : Measurable (rieszKernel α) := by
  have h : Measurable (fun x : Pos => (‖x‖ ^ (-(1 + α))) • x) := by
    have h1 : Measurable (fun x : Pos => ‖x‖ ^ (-(1 + α))) := by
      simpa using (measurable_norm (α := Pos)).pow_const (-(1 + α))
    exact h1.smul measurable_id
  have heq : rieszKernel α = fun x : Pos =>
      if x = 0 then (0 : Pos) else (‖x‖ ^ (-(1 + α))) • x := by
    funext x
    by_cases hx : x = 0
    · simp [rieszKernel, hx]
    · simp [rieszKernel, hx]
  rw [heq]
  exact Measurable.ite (measurableSet_singleton (0 : Pos)) measurable_const h

lemma rieszKernel_eq_inv_norm_rpow (α : ℝ) (x : Pos) :
    rieszKernel α x = ((‖x‖ ^ (1 + α))⁻¹) • x := by
  by_cases hx : x = 0
  · subst x
    simp [rieszKernel_zero]
  · exact rieszKernel_eq_inv_smul α hx

lemma contDiffAt_rieszKernel_one {α : ℝ} (hα : 1 < α) {z : Pos} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (rieszKernel α) z := by
  have hp : (1 : ℝ) < 1 + α := by linarith
  have hnorm : ContDiff ℝ 1 (fun y : Pos => ‖y‖ ^ (1 + α)) := contDiff_norm_rpow hp
  have hval : ‖z‖ ^ (1 + α) ≠ 0 :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _).ne'
  have hinv : ContDiffAt ℝ 1 (fun y : Pos => (‖y‖ ^ (1 + α))⁻¹) z :=
    hnorm.contDiffAt.inv hval
  have hsmul : ContDiffAt ℝ 1
      (fun y : Pos => ((‖y‖ ^ (1 + α))⁻¹) • y) z :=
    hinv.smul contDiffAt_id
  refine hsmul.congr_of_eventuallyEq ?_
  filter_upwards with y
  exact rieszKernel_eq_inv_norm_rpow α y

/-- Smooth cutoff around the singularity of the Riesz kernel. -/
noncomputable def rkcut : ContDiffBump (0 : Pos) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def rkNear (α : ℝ) (z : Pos) : Pos := rkcut z • rieszKernel α z

noncomputable def rkFar (α : ℝ) (z : Pos) : Pos := (1 - rkcut z) • rieszKernel α z

lemma rkNear_add_rkFar (α : ℝ) (z : Pos) :
    rkNear α z + rkFar α z = rieszKernel α z := by
  simp [rkNear, rkFar, ← add_smul]

lemma measurable_rkNear (α : ℝ) : Measurable (rkNear α) :=
  rkcut.continuous.measurable.smul (measurable_rieszKernel α)

lemma measurable_rkFar (α : ℝ) : Measurable (rkFar α) :=
  (measurable_const.sub rkcut.continuous.measurable).smul (measurable_rieszKernel α)

lemma norm_rkNear_le (α : ℝ) (z : Pos) :
    ‖rkNear α z‖ ≤ ‖z‖ ^ (-α) := by
  by_cases hz : z = 0
  · subst z
    simp [rkNear, rieszKernel_zero]
    positivity
  · have hk0 : 0 ≤ rkcut z := rkcut.nonneg
    have hk1 : rkcut z ≤ 1 := rkcut.le_one
    calc ‖rkNear α z‖ = |rkcut z| * ‖rieszKernel α z‖ := by
          simp [rkNear, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖z‖ ^ (-α) := by
          refine mul_le_mul (by rwa [abs_of_nonneg hk0]) ?_ (norm_nonneg _) zero_le_one
          exact le_of_eq (norm_rieszKernel α hz)
      _ = ‖z‖ ^ (-α) := one_mul _

lemma integrable_rkNear {α : ℝ} (hα : α < 3) : Integrable (rkNear α) (volume : Measure Pos) := by
  have hOn : IntegrableOn (fun z : Pos => ‖z‖ ^ (-α)) (Metric.ball (0 : Pos) 2)
      (volume : Measure Pos) :=
    CoulombCutoff.integrableOn_rpow_norm_ball (s := α) hα (by norm_num)
  have hInd : Integrable ((Metric.ball (0 : Pos) 2).indicator (fun z : Pos => ‖z‖ ^ (-α)))
      (volume : Measure Pos) := (integrable_indicator_iff measurableSet_ball).mpr hOn
  refine hInd.mono' (measurable_rkNear α).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ Metric.ball (0 : Pos) 2
  · rw [Set.indicator_of_mem hz]
    exact norm_rkNear_le α z
  · have hzb : ¬ dist z (0 : Pos) < 2 := by simpa [Metric.mem_ball] using hz
    have hdist : rkcut.rOut ≤ dist z (0 : Pos) := by
      simpa [rkcut, dist_zero_right] using not_lt.mp hzb
    have hzero : rkcut z = 0 := rkcut.zero_of_le_dist hdist
    simp [rkNear, hzero, Set.indicator_of_notMem hz]

lemma rkFar_eq_of_two_le {α : ℝ} {z : Pos} (hz : 2 ≤ ‖z‖) :
    rkFar α z = rieszKernel α z := by
  have hdist : (2 : ℝ) ≤ dist z (0 : Pos) := by simpa [dist_zero_right] using hz
  have hzero : rkcut z = 0 := rkcut.zero_of_le_dist hdist
  simp [rkFar, hzero]

lemma contDiff_rkFar {α : ℝ} (hα : 1 < α) : ContDiff ℝ 1 (rkFar α) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have heq : rkFar α =ᶠ[nhds (0 : Pos)] fun _ => 0 := by
      filter_upwards [rkcut.eventuallyEq_one] with y hy
      simp [rkFar, hy]
    exact (contDiffAt_const (c := (0 : Pos))).congr_of_eventuallyEq heq
  · have h1 : ContDiffAt ℝ 1 (fun y : Pos => 1 - rkcut y) z :=
      contDiffAt_const.sub rkcut.contDiffAt
    exact h1.smul (contDiffAt_rieszKernel_one hα hz)

lemma continuous_fderiv_rkFar {α : ℝ} (hα : 1 < α) :
    Continuous (fderiv ℝ (rkFar α)) :=
  (contDiff_rkFar hα).continuous_fderiv (by simp)

lemma exists_bound_rkFar {α : ℝ} (hα : 1 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Pos, ‖rkFar α z‖ ≤ B := by
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : Pos) 2).exists_bound_of_continuousOn
    (contDiff_rkFar hα).continuous.continuousOn
  refine ⟨max B₁ 0 + 1, by positivity, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ 2
  · have := hB₁ z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    exact this.trans (by linarith [le_max_left B₁ 0])
  · push Not at hz
    rw [rkFar_eq_of_two_le (le_of_lt hz)]
    have h := norm_rieszKernel α (norm_pos_iff.mp (by linarith : 0 < ‖z‖))
    rw [h]
    have hle1 : ‖z‖ ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hα])
    linarith [le_max_right B₁ 0]

lemma hasFDerivAt_rieszKernel_of_ne_zero {α : ℝ} (hα : 1 < α) {z : Pos} (hz : z ≠ 0) :
    DifferentiableAt ℝ (rieszKernel α) z :=
  ((contDiffAt_rieszKernel_one hα hz).differentiableAt (by norm_num))

lemma norm_fderiv_rieszKernel_le {α : ℝ} (hα : 1 < α) {z : Pos} (hz : z ≠ 0) :
    ‖fderiv ℝ (rieszKernel α) z‖ ≤ (2 + α) * ‖z‖ ^ (-(1 + α)) := by
  set p : ℝ := 1 + α with hp_def
  have hp : 1 < p := by rw [hp_def]; linarith
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm : ContDiff ℝ 1 (fun y : Pos => ‖y‖ ^ p) := contDiff_norm_rpow hp
  have hu : HasFDerivAt (fun y : Pos => ‖y‖ ^ p) (fderiv ℝ (fun y : Pos => ‖y‖ ^ p) z) z :=
    (hnorm.differentiable (by simp) z).hasFDerivAt
  have hu_norm : ‖fderiv ℝ (fun y : Pos => ‖y‖ ^ p) z‖ = p * ‖z‖ ^ (p - 1) :=
    norm_fderiv_norm_id_rpow z hp
  have huz : ‖z‖ ^ p ≠ 0 := (Real.rpow_pos_of_pos hzpos p).ne'
  have hinv0 : HasFDerivAt (fun t : ℝ => t⁻¹)
      (-((ContinuousLinearMap.mulLeftRight ℝ ℝ) (‖z‖ ^ p)⁻¹) (‖z‖ ^ p)⁻¹)
      (‖z‖ ^ p) := hasFDerivAt_inv' (𝕜 := ℝ) huz
  have hinv : HasFDerivAt (fun y : Pos => (‖y‖ ^ p)⁻¹)
      ((-((ContinuousLinearMap.mulLeftRight ℝ ℝ) (‖z‖ ^ p)⁻¹) (‖z‖ ^ p)⁻¹).comp
        (fderiv ℝ (fun y : Pos => ‖y‖ ^ p) z)) z :=
    hinv0.comp z hu
  have hinv_eq : (fun y : Pos => (‖y‖ ^ p)⁻¹) =ᶠ[nhds z]
      fun y : Pos => ((‖y‖ ^ p)⁻¹) := Filter.Eventually.of_forall fun _ => rfl
  have hprod : HasFDerivAt (fun y : Pos => ((‖y‖ ^ p)⁻¹) • y)
      ((‖z‖ ^ p)⁻¹ • ContinuousLinearMap.id ℝ Pos +
        ((-((ContinuousLinearMap.mulLeftRight ℝ ℝ) (‖z‖ ^ p)⁻¹) (‖z‖ ^ p)⁻¹).comp
          (fderiv ℝ (fun y : Pos => ‖y‖ ^ p) z)).smulRight z) z := by
    have hsm := hinv.smul (hasFDerivAt_id z)
    rw [show ((fun y : Pos => (‖y‖ ^ p)⁻¹) • id) = (fun y : Pos => (‖y‖ ^ p)⁻¹ • y) from by
      funext y; simp] at hsm
    exact hsm
  have hK_eq : rieszKernel α =ᶠ[nhds z] fun y : Pos => ((‖y‖ ^ p)⁻¹) • y := by
    filter_upwards [isOpen_ne.mem_nhds (show z ∈ {y : Pos | y ≠ 0} from hz)] with y hy
    rw [rieszKernel_eq_inv_norm_rpow α y, hp_def]
  have hKderiv : fderiv ℝ (rieszKernel α) z =
      (‖z‖ ^ p)⁻¹ • ContinuousLinearMap.id ℝ Pos +
        ((-((ContinuousLinearMap.mulLeftRight ℝ ℝ) (‖z‖ ^ p)⁻¹) (‖z‖ ^ p)⁻¹).comp
          (fderiv ℝ (fun y : Pos => ‖y‖ ^ p) z)).smulRight z := by
    rw [hK_eq.fderiv_eq]
    exact hprod.fderiv
  rw [hKderiv]
  have ha_norm : ‖(‖z‖ ^ p)⁻¹‖ = ‖z‖ ^ (-p) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hzpos.le p))]
    rw [← Real.rpow_neg hzpos.le p]
  have hc_norm : ‖(-((ContinuousLinearMap.mulLeftRight ℝ ℝ) (‖z‖ ^ p)⁻¹)
      (‖z‖ ^ p)⁻¹)‖ ≤ ‖z‖ ^ (-2 * p) := by
    have h1 : ‖((ContinuousLinearMap.mulLeftRight ℝ ℝ) (‖z‖ ^ p)⁻¹)
        (‖z‖ ^ p)⁻¹‖ ≤ ‖(‖z‖ ^ p)⁻¹‖ * ‖(‖z‖ ^ p)⁻¹‖ :=
      ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ ℝ _ _
    rw [norm_neg]
    refine h1.trans ?_
    rw [ha_norm]
    have hsum : ‖z‖ ^ (-p) * ‖z‖ ^ (-p) = ‖z‖ ^ (-2 * p) := by
      rw [← Real.rpow_add hzpos]
      congr 1
      ring
    exact le_of_eq hsum
  have hcomp_norm : ‖((-((ContinuousLinearMap.mulLeftRight ℝ ℝ) (‖z‖ ^ p)⁻¹)
      (‖z‖ ^ p)⁻¹).comp (fderiv ℝ (fun y : Pos => ‖y‖ ^ p) z))‖ ≤
      p * ‖z‖ ^ (-p - 1) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖(-((ContinuousLinearMap.mulLeftRight ℝ ℝ) (‖z‖ ^ p)⁻¹) (‖z‖ ^ p)⁻¹)‖ *
          ‖fderiv ℝ (fun y : Pos => ‖y‖ ^ p) z‖
        ≤ ‖z‖ ^ (-2 * p) * (p * ‖z‖ ^ (p - 1)) :=
          mul_le_mul hc_norm (le_of_eq hu_norm) (norm_nonneg _)
            (Real.rpow_nonneg hzpos.le _)
      _ = p * (‖z‖ ^ (-2 * p) * ‖z‖ ^ (p - 1)) := by ring
      _ = p * ‖z‖ ^ (-p - 1) := by
          congr 1
          rw [← Real.rpow_add hzpos]
          congr 1
          ring
  have hsum_norm : ‖(‖z‖ ^ p)⁻¹ • ContinuousLinearMap.id ℝ Pos +
      ((-((ContinuousLinearMap.mulLeftRight ℝ ℝ) (‖z‖ ^ p)⁻¹) (‖z‖ ^ p)⁻¹).comp
        (fderiv ℝ (fun y : Pos => ‖y‖ ^ p) z)).smulRight z‖ ≤
      (2 + α) * ‖z‖ ^ (-p) := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(‖z‖ ^ p)⁻¹ • ContinuousLinearMap.id ℝ Pos‖ = ‖z‖ ^ (-p) := by
      rw [norm_smul, ha_norm, ContinuousLinearMap.norm_id]
      ring
    have h2 : ‖(((-((ContinuousLinearMap.mulLeftRight ℝ ℝ) (‖z‖ ^ p)⁻¹)
        (‖z‖ ^ p)⁻¹).comp (fderiv ℝ (fun y : Pos => ‖y‖ ^ p) z)).smulRight z)‖ ≤
        p * ‖z‖ ^ (-p) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      calc _ ≤ p * ‖z‖ ^ (-p - 1) * ‖z‖ := by
            gcongr
        _ = p * (‖z‖ ^ (-p - 1) * ‖z‖) := by ring
        _ = p * ‖z‖ ^ (-p) := by
            congr 1
            calc ‖z‖ ^ (-p - 1) * ‖z‖ = ‖z‖ ^ (-p - 1) * ‖z‖ ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
              _ = ‖z‖ ^ (-p - 1 + 1) := (Real.rpow_add hzpos _ _).symm
              _ = ‖z‖ ^ (-p) := by ring_nf
    have hsum : (∫ _ : Unit, (0 : ℝ)) = 0 := by simp
    calc ‖(‖z‖ ^ p)⁻¹ • ContinuousLinearMap.id ℝ Pos‖ +
          ‖(((-((ContinuousLinearMap.mulLeftRight ℝ ℝ) (‖z‖ ^ p)⁻¹)
            (‖z‖ ^ p)⁻¹).comp (fderiv ℝ (fun y : Pos => ‖y‖ ^ p) z)).smulRight z)‖
        ≤ ‖z‖ ^ (-p) + p * ‖z‖ ^ (-p) := by rw [h1]; linarith
      _ = (1 + p) * ‖z‖ ^ (-p) := by ring
      _ = (2 + α) * ‖z‖ ^ (-p) := by rw [hp_def]; ring
  simpa [hp_def] using hsum_norm

lemma exists_bound_fderiv_rkFar {α : ℝ} (hα : 1 < α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Pos, ‖fderiv ℝ (rkFar α) z‖ ≤ M := by
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : Pos) 2).exists_bound_of_continuousOn
    (continuous_fderiv_rkFar hα).continuousOn
  refine ⟨max M₁ 0 + (2 + α), by positivity, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ 2
  · have := hM₁ z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    exact this.trans (by linarith [le_max_left M₁ 0, hα])
  · push Not at hz
    have hzne : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have heq : rkFar α =ᶠ[nhds z] rieszKernel α := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show z ∈ {w : Pos | (2 : ℝ) < ‖w‖} from hz)] with w hw
      exact rkFar_eq_of_two_le (le_of_lt hw)
    rw [heq.fderiv_eq]
    refine (norm_fderiv_rieszKernel_le hα hzne).trans ?_
    have hle1 : ‖z‖ ^ (-(1 + α)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hα])
    have h2a : 0 ≤ 2 + α := by linarith [hα]
    calc (2 + α) * ‖z‖ ^ (-(1 + α)) ≤ (2 + α) * 1 :=
          mul_le_mul_of_nonneg_left hle1 h2a
      _ ≤ max M₁ 0 + (2 + α) := by linarith [le_max_right M₁ 0]



lemma exists_spatialDensity_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ R := by
  obtain ⟨C, hC, hbound⟩ := schwartz_value_bound hf
  have h4 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-4 : ℝ))
      (volume : Measure Pos) := integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)
  set I4 : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) with hI4
  have hI4_nonneg : 0 ≤ I4 := integral_nonneg fun v => by positivity
  refine ⟨C * I4, mul_nonneg hC hI4_nonneg, ?_⟩
  intro t ht x
  have hint := hf.classical.spatialDensity_integrable t ht x
  have hpt : ∀ v : Pos, ‖f t (x, v)‖ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
    intro v
    have h := hbound t ht (x, v)
    have hle := one_add_phaseNormSq_rpow_neg_le_velocity x v (p := 4)
    calc ‖f t (x, v)‖ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) := h
      _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left hle hC
  have hmain : ‖spatialDensity f t x‖ ≤ ∫ v : Pos, C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
    unfold spatialDensity
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hint.norm (h4.const_mul C) hpt)
  rw [Real.norm_eq_abs] at hmain
  refine hmain.trans_eq ?_
  rw [integral_const_mul, hI4]

lemma rieszField_eq_near_add_far {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    rieszField α f t x =
      (∫ z : Pos, spatialDensity f t (x - z) • rkNear α z) +
      (∫ y : Pos, spatialDensity f t y • rkFar α (x - y)) := by
  obtain ⟨R, hR0, hR⟩ := exists_spatialDensity_bound hf
  have hρint : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    (hf.classical.integrable t ht).integral_prod_left
  have hρcont : Continuous (fun y : Pos => spatialDensity f t y) :=
    spatialDensity_continuous hf ht
  have hN : Integrable (fun y : Pos => spatialDensity f t y • rkNear α (x - y)) := by
    have hboundN : Integrable (fun y : Pos => R * ‖rkNear α (x - y)‖) (volume : Measure Pos) :=
      ((integrable_rkNear hα.lt_three).comp_sub_left x).norm.const_mul R
    refine hboundN.mono' ?_ ?_
    · have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f t y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkNear α (x - y)) (volume : Measure Pos) :=
        ((measurable_rkNear α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      exact hs.smul hv
    · filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hR t ht y) (norm_nonneg _)
  obtain ⟨B, hB0, hB⟩ := exists_bound_rkFar hα.one_lt
  have hF : Integrable (fun y : Pos => spatialDensity f t y • rkFar α (x - y)) := by
    have hboundF : Integrable (fun y : Pos => ‖spatialDensity f t y‖ * B) (volume : Measure Pos) :=
      hρint.norm.mul_const B
    refine hboundF.mono' ?_ ?_
    · have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f t y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkFar α (x - y)) (volume : Measure Pos) :=
        ((measurable_rkFar α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      exact hs.smul hv
    · filter_upwards with y
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB (x - y)) (norm_nonneg _)
  have hsplit : rieszField α f t x =
      (∫ y : Pos, spatialDensity f t y • rkNear α (x - y)) +
      (∫ y : Pos, spatialDensity f t y • rkFar α (x - y)) := by
    rw [← integral_add hN hF]
    unfold rieszField
    apply integral_congr_ae
    filter_upwards with y
    rw [← smul_add, rkNear_add_rkFar]
  rw [hsplit]
  have hsub : ∀ y : Pos, x - (x - y) = y := fun y => by abel
  have hEqN : (∫ y : Pos, spatialDensity f t y • rkNear α (x - y)) =
      ∫ z : Pos, spatialDensity f t (x - z) • rkNear α z := by
    simpa [hsub] using (integral_sub_left_eq_self
      (fun z : Pos => spatialDensity f t (x - z) • rkNear α z)
      (volume : Measure Pos) x)
  rw [hEqN]

noncomputable def rieszFieldDeriv (α : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) :
    Pos →L[ℝ] Pos :=
  (∫ z : Pos, (spatialDensityDeriv f t (x - z)).smulRight (rkNear α z)) +
  (∫ y : Pos, spatialDensity f t y • fderiv ℝ (rkFar α) (x - y))

lemma rieszField_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    HasFDerivAt (fun x' : Pos => rieszField α f t x') (rieszFieldDeriv α f t x) x := by
  let ρ : Pos → ℝ := spatialDensity f t
  let Enear : Pos → Pos := fun x' => ∫ z : Pos, ρ (x' - z) • rkNear α z
  let Efar : Pos → Pos := fun x' => ∫ y : Pos, ρ y • rkFar α (x' - y)
  have hEq : rieszField α f t = fun x' => Enear x' + Efar x' := by
    funext x'
    exact rieszField_eq_near_add_far hα hf ht x'
  obtain ⟨R, hR0, hR⟩ := exists_spatialDensity_bound hf
  obtain ⟨MD, hMD0, hMD⟩ := exists_spatialDensityDeriv_bound hf
  have hρcont : Continuous ρ := spatialDensity_continuous hf ht
  have hρint : Integrable ρ (volume : Measure Pos) :=
    (hf.classical.integrable t ht).integral_prod_left
  let FN : Pos → Pos → Pos := fun x' z => ρ (x' - z) • rkNear α z
  let FN' : Pos → Pos → Pos →L[ℝ] Pos := fun x' z =>
    (spatialDensityDeriv f t (x' - z)).smulRight (rkNear α z)
  have hnear_int : ∀ x', Integrable (FN x') (volume : Measure Pos) := by
    intro x'
    have hboundN : Integrable (fun z : Pos => R * ‖rkNear α z‖) (volume : Measure Pos) :=
      (integrable_rkNear hα.lt_three).norm.const_mul R
    refine hboundN.mono' ?_ ?_
    · have hs : AEStronglyMeasurable (fun z : Pos => ρ (x' - z)) (volume : Measure Pos) :=
        (hρcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun z : Pos => rkNear α z) (volume : Measure Pos) :=
        (measurable_rkNear α).aestronglyMeasurable
      exact hs.smul hv
    · filter_upwards with z
      rw [show FN x' z = ρ (x' - z) • rkNear α z from rfl, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hR t ht (x' - z)) (norm_nonneg _)
  have hnear_deriv : HasFDerivAt Enear
      (∫ z : Pos, (spatialDensityDeriv f t (x - z)).smulRight (rkNear α z)) x := by
    have aux0 : Continuous fun p : (Pos →L[ℝ] ℝ) × Pos => p.1.smulRight p.2 :=
      (StrongDual.smulRightL ℝ Pos Pos).continuous₂
    have hDcont : Continuous (fun z : Pos => spatialDensityDeriv f t (x - z)) :=
      (spatialDensityDeriv_continuous hf ht).comp (continuous_const.sub continuous_id)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := (volume : Measure Pos)) (𝕜 := ℝ) (E := Pos) (H := Pos) (α := Pos)
      (F := FN) (F' := FN') (bound := fun z => MD * ‖rkNear α z‖)
      (s := (univ : Set Pos)) (x₀ := x) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun x' => ?_
      have hc : Continuous (fun z : Pos => ρ (x' - z)) :=
        hρcont.comp (continuous_const.sub continuous_id)
      have hs : AEStronglyMeasurable (fun z : Pos => ρ (x' - z)) (volume : Measure Pos) :=
        hc.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun z : Pos => rkNear α z) (volume : Measure Pos) :=
        (measurable_rkNear α).aestronglyMeasurable
      exact hs.smul hv
    · exact hnear_int x
    · exact (aux0.comp_aestronglyMeasurable
        (hDcont.aestronglyMeasurable.prodMk (measurable_rkNear α).aestronglyMeasurable))
    · refine Filter.Eventually.of_forall fun z x' _ => ?_
      rw [ContinuousLinearMap.norm_smulRight_apply]
      have hz : ‖rkNear α z‖ ≤ ‖rkNear α z‖ := le_rfl
      exact mul_le_mul_of_nonneg_right (hMD t ht (x' - z)) (norm_nonneg _)
    · exact (integrable_rkNear hα.lt_three).norm.const_mul MD
    · refine Filter.Eventually.of_forall fun z x' _ => ?_
      have hsub : HasFDerivAt (fun x' : Pos => x' - z) (ContinuousLinearMap.id ℝ Pos) x' :=
        (hasFDerivAt_id x').sub_const z
      have hcomp := (spatialDensity_hasFDerivAt hf ht (x' - z)).comp x' hsub
      have hc : HasFDerivAt (fun x' : Pos => ρ (x' - z))
          (spatialDensityDeriv f t (x' - z)) x' := by
        simpa [ρ, ContinuousLinearMap.comp_id, Function.comp_def] using hcomp
      have hcs := hc.smul_const (rkNear α z)
      simpa [FN', ρ] using hcs
  obtain ⟨Mfar, hMfar0, hMfar⟩ := exists_bound_fderiv_rkFar hα.one_lt
  let FF : Pos → Pos → Pos := fun x' y => ρ y • rkFar α (x' - y)
  let FF' : Pos → Pos → Pos →L[ℝ] Pos := fun x' y =>
    ρ y • fderiv ℝ (rkFar α) (x' - y)
  have hfar_int : Integrable (FF x) (volume : Measure Pos) := by
    obtain ⟨B, hB0, hB⟩ := exists_bound_rkFar hα.one_lt
    have hboundF : Integrable (fun y : Pos => ‖ρ y‖ * B) (volume : Measure Pos) :=
      hρint.norm.mul_const B
    refine hboundF.mono' ?_ ?_
    · have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f t y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkFar α (x - y)) (volume : Measure Pos) :=
        ((measurable_rkFar α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      exact hs.smul hv
    · filter_upwards with y
      rw [show FF x y = ρ y • rkFar α (x - y) from rfl, norm_smul]
      exact mul_le_mul_of_nonneg_left (hB (x - y)) (norm_nonneg _)
  have hfar_deriv : HasFDerivAt Efar
      (∫ y : Pos, ρ y • fderiv ℝ (rkFar α) (x - y)) x := by
    have hKd : Continuous (fun y : Pos => fderiv ℝ (rkFar α) (x - y)) :=
      (continuous_fderiv_rkFar hα.one_lt).comp (continuous_const.sub continuous_id)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := (volume : Measure Pos)) (𝕜 := ℝ) (E := Pos) (H := Pos) (α := Pos)
      (F := FF) (F' := FF') (bound := fun y => ‖ρ y‖ * Mfar)
      (s := (univ : Set Pos)) (x₀ := x) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun x' => ?_
      have hc : Continuous (fun y : Pos => rkFar α (x' - y)) :=
        (contDiff_rkFar hα.one_lt).continuous.comp (continuous_const.sub continuous_id)
      have hs : AEStronglyMeasurable (fun y : Pos => ρ y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkFar α (x' - y)) (volume : Measure Pos) :=
        hc.aestronglyMeasurable
      exact hs.smul hv
    · exact hfar_int
    · have hs : AEStronglyMeasurable (fun y : Pos => ρ y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => fderiv ℝ (rkFar α) (x - y))
          (volume : Measure Pos) := hKd.aestronglyMeasurable
      exact hs.smul hv
    · refine Filter.Eventually.of_forall fun y x' _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hMfar (x' - y)) (abs_nonneg (ρ y))
    · exact hρint.norm.mul_const Mfar
    · refine Filter.Eventually.of_forall fun y x' _ => ?_
      have hd : DifferentiableAt ℝ (rkFar α) (x' - y) :=
        ((contDiff_rkFar hα.one_lt).differentiable (by simp)) (x' - y)
      have hsub : HasFDerivAt (fun x' : Pos => x' - y) (ContinuousLinearMap.id ℝ Pos) x' :=
        (hasFDerivAt_id x').sub_const y
      have hcomp := hd.hasFDerivAt.comp x' hsub
      have hc : HasFDerivAt (fun x' : Pos => rkFar α (x' - y))
          (fderiv ℝ (rkFar α) (x' - y)) x' := by
        simpa [ContinuousLinearMap.comp_id, Function.comp_def] using hcomp
      have hcs := hc.const_smul (ρ y)
      have hcs' : HasFDerivAt (fun x'' : Pos => ρ y • rkFar α (x'' - y))
          (ρ y • fderiv ℝ (rkFar α) (x' - y)) x' := by
        have hfun : (fun x'' : Pos => ρ y • rkFar α (x'' - y)) =
            ρ y • (fun x'' : Pos => rkFar α (x'' - y)) := by
          funext x''; simp
        rw [hfun]
        exact hcs
      simpa [FF, FF'] using hcs' 
  have hsum := hnear_deriv.add hfar_deriv
  have hsum' : HasFDerivAt (fun x' : Pos => Enear x' + Efar x')
      ((∫ z : Pos, (spatialDensityDeriv f t (x - z)).smulRight (rkNear α z)) +
        (∫ y : Pos, ρ y • fderiv ℝ (rkFar α) (x - y))) x := by
    have hfun : (fun x' : Pos => Enear x' + Efar x') =
        (fun x' : Pos => Enear x') + (fun x' : Pos => Efar x') := by
      funext x'; simp
    rw [hfun]
    exact hsum
  rw [hEq]
  simpa [rieszFieldDeriv, Enear, Efar, ρ] using hsum' 



lemma rieszField_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) :
    ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  let s : Set (ℝ × Pos) := profileTimeInterval T ×ˢ (univ : Set Pos)
  obtain ⟨R, hR0, hR⟩ := exists_spatialDensity_bound hf
  have hnear_cont : ContinuousOn
      (fun p : ℝ × Pos => ∫ z : Pos, spatialDensity f p.1 (p.2 - z) • rkNear α z) s := by
    have hbound : Integrable (fun z : Pos => R * ‖rkNear α z‖) (volume : Measure Pos) :=
      (integrable_rkNear hα.lt_three).norm.const_mul R
    have h := continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := Pos) (s := s)
      (F := fun p z => spatialDensity f p.1 (p.2 - z) • rkNear α z)
      (bound := fun z => R * ‖rkNear α z‖) ?_ ?_ hbound ?_
    · simpa using h
    · intro p hp
      have hs : AEStronglyMeasurable (fun z : Pos => spatialDensity f p.1 (p.2 - z))
          (volume : Measure Pos) :=
        ((spatialDensity_continuous hf hp.1).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun z : Pos => rkNear α z) (volume : Measure Pos) :=
        (measurable_rkNear α).aestronglyMeasurable
      exact hs.smul hv
    · intro p hp
      filter_upwards with z
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hR p.1 hp.1 (p.2 - z)) (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun z => ?_
      have hbase := spatialDensity_continuousOn (f := f) hf
      have hmap : ContinuousOn (fun p : ℝ × Pos => (p.1, p.2 - z)) s :=
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
      have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 (p.2 - z)) s := by
        have hcomp := ContinuousOn.comp (g := fun q : ℝ × Pos => spatialDensity f q.1 q.2)
          (f := fun p : ℝ × Pos => (p.1, p.2 - z)) (t := profileTimeInterval T ×ˢ (univ : Set Pos))
          (s := s) hbase hmap (fun p hp => ⟨hp.1, mem_univ _⟩)
        simpa [Function.comp_def] using hcomp
      exact hρ.smul continuousOn_const
  obtain ⟨W, CW, hCW0, hWint, hWbound, hWintρ⟩ := exists_spatialMajorant hf
  obtain ⟨B, hB0, hB⟩ := exists_bound_rkFar hα.one_lt
  have hfar_cont : ContinuousOn
      (fun p : ℝ × Pos => ∫ y : Pos, spatialDensity f p.1 y • rkFar α (p.2 - y)) s := by
    have hbound : Integrable (fun y : Pos => W y * B) (volume : Measure Pos) :=
      hWint.mul_const B
    have h := continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := Pos) (s := s)
      (F := fun p y => spatialDensity f p.1 y • rkFar α (p.2 - y))
      (bound := fun y => W y * B) ?_ ?_ hbound ?_
    · simpa using h
    · intro p hp
      have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f p.1 y)
          (volume : Measure Pos) :=
        (spatialDensity_continuous hf hp.1).aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkFar α (p.2 - y))
          (volume : Measure Pos) :=
        (((contDiff_rkFar hα.one_lt).continuous.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
      exact hs.smul hv
    · intro p hp
      filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      have hWy : 0 ≤ W y := (abs_nonneg _).trans (hWbound p.1 hp.1 y)
      exact mul_le_mul (hWbound p.1 hp.1 y) (hB (p.2 - y)) (norm_nonneg _) hWy
    · refine Filter.Eventually.of_forall fun y => ?_
      have hbase := spatialDensity_continuousOn (f := f) hf
      have hmap : ContinuousOn (fun p : ℝ × Pos => (p.1, y)) s :=
        (continuous_fst.prodMk continuous_const).continuousOn
      have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y) s := by
        have hcomp := ContinuousOn.comp (g := fun q : ℝ × Pos => spatialDensity f q.1 q.2)
          (f := fun p : ℝ × Pos => (p.1, y)) (t := profileTimeInterval T ×ˢ (univ : Set Pos))
          (s := s) hbase hmap (fun p hp => ⟨hp.1, mem_univ _⟩)
        simpa [Function.comp_def] using hcomp
      have hk : ContinuousOn (fun p : ℝ × Pos => rkFar α (p.2 - y)) s :=
        (((contDiff_rkFar hα.one_lt).continuous.comp
          (continuous_snd.sub continuous_const))).continuousOn
      exact hρ.smul hk
  have hsum : ContinuousOn
      (fun p : ℝ × Pos =>
        (∫ z : Pos, spatialDensity f p.1 (p.2 - z) • rkNear α z) +
        (∫ y : Pos, spatialDensity f p.1 y • rkFar α (p.2 - y))) s :=
    hnear_cont.add hfar_cont
  refine hsum.congr ?_
  intro p hp
  exact rieszField_eq_near_add_far hα hf hp.1 p.2

lemma rieszFieldDeriv_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) :
    ContinuousOn (fun p : ℝ × Pos => rieszFieldDeriv α f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  let s : Set (ℝ × Pos) := profileTimeInterval T ×ˢ (univ : Set Pos)
  obtain ⟨MD, hMD0, hMD⟩ := exists_spatialDensityDeriv_bound hf
  have aux0 : Continuous fun q : (Pos →L[ℝ] ℝ) × Pos => q.1.smulRight q.2 :=
    (StrongDual.smulRightL ℝ Pos Pos).continuous₂
  have hnear_cont : ContinuousOn
      (fun p : ℝ × Pos =>
        ∫ z : Pos, (spatialDensityDeriv f p.1 (p.2 - z)).smulRight (rkNear α z)) s := by
    have hbound : Integrable (fun z : Pos => MD * ‖rkNear α z‖) (volume : Measure Pos) :=
      (integrable_rkNear hα.lt_three).norm.const_mul MD
    have h := continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := Pos →L[ℝ] Pos) (s := s)
      (F := fun p z => (spatialDensityDeriv f p.1 (p.2 - z)).smulRight (rkNear α z))
      (bound := fun z => MD * ‖rkNear α z‖) ?_ ?_ hbound ?_
    · simpa using h
    · intro p hp
      have hDc : Continuous (fun z : Pos => spatialDensityDeriv f p.1 (p.2 - z)) :=
        (spatialDensityDeriv_continuous hf hp.1).comp (continuous_const.sub continuous_id)
      exact aux0.comp_aestronglyMeasurable
        (hDc.aestronglyMeasurable.prodMk (measurable_rkNear α).aestronglyMeasurable)
    · intro p hp
      filter_upwards with z
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hMD p.1 hp.1 (p.2 - z)) (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun z => ?_
      have hbase := spatialDensityDeriv_continuousOn (f := f) hf
      have hmap : ContinuousOn (fun p : ℝ × Pos => (p.1, p.2 - z)) s :=
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
      have hD : ContinuousOn (fun p : ℝ × Pos => spatialDensityDeriv f p.1 (p.2 - z)) s := by
        have hcomp := ContinuousOn.comp
          (g := fun q : ℝ × Pos => spatialDensityDeriv f q.1 q.2)
          (f := fun p : ℝ × Pos => (p.1, p.2 - z))
          (t := profileTimeInterval T ×ˢ (univ : Set Pos)) (s := s) hbase hmap
          (fun p hp => ⟨hp.1, mem_univ _⟩)
        simpa [Function.comp_def] using hcomp
      have hsmulR : Continuous fun q : Pos →L[ℝ] ℝ => q.smulRight (rkNear α z) :=
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos).flip (rkNear α z)).continuous
      exact hsmulR.comp_continuousOn hD
  obtain ⟨W, CW, hCW0, hWint, hWbound, hWintρ⟩ := exists_spatialMajorant hf
  obtain ⟨Mfar, hMfar0, hMfar⟩ := exists_bound_fderiv_rkFar hα.one_lt
  have hfar_cont : ContinuousOn
      (fun p : ℝ × Pos =>
        ∫ y : Pos, spatialDensity f p.1 y • fderiv ℝ (rkFar α) (p.2 - y)) s := by
    have hbound : Integrable (fun y : Pos => W y * Mfar) (volume : Measure Pos) :=
      hWint.mul_const Mfar
    have h := continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := Pos →L[ℝ] Pos) (s := s)
      (F := fun p y => spatialDensity f p.1 y • fderiv ℝ (rkFar α) (p.2 - y))
      (bound := fun y => W y * Mfar) ?_ ?_ hbound ?_
    · simpa using h
    · intro p hp
      have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f p.1 y)
          (volume : Measure Pos) :=
        (spatialDensity_continuous hf hp.1).aestronglyMeasurable
      have hv : AEStronglyMeasurable
          (fun y : Pos => fderiv ℝ (rkFar α) (p.2 - y)) (volume : Measure Pos) :=
        ((continuous_fderiv_rkFar hα.one_lt).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      exact hs.smul hv
    · intro p hp
      filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      have hWy : 0 ≤ W y := (abs_nonneg _).trans (hWbound p.1 hp.1 y)
      exact mul_le_mul (hWbound p.1 hp.1 y) (hMfar (p.2 - y)) (norm_nonneg _) hWy
    · refine Filter.Eventually.of_forall fun y => ?_
      have hbase := spatialDensity_continuousOn (f := f) hf
      have hmap : ContinuousOn (fun p : ℝ × Pos => (p.1, y)) s :=
        (continuous_fst.prodMk continuous_const).continuousOn
      have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y) s := by
        have hcomp := ContinuousOn.comp (g := fun q : ℝ × Pos => spatialDensity f q.1 q.2)
          (f := fun p : ℝ × Pos => (p.1, y)) (t := profileTimeInterval T ×ˢ (univ : Set Pos))
          (s := s) hbase hmap (fun p hp => ⟨hp.1, mem_univ _⟩)
        simpa [Function.comp_def] using hcomp
      have hk : ContinuousOn
          (fun p : ℝ × Pos => fderiv ℝ (rkFar α) (p.2 - y)) s :=
        ((continuous_fderiv_rkFar hα.one_lt).comp
          (continuous_snd.sub continuous_const)).continuousOn
      exact hρ.smul hk
  have hsum : ContinuousOn
      (fun p : ℝ × Pos =>
        (∫ z : Pos, (spatialDensityDeriv f p.1 (p.2 - z)).smulRight (rkNear α z)) +
        (∫ y : Pos, spatialDensity f p.1 y • fderiv ℝ (rkFar α) (p.2 - y))) s :=
    hnear_cont.add hfar_cont
  refine hsum.congr ?_
  intro p hp
  rfl

lemma exists_rieszFieldDeriv_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszFieldDeriv α f t x‖ ≤ K := by
  obtain ⟨MD, hMD0, hMD⟩ := exists_spatialDensityDeriv_bound hf
  obtain ⟨W, CW, hCW0, hWint, hWbound, hWintρ⟩ := exists_spatialMajorant hf
  obtain ⟨Mfar, hMfar0, hMfar⟩ := exists_bound_fderiv_rkFar hα.one_lt
  have hKn_int : Integrable (fun z : Pos => MD * ‖rkNear α z‖) (volume : Measure Pos) :=
    (integrable_rkNear hα.lt_three).norm.const_mul MD
  have hKf_int : Integrable (fun y : Pos => Mfar * W y) (volume : Measure Pos) :=
    hWint.const_mul Mfar
  set Kn : ℝ := ∫ z : Pos, MD * ‖rkNear α z‖ with hKn
  set Kf : ℝ := ∫ y : Pos, Mfar * W y with hKf
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hWnonneg : ∀ y : Pos, 0 ≤ W y := fun y => (abs_nonneg _).trans (hWbound 0 h0 y)
  have hKn0 : 0 ≤ Kn := integral_nonneg fun z => mul_nonneg hMD0 (norm_nonneg _)
  have hKf0 : 0 ≤ Kf := integral_nonneg fun y => mul_nonneg hMfar0 (hWnonneg y)
  refine ⟨Kn + Kf, add_nonneg hKn0 hKf0, ?_⟩
  intro t ht x
  have hnear_int : Integrable
      (fun z : Pos => (spatialDensityDeriv f t (x - z)).smulRight (rkNear α z))
      (volume : Measure Pos) := by
    have hb := (integrable_rkNear hα.lt_three).norm.const_mul MD
    refine hb.mono' ?_ ?_
    · have hDc : Continuous (fun z : Pos => spatialDensityDeriv f t (x - z)) :=
        (spatialDensityDeriv_continuous hf ht).comp (continuous_const.sub continuous_id)
      have haux : Continuous fun q : (Pos →L[ℝ] ℝ) × Pos => q.1.smulRight q.2 :=
        (StrongDual.smulRightL ℝ Pos Pos).continuous₂
      exact haux.comp_aestronglyMeasurable
        (hDc.aestronglyMeasurable.prodMk (measurable_rkNear α).aestronglyMeasurable)
    · filter_upwards with z
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hMD t ht (x - z)) (norm_nonneg _)
  have hfar_int : Integrable
      (fun y : Pos => spatialDensity f t y • fderiv ℝ (rkFar α) (x - y))
      (volume : Measure Pos) := by
    have hb : Integrable (fun y : Pos => Mfar * W y) (volume : Measure Pos) :=
      hWint.const_mul Mfar
    refine hb.mono' ?_ ?_
    · have hρ : AEStronglyMeasurable (fun y : Pos => spatialDensity f t y) (volume : Measure Pos) :=
        (spatialDensity_continuous hf ht).aestronglyMeasurable
      have hk : AEStronglyMeasurable (fun y : Pos => fderiv ℝ (rkFar α) (x - y))
          (volume : Measure Pos) :=
        ((continuous_fderiv_rkFar hα.one_lt).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      exact hρ.smul hk
    · filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |spatialDensity f t y| ≤ W y := hWbound t ht y
      have h2 : ‖fderiv ℝ (rkFar α) (x - y)‖ ≤ Mfar := hMfar (x - y)
      calc |spatialDensity f t y| * ‖fderiv ℝ (rkFar α) (x - y)‖
          ≤ W y * Mfar := mul_le_mul h1 h2 (norm_nonneg _) (hWnonneg y)
        _ = Mfar * W y := mul_comm _ _
  have hnear_le : ‖∫ z : Pos, (spatialDensityDeriv f t (x - z)).smulRight (rkNear α z)‖ ≤ Kn := by
    calc _ ≤ ∫ z : Pos, ‖(spatialDensityDeriv f t (x - z)).smulRight (rkNear α z)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : Pos, MD * ‖rkNear α z‖ := by
          refine integral_mono hnear_int.norm hKn_int ?_
          intro z
          change ‖(spatialDensityDeriv f t (x - z)).smulRight (rkNear α z)‖ ≤ MD * ‖rkNear α z‖
          rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_mul_of_nonneg_right (hMD t ht (x - z)) (norm_nonneg _)
      _ = Kn := rfl
  have hfar_le : ‖∫ y : Pos, spatialDensity f t y • fderiv ℝ (rkFar α) (x - y)‖ ≤ Kf := by
    calc _ ≤ ∫ y : Pos, ‖spatialDensity f t y • fderiv ℝ (rkFar α) (x - y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : Pos, Mfar * W y := by
          refine integral_mono hfar_int.norm hKf_int ?_
          intro y
          change ‖spatialDensity f t y • fderiv ℝ (rkFar α) (x - y)‖ ≤ Mfar * W y
          rw [norm_smul, Real.norm_eq_abs]
          have h1 : |spatialDensity f t y| ≤ W y := hWbound t ht y
          have h2 : ‖fderiv ℝ (rkFar α) (x - y)‖ ≤ Mfar := hMfar (x - y)
          calc |spatialDensity f t y| * ‖fderiv ℝ (rkFar α) (x - y)‖
              ≤ W y * Mfar := mul_le_mul h1 h2 (norm_nonneg _) (hWnonneg y)
            _ = Mfar * W y := mul_comm _ _
      _ = Kf := rfl
  refine (norm_add_le _ _).trans ?_
  simpa [rieszFieldDeriv] using add_le_add hnear_le hfar_le


end RieszChaos.FlatM4
