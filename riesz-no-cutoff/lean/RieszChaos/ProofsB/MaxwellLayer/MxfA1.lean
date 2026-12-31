module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.RieszFlowPotential

/-! # Riesz field of a signed Schwartz density (copy of the `TwoLaw` density lemmas)

The estimates of `RieszChaos.ProofsB.TwoLaw.RieszFlowPotentialDensity`, with the hypothesis
`GPath` replaced by `MxfPath`, which does not require nonnegativity. The proofs use only the
Schwartz bounds. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos

namespace RieszChaos.ProofsB.Mxw

/-- A signed time-dependent density with the Schwartz bounds used by the Riesz field estimates. -/
structure MxfPath (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  hT : 0 < T
  classical : IsClassicalVlasovOnInterval α T f
  schwartz : UniformSchwartz T f
  contDiff_two : ∀ t ∈ profileTimeInterval T, ContDiff ℝ 2 (f t)
  rapid_decay_two : ∀ n : ℕ, n ≤ 2 → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C

lemma mxf_schwartz_value_bound_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : MxfPath α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖f t z‖ ≤ C * (1 + phaseNormSq z) ^ (-4 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hf.rapid_decay_two 0 (by norm_num) 8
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

lemma mxf_schwartz_fderiv_bound_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : MxfPath α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (f t) z‖ ≤ C * (1 + phaseNormSq z) ^ (-5 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hf.rapid_decay_two 1 (by norm_num) 10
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

lemma mxf_spatialDensity_continuousOn_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : MxfPath α T f) :
    ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  obtain ⟨C, hC, hbound⟩ := mxf_schwartz_value_bound_gen hf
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
        (hf.contDiff_two p.1 hp.1).continuous.comp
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

lemma mxf_spatialDensity_continuous_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : MxfPath α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun x : Pos => spatialDensity f t x) := by
  have hcont := mxf_spatialDensity_continuousOn_gen (f := f) hf
  have hmap : Continuous (fun x : Pos => (t, x)) := continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn
      ((fun p : ℝ × Pos => spatialDensity f p.1 p.2) ∘ (fun x : Pos => (t, x)))
      (univ : Set Pos) :=
    hcont.comp hmap.continuousOn (fun x _ => ⟨ht, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)

lemma mxf_exists_spatialMajorant_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : MxfPath α T f) :
    ∃ (W : Pos → ℝ) (C : ℝ), 0 ≤ C ∧ Integrable W ∧
      (∀ t ∈ profileTimeInterval T, ∀ x : Pos, |spatialDensity f t x| ≤ W x) ∧
      (∀ t ∈ profileTimeInterval T, Integrable (spatialDensity f t)) := by
  obtain ⟨C, hC, hbound⟩ := mxf_schwartz_value_bound_gen hf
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
    · exact ((hf.contDiff_two t ht).continuous.comp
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
  · exact (mxf_spatialDensity_continuous_gen hf ht).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact hρ_bound t ht x

lemma mxf_spatialDensity_hasFDerivAt_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : MxfPath α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    HasFDerivAt (fun x' : Pos => spatialDensity f t x') (spatialDensityDeriv f t x) x := by
  obtain ⟨C, hC, hbound⟩ := mxf_schwartz_fderiv_bound_gen hf
  let F : Pos → Pos → ℝ := fun x' v => f t (x', v)
  let F' : Pos → Pos → Pos →L[ℝ] ℝ := fun x' v =>
    (fderiv ℝ (f t) (x', v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)
  let bound : Pos → ℝ := fun v => C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ)
  have hbound_int : Integrable bound (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 5) (by norm_num)).const_mul C
  have hderiv_cont : Continuous (fun z : Phase => fderiv ℝ (f t) z) :=
    (hf.contDiff_two t ht).continuous_fderiv (by simp)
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
      exact (((hf.contDiff_two t ht).continuous.comp
        ((continuous_const (y := x')).prodMk continuous_id))).aestronglyMeasurable
    · exact hf.classical.spatialDensity_integrable t ht x
    · exact hF'_cont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v x' _ => ?_
      simpa [bound] using hF'_bound x' v
    · refine Filter.Eventually.of_forall fun v x' _ => ?_
      have hd : Differentiable ℝ (f t) :=
        (hf.contDiff_two t ht).differentiable (by norm_num)
      have hcomp := (hd (x', v)).hasFDerivAt.comp x' (hasFDerivAt_prodMk_left x' v)
      simpa [F, F', Function.comp_def] using hcomp
  simpa [spatialDensity, spatialDensityDeriv, F, F'] using hD

lemma mxf_spatialDensityDeriv_continuousOn_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : MxfPath α T f) :
    ContinuousOn (fun p : ℝ × Pos => spatialDensityDeriv f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
  obtain ⟨C, hC, hbound⟩ := mxf_schwartz_fderiv_bound_gen hf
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
      ((hf.contDiff_two p.1 hp.1).continuous_fderiv (by simp)).comp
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

lemma mxf_spatialDensityDeriv_continuous_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : MxfPath α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun x : Pos => spatialDensityDeriv f t x) := by
  have hcont := mxf_spatialDensityDeriv_continuousOn_gen (f := f) hf
  have hmap : Continuous (fun x : Pos => (t, x)) := continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn
      ((fun p : ℝ × Pos => spatialDensityDeriv f p.1 p.2) ∘ (fun x : Pos => (t, x)))
      (univ : Set Pos) :=
    hcont.comp hmap.continuousOn (fun x _ => ⟨ht, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)

lemma mxf_exists_spatialDensityDeriv_bound_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : MxfPath α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖spatialDensityDeriv f t x‖ ≤ M := by
  obtain ⟨C, hC, hbound⟩ := mxf_schwartz_fderiv_bound_gen hf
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
        (hf.contDiff_two t ht).continuous_fderiv (by simp)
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

lemma mxf_exists_spatialDensity_bound_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : MxfPath α T f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ R := by
  obtain ⟨C, hC, hbound⟩ := mxf_schwartz_value_bound_gen hf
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


end RieszChaos.ProofsB.Mxw
