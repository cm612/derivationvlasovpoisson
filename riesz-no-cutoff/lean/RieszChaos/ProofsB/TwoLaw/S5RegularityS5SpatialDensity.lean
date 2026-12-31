module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S5.Regularity.S5SpatialDensity

/-! Version for two laws of
`RieszChaos.ProofsB.S5.Regularity.S5SpatialDensity`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

open RieszChaos.ProofsB

lemma hasFTaylorSeries_spatialDensity_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPath α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (N : ℕ) :
    HasFTaylorSeriesUpTo (N : WithTop ℕ∞) (spatialDensity f t)
      (fun x i => spatialDensityIter f t i x) := by
  have hbase : GPath α T f := hf
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (f t) := hbase.schwartz.contDiff t ht
  have hcdN : ContDiff ℝ (N : WithTop ℕ∞) (f t) :=
    hcd.of_le (by exact_mod_cast le_top)
  
  have hbound : ∀ i : ℕ, ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ x v : Pos,
      ‖iteratedFDeriv ℝ i (fun x' : Pos => f t (x', v)) x‖ ≤
        Ci * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
    intro i
    obtain ⟨Ci, hCi0, hCi⟩ := hbase.schwartz.bound i 16
    refine ⟨Ci, hCi0, fun x v => ?_⟩
    rw [iteratedFDeriv_slice_eq hcd x v]
    have h1 : ‖(iteratedFDeriv ℝ i (f t) (x, v)).compContinuousLinearMap
        (fun _ : Fin i => ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
        ‖iteratedFDeriv ℝ i (f t) (x, v)‖ := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : ∏ _ : Fin i, ‖(ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase)‖ ≤ 1 := by
        simp only [Finset.prod_const, Finset.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
      calc ‖iteratedFDeriv ℝ i (f t) (x, v)‖ *
            ∏ _ : Fin i, ‖(ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase)‖
          ≤ ‖iteratedFDeriv ℝ i (f t) (x, v)‖ * 1 :=
            mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ i (f t) (x, v)‖ := mul_one _
    have h2 : japaneseBracket ((x, v) : Phase) ^ 16 *
        ‖iteratedFDeriv ℝ i (f t) (x, v)‖ ≤ Ci := hCi t ht (x, v)
    have hbr : japaneseBracket ((x, v) : Phase) ^ 16 =
        (1 + phaseNormSq ((x, v) : Phase)) ^ 8 := by
      have h2' : japaneseBracket ((x, v) : Phase) ^ 2 = 1 + phaseNormSq ((x, v) : Phase) :=
        japaneseBracket_sq _
      calc japaneseBracket ((x, v) : Phase) ^ 16 =
            (japaneseBracket ((x, v) : Phase) ^ 2) ^ 8 := by ring
        _ = _ := by rw [h2']
    have hpos : 0 < 1 + phaseNormSq ((x, v) : Phase) := by
      have := phaseNormSq_nonneg ((x, v) : Phase); linarith
    have hde : ‖iteratedFDeriv ℝ i (f t) (x, v)‖ ≤
        Ci * (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ)) := by
      rw [hbr] at h2
      have h8 : (0 : ℝ) < (1 + phaseNormSq ((x, v) : Phase)) ^ (8 : ℕ) := by positivity
      have hde2 : ‖iteratedFDeriv ℝ i (f t) (x, v)‖ ≤
          Ci / ((1 + phaseNormSq ((x, v) : Phase)) ^ (8 : ℕ)) :=
        (le_div_iff₀ h8).mpr (by simpa [mul_comm] using h2)
      refine hde2.trans_eq ?_
      rw [div_eq_mul_inv, ← Real.rpow_natCast (1 + phaseNormSq ((x, v) : Phase)) 8,
        ← Real.rpow_neg hpos.le]
      norm_num
    have hle2 : (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ)) ≤
        (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
      have hprodle' : (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ)) ≤
          (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
        have := one_add_phaseNormSq_rpow_neg_le_prod x v 4
        norm_num at this
        simpa using this
      have hxle : (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) ≤ 1 := by
        have hx1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by
          nlinarith [sq_nonneg ‖x‖]
        exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
      calc (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ))
          ≤ (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := hprodle'
        _ ≤ 1 * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := mul_le_mul_of_nonneg_right hxle (by positivity)
        _ = _ := one_mul _
    calc ‖(iteratedFDeriv ℝ i (f t) (x, v)).compContinuousLinearMap
          (fun _ : Fin i => ContinuousLinearMap.inl ℝ Pos Pos)‖
        ≤ ‖iteratedFDeriv ℝ i (f t) (x, v)‖ := h1
      _ ≤ Ci * (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ)) := hde
      _ ≤ Ci * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hle2 hCi0
  choose bound hbound0 hboundle using hbound
  have hint_bound : ∀ i : ℕ, Integrable (fun v : Pos => bound i * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
      (volume : Measure Pos) := fun i =>
    (integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)).const_mul (bound i)
  let p : Pos → Pos → FormalMultilinearSeries ℝ Pos ℝ := fun x v i =>
    iteratedFDeriv ℝ i (fun x' : Pos => f t (x', v)) x
  have hFT : HasFTaylorSeriesUpToOn (N : WithTop ℕ∞)
      (fun x : Pos => ∫ v : Pos, f t (x, v)) (fun x i => ∫ v : Pos, p x v i) Set.univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound
      (μ := (volume : Measure Pos)) (s := Set.univ) isOpen_univ
      (bound := fun i v => bound i * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) ?_ ?_ ?_ ?_
    · intro x _ i hi
      have hiN : i ≤ N := by exact_mod_cast hi
      have hcontv : Continuous (fun v : Pos => p x v i) := by
        have hcont_full : Continuous (fun v : Pos => iteratedFDeriv ℝ i (f t) (x, v)) :=
          (hcd.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).comp
            (continuous_const.prodMk continuous_id)
        let Lmap : ContinuousMultilinearMap ℝ (fun _ : Fin i => Phase) ℝ →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin i => Pos) ℝ :=
          ContinuousMultilinearMap.compContinuousLinearMapL
            (fun _ : Fin i => ContinuousLinearMap.inl ℝ Pos Pos)
        have hcont_p : Continuous (fun v : Pos =>
            (iteratedFDeriv ℝ i (f t) (x, v)).compContinuousLinearMap
              (fun _ : Fin i => ContinuousLinearMap.inl ℝ Pos Pos)) :=
          Lmap.continuous.comp hcont_full
        refine hcont_p.congr (fun v => ?_)
        exact (iteratedFDeriv_slice_eq hcd x v).symm
      exact hcontv.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v x _ i hi => ?_
      exact hboundle i x v
    · intro i hi
      exact hint_bound i
    · refine Filter.Eventually.of_forall fun v => ?_
      have hsliceC : ContDiff ℝ (⊤ : ℕ∞) (fun x' : Pos => f t (x', v)) :=
        hcd.comp (contDiff_id.prodMk contDiff_const)
      have hslice := (hsliceC.ftaylorSeries).hasFTaylorSeriesUpToOn (s := Set.univ)
      have hslice' := hslice.of_le (m := (N : WithTop ℕ∞)) (by exact_mod_cast le_top)
      have hcoef : ftaylorSeries ℝ (fun x' : Pos => f t (x', v)) =
          fun x i => iteratedFDeriv ℝ i (fun x' : Pos => f t (x', v)) x := rfl
      rw [hcoef] at hslice'
      simpa [p] using hslice'
  have hFT' : HasFTaylorSeriesUpTo (N : WithTop ℕ∞) (fun x : Pos => ∫ v : Pos, f t (x, v))
      (fun x i => ∫ v : Pos, p x v i) := hasFTaylorSeriesUpToOn_univ_iff.mp hFT
  have hfun : (fun x : Pos => ∫ v : Pos, f t (x, v)) = spatialDensity f t := rfl
  rw [hfun] at hFT'
  simpa [spatialDensityIter, p] using hFT'

lemma contDiff_spatialDensity_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPath α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (N : ℕ) :
    ContDiff ℝ (N : WithTop ℕ∞) (spatialDensity f t) := by
  have h := hasFTaylorSeries_spatialDensity_gen hf ht N
  exact contDiffOn_univ.mp ((hasFTaylorSeriesUpToOn_univ_iff.mpr h).contDiffOn)

lemma iteratedFDeriv_spatialDensity_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPath α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (m : ℕ) (x : Pos) :
    iteratedFDeriv ℝ m (spatialDensity f t) x = spatialDensityIter f t m x := by
  have h := hasFTaylorSeries_spatialDensity_gen hf ht m
  exact (h.eq_iteratedFDeriv le_rfl x).symm

lemma exists_spatialDensityIter_bound_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPath α T f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖spatialDensityIter f t m x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) := by
  have hbase : GPath α T f := hf
  obtain ⟨Ci, hCi0, hCi⟩ := hbase.schwartz.bound m 16
  have h4 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)
  let I4 : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))
  have hI4 : 0 ≤ I4 := integral_nonneg fun v => by positivity
  refine ⟨Ci * I4, mul_nonneg hCi0 hI4, fun t ht x => ?_⟩
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (f t) := hbase.schwartz.contDiff t ht
  have hint : Integrable (fun v : Pos =>
      iteratedFDeriv ℝ m (fun x' : Pos => f t (x', v)) x) (volume : Measure Pos) := by
    have hbound : ∀ v : Pos, ‖iteratedFDeriv ℝ m (fun x' : Pos => f t (x', v)) x‖ ≤
        (Ci * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ))) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
      intro v
      rw [iteratedFDeriv_slice_eq hcd x v]
      have h1 : ‖(iteratedFDeriv ℝ m (f t) (x, v)).compContinuousLinearMap
          (fun _ : Fin m => ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
          ‖iteratedFDeriv ℝ m (f t) (x, v)‖ := by
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        have hprod : ∏ _ : Fin m, ‖(ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase)‖ ≤ 1 := by
          simp only [Finset.prod_const, Finset.card_fin]
          exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
        calc ‖iteratedFDeriv ℝ m (f t) (x, v)‖ *
              ∏ _ : Fin m, ‖(ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase)‖
            ≤ ‖iteratedFDeriv ℝ m (f t) (x, v)‖ * 1 :=
              mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ m (f t) (x, v)‖ := mul_one _
      have h2 : japaneseBracket ((x, v) : Phase) ^ 16 *
          ‖iteratedFDeriv ℝ m (f t) (x, v)‖ ≤ Ci := hCi t ht (x, v)
      have hbr : japaneseBracket ((x, v) : Phase) ^ 16 =
          (1 + phaseNormSq ((x, v) : Phase)) ^ 8 := by
        have h2' : japaneseBracket ((x, v) : Phase) ^ 2 = 1 + phaseNormSq ((x, v) : Phase) :=
          japaneseBracket_sq _
        calc japaneseBracket ((x, v) : Phase) ^ 16 =
              (japaneseBracket ((x, v) : Phase) ^ 2) ^ 8 := by ring
          _ = _ := by rw [h2']
      have hpos : 0 < 1 + phaseNormSq ((x, v) : Phase) := by
        have := phaseNormSq_nonneg ((x, v) : Phase); linarith
      have hde : ‖iteratedFDeriv ℝ m (f t) (x, v)‖ ≤
          Ci * (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ)) := by
        rw [hbr] at h2
        have h8 : (0 : ℝ) < (1 + phaseNormSq ((x, v) : Phase)) ^ (8 : ℕ) := by positivity
        have hde2 : ‖iteratedFDeriv ℝ m (f t) (x, v)‖ ≤
            Ci / ((1 + phaseNormSq ((x, v) : Phase)) ^ (8 : ℕ)) :=
          (le_div_iff₀ h8).mpr (by simpa [mul_comm] using h2)
        refine hde2.trans_eq ?_
        rw [div_eq_mul_inv, ← Real.rpow_natCast (1 + phaseNormSq ((x, v) : Phase)) 8,
          ← Real.rpow_neg hpos.le]
        norm_num
      have hprodle' : (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ)) ≤
          (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
        have := one_add_phaseNormSq_rpow_neg_le_prod x v 4
        norm_num at this
        simpa using this
      calc ‖(iteratedFDeriv ℝ m (f t) (x, v)).compContinuousLinearMap
            (fun _ : Fin m => ContinuousLinearMap.inl ℝ Pos Pos)‖
          ≤ ‖iteratedFDeriv ℝ m (f t) (x, v)‖ := h1
        _ ≤ Ci * (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ)) := hde
        _ ≤ Ci * ((1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hprodle' hCi0
        _ = (Ci * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ))) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by ring
    have hcontv : Continuous (fun v : Pos =>
        iteratedFDeriv ℝ m (fun x' : Pos => f t (x', v)) x) := by
      have hcont_full : Continuous (fun v : Pos => iteratedFDeriv ℝ m (f t) (x, v)) :=
        (hcd.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).comp
          (continuous_const.prodMk continuous_id)
      let Lmap : ContinuousMultilinearMap ℝ (fun _ : Fin m => Phase) ℝ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin m => Pos) ℝ :=
        ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin m => ContinuousLinearMap.inl ℝ Pos Pos)
      have hcont_p : Continuous (fun v : Pos =>
          (iteratedFDeriv ℝ m (f t) (x, v)).compContinuousLinearMap
            (fun _ : Fin m => ContinuousLinearMap.inl ℝ Pos Pos)) :=
        Lmap.continuous.comp hcont_full
      refine hcont_p.congr (fun v => ?_)
      exact (iteratedFDeriv_slice_eq hcd x v).symm
    refine ((h4.const_mul (Ci * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)))).mono'
      hcontv.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_))
    simpa [Real.norm_eq_abs] using hbound v
  have hmain : ‖spatialDensityIter f t m x‖ ≤
      ∫ v : Pos, (Ci * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ))) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
    unfold spatialDensityIter
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono hint.norm ((h4.const_mul (Ci * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ))))) ?_
    intro v
    dsimp only
    rw [iteratedFDeriv_slice_eq hcd x v]
    
    have h1 : ‖(iteratedFDeriv ℝ m (f t) (x, v)).compContinuousLinearMap
        (fun _ : Fin m => ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
        ‖iteratedFDeriv ℝ m (f t) (x, v)‖ := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : ∏ _ : Fin m, ‖(ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase)‖ ≤ 1 := by
        simp only [Finset.prod_const, Finset.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
      calc ‖iteratedFDeriv ℝ m (f t) (x, v)‖ *
            ∏ _ : Fin m, ‖(ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase)‖
          ≤ ‖iteratedFDeriv ℝ m (f t) (x, v)‖ * 1 :=
            mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ m (f t) (x, v)‖ := mul_one _
    have h2 : japaneseBracket ((x, v) : Phase) ^ 16 *
        ‖iteratedFDeriv ℝ m (f t) (x, v)‖ ≤ Ci := hCi t ht (x, v)
    have hbr : japaneseBracket ((x, v) : Phase) ^ 16 =
        (1 + phaseNormSq ((x, v) : Phase)) ^ 8 := by
      have h2' : japaneseBracket ((x, v) : Phase) ^ 2 = 1 + phaseNormSq ((x, v) : Phase) :=
        japaneseBracket_sq _
      calc japaneseBracket ((x, v) : Phase) ^ 16 =
            (japaneseBracket ((x, v) : Phase) ^ 2) ^ 8 := by ring
        _ = _ := by rw [h2']
    have hpos : 0 < 1 + phaseNormSq ((x, v) : Phase) := by
      have := phaseNormSq_nonneg ((x, v) : Phase); linarith
    have hde : ‖iteratedFDeriv ℝ m (f t) (x, v)‖ ≤
        Ci * (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ)) := by
      rw [hbr] at h2
      have h8 : (0 : ℝ) < (1 + phaseNormSq ((x, v) : Phase)) ^ (8 : ℕ) := by positivity
      have hde2 : ‖iteratedFDeriv ℝ m (f t) (x, v)‖ ≤
          Ci / ((1 + phaseNormSq ((x, v) : Phase)) ^ (8 : ℕ)) :=
        (le_div_iff₀ h8).mpr (by simpa [mul_comm] using h2)
      refine hde2.trans_eq ?_
      rw [div_eq_mul_inv, ← Real.rpow_natCast (1 + phaseNormSq ((x, v) : Phase)) 8,
        ← Real.rpow_neg hpos.le]
      norm_num
    have hprodle' : (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ)) ≤
        (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
      have := one_add_phaseNormSq_rpow_neg_le_prod x v 4
      norm_num at this
      simpa using this
    calc ‖(iteratedFDeriv ℝ m (f t) (x, v)).compContinuousLinearMap
          (fun _ : Fin m => ContinuousLinearMap.inl ℝ Pos Pos)‖
        ≤ ‖iteratedFDeriv ℝ m (f t) (x, v)‖ := h1
      _ ≤ Ci * (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ)) := hde
      _ ≤ Ci * ((1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hprodle' hCi0
      _ = (Ci * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ))) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by ring
  refine hmain.trans_eq ?_
  rw [integral_const_mul]
  simp only [I4]
  ring

end RieszChaos
