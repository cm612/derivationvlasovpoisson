module

public import RieszChaos.ProofsB.MaxwellLayer.MxrE
public import RieszChaos.ProofsB.S5.Regularity.S5SpatialDensity

/-! # Spatial densities of a phase function with weighted bounds

For a smooth `G : Phase → ℝ` whose derivatives of order `m` satisfy `⟨z⟩^16 ‖D^m G z‖ ≤ C_m`, the
density `x ↦ ∫ G(x,v) dv` is smooth, its derivatives are the integrals of the slice derivatives,
and they decay like `(1+|x|²)^{-4}`. This is the generic form of `MxfB1`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
open RieszChaos

namespace RieszChaos.ProofsB.Mxw

open RieszChaos.ProofsB

/-- The `m`-th `x`-derivative of a velocity slice is bounded by the weighted phase derivative. -/
theorem mxr_slice_iteratedFDeriv_le {G : Phase → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (m : ℕ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z : Phase, japaneseBracket z ^ 16 *
      ‖iteratedFDeriv ℝ m G z‖ ≤ C) (x v : Pos) :
    ‖iteratedFDeriv ℝ m (fun x' : Pos => G (x', v)) x‖ ≤
      C * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
  have hcd := hG
  rw [iteratedFDeriv_slice_eq hcd x v]
  have h1 : ‖(iteratedFDeriv ℝ m G (x, v)).compContinuousLinearMap
      (fun _ : Fin m => ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
      ‖iteratedFDeriv ℝ m G (x, v)‖ := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _ : Fin m, ‖(ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase)‖ ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
    calc ‖iteratedFDeriv ℝ m G (x, v)‖ *
          ∏ _ : Fin m, ‖(ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase)‖
        ≤ ‖iteratedFDeriv ℝ m G (x, v)‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ m G (x, v)‖ := mul_one _
  have h2 : japaneseBracket ((x, v) : Phase) ^ 16 *
      ‖iteratedFDeriv ℝ m G (x, v)‖ ≤ C := hC (x, v)
  have hbr : japaneseBracket ((x, v) : Phase) ^ 16 =
      (1 + phaseNormSq ((x, v) : Phase)) ^ 8 := by
    have h2' : japaneseBracket ((x, v) : Phase) ^ 2 = 1 + phaseNormSq ((x, v) : Phase) :=
      japaneseBracket_sq _
    calc japaneseBracket ((x, v) : Phase) ^ 16 =
          (japaneseBracket ((x, v) : Phase) ^ 2) ^ 8 := by ring
      _ = _ := by rw [h2']
  have hpos : 0 < 1 + phaseNormSq ((x, v) : Phase) := by
    have := phaseNormSq_nonneg ((x, v) : Phase); linarith
  have hde : ‖iteratedFDeriv ℝ m G (x, v)‖ ≤
      C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ)) := by
    rw [hbr] at h2
    have h8 : (0 : ℝ) < (1 + phaseNormSq ((x, v) : Phase)) ^ (8 : ℕ) := by positivity
    have hde2 : ‖iteratedFDeriv ℝ m G (x, v)‖ ≤
        C / ((1 + phaseNormSq ((x, v) : Phase)) ^ (8 : ℕ)) :=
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
  calc ‖(iteratedFDeriv ℝ m G (x, v)).compContinuousLinearMap
        (fun _ : Fin m => ContinuousLinearMap.inl ℝ Pos Pos)‖
      ≤ ‖iteratedFDeriv ℝ m G (x, v)‖ := h1
    _ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ)) := hde
    _ ≤ C * ((1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hprodle' hC0
    _ = C * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by ring

/-- The density `x ↦ ∫ G(x,v) dv` of a weighted phase function is smooth, with the slice
derivatives as Taylor coefficients. -/
theorem mxr_density_taylor {G : Phase → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hB : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      japaneseBracket z ^ 16 * ‖iteratedFDeriv ℝ i G z‖ ≤ C) (N : ℕ) :
    HasFTaylorSeriesUpTo (N : WithTop ℕ∞) (fun x : Pos => ∫ v : Pos, G (x, v))
      (fun x i => ∫ v : Pos, iteratedFDeriv ℝ i (fun x' : Pos => G (x', v)) x) := by
  choose C hC0 hC using hB
  have hint_bound : ∀ i : ℕ, Integrable (fun v : Pos => C i * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
      (volume : Measure Pos) := fun i =>
    (integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)).const_mul (C i)
  have hbound : ∀ i : ℕ, ∀ v x : Pos, ‖iteratedFDeriv ℝ i (fun x' : Pos => G (x', v)) x‖ ≤
      C i * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
    intro i v x
    have h := mxr_slice_iteratedFDeriv_le hG i (hC0 i) (hC i) x v
    have hxle : (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) ≤ 1 := by
      have hx1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    calc _ ≤ C i * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := h
      _ ≤ C i * 1 * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
          gcongr
          exact hC0 i
      _ = C i * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by ring
  let p : Pos → Pos → FormalMultilinearSeries ℝ Pos ℝ := fun x v i =>
    iteratedFDeriv ℝ i (fun x' : Pos => G (x', v)) x
  have hFT : HasFTaylorSeriesUpToOn (N : WithTop ℕ∞)
      (fun x : Pos => ∫ v : Pos, G (x, v)) (fun x i => ∫ v : Pos, p x v i) Set.univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound
      (μ := (volume : Measure Pos)) (s := Set.univ) isOpen_univ
      (bound := fun i v => C i * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) ?_ ?_ ?_ ?_
    · intro x _ i hi
      have hcontv : Continuous (fun v : Pos => p x v i) := by
        have hcont_full : Continuous (fun v : Pos => iteratedFDeriv ℝ i G (x, v)) :=
          (hG.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).comp
            (continuous_const.prodMk continuous_id)
        let Lmap : ContinuousMultilinearMap ℝ (fun _ : Fin i => Phase) ℝ →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin i => Pos) ℝ :=
          ContinuousMultilinearMap.compContinuousLinearMapL
            (fun _ : Fin i => ContinuousLinearMap.inl ℝ Pos Pos)
        have hcont_p : Continuous (fun v : Pos =>
            (iteratedFDeriv ℝ i G (x, v)).compContinuousLinearMap
              (fun _ : Fin i => ContinuousLinearMap.inl ℝ Pos Pos)) :=
          Lmap.continuous.comp hcont_full
        refine hcont_p.congr (fun v => ?_)
        exact (iteratedFDeriv_slice_eq hG x v).symm
      exact hcontv.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v x _ i hi => ?_
      exact hbound i v x
    · intro i hi
      exact hint_bound i
    · refine Filter.Eventually.of_forall fun v => ?_
      have hsliceC : ContDiff ℝ (⊤ : ℕ∞) (fun x' : Pos => G (x', v)) :=
        hG.comp (contDiff_id.prodMk contDiff_const)
      have hslice := (hsliceC.ftaylorSeries).hasFTaylorSeriesUpToOn (s := Set.univ)
      have hslice' := hslice.of_le (m := (N : WithTop ℕ∞)) (by exact_mod_cast le_top)
      have hcoef : ftaylorSeries ℝ (fun x' : Pos => G (x', v)) =
          fun x i => iteratedFDeriv ℝ i (fun x' : Pos => G (x', v)) x := rfl
      rw [hcoef] at hslice'
      simpa [p] using hslice'
  have hFT' : HasFTaylorSeriesUpTo (N : WithTop ℕ∞) (fun x : Pos => ∫ v : Pos, G (x, v))
      (fun x i => ∫ v : Pos, p x v i) := hasFTaylorSeriesUpToOn_univ_iff.mp hFT
  simpa [p] using hFT'

/-- The density derivatives decay like `(1+|x|²)^{-4}`, with the constant of the slice bound. -/
theorem mxr_density_iter_decay {G : Phase → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (m : ℕ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z : Phase, japaneseBracket z ^ 16 *
      ‖iteratedFDeriv ℝ m G z‖ ≤ C) (x : Pos) :
    ‖∫ v : Pos, iteratedFDeriv ℝ m (fun x' : Pos => G (x', v)) x‖ ≤
      C * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) := by
  have h4 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)
  have hbd : ∀ v : Pos, ‖iteratedFDeriv ℝ m (fun x' : Pos => G (x', v)) x‖ ≤
      (C * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ))) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := fun v => by
    have h := mxr_slice_iteratedFDeriv_le hG m hC0 hC x v
    linarith [h, show C * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) =
      (C * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ))) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) from by ring]
  have hcontv : Continuous (fun v : Pos =>
      iteratedFDeriv ℝ m (fun x' : Pos => G (x', v)) x) := by
    have hcont_full : Continuous (fun v : Pos => iteratedFDeriv ℝ m G (x, v)) :=
      (hG.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).comp
        (continuous_const.prodMk continuous_id)
    let Lmap : ContinuousMultilinearMap ℝ (fun _ : Fin m => Phase) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin m => Pos) ℝ :=
      ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin m => ContinuousLinearMap.inl ℝ Pos Pos)
    have hcont_p : Continuous (fun v : Pos =>
        (iteratedFDeriv ℝ m G (x, v)).compContinuousLinearMap
          (fun _ : Fin m => ContinuousLinearMap.inl ℝ Pos Pos)) :=
      Lmap.continuous.comp hcont_full
    refine hcont_p.congr (fun v => ?_)
    exact (iteratedFDeriv_slice_eq hG x v).symm
  have hint : Integrable (fun v : Pos =>
      iteratedFDeriv ℝ m (fun x' : Pos => G (x', v)) x) (volume : Measure Pos) :=
    (h4.const_mul (C * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)))).mono' hcontv.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by simpa [Real.norm_eq_abs] using hbd v)
  calc ‖∫ v : Pos, iteratedFDeriv ℝ m (fun x' : Pos => G (x', v)) x‖
      ≤ ∫ v : Pos, (C * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ))) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        exact integral_mono hint.norm (h4.const_mul _) hbd
    _ = C * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) := by
        rw [integral_const_mul]
        ring

end RieszChaos.ProofsB.Mxw
