module

public import RieszChaos.Loss.PathLossGaussianDefs

/-! # Standard normal distribution function facts for the `VarCor` consequences -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

instance vcor_gauss_nsc : NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal one_ne_zero

lemma vcor_gauss_ioo_pos {a b : ℝ} (hab : a < b) :
    0 < (gaussianReal 0 1) (Ioo a b) := by
  rw [gaussianReal_apply 0 one_ne_zero, setLIntegral_pos_iff (measurable_gaussianPDF 0 1)]
  have hsupp : Function.support (gaussianPDF 0 1) = univ := by
    ext x
    simp only [Function.support, mem_setOf_eq, mem_univ, iff_true, gaussianPDF]
    exact (ENNReal.ofReal_pos.2 (gaussianPDFReal_pos 0 1 x one_ne_zero)).ne'
  rw [hsupp, univ_inter, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)

lemma vcor_cdf_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨?_, (cdf μ).right_continuous x⟩
  rw [← continuousWithinAt_Iio_iff_Iic, (monotone_cdf μ).continuousWithinAt_Iio_iff_leftLim_eq]
  have h1 := (cdf μ).measure_singleton x
  rw [measure_cdf μ, NullSingletonClass.measure_singleton] at h1
  have h4 : cdf μ x - Function.leftLim (⇑(cdf μ)) x ≤ 0 := ENNReal.ofReal_eq_zero.1 h1.symm
  exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) (by linarith)

lemma vcor_phi_continuous : Continuous standardNormalCDF :=
  vcor_cdf_continuous (gaussianReal 0 1)

lemma vcor_stdCDF_eq (x : ℝ) :
    standardNormalCDF x = ((gaussianReal 0 1) (Iic x)).toReal := by
  unfold standardNormalCDF
  rw [cdf_eq_real, measureReal_def]

lemma vcor_map_neg_gauss : (gaussianReal 0 1).map (fun y : ℝ => -y) = gaussianReal 0 1 := by
  simpa using gaussianReal_map_neg (μ := 0) (v := 1)

lemma vcor_Iic_neg_eq (x : ℝ) :
    (gaussianReal 0 1) (Iic (-x)) = (gaussianReal 0 1) (Ioi x) := by
  calc (gaussianReal 0 1) (Iic (-x))
      = ((gaussianReal 0 1).map (fun y : ℝ => -y)) (Iic (-x)) := by rw [vcor_map_neg_gauss]
    _ = (gaussianReal 0 1) ((fun y : ℝ => -y) ⁻¹' Iic (-x)) :=
        Measure.map_apply measurable_neg measurableSet_Iic
    _ = (gaussianReal 0 1) (Ici x) := by
        congr 1
        ext y
        simp
    _ = (gaussianReal 0 1) (Ioi x) := by
        have hI : Ici x = Ioi x ∪ {x} := by
          ext y
          simp [le_iff_lt_or_eq]
        have hd : Disjoint (Ioi x) ({x} : Set ℝ) := by
          simp
        rw [hI, measure_union hd (measurableSet_singleton x),
          NullSingletonClass.measure_singleton, add_zero]

lemma vcor_stdCDF_neg (x : ℝ) :
    standardNormalCDF (-x) = 1 - standardNormalCDF x := by
  unfold standardNormalCDF
  have h : (gaussianReal 0 1).real (Iic (-x)) = (gaussianReal 0 1).real (Ioi x) := by
    rw [measureReal_def, measureReal_def, vcor_Iic_neg_eq]
  rw [cdf_eq_real, cdf_eq_real, h, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

lemma vcor_stdCDF_strictMono {x y : ℝ} (hxy : x < y) :
    standardNormalCDF x < standardNormalCDF y := by
  rw [vcor_stdCDF_eq, vcor_stdCDF_eq]
  have hdisj : Disjoint (Iic x) (Ioc x y) :=
    Set.disjoint_left.2 fun z hz hz' => absurd hz (not_le.2 hz'.1)
  have hsplit : (gaussianReal 0 1) (Iic y)
      = (gaussianReal 0 1) (Iic x) + (gaussianReal 0 1) (Ioc x y) := by
    rw [← measure_union hdisj measurableSet_Ioc, Set.Iic_union_Ioc_eq_Iic hxy.le]
  have hpos : 0 < (gaussianReal 0 1) (Ioc x y) :=
    lt_of_lt_of_le (vcor_gauss_ioo_pos hxy) (measure_mono Set.Ioo_subset_Ioc_self)
  have hfin : (gaussianReal 0 1) (Iic x) ≠ ⊤ := measure_ne_top _ _
  have hlt : (gaussianReal 0 1) (Iic x) < (gaussianReal 0 1) (Iic y) := by
    rw [hsplit]
    exact ENNReal.lt_add_right hfin hpos.ne'
  exact (ENNReal.toReal_lt_toReal hfin (measure_ne_top _ _)).2 hlt

lemma vcor_tv_pos {A : ℝ} (hA : 0 < A) : 0 < 2 * standardNormalCDF A - 1 := by
  have h1 := vcor_stdCDF_neg A
  have h2 := vcor_stdCDF_strictMono (show -A < A by linarith)
  linarith

lemma vcor_gap_pos {A : ℝ} (hA : 0 < A) : 0 < standardNormalCDF A - standardNormalCDF (-A) :=
  sub_pos.2 (vcor_stdCDF_strictMono (by linarith))

end RieszChaos.ProofsB
