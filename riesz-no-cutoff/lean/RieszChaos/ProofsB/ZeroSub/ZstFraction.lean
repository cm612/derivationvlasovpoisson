module

public import RieszChaos.ProofsB.ZeroSub.ZsbRemove
public import RieszChaos.ProofsB.VarSup.FractionCylinder

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace RieszChaos.ProofsB

theorem zst_levy_le_tv {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : levyProkhorovDist μ ν ≤ tvDistPaper μ ν := by
  apply levyProkhorovDist_le_of_forall_le μ ν (tvDistPaper_nonneg _ _)
  intro ε B hε hB
  have hpos : 0 < ε := (tvDistPaper_nonneg μ ν).trans_lt hε
  have h := (le_abs_self (μ.real B - ν.real B)).trans
    (abs_measureReal_sub_le_tvDistPaper μ ν B hB)
  have h' : μ.real B ≤ ν.real B + ε := by linarith
  have h'' := ENNReal.ofReal_le_ofReal h'
  rw [ENNReal.ofReal_add (by positivity) hpos.le] at h''
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h''
  exact h''.trans (add_le_add_left (measure_mono (μ := ν) (Metric.self_subset_thickening hpos B)) _)

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {d : ℕ}

theorem zst_fraction_partial (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (a : Fin d → VarSupTest (vlasovMeasure f 0))
    {N k : ℕ → ℕ} (hN : Tendsto N atTop atTop) {p : ℝ}
    (hp : Tendsto (fun n => (k n : ℝ) / (N n : ℝ)) atTop (𝓝 p))
    (hk : ∀ n, k n ≤ N n) :
    letI : ∀ n l, IsProbabilityMeasure (initialProductLaw (F (N n) 0) l) :=
      fun n l => zz_init_prob (H.prob (N n) 0 (zov_zero_mem H.hT)) l
    Tendsto (fun n => (initialProductLaw (F (N n) 0) (k n)).toProbabilityMeasure.map
      (fun z => (Real.sqrt (N n))⁻¹ • ∑ i, varSupVec a (z i))) atTop
      (𝓝 ((multivariateGaussian 0 (varSupTestGram a)).toProbabilityMeasure.map
        (fun x => Real.sqrt p • x))) := by
  letI : ∀ n l, IsProbabilityMeasure (initialProductLaw (F (N n) 0) l) :=
    fun n l => zz_init_prob (H.prob (N n) 0 (zov_zero_mem H.hT)) l
  letI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    hf.isProbabilityMeasure_vlasovMeasure_zero
  letI : ∀ l, IsProbabilityMeasure (initialProductLaw (f 0) l) :=
    isProbabilityMeasure_initialProductLaw_of_flat hf
  let U (n : ℕ) (z : Config (k n)) := (Real.sqrt (N n))⁻¹ • ∑ i, varSupVec a (z i)
  have hU (n : ℕ) : Measurable (U n) := by
    have := varSup_vec_measurable a
    dsimp [U]
    fun_prop
  let μ n := (initialProductLaw (f 0) (k n)).toProbabilityMeasure.map (U n)
  let ν n := (initialProductLaw (F (N n) 0) (k n)).toProbabilityMeasure.map (U n)
  let γ := (multivariateGaussian 0 (varSupTestGram a)).toProbabilityMeasure.map
    (fun x => Real.sqrt p • x)
  obtain ⟨ha₂, hz, hc⟩ := varSup_cylinder_moments a
  have hμ : Tendsto μ atTop (𝓝 γ) :=
    varSup_fraction_partial _ (varSup_vec_measurable a) ha₂ hz _ hc hN hp
  have hpμ := LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt.tendsto.comp hμ
  have hdist : Tendsto (fun n => dist (LevyProkhorov.ofMeasure (μ n))
      (LevyProkhorov.ofMeasure (ν n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (zsb_eta_small.comp hN)
    rw [LevyProkhorov.dist_probabilityMeasure_def]
    have hmap (i : ℕ) : (μ i : Measure _) = (initialProductLaw (f 0) (k i)).map (U i) := rfl
    have hmap' (i : ℕ) : (ν i : Measure _) =
        (initialProductLaw (F (N i) 0) (k i)).map (U i) := rfl
    rw [hmap, hmap']
    refine (zst_levy_le_tv _ _).trans ((zer_tv_map _ _ (hU n)).trans ?_)
    rw [tvDistPaper_comm]
    exact (H.coupling (N n) (k n) 0 (zov_zero_mem H.hT)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk n) (zovEta_nonneg _))
  exact LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp
    (hpμ.congr_dist hdist)

theorem zst_fraction_cylinder {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (hfam : ZsbFamily α T f F (rieszField α f)) {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    {N k : ℕ → ℕ} (hN : Tendsto N atTop atTop) {p : ℝ}
    (hp : Tendsto (fun n => (k n : ℝ) / (N n : ℝ)) atTop (𝓝 p))
    (hk : ∀ n, k n ≤ N n) (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    let M (n l : ℕ) := (initialProductLaw (F (N n) 0) l).map
      (fun z => (Real.sqrt (N n))⁻¹ • ∑ i, varSupVec a (z i))
    let G (r : ℝ) := (multivariateGaussian 0 (varSupTestGram a)).map (fun x => Real.sqrt r • x)
    let J (ρ η : Measure (EuclideanSpace ℝ (Fin d))) :=
      ∫ u, max ((∫ v, H (u+v) ∂η) - 1) 0 ∂ρ
    Tendsto (fun n => J (M n (k n)) (M n (N n-k n))) atTop (𝓝 (J (G p) (G (1-p)))) ∧
      Tendsto (fun n => ∫ z, H z ∂M n (N n)) atTop
        (𝓝 (∫ z, H z ∂multivariateGaussian 0 (varSupTestGram a))) := by
  intro M G J
  letI : ∀ n l, IsProbabilityMeasure (initialProductLaw (F (N n) 0) l) :=
    fun n l => zz_init_prob (hfam.prob (N n) 0 (zov_zero_mem hfam.hT)) l
  have hcomp : Tendsto (fun n => ((N n - k n : ℕ) : ℝ) / (N n : ℝ)) atTop (𝓝 (1 - p)) := by
    refine (tendsto_const_nhds.sub hp).congr' ?_
    filter_upwards [(tendsto_atTop.mp hN) 1] with n hn
    have hn' : (N n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.succ_le_iff.mp hn))
    rw [Nat.cast_sub (hk n), sub_div, div_self hn']
  have hret := zst_fraction_partial hf hfam a hN hp hk
  have hdis := zst_fraction_partial hf hfam a hN (k := fun n => N n - k n) hcomp
    (fun n => Nat.sub_le _ _)
  have hratio : Tendsto (fun n => (N n : ℝ) / (N n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_atTop.mp hN) 1] with n hn
    exact (div_self (by exact_mod_cast (Nat.ne_of_gt (Nat.succ_le_iff.mp hn)))).symm
  have hfull := zst_fraction_partial hf hfam a hN hratio (fun n => le_rfl)
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hfull H
  constructor
  · exact (varSup_projection_continuous H).continuousAt.tendsto.comp (hret.prodMk_nhds hdis)
  · simp only [Real.sqrt_one, one_smul, ProbabilityMeasure.toMeasure_map,
      Measure.coe_toProbabilityMeasure, aemeasurable_id] at htest
    rwa [show (fun x : EuclideanSpace ℝ (Fin d) => x) = id from rfl, Measure.map_id] at htest

#print axioms zst_fraction_cylinder
#print axioms zst_levy_le_tv
#print axioms zst_fraction_partial

end RieszChaos.ProofsB
