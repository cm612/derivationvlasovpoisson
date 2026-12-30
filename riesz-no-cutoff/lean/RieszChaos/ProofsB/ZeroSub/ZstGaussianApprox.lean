module

public import RieszChaos.ProofsB.ZeroSub.ZstSmooth
public import RieszChaos.ProofsB.VarSup.CylinderChoose

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProduct Topology

namespace RieszChaos.ProofsB

section

/-- Smooth endpoint observations approximate every noise coordinate with a centered direction. -/
theorem zst_cylinder_direction {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)}
    (P : ZstExperiment hf HF) (v : processTimeInterval T)
    (x : Lp ℝ 2 (vlasovMeasure f 0))
    (hx : letI := P.D.finiteMeasure; integralCLM₂ (vlasovMeasure f 0) x = 0) :
    letI := P.W.mΩ
    VarSupApprox P.W.μ (fun a : VarSupTest (vlasovMeasure f 0) => P.Y v a.x) (P.W.W x) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := P.D.finiteMeasure
  let μ := vlasovMeasure f 0
  let E := Lp ℝ 2 μ
  let A := P.D.Ufam v 0
  let B := P.D.Ufam 0 v
  let y := (B†) x
  have hv : (v : ℝ) ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval v.2
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hBA : B ∘L A = 1 := P.D.propagator.inverse_left hv h0
  have hfix : FixesConstants B := by
    intro c
    have he := congrArg (fun U : E →L[ℝ] E => U (Lp.const 2 μ c)) hBA
    have hAv : A (Lp.const 2 μ c) = Lp.const 2 μ c := P.D.fixesConstants v hv c
    change B (A (Lp.const 2 μ c)) = Lp.const 2 μ c at he
    rwa [hAv] at he
  have hy : (∫ z, y z ∂μ) = 0 := by
    rw [← integralCLM₂_apply]
    exact (adjoint_preservesAverage_of_fixesConstants hfix x).trans hx
  have hAy : (A†) y = x := by
    have he := congrArg (fun U : E →L[ℝ] E => (U†) x) hBA
    change ((B ∘L A)†) x = ((1 : E →L[ℝ] E)†) x at he
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_one] at he
    exact he
  let r (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have happrox (n : ℕ) : ∃ b : VarSupTest μ, ‖b.x - y‖ < r n := by
    have hn : 0 < r n := by dsimp [r]; positivity
    obtain ⟨g, hgs, hgb, hgm, hgi, hgn⟩ := zst_cylinder_dense hf y hy hn
    exact ⟨⟨g, hgs, hgb, hgm, hgi⟩, hgn⟩
  choose b hb using happrox
  have hlim : Tendsto (fun n => (b n).x) atTop (𝓝 y) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hb n).le) hr0)
  have hAlim : Tendsto (fun n => (A†) (b n).x) atTop (𝓝 x) := by
    rw [← hAy]
    exact (A†).continuous.continuousAt.tendsto.comp hlim
  obtain ⟨φ, _, hφ⟩ := varSup_cylinder_ae P.W.isonormal hAlim
  exact ⟨fun n => P.Y v (b (φ n)).x,
    fun n => ⟨1, fun _ => b (φ n), fun w => w 0, continuous_apply _, fun _ => rfl⟩, hφ⟩

end

section

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)}

/-- All nonzero spectral directions in the endpoint likelihood are centered. -/
theorem zst_cylinder_eigen (P : ZstExperiment hf HF) (u : processTimeInterval T) :
    letI := P.D.finiteMeasure
    let res := P.res u (mem_profileTimeInterval_of_mem_processTimeInterval u.2)
    ∀ i, res.lam i ≠ 0 → integralCLM₂ (vlasovMeasure f 0) (res.b i) = 0 := by
  let _ := P.D.finiteMeasure
  intro res i hi
  let μ := vlasovMeasure f 0
  have hu : (u : ℝ) ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval u.2
  have hzero : integralCLM₂ μ (A_t P.D.Ufam u (res.b i)) = 0 := by
    change integralCLM₂ μ
      (((P.D.Ufam u 0)†) (P.D.Ufam u 0 (res.b i)) - res.b i) = 0
    rw [map_sub, P.D.adjoint_preserves_average u hu, P.D.preserves_average u hu, sub_self]
  rw [res.eigen i, map_smul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hi

/-- Each nonzero spectral coordinate is an almost-sure limit of smooth
cylinders in the observations at any endpoint. -/
theorem zst_cylinder_eigen_approx (P : ZstExperiment hf HF) (u v : processTimeInterval T) :
    letI := P.W.mΩ
    let res := P.res u (mem_profileTimeInterval_of_mem_processTimeInterval u.2)
    ∀ i, res.lam i ≠ 0 →
      VarSupApprox P.W.μ (fun a : VarSupTest (vlasovMeasure f 0) => P.Y v a.x) (P.W.W (res.b i)) := by
  let _ := P.W.mΩ
  intro res i hi
  exact zst_cylinder_direction P v (res.b i) (zst_cylinder_eigen P u i hi)

end

section

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)} (P : ZstExperiment hf HF)

/-- The log density of the law at u relative to the law at v is
approximable almost surely by smooth observations at v. -/
theorem zst_cylinder_ratio (u v : processTimeInterval T) :
    letI := P.W.mΩ
    VarSupApprox (P.tilt v) (fun a : VarSupTest (vlasovMeasure f 0) => P.Y v a.x)
      (fun z => P.logL v z - P.logL u z) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let F := fun a : VarSupTest (vlasovMeasure f 0) => P.Y v a.x
  have hm : ∀ i, Measurable (F i) := fun _ => P.W.isonormal.measurable_coord _
  have h (t : processTimeInterval T) : VarSupApprox P.W.μ F (P.logL t) := by
    have hc := varSup_cylinder_chaos P.W.isonormal
      (P.res t (mem_profileTimeInterval_of_mem_processTimeInterval t.2))
      hm (zst_cylinder_eigen_approx P t v)
    exact varSup_approx_combine hc (varSup_approx_const P.W.μ F (m (A_t P.D.Ufam t)))
      (fun p => 1/2 * p.1 + p.2) (by fun_prop)
  obtain ⟨U,hU,hu⟩ := varSup_approx_combine (h v) (h u) (fun p => p.1 - p.2) (by fun_prop)
  exact ⟨U,hU,(withDensity_absolutelyContinuous P.W.μ _).ae_le hu⟩

theorem zst_cylinder_exp_ratio (u v : processTimeInterval T) :
    letI := P.W.mΩ
    Integrable (fun z => Real.exp (P.logL v z - P.logL u z)) (P.tilt v) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  have hv := (zst_cylinder_tilt P v).1
  have hw : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (-P.logL v z))) P.W.μ :=
    (Real.continuous_exp.measurable.comp_aemeasurable hv.neg).ennreal_ofReal
  rw [ZstExperiment.tilt, integrable_withDensity_iff_integrable_smul₀' hw
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (zst_cylinder_tilt P u).2.1.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← Real.exp_add]
  congr 1
  ring

end

section

/-- The absolute error under the endpoint tilt equals the sum of the two
masses minus twice the overlap under the reference law. -/
theorem zst_cylinder_error {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)}
    (P : ZstExperiment hf HF) (h : P.Joint) (u v : processTimeInterval T) {d : ℕ}
    (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    letI := P.W.mΩ
    (∫ z, |Real.exp (P.logL v z - P.logL u z) - H (P.field a v z)| ∂P.tilt v) =
      1 + (∫ x, H x ∂multivariateGaussian 0 (varSupTestGram a)) -
        2 * ∫ z, min (Real.exp (-P.logL u z))
          (Real.exp (-P.logL v z) * H (P.field a v z)) ∂P.W.μ := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let L (z : P.W.Ω) := Real.exp (-P.logL u z)
  let D (z : P.W.Ω) := Real.exp (-P.logL v z)
  let G (z : P.W.Ω) := D z * H (P.field a v z)
  let J (z : P.W.Ω) := |Real.exp (P.logL v z - P.logL u z) - H (P.field a v z)|
  have hD (z : P.W.Ω) : 0 ≤ D z := (Real.exp_pos _).le
  have hDm : AEMeasurable (fun z => ENNReal.ofReal (D z)) P.W.μ :=
    (Real.continuous_exp.measurable.comp_aemeasurable (zst_cylinder_tilt P v).1.neg).ennreal_ofReal
  have hA := integral_withDensity_eq_integral_toReal_smul₀ hDm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) J
  have hchange : (∫ z, J z ∂P.tilt v) = ∫ z, D z * J z ∂P.W.μ := by
    refine hA.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    change (ENNReal.ofReal (D z)).toReal • J z = D z * J z
    rw [ENNReal.toReal_ofReal (hD z), smul_eq_mul]
  have hLi : Integrable L P.W.μ := (zst_cylinder_tilt P u).2.1
  have hL1 : (∫ z, L z ∂P.W.μ) = 1 := (zst_cylinder_tilt P u).2.2.1
  have hfield := zst_cylinder_field_meas P a v
  obtain ⟨hGi, hGint⟩ := zst_cylinder_integral P v (P.field a v) hfield H
  have hG : (∫ z, G z ∂P.W.μ) = ∫ x, H x ∂multivariateGaussian 0 (varSupTestGram a) := by
    rw [show (∫ z, G z ∂P.W.μ) = ∫ z, H (P.field a v z) ∂P.tilt v from hGint,
      ← integral_map hfield.aemeasurable H.continuous.aestronglyMeasurable,
      zst_cylinder_smooth P h a v]
  have hpoint (z : P.W.Ω) : D z * J z = L z + G z - 2 * min (L z) (G z) := by
    have hprod : D z * Real.exp (P.logL v z - P.logL u z) = L z := by
      change Real.exp (-P.logL v z) * Real.exp (P.logL v z - P.logL u z) = _
      rw [← Real.exp_add]
      congr 1
      ring
    change D z * |Real.exp (P.logL v z - P.logL u z) - H (P.field a v z)| = _
    rw [← abs_of_nonneg (hD z), ← abs_mul, mul_sub, hprod]
    change |L z - G z| = _
    rcases le_total (L z) (G z) with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
  change (∫ z, J z ∂P.tilt v) = 1 + (∫ x, H x ∂multivariateGaussian 0 (varSupTestGram a)) -
    2 * ∫ z, min (L z) (G z) ∂P.W.μ
  rw [hchange]
  simp_rw [hpoint]
  have hGi' : Integrable G P.W.μ := hGi
  have hmin : Integrable (fun z => min (L z) (G z)) P.W.μ := hLi.inf hGi'
  have hsub := integral_sub (hLi.add hGi') (hmin.const_mul 2)
  simp only [Pi.add_apply] at hsub
  rw [hsub, integral_add hLi hGi', integral_const_mul, hG, hL1]

end

section

/-- A nonnegative bounded cylinder and a finite overlap cutoff make the
endpoint likelihood approximation error arbitrarily small. -/
theorem zst_cylinder_choose {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)}
    (P : ZstExperiment hf HF) (h : P.Joint) (u v : processTimeInterval T)
    {ε : ℝ} (hε : 0 < ε) :
    letI := P.W.mΩ
    ∃ (d : ℕ) (a : Fin d → VarSupTest (vlasovMeasure f 0))
      (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ),
      (∀ x, 0 ≤ H x) ∧ ∃ K : ℝ, 0 < K ∧
        1 + (∫ x, H x ∂multivariateGaussian 0 (varSupTestGram a)) -
          2 * (∫ z, min (min (Real.exp (-P.logL u z))
            (Real.exp (-P.logL v z) * H (P.field a v z))) K ∂P.W.μ) < ε := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := (zst_cylinder_tilt P v).2.2.2
  have hmeas (a : VarSupTest (vlasovMeasure f 0)) : Measurable (P.Y v a.x) :=
    P.W.isonormal.measurable_coord _
  obtain ⟨d, a, H, hH, hnear⟩ := varSup_cylinder_density hmeas
    (zst_cylinder_ratio P u v) (zst_cylinder_exp_ratio P u v) (half_pos hε)
  let L (z : P.W.Ω) := Real.exp (-P.logL u z)
  let G (z : P.W.Ω) := Real.exp (-P.logL v z) * H (P.field a v z)
  let X (z : P.W.Ω) := min (L z) (G z)
  have hLi : Integrable L P.W.μ := (zst_cylinder_tilt P u).2.1
  have hGi : Integrable G P.W.μ :=
    (zst_cylinder_integral P v (P.field a v) (zst_cylinder_field_meas P a v) H).1
  have hXi : Integrable X P.W.μ := hLi.inf hGi
  have hX0 (z : P.W.Ω) : 0 ≤ X z :=
    le_min (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hH _))
  obtain ⟨K, hK, hcut⟩ := varSup_projection_cut hXi hX0 (by positivity : 0 < ε / 4)
  change (∫ z, |Real.exp (P.logL v z - P.logL u z) - H (P.field a v z)| ∂P.tilt v) <
    ε / 2 at hnear
  rw [zst_cylinder_error P h u v a H] at hnear
  change 1 + (∫ x, H x ∂multivariateGaussian 0 (varSupTestGram a)) -
    2 * (∫ z, X z ∂P.W.μ) < ε / 2 at hnear
  refine ⟨d, a, H, hH, K, hK, ?_⟩
  change 1 + (∫ x, H x ∂multivariateGaussian 0 (varSupTestGram a)) -
    2 * (∫ z, min (X z) K ∂P.W.μ) < ε
  linarith

end

#print axioms zst_cylinder_direction
#print axioms zst_cylinder_eigen
#print axioms zst_cylinder_eigen_approx
#print axioms zst_cylinder_ratio
#print axioms zst_cylinder_exp_ratio
#print axioms zst_cylinder_error
#print axioms zst_cylinder_choose

end RieszChaos.ProofsB
