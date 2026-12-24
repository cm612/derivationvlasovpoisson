module

public import RepulsiveChaos.Likelihood.Outer.RawPrimitive

/-! Centering commutes with averaging under a fixed law and with transport. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem outer_centerKernel_const_mul (μ : Measure Phase) (P : Phase → Phase → ℝ)
    (q : ℝ) (a b : Phase) :
    centreKernel μ (fun z z' => q*P z z') a b = q*centreKernel μ P a b := by
  unfold centreKernel
  simp_rw [integral_const_mul]
  ring

/-- Pullback of a centered kernel through a measurable transport. -/
theorem outer_centerKernel_map (μ ν : Measure Phase) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : Phase → Phase) (hF : Measurable F) (hmap : μ.map F = ν)
    (P : Phase → Phase → ℝ) (hP : Measurable (Function.uncurry P)) (a b : Phase) :
    centreKernel μ (fun z z' => P (F z) (F z')) a b =
      centreKernel ν P (F a) (F b) := by
  have hm1 (x : Phase) :
      (∫ z, P x (F z) ∂μ) = ∫ y, P x y ∂ν := by
    rw [← hmap]
    exact (integral_map hF.aemeasurable
      (show AEStronglyMeasurable (P x) (μ.map F) from (hP.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).symm
  have hm2 (y : Phase) :
      (∫ z, P (F z) y ∂μ) = ∫ x, P x y ∂ν := by
    rw [← hmap]
    exact (integral_map hF.aemeasurable
      (show AEStronglyMeasurable (fun x => P x y) (μ.map F) from (hP.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)).symm
  have hm3 : (∫ z, ∫ z', P (F z) (F z') ∂μ ∂μ) = ∫ y, ∫ y', P y y' ∂ν ∂ν := by
    simp_rw [hm1]
    rw [← hmap,integral_map hF.aemeasurable]
    exact (hP.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable
  unfold centreKernel
  rw [hm1,hm2,hm3]

/-- Centering commutes with scalar averaging of a bounded measurable family
over a finite measure; the double projection follows from two applications
of ordinary Fubini. -/
theorem outer_centerKernel_integral (μ : Measure Phase) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → Phase → Phase → ℝ)
    (hU : Measurable (fun p : ℝ × Phase × Phase => U p.1 p.2.1 p.2.2))
    {M : ℝ} (hM : ∀ u a b, ‖U u a b‖ ≤ M) (z z' : Phase) :
    centreKernel μ (fun a b => ∫ u, U u a b ∂ν) z z' =
      ∫ u, centreKernel μ (U u) z z' ∂ν := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0 0)
  have h1 (a : Phase) : (∫ b, ∫ u, U u a b ∂ν ∂μ) = ∫ u, ∫ b, U u a b ∂μ ∂ν := by
    have hm : Measurable (fun p : Phase × ℝ => U p.2 a p.1) :=
      hU.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
    exact integral_integral_swap (Integrable.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ fun p => hM _ _ _))
  have h2 (b : Phase) : (∫ a, ∫ u, U u a b ∂ν ∂μ) = ∫ u, ∫ a, U u a b ∂μ ∂ν := by
    have hm : Measurable (fun p : Phase × ℝ => U p.2 p.1 b) :=
      hU.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
    exact integral_integral_swap (Integrable.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ fun p => hM _ _ _))
  have hJ : Measurable (fun p : Phase × ℝ => ∫ b, U p.2 p.1 b ∂μ) := by
    have hm : Measurable (fun p : (Phase × ℝ) × Phase => U p.1.2 p.1.1 p.2) :=
      hU.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hJb (a : Phase) (u : ℝ) : ‖∫ b, U u a b ∂μ‖ ≤ M := by
    simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ fun b => hM u a b))
  have h3 : (∫ a, ∫ b, ∫ u, U u a b ∂ν ∂μ ∂μ) =
      ∫ u, ∫ a, ∫ b, U u a b ∂μ ∂μ ∂ν := by
    simp_rw [h1]
    exact integral_integral_swap (Integrable.of_bound hJ.aestronglyMeasurable M
      (ae_of_all _ fun p => hJb p.1 p.2))
  have hI0 : Integrable (fun u => U u z z') ν :=
    Integrable.of_bound (hU.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ => (z,z'))))).aestronglyMeasurable M
      (ae_of_all _ fun u => hM u z z')
  have hI1m : Measurable (fun u => ∫ b, U u z b ∂μ) :=
    hJ.stronglyMeasurable.measurable.comp (measurable_const.prodMk measurable_id)
  have hI1 : Integrable (fun u => ∫ b, U u z b ∂μ) ν :=
    Integrable.of_bound hI1m.aestronglyMeasurable M (ae_of_all _ fun u => hJb z u)
  have hI2m : Measurable (fun u => ∫ a, U u a z' ∂μ) := by
    have hm : Measurable (fun p : ℝ × Phase => U p.1 p.2 z') :=
      hU.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hI2 : Integrable (fun u => ∫ a, U u a z' ∂μ) ν :=
    Integrable.of_bound hI2m.aestronglyMeasurable M
      (ae_of_all _ fun u => by simpa using
        (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ fun a => hM u a z')))
  have hI3m : Measurable (fun u => ∫ a, ∫ b, U u a b ∂μ ∂μ) :=
    (hJ.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hI3 : Integrable (fun u => ∫ a, ∫ b, U u a b ∂μ ∂μ) ν :=
    Integrable.of_bound hI3m.aestronglyMeasurable M
      (ae_of_all _ fun u => by simpa using
        (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ fun a => hJb a u)))
  unfold centreKernel
  rw [h1,h2,h3]
  have he := integral_add ((hI0.sub hI1).sub hI2) hI3
  have he2 := integral_sub (hI0.sub hI1) hI2
  have he1 := integral_sub hI0 hI1
  simp only [Pi.add_apply,Pi.sub_apply] at he he2 he1
  rw [he,he2,he1]

/-- Under transport, the primitive is exactly the centered raw average.
The extension ψ is only required to agree on the averaging window. -/
theorem outer_primitive_center_eq {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {φ ψ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ)
    {K : Pos → Pos} (hK : ContDiff ℝ 1 K)
    {B : ℝ} (hB : 0 ≤ B) (hKb : ∀ x, ‖K x‖ ≤ B)
    (hψC : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => ψ p.1 p.2.1 p.2.2))
    {t τ : ℝ} (ht : averagingWindow T pad τ t)
    (heq : ∀ u ∈ Icc 0 τ, φ (t+u) t = ψ (t+u) t)
    (N : ℕ) (z z' : Phase) :
    primitiveP f φ K N τ t z z' =
      centreKernel (markLaw f t) (fun a b => charge N * ∫ u in Icc 0 τ,
        outerWeight f K ψ t τ a b u) z z' := by
  have htW : t ∈ paddedWindow T pad := ht.2.1 ⟨le_rfl,by linarith [ht.2.2]⟩
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t htW).1
  let ν : Measure ℝ := volume.restrict (Icc 0 τ)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Icc]⟩
  let U : ℝ → Phase → Phase → ℝ := fun u a b => outerWeight f K ψ t τ a b (tpClamp τ u)
  have hU0 := (outer_weight_continuous hf hK hψC ht).1
  have hU : Measurable (fun p : ℝ × Phase × Phase => U p.1 p.2.1 p.2.2) :=
    (hU0.comp_continuous (continuous_snd.prodMk ((tpClamp_continuous τ).comp continuous_fst))
      (fun p => ⟨mem_univ _,tpClamp_mem ht.2.2.le _⟩)).measurable
  have hUbd (u : ℝ) (a b : Phase) : ‖U u a b‖ ≤ 2*C*B := by
    let v := tpClamp τ u
    have hv := tpClamp_mem ht.2.2.le u
    have hs : t+v ∈ paddedWindow T pad := ht.2.1 ⟨by linarith [hv.1],by linarith [hv.2]⟩
    have hS := (outer_score_spatial_bounds hf hs).2.1
    have hw : ‖1-v/τ‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [(div_le_one ht.2.2).mpr hv.2,div_nonneg hv.1 ht.2.2.le]
    unfold U outerWeight
    change ‖(1-v/τ)*_‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
    rw [one_mul]
    unfold pairScore
    exact (norm_inner_le_norm _ _).trans (mul_le_mul
      ((norm_sub_le _ _).trans (by linarith [hS (ψ (t+v) t a),hS (ψ (t+v) t b)]))
      (hKb _) (norm_nonneg _) (by positivity [hf.C_pos]))
  rw [outer_centerKernel_const_mul]
  have he (a b : Phase) : (∫ u in Icc 0 τ, outerWeight f K ψ t τ a b u) = ∫ u, U u a b ∂ν := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    simp [U,tpClamp_of_mem hu]
  simp_rw [he]
  rw [outer_centerKernel_integral _ _ U hU hUbd]
  unfold primitiveP
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  have hs : t+u ∈ paddedWindow T pad := ht.2.1 ⟨by linarith [hu.1],by linarith [hu.2]⟩
  haveI : IsProbabilityMeasure (markLaw f (t+u)) := (markLaw_facts hf _ hs).1
  have hψm : Measurable (ψ (t+u) t) := (hψC.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable
  have hmap : (markLaw f t).map (ψ (t+u) t) = markLaw f (t+u) := by
    rw [← heq u hu]; exact hφ.2 t htW _ hs
  have hpairm : Measurable (Function.uncurry (pairScore f K (t+u))) :=
    ((tp_pairScore_continuous_phase hK.continuous hf hs)).measurable
  have heU : U u = fun a b => (1-u/τ)*pairScore f K (t+u) (ψ (t+u) t a) (ψ (t+u) t b) := by
    funext a b; simp [U,outerWeight,tpClamp_of_mem hu]
  beta_reduce
  rw [heU,outer_centerKernel_const_mul,outer_centerKernel_map _ _ _ hψm hmap _ hpairm]
  rw [heq u hu]
  rfl

end RepulsiveChaos
