module

public import RieszChaos.ProofsB.Sign.SignInitialIBP

/-!
# Spatial bounds for the initial-time single-block estimate
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

lemma integrable_vel_norm_fderiv_slice {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun v : Pos => ‖fderiv ℝ (f s) (x, v)‖) volume := by
  let hC2 := hf.toBaseProfile.toC2
  obtain ⟨C, hC0, hC⟩ := RieszChaos.ProofsB.densityPackage_f_fderiv_bound hC2
  have hint2 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) :=
    RieszChaos.ProofsB.integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  have hmaj : Integrable (fun v : Pos => C * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) volume :=
    hint2.const_mul C
  have hmeas : AEStronglyMeasurable (fun v : Pos =>
      ‖fderiv ℝ (f s) (x, v)‖) volume := by
    have hC1 : ContDiff ℝ 1 (fderiv ℝ (f s)) :=
      (hC2.contDiff_two s hs).fderiv_right (m := 1) (by norm_num)
    have hcont : Continuous (fun v : Pos => ‖fderiv ℝ (f s) (x, v)‖) := by
      have hm : Continuous (fun v : Pos => (x, v)) := continuous_const.prodMk continuous_id
      exact (hC1.continuous.comp hm).norm
    exact hcont.aestronglyMeasurable
  refine hmaj.mono' hmeas (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have h := hC s hs (x, v)
  have hbase : 1 ≤ 1 + phaseNormSq ((x, v) : Phase) := by
    linarith [phaseNormSq_nonneg ((x, v) : Phase)]
  have h5 : (1 + phaseNormSq ((x, v) : Phase)) ^ (-5 : ℝ) ≤
      (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
  have h4 := RieszChaos.ProofsB.one_add_phaseNormSq_rpow_neg_four_le x v
  have hxle : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
    have hxbase : 1 ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
    exact Real.rpow_le_one_of_one_le_of_nonpos hxbase (by norm_num)
  calc ‖fderiv ℝ (f s) (x, v)‖
      ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-5 : ℝ) := h
    _ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) :=
        mul_le_mul_of_nonneg_left h5 hC0
    _ ≤ C * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h4 hC0
    _ ≤ C * (1 * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        exact mul_le_mul_of_nonneg_right hxle (by positivity)
    _ = C * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by ring

lemma inner_potential_kernel_bound {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T)
    {Cψ Cψ' Mρ Md : ℝ} (hCψ0 : 0 ≤ Cψ) (hCψ'0 : 0 ≤ Cψ')
    (hMρ : ∀ x : Pos, ∫ v : Pos, |f s (x, v)| ∂volume ≤ Mρ)
    (hMd : ∀ x : Pos, ∫ v : Pos, ‖fderiv ℝ (f s) (x, v)‖ ∂volume ≤ Md)
    (xi : Pos) :
    (∫ z' : Phase,
        (Cψ' * |f s z'| + 2 * Cψ * ‖fderiv ℝ (f s) z'‖) *
          |predictionPotential α χ row N (xi - position z')| ∂volume) ≤
      (Cψ' * Mρ + 2 * Cψ * Md) *
        (∫ y : Pos, |predictionPotential α χ row N y| ∂volume) := by
  let V : Pos → ℝ := predictionPotential α χ row N
  let G : Phase → ℝ := fun z => Cψ' * |f s z| + 2 * Cψ * ‖fderiv ℝ (f s) z‖
  have hC2 := hf.toBaseProfile.toC2
  have hα1 : 0 < α - 1 := by linarith [hα.1]
  have hpow_nonneg : 0 ≤ (signA row N) ^ (1 - α) :=
    Real.rpow_nonneg (signA_pos row hN).le _
  let C0 : ℝ := 4 * ((signA row N) ^ (1 - α) / (α - 1))
  have hC0_nonneg : 0 ≤ C0 := by
    exact mul_nonneg (by norm_num) (div_nonneg hpow_nonneg hα1.le)
  have hVbound : ∀ x : Pos, |V x| ≤ C0 := by
    intro x
    have hnn : 0 ≤ V x := predictionPotential_nonneg hχ hrow hN x
    rw [abs_of_nonneg hnn]
    exact predictionPotential_le_const hα hχ hrow hN x
  have hfint : Integrable (fun z : Phase => |f s z|) volume := by
    have h := (hf.toBaseProfile.classical).integrable s hs
    simpa [Real.norm_eq_abs] using h.norm
  have hfderivint : Integrable (fun z : Phase => ‖fderiv ℝ (f s) z‖) volume :=
    integrable_norm_fderiv_f_of_strongProfile hf hs
  have hGcont : Continuous G := by
    have hfc : Continuous (fun z : Phase => f s z) :=
      (hC2.contDiff_two s hs).continuous
    have hfd : Continuous (fun z : Phase => fderiv ℝ (f s) z) := by
      have hC1 : ContDiff ℝ 1 (fderiv ℝ (f s)) :=
        (hC2.contDiff_two s hs).fderiv_right (m := 1) (by norm_num)
      exact hC1.continuous
    exact (continuous_const.mul hfc.abs).add
      (continuous_const.mul hfd.norm)
  have hGint : Integrable G volume := by
    have h1 : Integrable (fun z : Phase => Cψ' * |f s z|) volume := hfint.const_mul Cψ'
    have h2 : Integrable (fun z : Phase => (2 * Cψ) * ‖fderiv ℝ (f s) z‖) volume :=
      hfderivint.const_mul (2 * Cψ)
    have hsum := h1.add h2
    convert hsum using 1
  have hGnonneg : ∀ z : Phase, 0 ≤ G z := by
    intro z
    exact add_nonneg (mul_nonneg hCψ'0 (abs_nonneg _))
      (mul_nonneg (by positivity) (norm_nonneg _))
  let F : Phase → ℝ := fun z' => G z' * |V (xi - position z')|
  have hVcont : Continuous V :=
    continuous_iff_continuousAt.mpr fun Y =>
      (hasFDerivAt_predictionPotential (α := α) hα hχ hrow hN Y).continuousAt
  have hFcont : Continuous F := by
    have hposcont : Continuous (fun z' : Phase => xi - position z') := by
      have hpos : Continuous (fun z' : Phase => position z') := by
        simpa [position] using (continuous_fst : Continuous fun p : Pos × Pos => p.1)
      exact continuous_const.sub hpos
    exact hGcont.mul (hVcont.comp hposcont).abs
  have hFint : Integrable F volume := by
    have hmaj : Integrable (fun z' : Phase => C0 * G z') volume :=
      hGint.const_mul C0
    refine hmaj.mono' hFcont.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hGnonneg z')]
    calc G z' * |V (xi - position z')| ≤ G z' * C0 :=
          mul_le_mul_of_nonneg_left (hVbound _) (hGnonneg z')
      _ = C0 * G z' := by ring
  have hFint_prod : Integrable (fun q : Pos × Pos => F q)
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    simpa [Measure.volume_eq_prod] using hFint
  have hFub : (∫ z' : Phase, F z') =
      ∫ x' : Pos, ∫ v' : Pos, F (x', v') ∂volume ∂volume := by
    have hvol : (volume : Measure Phase) =
        (volume : Measure Pos).prod (volume : Measure Pos) :=
    Measure.volume_eq_prod Pos Pos
    rw [hvol]
    exact integral_prod (fun q : Pos × Pos => F q) hFint_prod
  have hslice_bound : ∀ x' : Pos,
      (∫ v' : Pos, F (x', v') ∂volume) ≤
        (Cψ' * Mρ + 2 * Cψ * Md) * |V (xi - x')| := by
    intro x'
    have h1int : Integrable (fun v : Pos => |f s (x', v)|) volume := by
      have h := hC2.classical.spatialDensity_integrable s hs x'
      have heq : (fun v : Pos => |f s (x', v)|) = fun v : Pos => f s (x', v) := by
        funext v
        exact abs_of_pos (hC2.positive s hs (x', v))
      rw [heq]
      exact h
    have h2int : Integrable (fun v : Pos => ‖fderiv ℝ (f s) (x', v)‖) volume :=
      integrable_vel_norm_fderiv_slice hf hs x'
    have hGslice_eq : (∫ v : Pos, G (x', v) ∂volume) =
        Cψ' * (∫ v : Pos, |f s (x', v)| ∂volume) +
          2 * Cψ * (∫ v : Pos, ‖fderiv ℝ (f s) (x', v)‖ ∂volume) := by
      simp only [G]
      rw [integral_add (h1int.const_mul Cψ') (h2int.const_mul (2 * Cψ)),
        integral_const_mul, integral_const_mul]
    have hGslice_le : (∫ v : Pos, G (x', v) ∂volume) ≤
        Cψ' * Mρ + 2 * Cψ * Md := by
      rw [hGslice_eq]
      have h1 := mul_le_mul_of_nonneg_left (hMρ x') hCψ'0
      have h2 := mul_le_mul_of_nonneg_left (hMd x') (by positivity : 0 ≤ 2 * Cψ)
      linarith
    have hfun : (fun v' : Pos => F (x', v')) =
        fun v' : Pos => G (x', v') * |V (xi - x')| := by
      funext v'
      simp [F, position]
    calc (∫ v' : Pos, F (x', v') ∂volume)
        = ∫ v' : Pos, G (x', v') * |V (xi - x')| ∂volume := by rw [hfun]
      _ = (∫ v' : Pos, G (x', v') ∂volume) * |V (xi - x')| := by
          rw [integral_mul_const]
      _ ≤ (Cψ' * Mρ + 2 * Cψ * Md) * |V (xi - x')| :=
          mul_le_mul_of_nonneg_right hGslice_le (abs_nonneg _)
  have hinner_int : Integrable (fun x' : Pos =>
      ∫ v' : Pos, F (x', v') ∂volume) volume :=
    hFint_prod.integral_prod_left
  have hVint : Integrable (fun y : Pos => |V y|) volume :=
    integrable_abs_predictionPotential (α := α) hα hχ hrow hN
  have hVshift_int : Integrable (fun x' : Pos => |V (xi - x')|) volume := by
    have hmp : MeasurePreserving (fun y : Pos => xi - y) volume volume :=
      Measure.measurePreserving_sub_left volume xi
    have hemb : MeasurableEmbedding (fun y : Pos => xi - y) :=
      Homeomorph.measurableEmbedding (Homeomorph.subLeft xi)
    exact (hmp.integrable_comp_emb hemb).mpr hVint
  have hVshift_eq : (∫ x' : Pos, |V (xi - x')| ∂volume) =
      ∫ y : Pos, |V y| ∂volume := by
    have hmp : MeasurePreserving (fun y : Pos => xi - y) volume volume :=
      Measure.measurePreserving_sub_left volume xi
    have hemb : MeasurableEmbedding (fun y : Pos => xi - y) :=
      Homeomorph.measurableEmbedding (Homeomorph.subLeft xi)
    simpa [Function.comp_def] using hmp.integral_comp hemb (fun y : Pos => |V y|)
  have hmono_int : (∫ x' : Pos, ∫ v' : Pos, F (x', v') ∂volume ∂volume) ≤
      ∫ x' : Pos, (Cψ' * Mρ + 2 * Cψ * Md) * |V (xi - x')| ∂volume :=
    integral_mono hinner_int (hVshift_int.const_mul _) hslice_bound
  calc (∫ z' : Phase, F z')
      = ∫ x' : Pos, ∫ v' : Pos, F (x', v') ∂volume ∂volume := hFub
    _ ≤ ∫ x' : Pos, (Cψ' * Mρ + 2 * Cψ * Md) * |V (xi - x')| ∂volume := hmono_int
    _ = (Cψ' * Mρ + 2 * Cψ * Md) * (∫ x' : Pos, |V (xi - x')| ∂volume) := by
        rw [integral_const_mul]
    _ = (Cψ' * Mρ + 2 * Cψ * Md) * (∫ y : Pos, |V y| ∂volume) := by rw [hVshift_eq]


lemma continuous_uncurry_initialScalarField {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (k : Fin 3) :
    Continuous (Function.uncurry (fun zi z' : Phase =>
      initialScalarField α χ row N f s zi k z')) := by
  let hC2 := hf.toBaseProfile.toC2
  have hfc : Continuous (fun z : Phase => f s z) := (hC2.contDiff_two s hs).continuous
  have hψc : Continuous (fun z : Phase => velocityScore f s z) :=
    continuous_velocityScore_of_strongProfile hf hs
  have hψk : Continuous (fun z : Phase =>
      (velocityScore f s z : Fin 3 → ℝ) k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hψc
  have hvel : Continuous (fun p : Phase × Phase => velocity p.1 - velocity p.2) :=
    ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd))
  have hcut : Continuous (fun p : Phase × Phase =>
      1 - smoothExtend χ (‖velocity p.1 - velocity p.2‖ / signW row N)) :=
    continuous_const.sub ((contDiff_smoothExtend hχ).continuous.comp
      (hvel.norm.div_const (signW row N)))
  have heq : Function.uncurry (fun zi z' : Phase =>
      initialScalarField α χ row N f s zi k z') =
      fun p : Phase × Phase => (f s p.1) * (f s p.2) *
        (1 - smoothExtend χ (‖velocity p.1 - velocity p.2‖ / signW row N)) *
        ((velocityScore f s p.1 : Fin 3 → ℝ) k -
          (velocityScore f s p.2 : Fin 3 → ℝ) k) := by
    funext p
    unfold Function.uncurry initialScalarField
    have hw : 0 < signW row N := signW_pos row hN
    rw [smoothExtend_eq_chi_of_nonneg hχ
      (div_nonneg (norm_nonneg (velocity p.1 - velocity p.2)) hw.le)]
  rw [heq]
  exact ((hfc.comp continuous_fst).mul (hfc.comp continuous_snd) |>.mul hcut).mul
    ((hψk.comp continuous_fst).sub (hψk.comp continuous_snd))

lemma measurable_initial_fderiv_phaseDirection {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (k : Fin 3) :
    Measurable (fun p : Phase × Phase =>
      fderiv ℝ (fun z : Phase => initialScalarField α χ row N f s p.1 k z)
        p.2 (phaseDirection k)) := by
  have hcont := continuous_uncurry_initialScalarField hf hs hχ row hN k
  exact measurable_fderiv_apply_const_with_param ℝ (f := fun zi z' : Phase =>
    initialScalarField α χ row N f s zi k z') hcont (phaseDirection k)

end RieszChaos
