module
public import ChaosF.Section6.Proofs.CoarseShellBounds
public import ChaosF.Section6.Proofs.CoarseKernelBounds

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarse_row_tonelli {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (ν : Measure ℝ) [IsFiniteMeasure ν] (g : Ω × ℝ → ℝ) (hg : Measurable g)
    (g0 : ∀ p, 0 ≤ g p) (G : ℝ) (hG : ∀ p, g p ≤ G)
    (B : ℝ≥0∞) (hB : ∀ᵐ t ∂ν, ∫⁻ z, ENNReal.ofReal (g (z,t)) ∂μ ≤ B) :
    ∫⁻ z, ENNReal.ofReal (∫ t, g (z,t) ∂ν) ∂μ ≤ B * ν univ := by
  have hInt (z : Ω) : Integrable (fun t => g (z,t)) ν :=
    Integrable.of_bound (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable G
      (Filter.Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (g0 (z,t))]; exact hG (z,t))
  have hmeas : Measurable (fun p : Ω × ℝ => ENNReal.ofReal (g p)) := ENNReal.measurable_ofReal.comp hg
  calc
    _ = ∫⁻ z, ∫⁻ t, ENNReal.ofReal (g (z,t)) ∂ν ∂μ :=
      lintegral_congr fun z => ofReal_integral_eq_lintegral_ofReal (hInt z) (Filter.Eventually.of_forall fun t => g0 (z,t))
    _ = ∫⁻ p, ENNReal.ofReal (g p) ∂(μ.prod ν) := (lintegral_prod _ hmeas.aemeasurable).symm
    _ = ∫⁻ t, ∫⁻ z, ENNReal.ofReal (g (z,t)) ∂μ ∂ν := lintegral_prod_symm' _ hmeas
    _ ≤ ∫⁻ _t, B ∂ν := lintegral_mono_ae hB
    _ = _ := lintegral_const _

theorem coarse_static_cube {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Ω → ℝ) (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x)
    (R M : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (hM : 0 ≤ M)
    (hball : ∀ r, R ≤ r → r ≤ 1 → μ {x | d x ≤ r} ≤ ENNReal.ofReal (M*r^3)) :
    ∫⁻ x, ENNReal.ofReal (((R+d x)^3)⁻¹) ∂μ ≤
      ENNReal.ofReal (8*M*(Real.logb 2 (1/R)+2)+1) := by
  let S := {x : Ω | d x ≤ 1}
  let g := fun x => ENNReal.ofReal (((R+d x)^3)⁻¹)
  have hS : MeasurableSet S := measurableSet_le hd measurable_const
  have hg : Measurable g := ENNReal.measurable_ofReal.comp ((measurable_const.add hd).pow_const _).inv
  have he : g = fun x => S.indicator g x + Sᶜ.indicator g x := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  have hnear := coarse_shell_three μ d hd hd0 univ MeasurableSet.univ R 1 M hR hR1 hM
    (fun r hl hu => by rw [univ_inter]; exact hball r hl hu)
  have hfar : ∫⁻ x, Sᶜ.indicator g x ∂μ ≤ 1 := by
    rw [lintegral_indicator hS.compl]
    calc
      _ ≤ ∫⁻ _x in Sᶜ, 1 ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS.compl] with x hx
        have hx' : 1 < d x := lt_of_not_ge hx
        have hh : ((R+d x)^3)⁻¹ ≤ 1 := by
          apply inv_le_one_of_one_le₀
          exact one_le_pow₀ (show 1 ≤ R+d x by linarith)
        rw [←ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hh
      _ ≤ 1 := by rw [lintegral_const,one_mul,Measure.restrict_apply_univ]; exact prob_le_one
  have hlog : 0 ≤ Real.logb 2 (1/R) := by
    apply Real.logb_nonneg (by norm_num)
    exact (le_div_iff₀ hR).mpr (by simpa using hR1)
  calc
    _ = ∫⁻ x, S.indicator g x + Sᶜ.indicator g x ∂μ := congrArg (lintegral μ) he
    _ = (∫⁻ x, S.indicator g x ∂μ) + ∫⁻ x, Sᶜ.indicator g x ∂μ := lintegral_add_left (hg.indicator hS) _
    _ ≤ ENNReal.ofReal (8*M*(Real.logb 2 (1/R)+2)) + 1 := by
      gcongr
      simpa [S,g] using hnear
    _ = _ := by rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add (by positivity) zero_le_one]

theorem coarseB_mean {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) (z : Phase) :
    ∫⁻ z', ENNReal.ofReal (coarseB F N s z z') ∂μ ≤
      ENNReal.ofReal (charge N*scTau N^2*(8*K*coarseMassK Cf cf*(Real.logb 2 (1/scRf N)+2)+1)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hR1 : scRf N ≤ 1 := (od_scRf_bounds (show 1 ≤ N from le_trans (by decide : 1 ≤ 2) h.two)).2
  let R := scRf N
  let M := K*coarseMassK Cf cf
  have hM : 0 ≤ M := mul_nonneg hK (coarseMassK_nonneg Cf cf h.env.data.C_pos.le)
  let I := Icc F.α F.θ
  let ν := (volume : Measure ℝ).restrict I
  haveI : IsFiniteMeasure ν := ⟨by unfold ν I; rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let D := charge N*scTau N
  have hD : 0 ≤ D := by unfold D charge scTau powScale; positivity
  obtain ⟨k,hkc,hki,hke,hc⟩ := coarse_kernel_path_meas s P Bs T pad Cf cf h hpad
  let g := fun p : Phase × ℝ => ((R+‖(F.E.φ (k p.2) s z).1-(F.E.φ (k p.2) s p.1).1‖)^3)⁻¹
  have hg : Measurable g := by
    exact ((measurable_const.add ((hc.measurable.comp (measurable_const.prodMk measurable_snd)).fst.sub hc.measurable.fst).norm).pow_const _).inv
  have hg0 (p : Phase × ℝ) : 0 ≤ g p := by unfold g; positivity
  have hgB (p : Phase × ℝ) : g p ≤ (R^3)⁻¹ := by
    unfold g
    apply inv_anti₀ (by positivity : 0 < R^3)
    gcongr
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hs : s ∈ paddedWindow F.E.T pad := ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.mem.2]⟩
  have hsub : I ⊆ F.hor N := Icc_subset_Icc le_rfl (by linarith [h.ok.length])
  have hB : ∀ᵐ t ∂ν, ∫⁻ z', ENNReal.ofReal (g (z',t)) ∂μ ≤ ENNReal.ofReal (8*M*(Real.logb 2 (1/R)+2)+1) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with t ht
    have ht' : t ∈ paddedWindow F.E.T pad := ⟨by linarith [h.env.data.pad_pos,h.ok.start,ht.1],by linarith [h.env.data.pad_pos,h.ok.stop,ht.2]⟩
    let d := fun z' => ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖
    have hdm : Measurable d := (measurable_const.sub (coarse_reference_transport h.env.data h.env.flow hs ht').1.measurable.fst).norm
    have he : (fun z' => ENNReal.ofReal (g (z',t))) = fun z' => ENNReal.ofReal (((R+d z')^3)⁻¹) := by funext z'; simp only [g,d,hke t (hsub ht)]
    rw [he]
    exact coarse_static_cube μ d hdm (fun _ => norm_nonneg _) R M hR hR1 hM
      (fun r hl hu => coarse_one_mass h.env.data h.env.flow hs ht' μ K hK hμ _ r (hR.trans_le hl))
  have hv := coarse_row_tonelli μ ν g hg hg0 (R^3)⁻¹ hgB _ hB
  have hlog : 0 ≤ Real.logb 2 (1/R) := Real.logb_nonneg (by norm_num) ((le_div_iff₀ hR).mpr (by simpa using hR1))
  have hK' : 0 ≤ 8*M*(Real.logb 2 (1/R)+2)+1 := by positivity
  have he (z' : Phase) : coarseB F N s z z' = D * ∫ t, g (z',t) ∂ν := by
    unfold coarseB D ν
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only [g,R]
    rw [hke t (hsub ht)]
  simp_rw [he,ENNReal.ofReal_mul hD]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (8*M*(Real.logb 2 (1/R)+2)+1)*ν univ) := by gcongr
    _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (8*M*(Real.logb 2 (1/R)+2)+1)*ENNReal.ofReal (scTau N)) := by
      gcongr
      unfold ν I
      rw [Measure.restrict_apply_univ,Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal h.ok.length
    _ = _ := by
      rw [←ENNReal.ofReal_mul hK',←ENNReal.ofReal_mul hD]
      congr 1
      unfold D M R
      ring
end ChaosF.Proofs
