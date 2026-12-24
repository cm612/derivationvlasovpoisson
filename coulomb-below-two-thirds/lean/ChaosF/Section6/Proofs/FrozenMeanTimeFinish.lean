module
public import ChaosF.Section6.Proofs.FrozenWork
public import ChaosF.Section6.Proofs.FrozenMeanIntegrand
public import ChaosF.Section6.Proofs.FrozenWeight

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped RealInnerProductSpace

/-- Integrate the signed conditional estimate on the stopped interval
and enlarge the nonnegative coarse weight to its full horizon. -/
theorem frozen_mean_time_finish {F : Pred} {N n : ℕ} {Bs : ℕ → ℝ}
    (s t₁ t₂ : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos)
    (Q : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n)
    (P : Prof) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (h₁ : s ≤ t₁) (h₂ : t₁ ≤ t₂) (h₃ : t₂ ≤ F.θ)
    (hτpad : scTau N ≤ pad/2) (he : 0<F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hr : 0<scRf N)
    [IsProbabilityMeasure (F.offLaw N s (Zh (M e).1))]
    [IsProbabilityMeasure (F.offLaw N s (Zh (M e).2))]
    (hguard : ∀ x, F.mult s (frozenArray Zh M ξ Q ω e x) (M e).1 (M e).2=1)
    (A B : ℝ) (hB : 0 ≤ B)
    (hcond : ∀ t∈Icc t₁ t₂, ∀ y,
      |∫ x, frozenMeanIntegrand (F:=F) s Zh M ξ Q ω e ((x,y),t)
        ∂(F.offLaw N s (Zh (M e).1))|  ≤ 
      B*(if ‖(F.rel s Zh (M e).1 (M e).2 t).1‖ ≤ A*scRf N
        then min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ else 0)) :
    |∫ x, F.Xval s Zh (Icc t₁ t₂) M ξ Q (Function.update ω e x) e ∂(F.pairLaw s Zh M e)|  ≤ 
      (B*scRf N^3/scRho N)*F.Jw s Zh A (F.hor N) (M e).1 (M e).2 := by
  classical
  let i := (M e).1
  let j := (M e).2
  let μ := F.offLaw N s (Zh i)
  let ν := F.offLaw N s (Zh j)
  let τ := volume.restrict (Icc t₁ t₂)
  letI : IsFiniteMeasure τ := ⟨by simp [τ,measure_Icc_lt_top]⟩
  let G := frozenMeanIntegrand (F:=F) s Zh M ξ Q ω e
  let W (t : ℝ) := if ‖(F.rel s Zh i j t).1‖ ≤ A*scRf N then min 1 ‖(F.rel s Zh i j F.α).2‖ else 0
  let W₀ (t : ℝ) := if ‖(xvRel (F:=F) s i j (Zh,t)).1‖ ≤ A*scRf N then min 1 ‖(F.rel s Zh i j F.α).2‖ else 0
  have hτ (t : ℝ) (ht : t∈Icc t₁ t₂) : t∈Icc s F.θ := ⟨h₁.trans ht.1,ht.2.trans h₃⟩
  have hhor : Icc t₁ t₂⊆F.hor N := fun t ht =>
    ⟨h.mem.1.trans (hτ t ht).1,by linarith [h.ok.length,(hτ t ht).2]⟩
  have hW₀ : Measurable W₀ := by
    have hh := ((xv_rel_meas s i j P Bs T pad Cf cf h).comp ((measurable_const (a:=Zh)).prodMk measurable_id)).fst.norm
    exact Measurable.ite (measurableSet_le hh measurable_const) measurable_const measurable_const
  have hW₀b (t : ℝ) : 0 ≤ W₀ t ∧ W₀ t ≤ 1 := by
    unfold W₀
    split_ifs
    · exact ⟨by positivity,min_le_left _ _⟩
    · norm_num
  have hW₀eq (t : ℝ) (ht : t∈Icc t₁ t₂) : W₀ t=W t := by
    unfold W₀ W
    rw [xv_rel_eq s i j (Zh,t) ⟨h.ok.start.trans (h.mem.1.trans (hτ t ht).1),(hτ t ht).2.trans h.ok.stop⟩]
  have hW : Integrable W τ := by
    apply ((integrable_const (1:ℝ)).mono' hW₀.aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (hW₀b t).1]; exact (hW₀b t).2)).congr
    exact (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hW₀eq)
  have hWn (u : ℝ) : 0 ≤ W u := by unfold W; split_ifs <;> positivity
  have hGH : ∀ᵐ t ∂τ, t∈Icc t₁ t₂ := ae_restrict_mem measurableSet_Icc
  have hGm : Measurable G := frozen_mean_integrand_meas s Zh M ξ Q ω e P Bs T pad Cf cf h hP he
  let D := (2+max 0 (Bs 0))*(F.E.ε N^2)⁻¹*(2*Cf)
  have hGi : Integrable G ((μ.prod ν).prod τ) := by
    apply (integrable_const D).mono' hGm.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hGm.norm measurable_const)).mpr
    refine ae_of_all _ fun xy => ?_
    filter_upwards [hGH] with t ht
    change ‖frozenMeanIntegrand (F:=F) s Zh M ξ Q ω e (xy,t)‖ ≤ D
    rw [frozen_mean_integrand_eq s Zh M ξ Q ω e xy t P Bs T pad Cf cf h (hτ t ht)]
    change ‖inner ℝ (fineK F.E F.Kt N _) (F.coef s (frozenArray Zh M ξ Q ω e xy) i j t)‖ ≤ D
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · have hh := frozen_fine_norm F Bs h.env.cut h.ok.smoothed he heρ
        (F.dz s (frozenArray Zh M ξ Q ω e xy) i j t).1
      apply hh.trans
      split_ifs
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_left₀ he.le (le_max_left _ _) _
      · rw [mul_zero]; positivity
    · exact frozen_coef_uniform s (frozenArray Zh M ξ Q ω e xy) P Bs T pad Cf cf h hP i j t (hτ t ht)
  have hGint : |∫ xy, (∫ t, G (xy,t) ∂τ) ∂(μ.prod ν)| ≤ B*∫ t, W t ∂τ := by
    rw [←integral_const_mul]
    apply frozen_signed_time_assembly μ ν τ G hGi (fun t => B*W t) (hW.const_mul B)
    filter_upwards [hGH] with t ht
    exact ae_of_all _ (hcond t ht)
  have hXeq : (fun x => F.Xval s Zh (Icc t₁ t₂) M ξ Q (Function.update ω e x) e) =
      (fun x => charge N*∫ t, G (x,t) ∂τ) := by
    funext x
    change F.mult s (frozenArray Zh M ξ Q ω e x) i j *
      F.work s (frozenArray Zh M ξ Q ω e x) (Icc t₁ t₂) i j = _
    rw [hguard x,one_mul]
    unfold Pred.work Pred.workAt
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact (frozen_mean_integrand_eq s Zh M ξ Q ω e x t P Bs T pad Cf cf h (hτ t ht)).symm
  rw [hXeq,integral_const_mul,abs_mul,abs_of_nonneg (show 0 ≤ charge N by unfold charge; positivity)]
  change charge N*|∫ xy, (∫ t, G (xy,t) ∂τ) ∂(μ.prod ν)| ≤ _
  have hW' : IntegrableOn W (F.hor N) := by
    let σ := xvT F.α (F.α+scTau N)
    have hσ : Continuous σ := by unfold σ xvT; fun_prop
    have hστ : F.α ≤ F.α+scTau N := by linarith [h.ok.length,h.ok.order]
    have hsw : s∈paddedWindow F.E.T pad :=
      ⟨by linarith [h.ok.start,h.mem.1,h.env.data.pad_pos],
        by linarith [h.ok.stop,h.mem.2,h.env.data.pad_pos]⟩
    have hσw (u : ℝ) : σ u∈paddedWindow F.E.T pad := by
      have hh := xvT_mem hστ u
      exact ⟨by linarith [hh.1,h.ok.start,h.env.data.pad_pos],
        by linarith [hh.2,h.ok.order,h.ok.stop,h.env.data.pad_pos]⟩
    have hc (k : Fin N) : Continuous (fun u => (F.path s Zh k (σ u)).1) :=
      (h.env.flow.joint_continuous.comp_continuous
        (hσ.prodMk (continuous_const.prodMk continuous_const))
        (fun u => ⟨hσw u,hsw,mem_univ _⟩)).fst
    let B₀ := fun u => if ‖(F.rel s Zh i j (σ u)).1‖≤A*scRf N
      then min 1 ‖(F.rel s Zh i j F.α).2‖ else 0
    have hm : Measurable B₀ := by
      unfold B₀
      exact Measurable.ite (measurableSet_le (((hc i).sub (hc j)).norm.measurable) measurable_const)
        measurable_const measurable_const
    have hB₀ : IntegrableOn B₀ (F.hor N) :=
      ((integrableOn_const (C:=1) (measure_Icc_lt_top.ne))).mono' hm.aestronglyMeasurable
        (ae_of_all _ fun u => by
          unfold B₀
          split_ifs
          · exact (Real.norm_of_nonneg (by positivity)).le.trans (min_le_left _ _)
          · norm_num)
    exact hB₀.congr ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun u hu => by
      unfold B₀ W
      rw [show σ u=u from xvT_eq hu]))
  have hI := setIntegral_mono_set hW' (ae_of_all _ hWn) (ae_of_all _ fun _ ht => hhor ht)
  refine (mul_le_mul_of_nonneg_left hGint (by unfold charge; positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI hB) (by unfold charge; positivity)).trans_eq ?_
  have hρ := he.trans_le heρ
  change charge N*(B*∫ u in F.hor N, W u) =
    (B*scRf N^3/scRho N)*(charge N*scRho N/scRf N^3 * ∫ u in F.hor N, W u)
  field_simp

end ChaosF.S6
