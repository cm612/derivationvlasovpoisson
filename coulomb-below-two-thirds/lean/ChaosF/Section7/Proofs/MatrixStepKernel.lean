module
public import ChaosF.Section7.Proofs.MatrixReferenceMeans

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Step matrix with its true time average. Joint measurability,
symmetry, the physical cap, and its conditional mean. -/
theorem matrix_step_kernel_facts {F : Pred} {N : ℕ} (L : Restart N) (back : Bool)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hpad : scTau N≤pad/2) {μ : Measure Phase} [IsProbabilityMeasure μ]
    (hμ : μ=RepulsiveChaos.markLaw F.E.f (L.I.from' back)) :
    let B := L.I.Bker F.E back L.I.d
    Measurable (Function.uncurry B) ∧ (∀ z w,0≤B z w ∧ B z w≤charge N/L.I.d^3) ∧
    (∀ z w,B z w=B w z) ∧
    ∀ z,∫⁻ w,ENNReal.ofReal (B z w) ∂μ≤ENNReal.ofReal ((256*coarseMassK Cf cf+8)*logScale N*charge N) := by
  let I := L.I
  let E := F.E
  let s := L.I.from' back
  have ht : I.InTime E.T := ⟨hF.ok.start.trans hL.start,hL.order,hL.suffix.trans (hL.stop.trans hF.ok.stop),hL.len⟩
  have hI : I.Scales := by
    rcases hL.level with h|h
    · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
    · exact Or.inl ⟨h.1,h.2.1⟩
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  obtain ⟨hh,hh1,hd,hdh,_⟩ := miss_step_scales I hF.two hI
  obtain ⟨k,hkc,hki,hke,hc⟩ := coarse_kernel_path_meas s P Bs T pad Cf cf hF hpad
  have hhor (t : ℝ) (ht : t∈Icc I.a I.b) : t∈F.hor N :=
    ⟨hL.start.trans ht.1,by linarith [ht.2,hL.suffix,hL.stop,hF.ok.length]⟩
  let g := fun p : (Phase×Phase)×ℝ=>((max I.d ‖(F.E.φ (k p.2) s p.1.1).1-(F.E.φ (k p.2) s p.1.2).1‖)^3)⁻¹
  have hgC : Continuous g := by
    unfold g
    have h1 := hc.comp (show Continuous (fun p : (Phase×Phase)×ℝ=>(p.1.1,p.2)) from continuous_fst.fst.prodMk continuous_snd)
    have h2 := hc.comp (show Continuous (fun p : (Phase×Phase)×ℝ=>(p.1.2,p.2)) from continuous_fst.snd.prodMk continuous_snd)
    exact ((continuous_const.max (h1.fst.sub h2.fst).norm).pow 3).inv₀
      (fun p=>pow_ne_zero _ (hd.trans_le (le_max_left _ _)).ne')
  have he (z w : Phase) : I.Bker E back I.d z w=charge N/I.h*∫ t in Icc I.a I.b,g ((z,w),t) := by
    unfold Step.Bker
    rw [intervalIntegral.integral_of_le ht.order,←integral_Icc_eq_integral_Ioc]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht'
    dsimp [g,Step.path,E,s]
    rw [hke t (hhor t ht')]
  have hg0 (p : (Phase×Phase)×ℝ) : 0≤g p := by unfold g; positivity
  have hgB (p : (Phase×Phase)×ℝ) : g p≤(I.d^3)⁻¹ := by
    unfold g
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ hd.le (le_max_left _ _) _
  change Measurable (Function.uncurry (L.I.Bker F.E back L.I.d)) ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · have hEq : Function.uncurry (I.Bker E back I.d)=fun p=>charge N/I.h*∫ t in Icc I.a I.b,g (p,t) := funext fun p=>he p.1 p.2
    change Measurable (Function.uncurry (I.Bker E back I.d))
    rw [hEq]
    exact measurable_const.mul ((hgC.measurable.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Icc I.a I.b))).measurable)
  · intro z w
    rw [he]
    have hnon : 0≤charge N/I.h := div_nonneg (by unfold charge; positivity) hh.le
    refine ⟨mul_nonneg hnon (integral_nonneg fun t=>hg0 ((z,w),t)),?_⟩
    have hi : IntegrableOn (fun t=>g ((z,w),t)) (Icc I.a I.b) :=
      (hgC.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
    have hcap : (∫ t in Icc I.a I.b,g ((z,w),t))≤(I.b-I.a)*(I.d^3)⁻¹ := by
      have hc' : IntegrableOn (fun _ : ℝ=>(I.d^3)⁻¹) (Icc I.a I.b) :=
        continuous_const.continuousOn.integrableOn_compact isCompact_Icc
      refine (setIntegral_mono_on hi hc' measurableSet_Icc (fun t _=>hgB ((z,w),t))).trans_eq ?_
      rw [setIntegral_const,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr ht.order),smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left hcap hnon).trans ?_
    calc
      _ ≤ (charge N/I.h)*(I.h*(I.d^3)⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.length (by positivity : 0≤(I.d^3)⁻¹)) hnon
      _ = _ := by change (charge N/I.h)*(I.h*(I.d^3)⁻¹)=charge N/I.d^3; field_simp
  · intro z w
    unfold Step.Bker
    simp only [norm_sub_rev]
  · intro z
    rw [hμ]
    exact (far_B_mean I E hF.env ht hF.two hI I.d hd (hdh.trans hh1) (capped_d_ge_inv I hF.two hI) back z).2.2

end ChaosF.Proofs
