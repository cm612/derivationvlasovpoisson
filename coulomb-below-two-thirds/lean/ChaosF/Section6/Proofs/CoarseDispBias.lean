module
public import ChaosF.Section6.Proofs.CoarseDispBiasPoint
public import ChaosF.Section6.Proofs.CoarseDispField

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

private theorem coarse_integrated_bias {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : α × β → Pos) (E : β → Pos) (hH : Integrable H (μ.prod ν)) (hE : Integrable E ν)
    (b : ℝ) (hb : ∀ᵐ u ∂ν, ‖(∫ y,H (y,u) ∂μ)-E u‖ ≤ b) :
    ‖(∫ y, ∫ u,H (y,u) ∂ν ∂μ) - ∫ u,E u ∂ν‖ ≤ b*ν.real univ := by
  rw [integral_integral_swap (f:=fun y u => H (y,u)) hH,←integral_sub hH.integral_prod_right hE]
  exact norm_integral_le_of_norm_le_const hb

set_option maxHeartbeats 750000 in
theorem coarseDisp_bias {F : Pred} {N : ℕ} (s t : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok)
    (hpad : scTau N ≤ pad/2) (hsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4) (ht : t ∈ F.hor N)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (D : ℝ) (hD : 0 ≤ D) (hDsmall : D*scRf N ≤ 1)
    (hlo : ENNReal.ofReal (1-D*scRf N) • RepulsiveChaos.markLaw F.E.f s ≤ μ)
    (hhi : μ ≤ ENNReal.ofReal (1+D*scRf N) • RepulsiveChaos.markLaw F.E.f s) (z : Phase) :
    ‖(∫ z', coarseDispPrimitive F N s t z z' ∂μ) - charge N • coarseFieldPrimitive F N s t z‖ ≤
      charge N*scTau N^2*coarseBiasSize N Bs D Cf cf := by
  let I := Icc F.α t
  let m : Measure ℝ := volume.restrict I
  haveI : IsFiniteMeasure m := ⟨by unfold m I; rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let q := charge N
  let τ := scTau N
  let R := scRf N
  let b := coarseBiasSize N Bs D Cf cf
  have hsub : I ⊆ F.hor N := fun u hu => ⟨hu.1,hu.2.trans ht.2⟩
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn0 _
  have hR : 0 < R := Real.rpow_pos_of_pos hn0 _
  have hCf := h.env.data.C_pos.le
  have hmass := coarseMassK_nonneg Cf cf hCf
  have hb : 0 ≤ b := by unfold b coarseBiasSize scRf scYf scYv scUv powScale; have hm : 0 ≤ ∫ v : Pos, Real.exp (-(cf*‖v‖)) := integral_nonneg (fun v => (Real.exp_pos (-(cf*‖v‖))).le); positivity
  obtain ⟨k,hke,hc⟩ := coarseDispForce_clamp s P Bs T pad Cf cf h hP hpad
  let H := fun p : Phase × ℝ => coarseDispForce F N s z p.1 (k p.2)
  have hmap : Continuous (fun p : Phase × ℝ => ((z,p.1),p.2)) := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hH := hc.comp hmap
  change Continuous H at hH
  have hHint : Integrable H (μ.prod m) := Integrable.of_bound hH.measurable.aestronglyMeasurable (max 0 (Bs 0)/R^2)
    (ae_of_all _ fun p => (coarseDispForce_bound s P Bs T pad Cf cf h hP z p.1 (k p.2)).trans
      (div_le_div_of_nonneg_left (le_max_left _ _) (by positivity) (pow_le_pow_left₀ hR.le (by linarith [norm_nonneg ((F.E.φ (k p.2) s z).1-(F.E.φ (k p.2) s p.1).1)]) _)))
  have he (y : Phase) : coarseDispPrimitive F N s t z y = (q*τ) • ∫ u, H (y,u) ∂m := by
    unfold coarseDispPrimitive q τ m
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun u hu => by unfold H; rw [hke u (hsub hu)]
  have hE : (∫ y, coarseDispPrimitive F N s t z y ∂μ) =
      (q*τ) • ∫ y, ∫ u, H (y,u) ∂m ∂μ := by
    simp_rw [he]
    rw [integral_smul]
  have hfield := coarseField_continuousOn s P Bs T pad Cf cf h hpad z
  have hFi : Integrable (fun u => ChaosF.E F.E.f u (F.E.φ u s z).1) m := (hfield.mono hsub).integrableOn_Icc
  have htime : m.real univ ≤ τ := by
    unfold m Measure.real
    rw [Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have hpoint : ∀ᵐ u ∂m, ‖(∫ y, H (y,u) ∂μ)-ChaosF.E F.E.f u (F.E.φ u s z).1‖ ≤ b := by
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro u hu
    have he' (y : Phase) : H (y,u)=coarseDispForce F N s z y u := by unfold H; rw [hke u (hsub hu)]
    simp_rw [he']
    exact coarseDisp_bias_point s u P Bs T pad Cf cf h hP hpad hsmall hscale (hsub hu) μ D hD hDsmall hlo hhi z
  have hbound := (coarse_integrated_bias μ m H (fun u => ChaosF.E F.E.f u (F.E.φ u s z).1) hHint hFi b hpoint).trans (mul_le_mul_of_nonneg_left htime hb)
  rw [hE]
  unfold coarseFieldPrimitive
  change ‖(q*τ) • (∫ y, ∫ u, H (y,u) ∂m ∂μ)-q • τ • (∫ u, ChaosF.E F.E.f u (F.E.φ u s z).1 ∂m)‖ ≤ _
  rw [←mul_smul,←smul_sub,norm_smul,Real.norm_of_nonneg (mul_nonneg hq hτ.le)]
  exact (mul_le_mul_of_nonneg_left hbound (mul_nonneg hq hτ.le)).trans_eq (by unfold q τ b; ring)
end ChaosF.Proofs
