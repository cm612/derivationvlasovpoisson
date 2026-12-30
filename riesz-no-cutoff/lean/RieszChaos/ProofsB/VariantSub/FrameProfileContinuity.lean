module

public import RieszChaos.ProofsB.VariantSub.CommonFrame
public import RieszChaos.ProofsB.VariantSub.ChartStability
public import RieszChaos.ProofsB.VariantSub.RelativeLogBounds

/-! # Joint density continuity in the smooth profile and the phase point -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter CoulombCutoff
open scoped Topology ContDiff NNReal

set_option maxHeartbeats 900000 in
theorem variant_frame_profile_continuity {A K : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (F : VariantCommonFrame A K χ) (hStab : VariantChartStabilityBudget K)
    {a r : ℝ} (ha : 1<a) (ha₂ : a≤2) (hr : 0≤r) (t : ℝ) :
    Continuous (fun p : profileOA (A+1)×Phase=>(F.chart ha ha₂ hr p.1).density t p.2) := by
  obtain ⟨C,hC,HC⟩ := variant_weighted_field_stability
  let W := (21:ℝ)^10
  let B := F.B
  let M := Real.exp (max 1 F.R*F.T)*F.T
  have hW : 0≤W := by dsimp [W]; positivity
  have hB := F.B_nonneg
  have hM : 0≤M := by dsimp [M]; positivity [F.T_pos.le]
  let Δ (d : ℝ) := C*(B*W)*(Real.exp (2*d)-1)
  have hΔ (d : ℝ) (hd : 0≤d) : 0≤Δ d := by
    unfold Δ
    exact mul_nonneg (mul_nonneg hC (mul_nonneg hB hW))
      (sub_nonneg.mpr (by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)))
  let L (p : profileOA (A+1)×Phase) := Real.log ((F.chart ha ha₂ hr p.1).density t p.2)
  have hL : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro p
    let g := normalizedExpDensity p.1
    let Q := F.chart ha ha₂ hr p.1
    let l (z : Phase) := Real.log (Q.density t z)
    obtain ⟨hg,hgpos,hgb⟩ := F.initial p.1
    have hcQ (s : ℝ) : Continuous (Q.picard.inverse 0 s) := by
      rw [show Q.picard.inverse 0 s = Q.characteristic 0 (clampLE F.T s) from funext (Q.inverse_eq s)]
      exact (Q.flow.continuous_joint (lipschitzWith_vlasovField Q.force_lip)).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hl : Continuous l := (hg.continuous.comp (hcQ t)).log (fun z=>(hgpos _).ne')
    have hφ (v : profileOA (A+1)) (x y : Phase) :
        |Real.log (normalizedExpDensity v x)-Real.log (normalizedExpDensity v y)| ≤ B*‖x-y‖ := by
      obtain ⟨hv,hvp,hvb⟩ := F.initial v
      have H := lipschitzWith_of_nnNorm_fderiv_le
        (f:=fun z=>Real.log (normalizedExpDensity v z)) (C:=⟨B,hB⟩)
        ((hv.differentiable (by simp)).log (fun z=>(hvp z).ne'))
        (by intro z; change ((‖fderiv ℝ (fun z=>Real.log (normalizedExpDensity v z)) z‖₊ : NNReal):ℝ) ≤ B
            rw [coe_nnNorm]; exact (hvb z).2.2)
      have hdist := H.dist_le_mul x y
      rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs] at hdist
      exact hdist
    let d (q : profileOA (A+1)×Phase) := cbSmoothSeminorm 0 ((q.1:CbSmoothProfile)-p.1)
    let e (q : profileOA (A+1)×Phase) := B*(2*M*Δ (d q))+2*d q+|l q.2-l p.2|
    have he : Continuous e := by
      have hd : Continuous d := (cbSmoothSeminorm_continuous 0).comp
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const)
      have hΔc : Continuous Δ := continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const)
      exact ((continuous_const.mul ((hΔc.comp hd).const_mul _)).add (hd.const_mul _)).add
        (((hl.comp continuous_snd).sub continuous_const).abs)
    have he₀ : e p=0 := by simp [e,d,Δ,cbSmoothSeminorm_zero]
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun q=>abs_nonneg _)
      (Eventually.of_forall fun q=>?_) (by simpa only [he₀] using (he.continuousAt (x:=p)).tendsto)
    let f := normalizedExpDensity q.1
    let P := F.chart ha ha₂ hr q.1
    obtain ⟨hf,hfpos,hfb⟩ := F.initial q.1
    have hd : 0≤d q := cbSmoothSeminorm_nonneg _ _
    have hDiff (z : Phase) : ‖f z-g z‖ ≤ (Real.exp (2*d q)-1)*g z :=
      variant_log_to_relative (hfpos z) (hgpos z) (by positivity) (dense_initial_log_modulus q.1 p.1 z)
    have hErr (s : ℝ) (x : Pos) : ‖variantRieszField a r χ
        (fun t z=>f (Q.picard.inverse 0 t z)) s x-variantRieszField a r χ Q.density s x‖ ≤ Δ (d q) := by
      have h₁ z : ‖f (Q.picard.inverse 0 s z)‖ ≤ (B*W)*(japaneseBracket z^10)⁻¹ := ((hfb (Q.picard.inverse 0 s z)).1.trans
        (mul_le_mul_of_nonneg_left (Q.weight_bound s z) hB)).trans_eq (by unfold w1PhaseWeight; ring)
      have h₂ z : ‖g (Q.picard.inverse 0 s z)‖ ≤ (B*W)*(japaneseBracket z^10)⁻¹ := ((hgb (Q.picard.inverse 0 s z)).1.trans
        (mul_le_mul_of_nonneg_left (Q.weight_bound s z) hB)).trans_eq (by unfold w1PhaseWeight; ring)
      have h₃ z : ‖f (Q.picard.inverse 0 s z)-g (Q.picard.inverse 0 s z)‖ ≤ (Real.exp (2*d q)-1)*(B*W)*(japaneseBracket z^10)⁻¹ := (hDiff (Q.picard.inverse 0 s z)).trans
        ((mul_le_mul_of_nonneg_left ((by have hpos : 0≤g (Q.picard.inverse 0 s z) := (hgpos _).le; rw [←Real.norm_of_nonneg hpos]; exact h₂ z) : g (Q.picard.inverse 0 s z) ≤ (B*W)*(japaneseBracket z^10)⁻¹)
          (sub_nonneg.mpr (by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)))).trans_eq (by ring))
      have h := HC hχ ha ha₂ hr _ _ (hf.continuous.comp (hcQ s)) (hg.continuous.comp (hcQ s))
        (mul_nonneg hB hW) (mul_nonneg hB hW)
        (show 0≤ (Real.exp (2*d q)-1)*(B*W) by
          apply mul_nonneg _ (mul_nonneg hB hW)
          rw [sub_nonneg,←Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith))
        h₁ h₂ h₃ x
      exact h.trans_eq (by unfold Δ; ring)
    have hD := hStab F.T_pos.le F.R_nonneg hB (hΔ _ hd) hχ ha ha₂ hr
      (hf.differentiable (by simp)) (fun z=>(hfb z).1) (fun z=>(hfb z).2.1)
      P Q F.stability_budget hErr t q.2
    refine (abs_sub_le (L q) (l q.2) (L p)).trans (add_le_add ?_ le_rfl)
    let x := P.picard.inverse 0 t q.2
    let y := Q.picard.inverse 0 t q.2
    exact (abs_sub_le (Real.log (f x)) (Real.log (f y)) (Real.log (g y))).trans
      (add_le_add ((hφ q.1 x y).trans (mul_le_mul_of_nonneg_left hD hB)) (dense_initial_log_modulus q.1 p.1 y))
  exact (Real.continuous_exp.comp hL).congr (fun p=>Real.exp_log ((F.initial p.1).2.1 _))

end RieszChaos.ProofsB
