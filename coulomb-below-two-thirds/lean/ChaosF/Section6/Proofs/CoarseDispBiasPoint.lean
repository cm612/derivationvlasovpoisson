module
public import ChaosF.Section6.Proofs.CoarseKRMean
public import ChaosF.Section6.Proofs.CoarseLawContrast
public import ChaosF.Section6.Proofs.CoarsePsiMean
public import ChaosF.Section6.Proofs.CoarseDispKernel

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set CoulombCutoff ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def coarseBiasSize (N : ℕ) (Bs : ℕ → ℝ) (D Cf cf : ℝ) :=
  let B := max 0 (Bs 0)
  let M := |Cf| *(∫ v : Pos, Real.exp (-(cf*‖v‖)))
  let K := 1+D
  (3*D*B*(4*Real.pi*M+1)+(B+1)*M*4*Real.pi)*scRf N+
  B*(64*K*coarseMassK Cf cf*scYf N+64*K*Cf*RepulsiveChaos.spatialBallConstant^2*(8*scUv N)^3*scYv N)

theorem coarseDisp_bias_point {F : Pred} {N : ℕ} (s t : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok)
    (hpad : scTau N ≤ pad/2) (hsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4) (ht : t ∈ F.hor N)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (D : ℝ) (hD : 0 ≤ D) (hDsmall : D*scRf N ≤ 1)
    (hlo : ENNReal.ofReal (1-D*scRf N) • RepulsiveChaos.markLaw F.E.f s ≤ μ)
    (hhi : μ ≤ ENNReal.ofReal (1+D*scRf N) • RepulsiveChaos.markLaw F.E.f s) (z : Phase) :
    ‖(∫ z', coarseDispForce F N s z z' t ∂μ) - ChaosF.E F.E.f t (F.E.φ t s z).1‖ ≤ coarseBiasSize N Bs D Cf cf := by
  let R := scRf N
  let B := max 0 (Bs 0)
  let M := |Cf| *(∫ v : Pos, Real.exp (-(cf*‖v‖)))
  let K := 1+D
  let ν := RepulsiveChaos.markLaw F.E.f s
  let x := (F.E.φ t s z).1
  let G := fun z' : Phase => F.KR (x-(F.E.φ t s z').1)
  let Psi := fun z' : Phase => F.Psi N (x-(F.E.φ t s z').1) ((F.E.φ F.α s z).2-(F.E.φ F.α s z').2)
  let g := fun z' : Phase => Psi z' • G z'
  let L := 64*K*coarseMassK Cf cf*scYf N+64*K*Cf*RepulsiveChaos.spatialBallConstant^2*(8*scUv N)^3*scYv N
  have ⟨hR,hR1,hτ,_,_,_,_,_,_,_,_,_,_⟩ := coarse_scale_bounds N h.two
  have hB : 0 ≤ B := le_max_left _ _
  have hCf := h.env.data.C_pos.le
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hK : 0 ≤ K := by unfold K; positivity
  have hprof : F.P.Ok := h.prof ▸ hP
  have hs : s ∈ paddedWindow F.E.T pad := ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hwin (u : ℝ) (hu : u ∈ F.hor N) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,hu.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.ok.order,hu.2]⟩
  have hα : F.α ∈ F.hor N := ⟨le_rfl,by linarith⟩
  haveI : IsProbabilityMeasure ν := (RepulsiveChaos.markLaw_facts h.env.data.toRepulsive s hs).1
  obtain ⟨hflow,hmap⟩ := coarse_reference_transport h.env.data h.env.flow hs (hwin _ ht)
  have hfα := (coarse_reference_transport h.env.data h.env.flow hs (hwin _ hα)).1
  have hGm : Measurable G := h.ok.trunc.smooth.continuous.measurable.comp (measurable_const.sub hflow.measurable.fst)
  have hGb (z' : Phase) : ‖G z'‖ ≤ B/R^2 := (guard_KR_norm h.ok.trunc hR _).trans
    (div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ hR.le (by linarith [norm_nonneg (x-(F.E.φ t s z').1)]) 2))
  have hGν : Integrable G ν := Integrable.of_bound hGm.aestronglyMeasurable _ (ae_of_all _ hGb)
  have hGμ : Integrable G μ := Integrable.of_bound hGm.aestronglyMeasurable _ (ae_of_all _ hGb)
  have hPm : Measurable Psi := by
    unfold Psi Pred.Psi
    have hx := (show Measurable (fun _ : Phase => x) from measurable_const).sub hflow.measurable.fst
    have hv := (show Measurable (fun _ : Phase => (F.E.φ F.α s z).2) from measurable_const).sub hfα.measurable.snd
    let q := F.P.φ
    have hq : Measurable q := hprof.φ.smooth.continuous.measurable
    exact (hq.comp (hx.norm.div_const _)).add (((measurable_const.sub (hq.comp (hx.norm.div_const _))).mul (hq.comp (hx.norm.div_const _))).mul (hq.comp (hv.norm.div_const _)))
  have hPb (y : Phase) : 0 ≤ Psi y ∧ Psi y ≤ 1 := guard_psi_bounds _ _ hprof _ _
  have hgμ : Integrable g μ := Integrable.of_bound (hPm.smul hGm).aestronglyMeasurable (B/R^2) (ae_of_all _ fun y => by
    unfold g
    rw [norm_smul,Real.norm_of_nonneg (hPb y).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hPb y).2).trans (hGb y))
  have hGme : (∫ y, G y ∂ν) = RepulsiveChaos.forceMean F.KR F.E.f t x := by
    have hm : Measurable (fun z' : Phase => F.KR (x-z'.1)) := h.ok.trunc.smooth.continuous.measurable.comp (measurable_const.sub measurable_fst)
    have hh := integral_map (μ:=ν) hflow.measurable.aemeasurable (f:=fun y : Phase => F.KR (x-y.1)) (by rw [hmap]; exact hm.aestronglyMeasurable)
    rw [hmap] at hh
    exact hh.symm
  have hGabs : (∫ y, ‖G y‖ ∂ν) ≤ B*(4*Real.pi*M+1) := by
    have hm : Measurable (fun z' : Phase => ‖F.KR (x-z'.1)‖) := (h.ok.trunc.smooth.continuous.measurable.comp (measurable_const.sub measurable_fst)).norm
    have hh := integral_map (μ:=ν) hflow.measurable.aemeasurable (f:=fun y : Phase => ‖F.KR (x-y.1)‖) (by rw [hmap]; exact hm.aestronglyMeasurable)
    rw [hmap] at hh
    exact hh.symm.le.trans (coarseKR_abs h.ok.trunc hR h.env.data.toRepulsive (hwin _ ht) x)
  have hcontrast := coarse_law_contrast μ ν (D*R) (mul_nonneg hD hR.le) hDsmall hlo hhi G hGν
  have hKRbias := coarseKR_bias h.ok.trunc hR h.env.data.toRepulsive (hwin _ ht) x
  have hGcomp : ‖(∫ y,G y ∂μ)-ChaosF.E F.E.f t x‖ ≤ (3*D*B*(4*Real.pi*M+1)+(B+1)*M*4*Real.pi)*R := by
    rw [←hGme] at hKRbias
    have hh := (norm_sub_le_norm_sub_add_norm_sub (∫ y,G y ∂μ) (∫ y,G y ∂ν) (ChaosF.E F.E.f t x))
    refine hh.trans ((add_le_add (hcontrast.trans (mul_le_mul_of_nonneg_left hGabs (by positivity))) hKRbias).trans_eq ?_)
    unfold B M R
    ring
  have hμK : μ ≤ ENNReal.ofReal K • ν := hhi.trans (by
    have hh : ENNReal.ofReal (1+D*scRf N) ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (by unfold K; nlinarith [mul_le_mul_of_nonneg_left hR1 hD])
    change ENNReal.ofReal (1+D*scRf N) • ν ≤ ENNReal.ofReal K • ν
    gcongr)
  have hXi := coarse_static_Xi s t P Bs T pad Cf cf h hpad hsmall hscale ht μ K hK hμK z
  have hgpoint (y : Phase) : ‖g y‖ ≤ B*(Pred.Xi N (x-(F.E.φ t s y).1) ((F.E.φ F.α s z).2-(F.E.φ F.α s y).2)/(R+‖x-(F.E.φ t s y).1‖)^2) := by
    unfold g
    rw [norm_smul,Real.norm_of_nonneg (hPb y).1]
    have hXi0 : 0 ≤ Pred.Xi N (x-(F.E.φ t s y).1) ((F.E.φ F.α s z).2-(F.E.φ F.α s y).2) := by unfold Pred.Xi; split_ifs <;> norm_num
    have hh := mul_le_mul (coarsePsi_le_Xi F N hprof h.two (x-(F.E.φ t s y).1) ((F.E.φ F.α s z).2-(F.E.φ F.α s y).2)) (guard_KR_norm h.ok.trunc hR (x-(F.E.φ t s y).1)) (norm_nonneg _) hXi0
    exact hh.trans_eq (by unfold B R; ring)
  have hgint : ‖∫ y,g y ∂μ‖ ≤ B*L := by
    have hh : ENNReal.ofReal ‖∫ y,g y ∂μ‖ ≤ ENNReal.ofReal (B*L) := by
      rw [ofReal_norm]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      simp_rw [←ofReal_norm]
      calc
        _ ≤ ∫⁻ y, ENNReal.ofReal (B*(Pred.Xi N (x-(F.E.φ t s y).1) ((F.E.φ F.α s z).2-(F.E.φ F.α s y).2)/(R+‖x-(F.E.φ t s y).1‖)^2)) ∂μ := lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hgpoint y)
        _ = ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (Pred.Xi N (x-(F.E.φ t s y).1) ((F.E.φ F.α s z).2-(F.E.φ F.α s y).2)/(R+‖x-(F.E.φ t s y).1‖)^2) ∂μ := by
          simp_rw [ENNReal.ofReal_mul hB]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal B * ENNReal.ofReal L := mul_le_mul_right hXi _
        _ = _ := (ENNReal.ofReal_mul hB).symm
    have hL : 0 ≤ L := by unfold L scYf scYv scUv powScale; have := coarseMassK_nonneg Cf cf hCf; positivity
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB hL)).mp hh
  have he (y : Phase) : coarseDispForce F N s z y t = G y-g y := by
    unfold coarseDispForce G g Psi x
    rw [sub_smul,one_smul]
  simp_rw [he]
  rw [integral_sub hGμ hgμ]
  -- Reassociate the two vector differences so that the two errors are separate.
  have heq : (∫ y,G y ∂μ)-(∫ y,g y ∂μ)-ChaosF.E F.E.f t x =
      ((∫ y,G y ∂μ)-ChaosF.E F.E.f t x)-(∫ y,g y ∂μ) := by abel
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add hGcomp hgint)
end ChaosF.Proofs
