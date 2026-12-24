module
public import ChaosF.Section6.Proofs.CoarseFirstRows
public import ChaosF.Section6.Proofs.CoarseRelativeVelocity

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Conditional mean of the position kernel with the extra initial relative
velocity restriction. The restriction can be transported to the current
velocity on the spatial support. -/
theorem coarse_static_slow {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s α τ : ℝ} (hs : s ∈ paddedWindow T pad) (hτ : 0 < τ)
    (hwin : Icc α (α+τ) ⊆ paddedWindow T pad) (hsmall : C*τ^2 ≤ 1/8)
    (z : Phase) (R ρ u : ℝ) (hR : 0 < R) (hρ : R ≤ ρ) (hu : 0 ≤ u) (hscale : 2*C*τ*ρ ≤ u/4)
    (t : ℝ) (ht : t ∈ Icc α (α+τ)) (μ : Measure Phase) (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s) :
    ∫⁻ z', ({z' | ‖(φ α s z).2-(φ α s z').2‖ ≤ u} ∩ {z' | ‖(φ t s z).1-(φ t s z').1‖ ≤ ρ}).indicator
      (fun z' => ENNReal.ofReal (((R+‖(φ t s z).1-(φ t s z').1‖)^2)⁻¹)) z' ∂μ ≤
      ENNReal.ofReal (16*(K*C*RepulsiveChaos.spatialBallConstant^2*(2*u)^3)*ρ) := by
  let d := fun z' : Phase => ‖(φ t s z).1-(φ t s z').1‖
  let S := {z' : Phase | ‖(φ α s z).2-(φ α s z').2‖ ≤ u}
  have hα : α ∈ Icc α (α+τ) := ⟨le_rfl,by linarith⟩
  have hdm : Measurable d :=
    (measurable_const.sub ((coarse_reference_transport hf hφ hs (hwin ht)).1.measurable.fst)).norm
  have hSm : MeasurableSet S := measurableSet_le (measurable_const.sub ((coarse_reference_transport hf hφ hs (hwin hα)).1.measurable.snd)).norm measurable_const
  let M := K*C*RepulsiveChaos.spatialBallConstant^2*(2*u)^3
  have hC := hf.C_pos.le
  have hM : 0 ≤ M := by unfold M; positivity
  have hball (r : ℝ) (hr : R ≤ r) (hrρ : r ≤ ρ) :
      μ (S ∩ {z' | d z' ≤ r}) ≤ ENNReal.ofReal (M*r^3) := by
    have hsub : S ∩ {z' | d z' ≤ r} ⊆ {z' | ‖(φ t s z).1-(φ t s z').1‖ ≤ r ∧ ‖(φ t s z).2-(φ t s z').2‖ ≤ 2*u} := by
      intro z' hz'
      refine ⟨hz'.2,?_⟩
      exact coarse_slow_compare hf hφ hs hτ hwin hsmall z z' ρ u (hR.trans_le hρ).le hu hscale t ht (hz'.2.trans hrρ) hz'.1
    refine (measure_mono hsub).trans ?_
    have h1 := coarse_transported_box_mass hf hφ hs (hwin ht) μ K hK hμ (φ t s z).1 (φ t s z).2 r (2*u) (hR.trans_le hr).le (by positivity)
    refine h1.trans_eq ?_
    unfold M
    congr 1
    ring
  exact coarse_shell_two μ d hdm (fun _ => norm_nonneg _) S hSm R ρ M hR hρ hM hball

theorem coarseC_mean {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8)
    (hY : scRf N ≤ 4*scYf N) (hYv : scRf N ≤ 4*scYv N)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) (z : Phase) :
    ∫⁻ z', ENNReal.ofReal (coarseC F N s z z') ∂μ ≤
      ENNReal.ofReal (charge N*scTau N^2*(64*K*coarseMassK Cf cf*scYf N+
        64*K*Cf*RepulsiveChaos.spatialBallConstant^2*(8*scUv N)^3*scYv N)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hUv : 0 < scUv N := Real.rpow_pos_of_pos hn _
  let R := scRf N
  let M := K*coarseMassK Cf cf
  let M' := K*Cf*RepulsiveChaos.spatialBallConstant^2*(8*scUv N)^3
  have hM : 0 ≤ M := mul_nonneg hK (coarseMassK_nonneg Cf cf h.env.data.C_pos.le)
  have hCf := h.env.data.C_pos.le
  have hM' : 0 ≤ M' := by unfold M'; positivity
  let I := Icc F.α F.θ
  let ν := (volume : Measure ℝ).restrict I
  haveI : IsFiniteMeasure ν := ⟨by unfold ν I; rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let D := charge N*scTau N
  have hD : 0 ≤ D := by unfold D charge scTau powScale; positivity
  obtain ⟨k,hkc,hki,hke,hc⟩ := coarse_kernel_path_meas s P Bs T pad Cf cf h hpad
  let x := fun p : Phase × ℝ => (F.E.φ (k p.2) s z).1-(F.E.φ (k p.2) s p.1).1
  let v := fun p : Phase × ℝ => (F.E.φ F.α s z).2-(F.E.φ F.α s p.1).2
  let g := fun p : Phase × ℝ => Pred.Xi N (x p) (v p)/(R+‖x p‖)^2
  have hs : s ∈ paddedWindow F.E.T pad := ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.mem.2]⟩
  have hwin (t : ℝ) (ht : t ∈ F.hor N) : t ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,ht.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.ok.order,ht.2]⟩
  have hα : F.α ∈ F.hor N := ⟨le_rfl,by linarith⟩
  have hx : Measurable x := (hc.measurable.comp (measurable_const.prodMk measurable_snd)).fst.sub hc.measurable.fst
  have hv : Measurable v := measurable_const.sub (((coarse_reference_transport h.env.data h.env.flow hs (hwin _ hα)).1.measurable.comp measurable_fst).snd)
  have hXi : Measurable (fun p => Pred.Xi N (x p) (v p)) := by
    unfold Pred.Xi
    exact (Measurable.ite (measurableSet_le hx.norm measurable_const) measurable_const measurable_const).add
      (Measurable.ite ((measurableSet_le hx.norm measurable_const).inter (measurableSet_le hv.norm measurable_const)) measurable_const measurable_const)
  have hg : Measurable g := hXi.div ((measurable_const.add hx.norm).pow_const _)
  have hXi0 (p : Phase × ℝ) : 0 ≤ Pred.Xi N (x p) (v p) ∧ Pred.Xi N (x p) (v p) ≤ 2 := by
    unfold Pred.Xi
    split_ifs <;> norm_num
  have hg0 (p : Phase × ℝ) : 0 ≤ g p := div_nonneg (hXi0 p).1 (sq_nonneg _)
  have hgB (p : Phase × ℝ) : g p ≤ 2/R^2 := by
    unfold g
    calc
      _ ≤ Pred.Xi N (x p) (v p)/R^2 := div_le_div_of_nonneg_left (hXi0 p).1 (by positivity : 0 < R^2) (by gcongr; exact le_add_of_nonneg_right (norm_nonneg _))
      _ ≤ _ := div_le_div_of_nonneg_right (hXi0 p).2 (by positivity)
  have hsub : I ⊆ F.hor N := Icc_subset_Icc le_rfl (by linarith [h.ok.length])
  let L := 64*M*scYf N+64*M'*scYv N
  have hL : 0 ≤ L := by unfold L scYf scYv powScale; positivity
  have hB : ∀ᵐ t ∂ν, ∫⁻ z', ENNReal.ofReal (g (z',t)) ∂μ ≤ ENNReal.ofReal L := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with t ht
    let d := fun z' => ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖
    let S := {z' : Phase | ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖ ≤ 4*scUv N}
    let G := fun z' => ENNReal.ofReal (((R+d z')^2)⁻¹)
    have hdm : Measurable d := (measurable_const.sub (coarse_reference_transport h.env.data h.env.flow hs (hwin _ (hsub ht))).1.measurable.fst).norm
    have hG : Measurable G := ENNReal.measurable_ofReal.comp ((measurable_const.add hdm).pow_const _).inv
    have he : (fun z' => ENNReal.ofReal (g (z',t))) = fun z' => ({z' | d z' ≤ 4*scYf N}).indicator G z' +
        (S ∩ {z' | d z' ≤ 4*scYv N}).indicator G z' := by
      funext z'
      dsimp only [g,x,v]
      rw [hke t (hsub ht)]
      unfold Pred.Xi S G d
      rw [add_div,ENNReal.ofReal_add (by split_ifs <;> positivity) (by split_ifs <;> positivity)]
      congr 1
      · split_ifs with h1
        · rw [indicator_of_mem h1]; simp [one_div]
        · rw [indicator_of_notMem h1,zero_div,ENNReal.ofReal_zero]
      · by_cases h2 : ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ 4*scYv N ∧ ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖ ≤ 4*scUv N
        · rw [if_pos h2,indicator_of_mem (show z' ∈ {z' | ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖ ≤ 4*scUv N} ∩ {z' | ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ 4*scYv N} from ⟨h2.2,h2.1⟩)]
          simp [one_div]
        · have hnot : z' ∉ {z' | ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖ ≤ 4*scUv N} ∩ {z' | ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ 4*scYv N} := fun hz => h2 ⟨hz.2,hz.1⟩
          rw [if_neg h2,indicator_of_notMem hnot,zero_div,ENNReal.ofReal_zero]
    rw [he,lintegral_add_left (hG.indicator (measurableSet_le hdm measurable_const))]
    have hb1 := coarse_shell_two μ d hdm (fun _ => norm_nonneg _) univ MeasurableSet.univ R (4*scYf N) M hR hY hM
      (fun r hl hu => by rw [univ_inter]; exact coarse_one_mass h.env.data h.env.flow hs (hwin _ (hsub ht)) μ K hK hμ _ r (hR.trans_le hl))
    rw [univ_inter] at hb1
    have hb2 := coarse_static_slow h.env.data h.env.flow hs hτ (fun _ ht => hwin _ ht) hsmall z R (4*scYv N) (4*scUv N) hR hYv (by positivity) hscale t (hsub ht) μ K hK hμ
    refine (add_le_add hb1 hb2).trans_eq ?_
    have hYpos : 0 ≤ scYf N := (Real.rpow_pos_of_pos hn _).le
    have hYvpos : 0 ≤ scYv N := (Real.rpow_pos_of_pos hn _).le
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    unfold L M'
    ring
  have hm := coarse_row_tonelli μ ν g hg hg0 (2/R^2) hgB _ hB
  have he (z' : Phase) : coarseC F N s z z' = D * ∫ t, g (z',t) ∂ν := by
    unfold coarseC D ν
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only [g,x,v,R]
    rw [hke t (hsub ht)]
  simp_rw [he,ENNReal.ofReal_mul hD]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ENNReal.ofReal D * (ENNReal.ofReal L*ν univ) := by gcongr
    _ ≤ ENNReal.ofReal D * (ENNReal.ofReal L*ENNReal.ofReal (scTau N)) := by
      gcongr
      unfold ν I
      rw [Measure.restrict_apply_univ,Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal h.ok.length
    _ = _ := by rw [←ENNReal.ofReal_mul hL,←ENNReal.ofReal_mul hD]; congr 1; unfold D L M M'; ring
end ChaosF.Proofs
