module

public import RieszChaos.ProofsB.Cut.PathFlat
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetTransport
public import RieszChaos.ProofsB.M3.Advected
public import RieszChaos.ProofsB.M3.KernelJets
public import RieszChaos.ProofsB.M3.MarkMeasurable
public import RieszChaos.Proofs.RegKernelVelocity
public import RieszChaos.ProofsB.Cut.MixBracket
public import RieszChaos.ProofsB.Cut.CoulSliceField

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped InnerProductSpace ContDiff

theorem cut_mix_clamped_density_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun p : ℝ × Phase => D.F N (micClamp D.T p.1) p.2) := by
  have h0 : (0:ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl,by linarith [D.hT]⟩
  have hc := (micClamp_continuous D.T).measurable
  have hf : Measurable (fun p : ℝ × Phase => D.F N 0
      (D.flow.Φ 0 (micClamp D.T p.1) p.2)) :=
    (D.meas N hN 0 h0).comp (D.flow.measurable.comp
      ((measurable_const.prodMk (hc.comp measurable_fst)).prodMk measurable_snd))
  have he : (fun p : ℝ × Phase => D.F N 0 (D.flow.Φ 0 (micClamp D.T p.1) p.2)) =
      (fun p : ℝ × Phase => D.F N (micClamp D.T p.1) p.2) :=
    funext (fun p => cut_mix_transport_density D hm N (micClamp_mem D.hT _) h0 p.2)
  rwa [he] at hf

theorem cut_mix_clamped_score_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    (hd : ∀ t ∈ profileTimeInterval D.T, Differentiable ℝ (Real.log ∘ D.F N t)) :
    Measurable (fun p : ℝ × Phase => velocityScore (D.F N) (micClamp D.T p.1) p.2) := by
  classical
  let G := fun (p : ℝ × Pos) (v : Pos) => Real.log (D.F N (micClamp D.T p.1) (p.2,v))
  have hGm : Measurable (Function.uncurry G) :=
    Real.measurable_log.comp ((cut_mix_clamped_density_meas D hm hN).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hG (p : ℝ × Pos) : Differentiable ℝ (G p) :=
    (hd _ (micClamp_mem D.hT _)).comp ((differentiable_const p.2).prodMk differentiable_id)
  have hgrad := (mthree_measurable_fderiv hGm hG).comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have hdual := (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp hgrad
  exact Measurable.piecewise (measurableSet_eq_fun (cut_mix_clamped_density_meas D hm hN)
    measurable_const) measurable_const hdual

theorem cut_mix_clamped_shell_field_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    (r : ℝ) (hr : 0 < r) :
    Measurable (fun p : ℝ × Pos => shellRieszField D.α D.χ r (D.F N)
      (micClamp D.T p.1) p.2) := by
  have hf : Measurable (fun p : (ℝ × Pos) × Pos =>
      D.F N (micClamp D.T p.1.1) (p.1.2,p.2)) :=
    (cut_mix_clamped_density_meas D hm hN).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hρ : StronglyMeasurable (fun p : ℝ × Pos =>
      spatialDensity (D.F N) (micClamp D.T p.1) p.2) :=
    hf.stronglyMeasurable.integral_prod_right'
  have hK := (mthree_kernel_smooth (α := D.α) D.hχ hr).continuous.measurable
  have h : StronglyMeasurable (fun p : (ℝ × Pos) × Pos =>
      spatialDensity (D.F N) (micClamp D.T p.1.1) p.2 •
        shellRieszKernel D.α D.χ r (p.1.2-p.2)) :=
    (hρ.comp_measurable (measurable_fst.fst.prodMk measurable_snd)).smul
      (hK.comp (measurable_fst.snd.sub measurable_snd)).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem cut_mix_clamped_symbol_meas (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun p : ℝ × Phase => D.a N (micClamp D.T p.1) p.2) := by
  have hP : CutParam (fun t => D.a N (flowClamp D.T t)) := cut_path_symbol_all D N hN
  have hcl (t : ℝ) : micClamp D.T t = flowClamp D.T t := by
    unfold micClamp flowClamp
    rw [min_comm]
  have he : (fun p : ℝ × Phase => D.a N (micClamp D.T p.1) p.2) =
      Function.uncurry (fun t => D.a N (flowClamp D.T t)) := by
    funext p
    simp only [hcl]
    rfl
  rw [he]
  exact hP.cont.measurable

theorem cut_mix_vlasov_int_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {X : Type} [MeasurableSpace X] {τ : X → ℝ} (hτ : Measurable τ)
    {g : X × Phase → ℝ} (hg : Measurable g) :
    Measurable (fun x : X =>
      ∫ w : Phase, g (x, w) ∂vlasovMeasure (D.F N) (micClamp D.T (τ x))) := by
  obtain ⟨_, _, hb⟩ := cut_mix_density_bracket D hm 0
  have hnn (t : ℝ) (z : Phase) : 0 ≤ D.F N (micClamp D.T t) z :=
    (hb N _ (micClamp_mem D.hT t) z).1
  have hF := cut_mix_clamped_density_meas D hm hN
  have hH : Measurable (fun p : X × Phase => D.F N (micClamp D.T (τ p.1)) p.2 * g p) :=
    (hF.comp ((hτ.comp measurable_fst).prodMk measurable_snd)).mul hg
  have he : (fun x : X => ∫ w : Phase, g (x, w) ∂vlasovMeasure (D.F N) (micClamp D.T (τ x))) =
      fun x : X => ∫ w : Phase, D.F N (micClamp D.T (τ x)) w * g (x, w) := by
    funext x
    have hFx : Measurable (fun w : Phase => D.F N (micClamp D.T (τ x)) w) :=
      D.meas N hN _ (micClamp_mem D.hT _)
    unfold vlasovMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hFx.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    funext w
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hnn (τ x) w)]
  rw [he]
  exact hH.stronglyMeasurable.integral_prod_right'.measurable

theorem cut_mix_clamped_G_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    Measurable (fun p : ℝ × Pos => cut_mix_G D r N (micClamp D.T p.1) p.2) := by
  have hK := (mthree_kernel_smooth (α := D.α) D.hχ hr).continuous.measurable
  have hA := cut_mix_clamped_symbol_meas D hN
  have hg : Measurable (fun q : (ℝ × Pos) × Phase =>
      ⟪D.a N (micClamp D.T q.1.1) q.2,
        shellRieszKernel D.α D.χ r (position q.2 - q.1.2)⟫_ℝ) :=
    (hA.comp (measurable_fst.fst.prodMk measurable_snd)).inner
      (hK.comp (measurable_snd.fst.sub measurable_fst.snd))
  have h := cut_mix_vlasov_int_meas D hm hN (measurable_fst (α := ℝ) (β := Pos)) hg
  unfold cut_mix_G
  exact h

theorem cut_mix_clamped_c_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    Measurable (fun t : ℝ => cut_mix_c D r N (micClamp D.T t)) := by
  have hA := cut_mix_clamped_symbol_meas D hN
  have hE := cut_mix_clamped_shell_field_meas D hm hN r hr
  have hg : Measurable (fun q : ℝ × Phase =>
      ⟪D.a N (micClamp D.T q.1) q.2,
        shellRieszField D.α D.χ r (D.F N) (micClamp D.T q.1) (position q.2)⟫_ℝ) :=
    hA.inner (hE.comp (measurable_fst.prodMk measurable_snd.fst))
  have h := cut_mix_vlasov_int_meas D hm hN (measurable_id (α := ℝ)) hg
  unfold cut_mix_c
  exact h

set_option maxHeartbeats 800000 in
theorem cut_mix_clamped_q_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    Measurable (fun p : ℝ × Phase × Phase =>
      cut_mix_q D r N (micClamp D.T p.1) p.2.1 p.2.2) := by
  have hA := cut_mix_clamped_symbol_meas D hN
  have hE := cut_mix_clamped_shell_field_meas D hm hN r hr
  have hK := (mthree_kernel_smooth (α := D.α) D.hχ hr).continuous.measurable
  have hG := cut_mix_clamped_G_meas D hm hN hr
  have hc := cut_mix_clamped_c_meas D hm hN hr
  have hzp : Measurable (fun p : ℝ × Phase × Phase => position p.2.1) := measurable_snd.fst.fst
  have hwp : Measurable (fun p : ℝ × Phase × Phase => position p.2.2) := measurable_snd.snd.fst
  have hzt : Measurable (fun p : ℝ × Phase × Phase => (p.1, p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hwt : Measurable (fun p : ℝ × Phase × Phase => (p.1, p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hAz : Measurable (fun p : ℝ × Phase × Phase => D.a N (micClamp D.T p.1) p.2.1) :=
    hA.comp hzt
  have hAw : Measurable (fun p : ℝ × Phase × Phase => D.a N (micClamp D.T p.1) p.2.2) :=
    hA.comp hwt
  have hEz : Measurable (fun p : ℝ × Phase × Phase =>
      shellRieszField D.α D.χ r (D.F N) (micClamp D.T p.1) (position p.2.1)) :=
    hE.comp (measurable_fst.prodMk hzp)
  have hEw : Measurable (fun p : ℝ × Phase × Phase =>
      shellRieszField D.α D.χ r (D.F N) (micClamp D.T p.1) (position p.2.2)) :=
    hE.comp (measurable_fst.prodMk hwp)
  have hKzw : Measurable (fun p : ℝ × Phase × Phase =>
      shellRieszKernel D.α D.χ r (position p.2.1 - position p.2.2)) :=
    hK.comp (hzp.sub hwp)
  have hKwz : Measurable (fun p : ℝ × Phase × Phase =>
      shellRieszKernel D.α D.χ r (position p.2.2 - position p.2.1)) :=
    hK.comp (hwp.sub hzp)
  have hlin1 : Measurable (fun p : ℝ × Phase × Phase =>
      cut_mix_lin D r N (micClamp D.T p.1) p.2.1 p.2.2) := by
    unfold cut_mix_lin
    exact hAz.inner (hKzw.sub hEz)
  have hlin2 : Measurable (fun p : ℝ × Phase × Phase =>
      cut_mix_lin D r N (micClamp D.T p.1) p.2.2 p.2.1) := by
    unfold cut_mix_lin
    exact hAw.inner (hKwz.sub hEw)
  have hG1 : Measurable (fun p : ℝ × Phase × Phase =>
      cut_mix_G D r N (micClamp D.T p.1) (position p.2.1)) :=
    hG.comp (measurable_fst.prodMk hzp)
  have hG2 : Measurable (fun p : ℝ × Phase × Phase =>
      cut_mix_G D r N (micClamp D.T p.1) (position p.2.2)) :=
    hG.comp (measurable_fst.prodMk hwp)
  have hc1 : Measurable (fun p : ℝ × Phase × Phase => cut_mix_c D r N (micClamp D.T p.1)) :=
    hc.comp measurable_fst
  unfold cut_mix_q
  exact ((hlin1.add hlin2).sub (hG1.add hG2)).add (hc1.const_mul 2)

set_option maxHeartbeats 800000 in
/-- The transported shell kernel is measurable in the time shift and both phase points. -/
theorem cut_mix_advected_shell_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha : cut_mix_symbol D) {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr : 0 < r) (s : ℝ) :
    Measurable (fun q : ℝ × Phase × Phase =>
      cut_mix_adv D r N s q.1 q.2.1 q.2.2) := by
  let c := fun u : ℝ => micClamp D.T (s+u)
  let A : ℝ × Phase × Phase → Phase := fun q => D.flow.Φ (c q.1) s q.2.1
  let B : ℝ × Phase × Phase → Phase := fun q => D.flow.Φ (c q.1) s q.2.2
  have hc : Measurable c := (micClamp_continuous D.T).measurable.comp
    (measurable_const.add measurable_id)
  have hA : Measurable A := D.flow.measurable.comp
    (((hc.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd.fst)
  have hB : Measurable B := D.flow.measurable.comp
    (((hc.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd.snd)
  have hQ := cut_mix_clamped_q_meas D hm hN hr
  have hT : Measurable (fun q : ℝ × Phase × Phase => (s + q.1, (A q, B q))) :=
    (measurable_const.add measurable_fst).prodMk (hA.prodMk hB)
  have hfin := hQ.comp hT
  unfold cut_mix_adv
  exact hfin

end RieszChaos.ProofsB
