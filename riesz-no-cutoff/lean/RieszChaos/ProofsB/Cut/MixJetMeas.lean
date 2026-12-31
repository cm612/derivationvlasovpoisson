module

public import RieszChaos.ProofsB.Cut.MixJetTransport
public import RieszChaos.ProofsB.M3.Advected
public import RieszChaos.ProofsB.M3.KernelJets
public import RieszChaos.ProofsB.M3.MarkMeasurable
public import RieszChaos.Proofs.RegKernelVelocity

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

theorem cut_mix_advected_shell_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    (hd : ∀ t ∈ profileTimeInterval D.T, Differentiable ℝ (Real.log ∘ D.F N t))
    {r : ℝ} (hr : 0 < r) (s : ℝ) :
    Measurable (fun q : ℝ × Phase × Phase =>
      mthree_advected D.T D.α D.χ r (D.F N) D.flow.Φ s q.1 q.2.1 q.2.2) := by
  let c := fun u => micClamp D.T (s+u)
  let A : ℝ × Phase × Phase → Phase := fun q => D.flow.Φ (c q.1) s q.2.1
  let B : ℝ × Phase × Phase → Phase := fun q => D.flow.Φ (c q.1) s q.2.2
  have hc : Measurable c := (micClamp_continuous D.T).measurable.comp
    (measurable_const.add measurable_id)
  have hA : Measurable A := D.flow.measurable.comp
    (((hc.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd.fst)
  have hB : Measurable B := D.flow.measurable.comp
    (((hc.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd.snd)
  have hK := (mthree_kernel_smooth (α := D.α) D.hχ hr).continuous.measurable
  have hsco := cut_mix_clamped_score_meas D hm hN hd
  have hfld := cut_mix_clamped_shell_field_meas D hm hN r hr
  have hterm {a b : ℝ × Phase × Phase → Phase} (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun q : ℝ × Phase × Phase =>
        shellLinearisedKernel D.α D.χ r (D.F N) (c q.1) (a q) (b q)) :=
    (hsco.comp ((measurable_const.add measurable_fst).prodMk ha)).inner
      ((hK.comp (ha.fst.sub hb.fst)).sub
        (hfld.comp ((measurable_const.add measurable_fst).prodMk ha.fst)))
  exact (hterm hA hB).add (hterm hB hA)

end RieszChaos.ProofsB
