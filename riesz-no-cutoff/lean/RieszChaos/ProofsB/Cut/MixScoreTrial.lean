module

public import RieszChaos.ProofsB.Cut.MixSliceData
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.CoulSliceField
public import RieszChaos.ProofsB.MshKernel

/-! # The trial of a mixture law with its own score

Estimates of the score of the law hold for a mixture trial with any symbol: one applies them to
the trial with the same law, flow and particle system whose symbol is the score. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace

/-- The mixture trial whose symbol is the score of its law. -/
noncomputable def cut_score_trial (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) : CutTrial :=
  { D with
    a := fun N => velocityScore (D.F N)
    regime := Or.inr ⟨hm,Or.inl fun _ => rfl⟩ }

theorem cut_score_trial_symbol (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) : cut_mix_symbol (cut_score_trial D hm) :=
  Or.inl fun _ => rfl

/-- For the score of the law the field terms vanish and the shell kernel is the symmetrised
linearised kernel. -/
theorem cut_mix_q_score (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ Icc 0 D.T) {r : ℝ} (hr : 0 < r) :
    cut_mix_q D r N s = shellSymmetrisedKernel D.α D.χ r (D.F N) s := by
  have hs' := profileTimeInterval_subset hs
  let _ := D.prob N hN s hs'
  obtain ⟨B,hB,hdec⟩ := cut_mix_density_bracket D hm 8
  obtain ⟨L,hL,hscore,hcent⟩ := cut_mix_centring D hm N hN s hs
  let K := shellRieszKernel D.α D.χ r
  have hKeq (x : Pos) : K x = regularisedKernel D.α D.χ (r/2) x - regularisedKernel D.α D.χ r x :=
    msh_shellRieszKernel_eq_sub D.α D.χ r x
  have hr2 : 0 < r/2 := by positivity
  have hKm : Measurable K := by
    rw [show K = fun x => regularisedKernel D.α D.χ (r/2) x - regularisedKernel D.α D.χ r x from
      funext hKeq]
    exact (pr_regKernel_measurable D.hχ hr2).sub (pr_regKernel_measurable D.hχ hr)
  let M := (r/2)^(-D.α) + r^(-D.α)
  have hKb (x : Pos) : ‖K x‖ ≤ M := by
    rw [hKeq]
    exact (norm_sub_le _ _).trans (add_le_add (pr_regKernel_bound D.hα D.hχ hr2 x)
      (pr_regKernel_bound D.hα D.hχ hr x))
  have hG (x : Pos) : cut_mix_G D r N s x = 0 := by
    unfold cut_mix_G
    rw [ha N]
    have hm' : Measurable (fun y : Pos => K (y-x)) := hKm.comp (measurable_id.sub measurable_const)
    exact hcent hm' (pr_bounded_weight_integrable hm' fun y => hKb _)
  have hE (x : Pos) : ‖shellRieszField D.α D.χ r (D.F N) s x‖ ≤ M := by
    have hi : Integrable (fun w : Phase => K (x-position w)) (vlasovMeasure (D.F N) s) :=
      (integrable_const M).mono' (hKm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
        (ae_of_all _ fun w => hKb _)
    have h := cut_slice_kernel_fubini (D.meas N hN s hs') (fun z => (hdec N s hs' z).1)
      (fun y => K (x-y)) hi
    change ‖∫ y : Pos, spatialDensity (D.F N) s y • K (x-y)‖ ≤ M
    rw [← h]
    simpa using norm_integral_le_of_norm_le_const (μ := vlasovMeasure (D.F N) s)
      (ae_of_all _ fun w : Phase => hKb (x-position w))
  have hc : cut_mix_c D r N s = 0 := by
    unfold cut_mix_c
    rw [ha N]
    have hEm : Measurable (shellRieszField D.α D.χ r (D.F N) s) :=
      cut_slice_kernel_measurable (D.meas N hN s hs') hKm
    exact hcent hEm (pr_bounded_weight_integrable hEm hE)
  exact cut_mix_q_eq_of_zero D r N s (ha N) hG hc

end RieszChaos.ProofsB
