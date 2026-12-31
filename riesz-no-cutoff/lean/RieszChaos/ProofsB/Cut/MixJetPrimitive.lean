module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetVelocityIntegral
public import RieszChaos.ProofsB.Cut.MixJetFlowShell
public import RieszChaos.ProofsB.M3.MarkHyp

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs RepulsiveChaos.ExampleSplit

private theorem cut_mix_triangle_meas {G : ℝ × Phase × Phase → ℝ}
    (hG : Measurable G) {h : ℝ} (hh : 0 ≤ h) :
    Measurable (fun q : Phase × Phase =>
      ∫ u in (0:ℝ)..h, (1-u/h)*G (u,q)) := by
  have hm : Measurable (fun q : (Phase × Phase) × ℝ => (1-q.2/h)*G (q.2,q.1)) :=
    (measurable_const.sub (measurable_snd.div_const h)).mul
      (hG.comp (measurable_snd.prodMk measurable_fst))
  simp_rw [intervalIntegral.integral_of_le hh]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 650000 in
/-- The triangular primitive has the required measurable and bounded mixed
velocity jets. The same constant works for all radii and horizons. -/
theorem cut_mix_primitive_jets (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D)
    (hJ : JetH unitW 0 4 Phase
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g)))
    {η : ℝ}
    (hs : ∃ S ≥ 0, ∀ N ≥ 2, ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ 3 (D.a N t) ∧ ∀ m ≤ 3, ∀ z,
        ‖iteratedFDeriv ℝ m (D.a N t) z‖ ≤ S*(N:ℝ)^η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ 2, ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ 1 → s ∈ Icc 0 D.T →
      mthree_primitive_jets (cut_mix_p D h r N s)
        (mthree_moment_envelope D.α (C*(N:ℝ)^η) r h D.flow.Φ s) (2 * (h / r)) := by
  obtain ⟨C,hC,H⟩ := cut_mix_flow_shell_jets D hm ha hJ hs
  refine ⟨C, hC, ?_⟩
  intro N hN r h s hr hrh hh1 hs
  have hh := hr.trans_le hrh
  let B := C*(N:ℝ)^η
  have hB : 0 ≤ B := by positivity
  have hvel : cut_mix_velocity_bound D N B := by
    intro r hr s hs u hu x y
    have ht : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1,add_le_add hs.2 hu.2⟩
    simpa only [cut_mix_adv,micClamp_of_mem ht,mthree_major] using
      H N hN r hr s hs u hu x y
  have hj := cut_mix_velocity_integrals D hm (show 1 ≤ N by omega)
    ha hB hvel hr hrh hh1 hs
  have hcap (i j : Phase) (k : ℕ) :
      (∫ u in (0:ℝ)..h, mthree_major D.α B r D.flow.Φ s i j k u) ≤
        h * mthree_cap D.α B r h k := by
    have hi := cut_mix_major_integrable D hB hr hh.le s i j k
    have hm := intervalIntegral.integral_mono_on hh.le hi intervalIntegrable_const
      (fun u hu => mthree_major_le hB hr hu D.α D.flow.Φ s i j k)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hm
  refine ⟨?_,?_,?_⟩
  · have hmeas := cut_mix_triangle_meas
      (cut_mix_advected_shell_meas D hm ha (N := N) (by omega) hr s) hh.le
    simpa only [Function.uncurry_def,cut_mix_p,micTriKernel,cut_mix_adv] using hmeas
  · let L := fun k => h * mthree_cap D.α B r h k
    refine ⟨max 0 (max (L 0) (L 1)), le_max_left _ _, fun i j => ⟨?_, ?_⟩⟩
    · have hp := (hj i.1 j.1).1.2 (i.2,j.2) 0 (by decide)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hp
      exact hp.trans ((hcap i j 0).trans (le_max_of_le_right (le_max_left _ _)))
    · have h1 := hcap i j 1
      rw [mthree_major_one hr i j] at h1
      exact h1.trans (le_max_of_le_right (le_max_right _ _))
  · intro x y
    refine ⟨(hj x y).1.1,?_⟩
    intro v w k hk
    refine ((hj x y).1.2 (v,w) (k+1) (by omega)).trans ?_
    let i : Phase := (x,v)
    let j : Phase := (y,w)
    have hi := cut_mix_major_integrable D hB hr hh.le s i j
    have h1 := hi 1
    rw [mthree_major_one hr i j] at h1
    unfold mthree_moment_envelope
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hh.le (hi _) (h1.const_mul _)
    intro u hu
    rw [mthree_major_succ hr]
    apply mul_le_mul_of_nonneg_right _ (varSup_grad_nonneg hB hr D.flow.Φ s i j hu.1)
    apply pow_le_pow_left₀ (div_nonneg (add_nonneg hr.le hu.1) hr.le)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [hu.2]) hr.le

end RieszChaos.ProofsB
