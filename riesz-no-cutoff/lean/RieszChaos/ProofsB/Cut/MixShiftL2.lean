module
public import RieszChaos.ProofsB.Cut.MixShiftPart
public import RieszChaos.ProofsB.Cut.MixShiftN5Rows
public import RieszChaos.ProofsB.Mid.MidUniformE2N5

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
theorem cut_mix_shift_l1_of_l2 (D : CutTrial) {K : Set ℝ} {sc : ℝ → MidScales} (m : Fin 11)
    (hV : ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) D.T,
      let V := midPhysicalE2Part (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (sc z) s m
      Measurable V ∧ Integrable (fun X=>V X^2) (productLaw (D.F N) s N))
    (hL2 : UniformShellTimeStarBound K D.T (fun z N s=>midRawL2 (D.F N) s (midPhysicalE2Part (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (sc z) s m))
      (fun z N=>midRawResidualScale (sc z) N)) :
    cut_mix_shift_part D K sc m := by
  intro η hη
  obtain ⟨C,hC,HC⟩ := hL2 η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,hV,eventually_ge_atTop (1:ℕ)] with N hc hv hn z hz s hs V
  haveI : IsProbabilityMeasure (productLaw (D.F N) s N) := isProbabilityMeasure_productLaw
    (D.prob N hn s (profileTimeInterval_subset hs))
  obtain ⟨hVm,hVI⟩ := hv z hz s hs
  obtain ⟨hI,hL1⟩ := mid_real_L1_le_L2 V hVm.aestronglyMeasurable hVI
  have hL2' : midRawL2 (D.F N) s V ≤ C*(N:ℝ)^η*|midRawResidualScale (sc z) N| := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),midRawL2] using hc z hz s hs
  refine ⟨hVm,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ fun _=>abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hL1.trans hL2')

set_option backward.isDefEq.respectTransparency false in
theorem cut_mix_shift_drift_fixed (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} (hn : 1 ≤ N)
    {sc : MidScales} (hsc : MidPhysicalScales sc N) {s : ℝ} (hs : s∈Icc (0:ℝ) D.T)
    (hpm : Measurable (Function.uncurry (micTriDrift D.T (sc.h N) (shellSymmetrisedKernel D.α D.χ (sc.r N) (D.F N)) D.flow.Φ s)))
    {P : ℝ} (hP : 0 ≤ P) (hp : ∀ i j,|micTriDrift D.T (sc.h N) (shellSymmetrisedKernel D.α D.χ (sc.r N) (D.F N)) D.flow.Φ s i j| ≤ P) :
    let V := midPhysicalE2Part (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ sc s 0
    Measurable V ∧ Integrable (fun X=>V X^2) (productLaw (D.F N) s N) := by
  intro V
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  haveI : IsProbabilityMeasure (productLaw (D.F N) s N) := isProbabilityMeasure_productLaw
    (D.prob N hn s (profileTimeInterval_subset hs))
  have hAm := cut_mix_shift_A_meas D hm hn hc hcB hν hL.le hL1 hs
  have he := funext (mid_E2_drift_eval (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ sc s)
  change Measurable (midPhysicalE2Part (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ sc s 0) ∧ Integrable (fun X=>midPhysicalE2Part D.α D.T (D.F N) D.flow.Φ D.χ sc s 0 X^2) _
  rw [he]
  exact mid_shifted_scalar_difference_facts _ _ hpm hAm hP hp

set_option backward.isDefEq.respectTransparency false in
theorem cut_mix_shift_spatial_fixed (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} (hn : 1 ≤ N)
    {sc : MidScales} (hsc : MidPhysicalScales sc N) {s : ℝ} (hs : s∈Icc (0:ℝ) D.T)
    (hgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun x : Pos=>shlP D.T (sc.h N) D.α D.χ (sc.r N) (D.F N) D.flow.Φ s (x,q.1.2) q.2) q.1.1))
    {G : ℝ} (hG : 0 ≤ G) (hg : ∀ i j : Phase,‖fderiv ℝ (fun x : Pos=>shlP D.T (sc.h N) D.α D.χ (sc.r N) (D.F N) D.flow.Φ s (x,i.2) j) i.1‖ ≤ G) :
    let V := midPhysicalE2Part (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ sc s 1
    Measurable V ∧ Integrable (fun X=>V X^2) (productLaw (D.F N) s N) := by
  intro V
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  let μ := productLaw (D.F N) s N
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw
    (D.prob N hn s (profileTimeInterval_subset hs))
  let p := shlP D.T (sc.h N) D.α D.χ (sc.r N) (D.F N) D.flow.Φ s
  let g (i j : Phase) := fderiv ℝ (fun x : Pos=>p (x,i.2) j) i.1
  let A := n2A D.α (D.F N) D.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s D.flow.Φ
  have hAm := cut_mix_shift_A_meas D hm hn hc hcB hν hL.le hL1 hs
  have hgm' : Measurable (Function.uncurry g) := hgm
  haveI := D.prob N hn s (profileTimeInterval_subset hs)
  have htri (u : ℝ) (hu : u∈Icc 0 (sc.L N)) : |1-u/sc.L N| ≤ 1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hAb (i k : Phase) : ‖A i k‖ ≤ 2*(sc.L N)*(sc.c N)^(-D.α) :=
    cut_mix_shift_impulse_bound D (N:=N) (s:=s) hL hc hcB hν _ htri i k
  let Y : Config N → ℝ := fun X=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midShiftedEval N A g (fun i _ k=>A i k) false (X i) (X j) (X k))
  obtain ⟨hYm,_,hY2⟩ := mid_shifted_U_fixed (μ:=μ) g A A hgm' hAm hAm hG (by positivity) hg hAb
  have heV : V=fun X=>-Y X := by
    funext X
    exact (mid_E2_spatial_eval D.α D.T (D.F N) D.flow.Φ D.χ sc s X).trans (by simp only [Y,midShiftedEval,Bool.false_eq_true,if_false,sub_zero]; rfl)
  rw [heV]
  exact ⟨hYm.neg,by simpa only [neg_pow_two] using hY2⟩
end RieszChaos.ProofsB
