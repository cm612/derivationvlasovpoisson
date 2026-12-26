module
public import RieszChaos.ProofsB.Mid.MidE2N5Eval
public import RieszChaos.ProofsB.Mid.MidShiftedTripleFacts
public import RieszChaos.ProofsB.Mid.MidImpulseUniform
public import RieszChaos.ProofsB.Mid.MidPhysicalData
public import RieszChaos.ProofsB.Mid.MidShiftedUFacts
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 500000
/-- Bounded pair kernels and a measurable phase shift give a
measurable and square-integrable normalized difference. -/
theorem mid_shifted_scalar_difference_facts {N : ℕ} {μ : Measure (Config N)} [IsFiniteMeasure μ]
    (p : Phase → Phase → ℝ) (A : Phase → Phase → Pos)
    (hpm : Measurable (Function.uncurry p)) (hAm : Measurable (Function.uncurry A))
    {C : ℝ} (hC : 0 ≤ C) (hp : ∀ i j,|p i j| ≤ C) :
    let V := fun X : Config N=>(N:ℝ)⁻¹*midTripleSum (fun i j k=>
      p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j))
    Measurable V ∧ Integrable (fun X=>V X^2) μ := by
  intro V
  let W (i j k : Fin N) (X : Config N) := p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j)
  have hWm (i j k : Fin N) : Measurable (W i j k) := by
    have hA' : Measurable (fun X : Config N=>A (X i) (X k)) := by
      change Measurable (Function.uncurry A ∘ (fun X : Config N=>(X i,X k)))
      exact hAm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
    have hm : Measurable (fun X : Config N=>((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k))) :=
      (measurable_pi_apply i).fst.prodMk ((measurable_pi_apply i).snd.add ((measurable_const (a:=(N:ℝ)⁻¹)).smul hA'))
    have h1 : Measurable (fun X : Config N=>p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)) := hpm.comp (hm.prodMk (measurable_pi_apply j))
    have h2 : Measurable (fun X : Config N=>p (X i) (X j)) := by
      change Measurable (Function.uncurry p ∘ (fun X : Config N=>(X i,X j)))
      exact hpm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact h1.sub h2
  have hWb (i j k : Fin N) (X : Config N) : |W i j k X| ≤ 2*C := by
    unfold W
    have H := abs_sub_le (p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)) 0 (p (X i) (X j))
    rw [sub_zero,zero_sub,abs_neg] at H
    exact H.trans (by linarith [hp ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j),hp (X i) (X j)])
  obtain ⟨hVm,_,_,hV2⟩ := mid_triple_bounded (μ:=μ) W hWm (by positivity : 0 ≤ 2*C) hWb ((N:ℝ)⁻¹)
  exact ⟨hVm,hV2⟩
/-- Fixed-scale legitimacy of the exact N5 drift part. -/
theorem mid_E2_drift_fixed {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {sc : MidScales} (hsc : MidPhysicalScales sc N) {s : ℝ} (hs : s∈Icc (0:ℝ) T)
    (hpm : Measurable (Function.uncurry (micTriDrift T (sc.h N) (shellSymmetrisedKernel α χ (sc.r N) f) Φ s)))
    {P : ℝ} (hP : 0 ≤ P) (hp : ∀ i j,|micTriDrift T (sc.h N) (shellSymmetrisedKernel α χ (sc.r N) f) Φ s i j| ≤ P) :
    let V := midPhysicalE2Part (N:=N) α T f Φ χ sc s 0
    Measurable V ∧ Integrable (fun X=>V X^2) (productLaw f s N) := by
  intro V
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  haveI : IsProbabilityMeasure (productLaw f s N) := isProbabilityMeasure_productLaw
    (hb.isProbabilityMeasure_vlasovMeasure hframe ⟨hs.1,by linarith [hs.2]⟩)
  have hAm := mid_N2_A_measurable hframe hs hL.le hL1 hχ hc (hc.trans_le hcB) hν
  have he := funext (mid_E2_drift_eval (N:=N) α T f Φ χ sc s)
  change Measurable (midPhysicalE2Part (N:=N) α T f Φ χ sc s 0) ∧ Integrable (fun X=>midPhysicalE2Part α T f Φ χ sc s 0 X^2) _
  rw [he]
  exact mid_shifted_scalar_difference_facts _ _ hpm hAm hP hp
/-- Fixed-scale legitimacy of the spatial N5 part, using only
an ordinary crude bound for the spatial derivative. -/
theorem mid_E2_spatial_fixed {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {sc : MidScales} (hsc : MidPhysicalScales sc N) {s : ℝ} (hs : s∈Icc (0:ℝ) T)
    (hgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun x : Pos=>shlP T (sc.h N) α χ (sc.r N) f Φ s (x,q.1.2) q.2) q.1.1))
    {G : ℝ} (hG : 0 ≤ G) (hg : ∀ i j : Phase,‖fderiv ℝ (fun x : Pos=>shlP T (sc.h N) α χ (sc.r N) f Φ s (x,i.2) j) i.1‖ ≤ G) :
    let V := midPhysicalE2Part (N:=N) α T f Φ χ sc s 1
    Measurable V ∧ Integrable (fun X=>V X^2) (productLaw f s N) := by
  intro V
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  let μ := productLaw f s N
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw
    (hb.isProbabilityMeasure_vlasovMeasure hframe ⟨hs.1,by linarith [hs.2]⟩)
  let p := shlP T (sc.h N) α χ (sc.r N) f Φ s
  let g (i j : Phase) := fderiv ℝ (fun x : Pos=>p (x,i.2) j) i.1
  let A := n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ
  have hAm := mid_N2_A_measurable hframe hs hL.le hL1 hχ hc (hc.trans_le hcB) hν
  have hgm' : Measurable (Function.uncurry g) := hgm
  obtain ⟨C,hC,HC⟩ := mid_impulse_uniform hα.1 hb hframe hχ
  have htri (u : ℝ) (hu : u∈Icc 0 (sc.L N)) : |1-u/sc.L N| ≤ 1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hAb (i k : Phase) : ‖A i k‖ ≤ 2*(sc.L N)*(sc.c N)^(-α) :=
    (HC s hs _ hL hL1 _ _ _ hc hcB hν (fun u=>1-u/sc.L N) (measurable_const.sub (measurable_id.div_const _)) htri i k).1
  let Y : Config N → ℝ := fun X=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midShiftedEval N A g (fun i _ k=>A i k) false (X i) (X j) (X k))
  obtain ⟨hYm,_,hY2⟩ := mid_shifted_U_fixed (μ:=μ) g A A hgm' hAm hAm hG (by positivity) hg hAb
  have heV : V=fun X=>-Y X := by
    funext X
    exact (mid_E2_spatial_eval α T f Φ χ sc s X).trans (by simp only [Y,midShiftedEval,Bool.false_eq_true,if_false,sub_zero]; rfl)
  rw [heV]
  exact ⟨hYm.neg,by simpa only [neg_pow_two] using hY2⟩
end RieszChaos.ProofsB
