module

public import RieszChaos.ProofsB.DysonRep
public import RieszChaos.ProofsB.VarSup.ProcessFlowDeriv

@[expose] public section

namespace RieszChaos.ProofsB

open Filter Set MeasureTheory
open scoped Topology Interval

/-- The derivative of a shrinking integral only uses continuity at the
point where the endpoints meet, even when the integrand varies with the endpoint. -/
private theorem varSup_dyson_moving_integral (J : ℝ × ℝ → ℝ) (s : ℝ)
    (hJ : ContinuousAt J (s,s))
    (hi : ∀ᶠ r in 𝓝 s, IntervalIntegrable (fun l => J (l,r)) volume s r) :
    HasDerivAt (fun r => ∫ l in s..r, J (l,r)) (J (s,s)) s := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp hJ ε hε
  filter_upwards [Metric.ball_mem_nhds s hδ, hi] with r hr hir
  have hb (l : ℝ) (hl : l ∈ Ι s r) : ‖J (l,r) - J (s,s)‖ ≤ ε := by
    have hls := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hl)
    apply (hc (x := (l,r)) ?_).le
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have hr' : |r-s| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at hr
    exact ⟨hls.trans_lt hr', hr'⟩
  simp only [intervalIntegral.integral_same, sub_zero]
  rw [← intervalIntegral.integral_const, ← intervalIntegral.integral_sub hir intervalIntegrable_const]
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hb

private theorem varSup_dyson_moving_cont {Y : Type*} [TopologicalSpace Y]
    (H : ℝ → Y → ℝ) (Z : ℝ → Y) (s : ℝ)
    (hH : ContinuousAt (Function.uncurry H) (s,Z s)) (hZ : ContinuousAt Z s) :
    ContinuousAt (fun p : ℝ × ℝ => H p.1 (Z p.2)) (s,s) := by
  have hsnd : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (s,s) := continuous_snd.continuousAt
  have hsndZ : ContinuousAt (fun p : ℝ × ℝ => Z p.2) (s,s) :=
    ContinuousAt.comp' (f := Prod.snd) (g := Z) hZ hsnd
  have hmap : ContinuousAt (fun p : ℝ × ℝ => (p.1,Z p.2)) (s,s) :=
    continuous_fst.continuousAt.prodMk hsndZ
  exact ContinuousAt.comp' (f := fun p : ℝ × ℝ => (p.1,Z p.2))
    (g := Function.uncurry H) (x := (s,s)) hH hmap

/-- The Dyson test in the physical frame has a running-time derivative
given by the generator and the spatial derivative in the excess-force direction. -/
theorem varSup_dyson_chain {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T) {s t : ℝ}
    (ht : t ∈ processTimeInterval T) (hs : s ∈ Ioo (0 : ℝ) t)
    (hq : ContDiff ℝ 1 (dysonSol α f D.Φ φ t s))
    (x : ℝ → Phase) (b : Pos) (hx : HasDerivAt x (velocity (x s), b) s) :
    let a := fun y => dysonSol α f D.Φ φ t s (D.Φ 0 s y)
    HasDerivAt (fun r => dysonSol α f D.Φ φ t r (D.Φ 0 r (x r)))
      (genAct α f D.Φ s (dysonSol α f D.Φ φ t s) (D.Φ 0 s (x s)) +
        fderiv ℝ a (x s) (0,b - rieszField α f s (position (x s)))) s := by
  intro a
  let Z (r : ℝ) := D.Φ 0 r (x r)
  let q := dysonSol α f D.Φ φ t s
  let w : Phase := (0,b - rieszField α f s (position (x s)))
  let H (r : ℝ) (y : Phase) := genAct α f D.Φ r (dysonSol α f D.Φ φ t r) y
  have hsT : s ∈ Ioo (0 : ℝ) T := ⟨hs.1, hs.2.trans_le ht.2⟩
  have hZ : HasDerivAt Z (fderiv ℝ (D.Φ 0 s) (x s) w) s := varSup_flow_deriv hf D hsT x b hx
  have hsn : profileTimeInterval T ∈ 𝓝 s := Icc_mem_nhds hs.1 (by linarith [hsT.2])
  have hΦ : DifferentiableAt ℝ (D.Φ 0 s) (x s) := by
    have hjoint : DifferentiableAt ℝ (fun p : ℝ × Phase => D.Φ 0 p.1 p.2) (s,x s) := ((D.frame.characteristics.contDiffOn_backward.contDiffAt
      (prod_mem_nhds hsn (univ_mem (α := Phase)))).differentiableAt (by norm_num))
    exact hjoint.comp (x s) (hasFDerivAt_prodMk_right s (x s)).differentiableAt
  have hq' : DifferentiableAt ℝ q (Z s) := (hq.differentiable (by norm_num)) _
  have hspace : HasDerivAt (fun r => q (Z r)) (fderiv ℝ a (x s) w) s := by
    have hfa : fderiv ℝ a (x s) = (fderiv ℝ q (Z s)).comp (fderiv ℝ (D.Φ 0 s) (x s)) :=
      (hq'.hasFDerivAt.comp (x s) hΦ.hasFDerivAt).fderiv
    rw [hfa]
    exact hq'.hasFDerivAt.comp_hasDerivAt s hZ
  have hmap : Continuous (fun p : ℝ × Phase => (t,p.1,p.2)) :=
    continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
  have hH : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) T ×ˢ (univ : Set Phase)) :=
    (dysonFullIntegrand_continuous hf h1 hm D.frame φ).comp hmap.continuousOn
      (fun p hp => ⟨ht,hp.1,hp.2⟩)
  have hInt {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (hv : v ∈ Icc (0 : ℝ) T) (y : Phase) :
      IntervalIntegrable (fun l => H l y) volume u v := by
    apply ContinuousOn.intervalIntegrable
    exact hH.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨uIcc_subset_Icc hu hv hr,mem_univ _⟩)
  have hnear : Ioo (0 : ℝ) t ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
  have hsclosed : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hsT
  have hmove : HasDerivAt (fun r => ∫ l in s..r, H l (Z r)) (H s (Z s)) s := by
    let J (p : ℝ × ℝ) := H p.1 (Z p.2)
    have hHpt : ContinuousAt (Function.uncurry H) (s,Z s) :=
      hH.continuousAt (prod_mem_nhds (Icc_mem_nhds hsT.1 hsT.2) univ_mem)
    have hJ : ContinuousAt J (s,s) := varSup_dyson_moving_cont H Z s hHpt hZ.continuousAt
    exact varSup_dyson_moving_integral J s hJ (by
      filter_upwards [hnear] with r hr
      exact hInt hsclosed ⟨hr.1.le, hr.2.le.trans ht.2⟩ (Z r))
  refine (hmove.add hspace).congr_of_eventuallyEq ?_
  filter_upwards [hnear] with r hr
  have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le.trans ht.2⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hInt hsclosed hrT (Z r)) (hInt hrT ht (Z r))
  change dysonSol α f D.Φ φ t r (Z r) = _ + dysonSol α f D.Φ φ t s (Z r)
  rw [dysonSol_integral_eq hf h1 hm D.frame φ ht hrT hr.2.le,
    dysonSol_integral_eq hf h1 hm D.frame φ ht hsclosed hs.2.le]
  change _ - (∫ l in r..t, H l (Z r)) =
    (∫ l in s..r, H l (Z r)) + (_ - ∫ l in s..t, H l (Z r))
  rw [← hsplit]
  ring

end RieszChaos.ProofsB
