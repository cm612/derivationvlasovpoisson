module

public import RieszChaos.ProofsB.VarSup.ProcessDysonChain
public import RieszChaos.ProofsB.FlatDyson

@[expose] public section

open Filter MeasureTheory Set RieszChaos.I1
open scoped Topology Interval

namespace RieszChaos.ProofsB

/-- Differentiating an arbitrary forced trajectory in the backward Vlasov
frame leaves only the difference between its force and the Vlasov force. -/
theorem zst_flow_deriv {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (D : LinearisedData α T f) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) T)
    (x : ℝ → Phase) (b : Pos) (hx : HasDerivAt x (velocity (x s), b) s) :
    HasDerivAt (fun r => D.Φ 0 r (x r))
      (fderiv ℝ (D.Φ 0 s) (x s) (0,b - rieszField α f s (position (x s)))) s := by
  let Φ := D.Φ
  let F (p : ℝ × Phase) := Φ 0 p.1 p.2
  let L := fderiv ℝ F (s,x s)
  let V := vlasovField α f s (x s)
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hT : s < T+1 := by linarith [hs.2]
  have hsn : profileTimeInterval T ∈ 𝓝 s := Icc_mem_nhds hs.1 hT
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1.le, hT.le⟩
  have hF : HasFDerivAt F L (s,x s) :=
    ((D.frame.characteristics.contDiffOn_backward.contDiffAt
      (prod_mem_nhds hsn univ_mem)).differentiableAt (by norm_num)).hasFDerivAt
  have hid : Φ s s (x s) = x s := D.frame.characteristics.identity s hs' (x s)
  have hΦ : HasDerivAt (fun r => Φ r s (x s)) V s := by
    have hd := (D.frame.characteristics.deriv s hs' s hs' (x s)).hasDerivAt hsn
    change HasDerivAt (fun r => Φ r s (x s)) (vlasovField α f s (Φ s s (x s))) s at hd
    rwa [hid] at hd
  have htraj : HasDerivAt (fun r => F (r, Φ r s (x s))) (L (1,V)) s :=
    hF.comp_hasDerivAt_of_eq s ((hasDerivAt_id s).prodMk hΦ)
      (show (s,x s) = (s,Φ s s (x s)) by rw [hid])
  have hconst : HasDerivAt (fun r => F (r, Φ r s (x s))) 0 s := by
    refine (hasDerivAt_const s (Φ 0 s (x s))).congr_of_eventuallyEq ?_
    filter_upwards [hsn] with r hr
    exact D.frame.characteristics.composition 0 h0 r hr s hs' (x s)
  have hzero : L (1,V) = 0 := htraj.unique hconst
  let w : Phase := (0,b - rieszField α f s (position (x s)))
  have hsplit : ((1 : ℝ), (velocity (x s), b)) = ((0 : ℝ), w) + (1,V) := by
    ext <;> simp [w, V, vlasovField]
  have hslice : fderiv ℝ (Φ 0 s) (x s) = L.comp (ContinuousLinearMap.inr ℝ ℝ Phase) :=
    (hF.comp (x s) (hasFDerivAt_prodMk_right s (x s))).fderiv
  have key : L (1,(velocity (x s), b)) = fderiv ℝ (Φ 0 s) (x s) w := by
    rw [hsplit, map_add, hzero, add_zero, hslice]
    rfl
  have hpair : HasDerivAt (fun r => (r,x r)) (1,(velocity (x s), b)) s :=
    (hasDerivAt_id s).prodMk hx
  have hcurve : HasDerivAt (fun r => Φ 0 r (x r)) (L (1,(velocity (x s), b))) s :=
    hF.comp_hasDerivAt_of_eq s hpair rfl
  rw [key] at hcurve
  exact hcurve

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
theorem zst_dyson_chain {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T) {s t : ℝ}
    (ht : t ∈ processTimeInterval T) (hs : s ∈ Ioo (0 : ℝ) t)
    (hq : ContDiff ℝ 1 (I1.dysonSol α f D.Φ φ t s))
    (x : ℝ → Phase) (b : Pos) (hx : HasDerivAt x (velocity (x s), b) s) :
    let a := fun y => I1.dysonSol α f D.Φ φ t s (D.Φ 0 s y)
    HasDerivAt (fun r => I1.dysonSol α f D.Φ φ t r (D.Φ 0 r (x r)))
      (genAct α f D.Φ s (I1.dysonSol α f D.Φ φ t s) (D.Φ 0 s (x s)) +
        fderiv ℝ a (x s) (0,b - rieszField α f s (position (x s)))) s := by
  intro a
  let Z (r : ℝ) := D.Φ 0 r (x r)
  let q := I1.dysonSol α f D.Φ φ t s
  let w : Phase := (0,b - rieszField α f s (position (x s)))
  let H (r : ℝ) (y : Phase) := genAct α f D.Φ r (I1.dysonSol α f D.Φ φ t r) y
  have hsT : s ∈ Ioo (0 : ℝ) T := ⟨hs.1, hs.2.trans_le ht.2⟩
  have hZ : HasDerivAt Z (fderiv ℝ (D.Φ 0 s) (x s) w) s := zst_flow_deriv hf D hsT x b hx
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
    (flat_dysonFullIntegrand_continuous hf h1 hm D.frame φ).comp hmap.continuousOn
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
  change I1.dysonSol α f D.Φ φ t r (Z r) = _ + I1.dysonSol α f D.Φ φ t s (Z r)
  rw [flat_dysonSol_integral_eq hf h1 hm D.frame φ ht hrT hr.2.le,
    flat_dysonSol_integral_eq hf h1 hm D.frame φ ht hsclosed hs.2.le]
  change _ - (∫ l in r..t, H l (Z r)) =
    (∫ l in s..r, H l (Z r)) + (_ - ∫ l in s..t, H l (Z r))
  rw [← hsplit]
  ring


#print axioms zst_flow_deriv
#print axioms zst_dyson_chain

end RieszChaos.ProofsB
