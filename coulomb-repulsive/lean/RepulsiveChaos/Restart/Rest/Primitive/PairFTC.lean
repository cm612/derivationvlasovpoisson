module
public import RepulsiveChaos.Restart.Rest.Primitive.PrimitiveRegularity

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

set_option maxHeartbeats 1500000 in
/-- IP1, exact transported primitive identity integrated along the
reference path. Both primitive and derivative are integrable on the
whole closed physical interval. -/
theorem transported_primitive_ftc {T pad Cdata cdata : ℝ}
    {f : ℝ→Phase→ℝ} (hf : RepulsiveData T pad Cdata cdata f)
    {φ : ℝ→ℝ→Phase→Phase} (hφ : TransportsReference T pad f φ)
    (K : Pos→Pos) (hc : Continuous K) (ho : ∀ x,K (-x) = -K x)
    (M : ℝ) (hM : 0≤M) (hKb : ∀ x,‖K x‖≤M)
    (N : ℕ) (τ : ℝ) (hτ : 0<τ)
    (hWin : ∀ t∈Icc 0 T,averagingWindow T pad τ t)
    (a b : ℝ) (ha : a∈Icc 0 T) (hb : b∈Icc a T) (z z' : Phase) :
    charge N * ∫ u in a..b,centredScore f K u (φ u a z) (φ u a z')=
      (∫ u in a..b,primitiveB f φ K N τ u (φ u a z) (φ u a z'))-
      (primitiveP f φ K N τ b (φ b a z) (φ b a z')-primitiveP f φ K N τ a z z') := by
  let F := fun u=>centredScore f K u (φ u a z) (φ u a z')
  let P := fun u=>primitiveP f φ K N τ u (φ u a z) (φ u a z')
  let B := fun u=>primitiveB f φ K N τ u (φ u a z) (φ u a z')
  have htime (u : ℝ) (hu : u∈Icc a b) : u∈Icc 0 T := ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
  have hw (u : ℝ) (hu : u∈Icc a b) : u∈paddedWindow T pad := stop_padded hf (htime u hu)
  have hpath (w : Phase) : ContinuousOn (fun u => φ u a w) (Icc a b) :=
    hφ.1.joint_continuous.comp ((continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn)
      (fun u hu=>⟨hw u hu,stop_padded hf ha,mem_univ _⟩)
  have hmap : ContinuousOn (fun u : ℝ=>(u,φ u a z,φ u a z')) (Icc a b) :=
    continuousOn_id.prodMk ((hpath z).prodMk (hpath z'))
  have hFc : ContinuousOn F (Icc a b) :=
    pair_observable_along (paddedWindow T pad) (centredScore f K)
      (tp_centredScore_jointCont (K:=K) hf hc ho hKb hM) (fun u=>φ u a z) (fun u=>φ u a z') (hpath z) (hpath z') hw
  have hBc : ContinuousOn B (Icc a b) := by
    have hc := (outer_primitive_joint hf hφ hc ho hM hKb hτ (fun t ht=>(hWin t ht).2.1) N).2.comp_continuousOn hmap
    refine hc.congr ?_
    intro u hu
    change primitiveB f φ K N τ u (φ u a z) (φ u a z')=primitiveB f φ K N τ (tpClamp T u) (φ u a z) (φ u a z')
    rw [tpClamp_of_mem (htime u hu)]
  have hFi : IntervalIntegrable F volume a b := by rw [← uIcc_of_le hb.1] at hFc;exact hFc.intervalIntegrable
  have hBi : IntervalIntegrable B volume a b := by rw [← uIcc_of_le hb.1] at hBc;exact hBc.intervalIntegrable
  have hder (u : ℝ) (hu : u∈Icc a b) : HasDerivAt P (-charge N*F u+B u) u := by
    have h := (primitive_transport hf hφ K hc ho ⟨M,hM,hKb⟩ N τ u (hWin u (htime u hu))).2
      (φ u a z) (φ u a z')
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (hw u hu).1 (hw u hu).2] with v hv
    change P v=primitiveP f φ K N τ v (φ v u (φ u a z)) (φ v u (φ u a z'))
    unfold P
    rw [hφ.1.comp v hv u (hw u hu) a (stop_padded hf ha),hφ.1.comp v hv u (hw u hu) a (stop_padded hf ha)]
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu=>hder u (by simpa only [uIcc_of_le hb.1] using hu))
    ((hFi.const_mul (-charge N)).add hBi)
  rw [intervalIntegral.integral_add (hFi.const_mul _) hBi,intervalIntegral.integral_const_mul] at hI
  have hPa : P a=primitiveP f φ K N τ a z z' := by unfold P;rw [hφ.1.self a (stop_padded hf ha),hφ.1.self a (stop_padded hf ha)]
  change charge N*(∫ u in a..b,F u)=(∫ u in a..b,B u)-(P b-primitiveP f φ K N τ a z z')
  rw [← hPa]
  linarith only [hI]

theorem pair_primitive_ftc (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → ∀ z z' : Phase,
      charge N * ∫ u in a..b, centredScore f (nearForce χ δ σ N) u (φ u a z) (φ u a z') =
        (∫ u in a..b, primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u (φ u a z) (φ u a z')) -
          (primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) b (φ b a z) (φ b a z') -
            primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) a z z'):= by
  by_cases hp : 0<pad
  swap
  · exact ⟨0,fun N hn hn2 f hf=>(hp hf.pad_pos).elim⟩
  obtain ⟨N₀,hWin⟩ := avgTau_window δ T pad 1 hδ hδ' hp one_pos
  refine ⟨N₀,?_⟩
  intro N hN hN2 f hf φ hφ a b ha hb z z'
  obtain ⟨hc,ho,M,hM,hKb⟩ := nearForce_properties δ σ χ hχ N (by omega) hδ hσ (by linarith)
  exact transported_primitive_ftc hf hφ _ hc ho M hM hKb N (avgTau δ N) (by unfold avgTau;positivity)
    (hWin N hN).2.2 a b ha hb z z'

end RepulsiveChaos.RestartRest
