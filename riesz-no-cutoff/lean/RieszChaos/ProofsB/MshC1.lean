module

public import RieszChaos.ProofsB.MshPair
public import RieszChaos.ProofsB.MicLagTri
public import RieszChaos.ProofsB.MicLagWeak
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import RieszChaos.ProofsB.RieszFlowPotential

/-!
# `C¹` regularity in time and phase from partial derivatives (`MshC1`)

* `msh_c1_of_partials`: a function `P` on `I × E` with a derivative `D` in the time variable
  (within `I`, at every point, end points included) and a spatial derivative `G` jointly continuous
  on `I × E` is `C¹` on `I × E`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics
open RieszChaos

namespace RieszChaos.ProofsB

/-- A function with a jointly continuous time-derivative `D` (within `I`) and a jointly continuous
phase derivative `G` on `I × E` is `C¹` on `I × E`. -/
theorem msh_c1_of_partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {P : ℝ × E → ℝ} {D : ℝ × E → ℝ}
    {G : ℝ × E → E →L[ℝ] ℝ}
    (hD : ContinuousOn D (I ×ˢ univ)) (hG : ContinuousOn G (I ×ˢ univ))
    (hdt : ∀ s ∈ I, ∀ w : E, HasDerivWithinAt (fun r => P (r, w)) (D (s, w)) I s)
    (hsp : ∀ s ∈ I, ∀ w : E, HasFDerivAt (fun y => P (s, y)) (G (s, w)) w) :
    ContDiffOn ℝ 1 P (I ×ˢ univ) := by
  set S : Set (ℝ × E) := I ×ˢ univ with hS
  let L : ℝ × E → (ℝ × E →L[ℝ] ℝ) := fun x =>
    D x • ContinuousLinearMap.fst ℝ ℝ E + (G x).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hLc : ContinuousOn L S :=
    (hD.smul continuousOn_const).add (hG.clm_comp continuousOn_const)
  have hL : ∀ x ∈ S, HasFDerivWithinAt P (L x) S x := by
    rintro ⟨s, w⟩ hx
    have hs : s ∈ I := hx.1
    have hτ : Tendsto (fun x : ℝ × E => x.1) (𝓝[S] (s, w)) (𝓝[I] s) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall (fun x hx => hx.1)
    -- time piece: `P(s',w) - P(s,w) - D (s'-s) = o(s'-s)`
    have hTA := hasDerivWithinAt_iff_isLittleO.1 (hdt s hs w)
    have hA : ∀ c : ℝ, 0 < c → ∀ᶠ x in 𝓝[S] (s, w),
        ‖P (x.1, w) - P (s, w) - (x.1 - s) * D (s, w)‖ ≤ c * ‖x.1 - s‖ := by
      intro c hc
      have h1 := hτ.eventually (hTA.bound hc)
      filter_upwards [h1] with x hx
      simpa [smul_eq_mul] using hx
    -- spatial piece: mean value inequality on a ball, using joint continuity of `G`
    have hB : ∀ c : ℝ, 0 < c → ∀ᶠ x in 𝓝[S] (s, w),
        ‖P (x.1, x.2) - P (x.1, w) - G (s, w) (x.2 - w)‖ ≤ c * ‖x.2 - w‖ := by
      intro c hc
      have hGc : ContinuousWithinAt G S (s, w) := hG.continuousWithinAt ⟨hs, mem_univ _⟩
      obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousWithinAt_iff.1 hGc c hc
      have hev : ∀ᶠ x in 𝓝[S] (s, w), dist x (s, w) < δ / 2 :=
        nhdsWithin_le_nhds (Metric.eventually_nhds_iff.2 ⟨δ / 2, by linarith, fun y hy => hy⟩)
      filter_upwards [hev, self_mem_nhdsWithin] with x hxd hxS
      have hx1 : x.1 ∈ I := hxS.1
      rw [Prod.dist_eq, max_lt_iff] at hxd
      obtain ⟨h1, h2⟩ := hxd
      have hxn : ‖x.2 - w‖ < δ / 2 := by rw [← dist_eq_norm]; exact h2
      have hφ : ∀ ξ ∈ Metric.closedBall w ‖x.2 - w‖,
          HasFDerivWithinAt (fun y => P (x.1, y) - G (s, w) y)
            (G (x.1, ξ) - G (s, w)) (Metric.closedBall w ‖x.2 - w‖) ξ := by
        intro ξ _
        exact ((hsp x.1 hx1 ξ).sub (G (s, w)).hasFDerivAt).hasFDerivWithinAt
      have hbd : ∀ ξ ∈ Metric.closedBall w ‖x.2 - w‖, ‖G (x.1, ξ) - G (s, w)‖ ≤ c := by
        intro ξ hξ
        have hξw : dist ξ w ≤ ‖x.2 - w‖ := Metric.mem_closedBall.1 hξ
        have hdist : dist (x.1, ξ) (s, w) < δ := by
          rw [Prod.dist_eq]
          exact max_lt (by linarith) (by linarith)
        have := @hGδ (x.1, ξ) ⟨hx1, mem_univ _⟩ hdist
        rw [dist_eq_norm] at this
        exact this.le
      have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hφ hbd
        (convex_closedBall w _) (Metric.mem_closedBall_self (norm_nonneg _))
        (Metric.mem_closedBall.2 (le_of_eq (dist_eq_norm _ _)))
      have e : P (x.1, x.2) - P (x.1, w) - G (s, w) (x.2 - w) =
          (P (x.1, x.2) - G (s, w) x.2) - (P (x.1, w) - G (s, w) w) := by
        rw [map_sub]; ring
      rw [e]
      exact hmv
    have hfin : ∀ c : ℝ, 0 < c → ∀ᶠ x in 𝓝[S] (s, w),
        ‖P x - P (s, w) - L (s, w) (x - (s, w))‖ ≤ c * ‖x - (s, w)‖ := by
      intro c hc
      filter_upwards [hA (c / 2) (by linarith), hB (c / 2) (by linarith)] with x h1 h2
      have key : P x - P (s, w) - L (s, w) (x - (s, w)) =
          (P (x.1, w) - P (s, w) - (x.1 - s) * D (s, w)) +
            (P (x.1, x.2) - P (x.1, w) - G (s, w) (x.2 - w)) := by
        simp [L, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [key]
      have hn1 : ‖x.1 - s‖ ≤ ‖x - (s, w)‖ := by
        have := norm_fst_le (x - (s, w))
        simpa using this
      have hn2 : ‖x.2 - w‖ ≤ ‖x - (s, w)‖ := by
        have := norm_snd_le (x - (s, w))
        simpa using this
      have hsum := norm_add_le (P (x.1, w) - P (s, w) - (x.1 - s) * D (s, w))
        (P (x.1, x.2) - P (x.1, w) - G (s, w) (x.2 - w))
      have hnn := norm_nonneg (x - (s, w))
      nlinarith [hsum, h1, h2, hn1, hn2, hnn]
    exact hasFDerivWithinAt_iff_isLittleO.2 (isLittleO_iff.2 hfin)
  have hS' : UniqueDiffOn ℝ S := hI.prod uniqueDiffOn_univ
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) hS').2
    ⟨fun h => by simp at h, L, contDiffOn_zero.2 hLc, hL⟩

/-- Joint continuity of the Vlasov field `(t, z) ↦ V_t z` on `I × Phase`. -/
lemma msh_vlasovField_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) :
    ContinuousOn (fun p : ℝ × Phase => vlasovField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  have hr := rieszField_continuousOn hα hbase.toC2
  have hpos : Continuous (fun p : ℝ × Phase => ((p.1, position p.2) : ℝ × Pos)) := by
    unfold position; fun_prop
  have h2 : ContinuousOn (fun p : ℝ × Phase => rieszField α f p.1 (position p.2))
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    hr.comp hpos.continuousOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  have h1 : Continuous (fun p : ℝ × Phase => velocity p.2) := by
    unfold velocity; fun_prop
  unfold vlasovField
  exact (h1.continuousOn).prodMk h2

/-- The drift `D₀` is jointly continuous on `I × Phase²`. -/
lemma msh_micTriDrift_continuousOn {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {β : ℝ → Phase → Phase → ℝ}
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))) :
    ContinuousOn (fun q : ℝ × (Phase × Phase) => micTriDrift T h β Φ q.1 q.2.1 q.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hΦ := msh_Phi3_continuousOn hframe
  have hc : Continuous (fun k : (ℝ × (Phase × Phase)) × ℝ => micClamp T (k.1.1 + k.2)) :=
    (micClamp_continuous T).comp (continuous_fst.comp continuous_fst |>.add continuous_snd)
  have hcs : Continuous (fun k : (ℝ × (Phase × Phase)) × ℝ => micClamp T k.1.1) :=
    (micClamp_continuous T).comp (continuous_fst.comp continuous_fst)
  have hΦ1 : Continuous (fun k : (ℝ × (Phase × Phase)) × ℝ =>
      Φ (micClamp T (k.1.1 + k.2)) (micClamp T k.1.1) k.1.2.1) :=
    hΦ.comp_continuous (f := fun k : (ℝ × (Phase × Phase)) × ℝ =>
      ((micClamp T (k.1.1 + k.2), micClamp T k.1.1, k.1.2.1) : ℝ × ℝ × Phase))
      (hc.prodMk (hcs.prodMk (by fun_prop)))
      (fun k => ⟨micClamp_mem hT _, micClamp_mem hT _, mem_univ _⟩)
  have hΦ2 : Continuous (fun k : (ℝ × (Phase × Phase)) × ℝ =>
      Φ (micClamp T (k.1.1 + k.2)) (micClamp T k.1.1) k.1.2.2) :=
    hΦ.comp_continuous (f := fun k : (ℝ × (Phase × Phase)) × ℝ =>
      ((micClamp T (k.1.1 + k.2), micClamp T k.1.1, k.1.2.2) : ℝ × ℝ × Phase))
      (hc.prodMk (hcs.prodMk (by fun_prop)))
      (fun k => ⟨micClamp_mem hT _, micClamp_mem hT _, mem_univ _⟩)
  have hB : Continuous (fun k : (ℝ × (Phase × Phase)) × ℝ =>
      β (micClamp T (k.1.1 + k.2)) (Φ (micClamp T (k.1.1 + k.2)) (micClamp T k.1.1) k.1.2.1)
        (Φ (micClamp T (k.1.1 + k.2)) (micClamp T k.1.1) k.1.2.2)) :=
    hβc.comp_continuous (f := fun k : (ℝ × (Phase × Phase)) × ℝ =>
      ((micClamp T (k.1.1 + k.2), (Φ (micClamp T (k.1.1 + k.2)) (micClamp T k.1.1) k.1.2.1,
        Φ (micClamp T (k.1.1 + k.2)) (micClamp T k.1.1) k.1.2.2)) : ℝ × Phase × Phase))
      (hc.prodMk (hΦ1.prodMk hΦ2))
      (fun k => ⟨micClamp_mem hT _, mem_univ _⟩)
  have hint : Continuous (fun q : ℝ × (Phase × Phase) => ∫ u in (0 : ℝ)..h,
      β (micClamp T (q.1 + u)) (Φ (micClamp T (q.1 + u)) (micClamp T q.1) q.2.1)
        (Φ (micClamp T (q.1 + u)) (micClamp T q.1) q.2.2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (q : ℝ × (Phase × Phase)) (u : ℝ) =>
      β (micClamp T (q.1 + u)) (Φ (micClamp T (q.1 + u)) (micClamp T q.1) q.2.1)
        (Φ (micClamp T (q.1 + u)) (micClamp T q.1) q.2.2)) hB 0 h
  have hbeta : Continuous (fun q : ℝ × (Phase × Phase) => β (micClamp T q.1) q.2.1 q.2.2) :=
    hβc.comp_continuous (f := fun q : ℝ × (Phase × Phase) =>
      ((micClamp T q.1, q.2.1, q.2.2) : ℝ × Phase × Phase))
      (((micClamp_continuous T).comp continuous_fst).prodMk
        ((by fun_prop : Continuous fun q : ℝ × (Phase × Phase) => q.2.1).prodMk
          (by fun_prop : Continuous fun q : ℝ × (Phase × Phase) => q.2.2)))
      (fun q => ⟨micClamp_mem hT _, mem_univ _⟩)
  have hQ : Continuous (fun q : ℝ × (Phase × Phase) =>
      h⁻¹ * (∫ u in (0 : ℝ)..h, β (micClamp T (q.1 + u)) (Φ (micClamp T (q.1 + u)) (micClamp T q.1) q.2.1)
        (Φ (micClamp T (q.1 + u)) (micClamp T q.1) q.2.2)) - β (micClamp T q.1) q.2.1 q.2.2) :=
    (continuous_const.mul hint).sub hbeta
  refine hQ.continuousOn.congr (fun q hq => ?_)
  have hs : q.1 ∈ profileTimeInterval T := hq.1
  simp only [micTriDrift, micClamp_of_mem hs]


/-- Step 1: the time derivative of `r ↦ P_r w` within `I` at every `s ∈ I` (end points included),
equal to `D₀ s w - D_w P_s w (V_s w)`. -/
lemma msh_micTri_hasDerivWithinAt_time {α T h : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) (hh : 0 < h)
    {β : ℝ → Phase → Phase → ℝ}
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => β t q.1 q.2) w)
    (hβpg : ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => β w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (w : Phase × Phase) :
    HasDerivWithinAt (fun r => micTriKernel T h β Φ r w.1 w.2)
      (micTriDrift T h β Φ s w.1 w.2 - fderiv ℝ (fun y : Phase × Phase =>
        micTriKernel T h β Φ s y.1 y.2) w (vlasovField α f s w.1, vlasovField α f s w.2))
      (profileTimeInterval T) s := by
  obtain ⟨z, z'⟩ := w
  have hz : HasDerivWithinAt (fun r => Φ r s z) (vlasovField α f s z) (profileTimeInterval T) s := by
    have := hframe.characteristics.deriv s hs s hs z
    rwa [hframe.characteristics.identity s hs z] at this
  have hz' : HasDerivWithinAt (fun r => Φ r s z') (vlasovField α f s z') (profileTimeInterval T) s := by
    have := hframe.characteristics.deriv s hs s hs z'
    rwa [hframe.characteristics.identity s hs z'] at this
  have ha : HasDerivWithinAt (fun r => (Φ r s z, Φ r s z'))
      (vlasovField α f s z, vlasovField α f s z') (profileTimeInterval T) s := hz.prodMk hz'
  have hb : HasDerivWithinAt (fun _ : ℝ => (z, z')) (0 : Phase × Phase) (profileTimeInterval T) s :=
    hasDerivWithinAt_const _ _ _
  have ha0 : (Φ s s z, Φ s s z') = (z, z') := by
    simp [hframe.characteristics.identity s hs]
  have hG : ∀ r ∈ profileTimeInterval T, ∀ q : Phase × Phase,
      DifferentiableAt ℝ (fun y : Phase × Phase => micTriKernel T h β Φ r y.1 y.2) q :=
    fun r hr q => msh_micTri_differentiableAt hT hframe hh hβc hβd hβpg hr q
  have hcont : ContinuousWithinAt (fun q : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun y : Phase × Phase => micTriKernel T h β Φ q.1 y.1 y.2) q.2)
      (profileTimeInterval T ×ˢ univ) (s, (z, z')) :=
    (msh_micTri_fderiv_continuousOn hT hframe hh hβc hβd hβpg).continuousWithinAt ⟨hs, mem_univ _⟩
  have key := mic_mv_hasDerivWithinAt (G := fun r q => micTriKernel T h β Φ r q.1 q.2) hs hG hcont
    ha hb ha0 rfl
  have hA := mic_tri_hasDerivWithinAt hT hframe hh hβc hs z z'
  have hfull := hA.sub key
  have hfun : (fun r => micTriKernel T h β Φ r z z') = fun r =>
      micTriKernel T h β Φ r (Φ r s z) (Φ r s z') -
        (micTriKernel T h β Φ r (Φ r s z) (Φ r s z') - micTriKernel T h β Φ r z z') := by
    funext r; ring
  show HasDerivWithinAt (fun r => micTriKernel T h β Φ r z z') _ _ _
  rw [hfun]
  convert hfull using 1
  simp

/-- The triangular average `P_r w = micTriKernel T h β Φ r w.1 w.2` is `C¹` jointly in
`(r, w) ∈ [0, T+1] × Phase²`. -/
theorem msh_micTri_contDiffOn {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hh : 0 < h) {β : ℝ → Phase → Phase → ℝ}
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => β t q.1 q.2) w)
    (hβpg : ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => β w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))) :
    ContDiffOn ℝ 1 (fun q : ℝ × (Phase × Phase) => micTriKernel T h β Φ q.1 q.2.1 q.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hT : 0 < T := hbase.hT
  have hI : UniqueDiffOn ℝ (profileTimeInterval T) := uniqueDiffOn_Icc (by linarith)
  have hG := msh_micTri_fderiv_continuousOn hT hframe hh hβc hβd hβpg
  have hV1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => vlasovField α f q.1 q.2.1)
      (profileTimeInterval T ×ˢ univ) :=
    (msh_vlasovField_continuousOn hα hbase).comp
      (f := fun q : ℝ × (Phase × Phase) => (q.1, q.2.1))
      (by fun_prop : Continuous fun q : ℝ × (Phase × Phase) => (q.1, q.2.1)).continuousOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hV2 : ContinuousOn (fun q : ℝ × (Phase × Phase) => vlasovField α f q.1 q.2.2)
      (profileTimeInterval T ×ˢ univ) :=
    (msh_vlasovField_continuousOn hα hbase).comp
      (f := fun q : ℝ × (Phase × Phase) => (q.1, q.2.2))
      (by fun_prop : Continuous fun q : ℝ × (Phase × Phase) => (q.1, q.2.2)).continuousOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hD : ContinuousOn (fun q : ℝ × (Phase × Phase) => micTriDrift T h β Φ q.1 q.2.1 q.2.2 -
      fderiv ℝ (fun y : Phase × Phase => micTriKernel T h β Φ q.1 y.1 y.2) q.2
        (vlasovField α f q.1 q.2.1, vlasovField α f q.1 q.2.2))
      (profileTimeInterval T ×ˢ univ) :=
    (msh_micTriDrift_continuousOn hT hframe hβc).sub (hG.clm_apply (hV1.prodMk hV2))
  refine msh_c1_of_partials hI hD hG (fun s hs w => msh_micTri_hasDerivWithinAt_time hT hframe hh
    hβc hβd hβpg hs w) (fun s hs w => ?_)
  exact (msh_micTri_differentiableAt hT hframe hh hβc hβd hβpg hs w).hasFDerivAt


end RieszChaos.ProofsB
