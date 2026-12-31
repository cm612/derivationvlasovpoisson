module

public import RieszChaos.ProofsB.MaxwellLayer.MxeK
public import RieszChaos.ProofsB.MaxwellLayer.MxeA

/-! # The repaired energy step `mxe_energy'`

The clamped energy `Wclamp` is jointly continuous in (time, configuration) because its Lagrangian
expansion is built from integrals whose integrands are continuous in the clamped time. Its transport
derivative is then the one from `mxe_transport_hasDerivWithin`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

theorem mxe_cont_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι) (g : ι → X → ℝ) :
    (∀ i ∈ s, Continuous (g i)) → Continuous fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simpa using continuous_const
  | @insert a s ha ih =>
    intro hg
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem mxe_clamp_mem {T : ℝ} (hT : 0 < T) (t : ℝ) :
    min (max t 0) (T + 1) ∈ profileTimeInterval T :=
  ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

theorem mxe_clamp_continuous (T : ℝ) : Continuous fun t : ℝ => min (max t 0) (T + 1) :=
  (continuous_id.max continuous_const).min continuous_const

theorem mxe_pos_clamp_continuous {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) (z : Phase) :
    Continuous fun t : ℝ => position (Φ (min (max t 0) (T + 1)) 0 z) :=
  (mxe_pos_continuousOn hΦ h z).comp_continuous (mxe_clamp_continuous T)
    (fun t => mxe_clamp_mem h.hT t)

theorem mxe_mean_cont_fn {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {t : X → ℝ} {x : X → Pos} (ht : Continuous t) (hx : Continuous x) :
    Continuous fun q : X => ∫ z, Y χ τ r (x q - position (Φ (min (max (t q) 0) (T + 1)) 0 z))
      ∂(vlasovMeasure f 0) := by
  haveI := mxe_prob_zero h
  have hY := (mxe_Y_contDiff hχ hτ hr hrτ).continuous
  refine continuous_of_dominated (bound := fun _ => r⁻¹) (fun q => ?_) (fun q => ?_)
    (integrable_const _) (Filter.Eventually.of_forall fun z => ?_)
  · have hm : Measurable fun z : Phase => Φ (min (max (t q) 0) (T + 1)) 0 z :=
      (hΦ.pushes_measure _ (mxe_clamp_mem h.hT (t q))).measurable
    exact (hY.measurable.comp (measurable_const.sub (measurable_fst.comp hm))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact mxe_Y_abs_le hχ hτ hr hrτ _
  · exact hY.comp (hx.sub ((mxe_pos_clamp_continuous h hΦ z).comp ht))

theorem mxe_double_cont_fn {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ)
    (hr : 0 < r) (hrτ : r ≤ τ) {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {t : X → ℝ} (ht : Continuous t) :
    Continuous fun q : X => ∫ p : Phase × Phase,
      Y χ τ r (position (Φ (min (max (t q) 0) (T + 1)) 0 p.1) -
        position (Φ (min (max (t q) 0) (T + 1)) 0 p.2))
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  haveI := mxe_prob_zero h
  have hY := (mxe_Y_contDiff hχ hτ hr hrτ).continuous
  refine continuous_of_dominated (bound := fun _ => r⁻¹) (fun q => ?_) (fun q => ?_)
    (integrable_const _) (Filter.Eventually.of_forall fun p => ?_)
  · have hm : Measurable fun z : Phase => Φ (min (max (t q) 0) (T + 1)) 0 z :=
      (hΦ.pushes_measure _ (mxe_clamp_mem h.hT (t q))).measurable
    exact (hY.measurable.comp ((measurable_fst.comp (hm.comp measurable_fst)).sub
      (measurable_fst.comp (hm.comp measurable_snd)))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact mxe_Y_abs_le hχ hτ hr hrτ _
  · exact hY.comp (((mxe_pos_clamp_continuous h hΦ p.1).comp ht).sub
      ((mxe_pos_clamp_continuous h hΦ p.2).comp ht))

/-- The Lagrangian expansion of the clamped energy, as a function of (time, configuration). -/
noncomputable def mxeE (χ : ℝ → ℝ) (τ r T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (p : ℝ × Config N) : ℝ :=
  (N : ℝ)⁻¹ *
    ((∑ i : Fin N, ∑ j : Fin N,
        if i < j then Y χ τ r (position (p.2 i) - position (p.2 j)) else 0) -
      ((N : ℝ) - 1) * ∑ i : Fin N,
        ∫ z, Y χ τ r (position (p.2 i) - position (Φ (min (max p.1 0) (T + 1)) 0 z))
          ∂(vlasovMeasure f 0) +
      (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) *
        ∫ q : Phase × Phase,
          Y χ τ r (position (Φ (min (max p.1 0) (T + 1)) 0 q.1) -
            position (Φ (min (max p.1 0) (T + 1)) 0 q.2))
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))

theorem mxeE_continuous {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) (N : ℕ) :
    Continuous (mxeE χ τ r T f Φ N) := by
  have hY := (mxe_Y_contDiff hχ hτ hr hrτ).continuous
  have hPi : ∀ i : Fin N, Continuous fun p : ℝ × Config N => position (p.2 i) :=
    fun i => continuous_fst.comp ((continuous_apply i).comp continuous_snd)
  have hPair : ∀ i j : Fin N, Continuous fun p : ℝ × Config N =>
      if i < j then Y χ τ r (position (p.2 i) - position (p.2 j)) else 0 := by
    intro i j
    by_cases hij : i < j
    · simp only [if_pos hij]
      exact hY.comp ((hPi i).sub (hPi j))
    · simp only [if_neg hij]
      exact continuous_const
  have h1 : Continuous fun p : ℝ × Config N => ∑ i : Fin N, ∑ j : Fin N,
      if i < j then Y χ τ r (position (p.2 i) - position (p.2 j)) else 0 :=
    mxe_cont_sum _ _ fun i _ => mxe_cont_sum _ _ fun j _ => hPair i j
  have h2 : Continuous fun p : ℝ × Config N => ∑ i : Fin N,
      ∫ z, Y χ τ r (position (p.2 i) - position (Φ (min (max p.1 0) (T + 1)) 0 z))
        ∂(vlasovMeasure f 0) :=
    mxe_cont_sum _ _ fun i _ =>
      mxe_mean_cont_fn hχ hτ hr hrτ h hΦ (t := Prod.fst) (x := fun p : ℝ × Config N => position (p.2 i))
        continuous_fst (hPi i)
  have h3 : Continuous fun p : ℝ × Config N => ∫ q : Phase × Phase,
      Y χ τ r (position (Φ (min (max p.1 0) (T + 1)) 0 q.1) -
        position (Φ (min (max p.1 0) (T + 1)) 0 q.2))
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    mxe_double_cont_fn hχ hτ hr hrτ h hΦ (t := Prod.fst) continuous_fst
  unfold mxeE
  exact continuous_const.mul
    ((h1.sub (continuous_const.mul h2)).add (continuous_const.mul h3))

theorem mxe_clamp_eq_mxeE {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) {N : ℕ} (p : ℝ × Config N) :
    Wclamp T f χ τ r N p.1 p.2 = mxeE χ τ r T f Φ N p := by
  unfold Wclamp mxeE
  exact mxe_W_expansion hχ hτ hr hrτ h hΦ (mxe_clamp_mem h.hT p.1) p.2

/-- The repaired energy step, with the clamped energy. -/
theorem mxe_energy' : StepEnergy' := by
  intro T f h χ hχ N S hS τ r hr hrτ
  have hτ : 0 < τ := lt_of_lt_of_le hr hrτ
  obtain ⟨Φ, hΦ⟩ := mxe_frame h
  refine ⟨?_, ?_, ?_⟩
  · have hu : Function.uncurry (Wclamp T f χ τ r N) = mxeE χ τ r T f Φ N :=
      funext fun p => mxe_clamp_eq_mxeE hχ hτ hr hrτ h hΦ p
    rw [hu]
    exact (mxeE_continuous hχ hτ hr hrτ h hΦ N).measurable
  · intro s hs Z hZ
    have hD := mxe_transport_hasDerivWithin hχ hτ hr hrτ h hΦ hS hs hZ
    have hc : HasDerivWithinAt (fun t => Wclamp T f χ τ r N t (S (t - s) Z))
        (B (N := N) f s velocity (gradient (Y χ τ r)) Z) (profileTimeInterval T) s :=
      hD.congr (fun t ht => mxe_clamp_eq T f χ τ r N ht (S (t - s) Z))
        (mxe_clamp_eq T f χ τ r N hs (S (s - s) Z))
    exact hc.differentiableWithinAt
  · intro s hs Z hZ
    have hsI : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans (by linarith [h.hT])⟩
    have hD := mxe_transport_hasDerivWithin hχ hτ hr hrτ h hΦ hS hsI hZ
    have hc : HasDerivWithinAt (fun t => Wclamp T f χ τ r N t (S (t - s) Z))
        (B (N := N) f s velocity (gradient (Y χ τ r)) Z) (profileTimeInterval T) s :=
      hD.congr (fun t ht => mxe_clamp_eq T f χ τ r N ht (S (t - s) Z))
        (mxe_clamp_eq T f χ τ r N hsI (S (s - s) Z))
    have hU : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
      uniqueDiffOn_Icc (by linarith [h.hT]) s hsI
    unfold particleTransportDerivative
    exact hc.derivWithin hU

end ProofsB.Mxw
end RieszChaos
