module

public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.ProofsB.MicLagTri
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Regularity of the characteristic flow in space and time (`MshPairPhi`)

For a Vlasov frame `Φ` (`IsVlasovFrame`) and times `t, s` in `[0,T+1]`:

* `Φ t s = Φ t 0 ∘ Φ 0 s` (composition), so `z ↦ Φ t s z` is `C¹` on `Phase`;
* the spatial derivative `fderiv (z ↦ Φ t s z) a` is jointly continuous in `(t,s,a)`;
* `(t,s,a) ↦ Φ t s a` is jointly continuous on `[0,T+1]² × Phase`.

The slice derivative of a `C¹` map on `I × univ` in the phase variable is the within
derivative composed with the inclusion, and it is jointly continuous.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The slice derivative of a `C¹` map `F : ℝ × Phase → Phase` on `I × univ`, in the phase
variable, is jointly continuous on `I × univ`. -/
lemma msh_slice_fderiv_contOn {I : Set ℝ} {F : ℝ × Phase → Phase}
    (hU : UniqueDiffOn ℝ (I ×ˢ (univ : Set Phase))) (hF : ContDiffOn ℝ 1 F (I ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × Phase => fderiv ℝ (fun y : Phase => F (q.1, y)) q.2)
      (I ×ˢ univ) := by
  set L : Phase →L[ℝ] (ℝ × Phase) := (0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)
    with hL
  have hd : ContinuousOn (fun q => fderivWithin ℝ F (I ×ˢ univ) q) (I ×ˢ univ) :=
    hF.continuousOn_fderivWithin hU le_rfl
  have hslice : ∀ q ∈ I ×ˢ (univ : Set Phase), fderiv ℝ (fun y : Phase => F (q.1, y)) q.2 =
      (fderivWithin ℝ F (I ×ˢ univ) q).comp L := by
    intro q hq
    have h1 : HasFDerivWithinAt F (fderivWithin ℝ F (I ×ˢ univ) q) (I ×ˢ univ) q :=
      (hF.differentiableOn (by norm_num) q hq).hasFDerivWithinAt
    have hc : HasFDerivAt (fun _ : Phase => q.1) (0 : Phase →L[ℝ] ℝ) q.2 :=
      hasFDerivAt_const _ _
    have hi : HasFDerivAt (fun y : Phase => y) (ContinuousLinearMap.id ℝ Phase) q.2 :=
      hasFDerivAt_id _
    have h2 : HasFDerivAt (fun y : Phase => ((q.1, y) : ℝ × Phase)) L q.2 := hc.prodMk hi
    have h3 := h1.comp q.2 (h2.hasFDerivWithinAt (s := (univ : Set Phase)))
      (fun y _ => (⟨hq.1, mem_univ y⟩ : (q.1, y) ∈ I ×ˢ (univ : Set Phase)))
    exact (hasFDerivWithinAt_univ.1 h3).fderiv
  exact (ContinuousOn.clm_comp hd continuousOn_const).congr hslice

/-- `z ↦ Φ t 0 z` is `C¹` for `t ∈ [0,T+1]`. -/
lemma msh_fwd_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun y : Phase => Φ t 0 y) := by
  have h := hframe.characteristics.contDiffOn.comp
    (f := fun y : Phase => ((t, y) : ℝ × Phase)) (s := univ)
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨ht, mem_univ _⟩)
  exact contDiffOn_univ.1 h

/-- `z ↦ Φ 0 s z` is `C¹` for `s ∈ [0,T+1]`. -/
lemma msh_bwd_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun y : Phase => Φ 0 s y) := by
  have h := hframe.characteristics.contDiffOn_backward.comp
    (f := fun y : Phase => ((s, y) : ℝ × Phase)) (s := univ)
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨hs, mem_univ _⟩)
  exact contDiffOn_univ.1 h

/-- The two-time flow `z ↦ Φ t s z` is `C¹` for `t, s ∈ [0,T+1]`. -/
lemma msh_Phi_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t s : ℝ} (ht : t ∈ profileTimeInterval T)
    (hs : s ∈ profileTimeInterval T) : ContDiff ℝ 1 (fun z : Phase => Φ t s z) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have hfun : (fun z : Phase => Φ t s z) = fun z => Φ t 0 (Φ 0 s z) :=
    funext fun z => (hframe.characteristics.composition t ht 0 h0 s hs z).symm
  rw [hfun]
  exact (msh_fwd_contDiff hframe ht).comp (msh_bwd_contDiff hframe hs)

/-- Joint continuity of `(t,s,a) ↦ Φ t s a` on `[0,T+1]² × Phase`. -/
lemma msh_Phi3_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) :
    ContinuousOn (fun q : ℝ × ℝ × Phase => Φ q.1 q.2.1 q.2.2)
      (profileTimeInterval T ×ˢ profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  have hA := hframe.characteristics.contDiffOn.continuousOn
  have hB := hframe.characteristics.contDiffOn_backward.continuousOn
  have hMB : ContinuousOn (fun q : ℝ × ℝ × Phase => ((q.1, Φ 0 q.2.1 q.2.2) : ℝ × Phase))
      (profileTimeInterval T ×ˢ profileTimeInterval T ×ˢ (univ : Set Phase)) := by
    refine ContinuousOn.prodMk continuousOn_fst ?_
    exact hB.comp (f := fun q : ℝ × ℝ × Phase => ((q.2.1, q.2.2) : ℝ × Phase))
      (continuous_fst.comp continuous_snd |>.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.2.1, mem_univ _⟩)
  have hcomp := hA.comp hMB (fun q hq => ⟨hq.1, mem_univ _⟩)
  refine hcomp.congr fun q hq => ?_
  exact (hframe.characteristics.composition q.1 hq.1 0
    ⟨le_rfl, by linarith [hq.2.1.1, hq.2.1.2]⟩ q.2.1 hq.2.1 q.2.2).symm

/-- Unique differentiability of `[0,T+1] × Phase`. -/
lemma msh_uniqueDiff_profile {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
  UniqueDiffOn.prod (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) uniqueDiffOn_univ

/-- The spatial derivative of the two-time flow is the composition of the forward and backward
derivatives: `D_z Φ_{t,s}(a) = D_y Φ_{t,0}(Φ_{0,s} a) ∘ D_z Φ_{0,s}(a)`. -/
lemma msh_Phi_fderiv_formula {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t s : ℝ} (ht : t ∈ profileTimeInterval T)
    (hs : s ∈ profileTimeInterval T) (a : Phase) :
    fderiv ℝ (fun z : Phase => Φ t s z) a =
      (fderiv ℝ (fun y : Phase => Φ t 0 y) (Φ 0 s a)).comp (fderiv ℝ (fun z : Phase => Φ 0 s z) a) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have hfun : (fun z : Phase => Φ t s z) = (fun y : Phase => Φ t 0 y) ∘ (fun z : Phase => Φ 0 s z) :=
    funext fun z => (hframe.characteristics.composition t ht 0 h0 s hs z).symm
  rw [hfun]
  exact fderiv_comp a ((msh_fwd_contDiff hframe ht).differentiable (by norm_num) _)
    ((msh_bwd_contDiff hframe hs).differentiable (by norm_num) a)

/-- Joint continuity of the spatial derivative of the two-time flow in `(t,s,a)`. -/
lemma msh_Phi_fderiv_cont3 {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) (hT : 0 < T) :
    ContinuousOn (fun q : ℝ × ℝ × Phase => fderiv ℝ (fun z : Phase => Φ q.1 q.2.1 z) q.2.2)
      (profileTimeInterval T ×ˢ profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  have hA := msh_slice_fderiv_contOn (msh_uniqueDiff_profile hT)
    (F := fun p : ℝ × Phase => Φ p.1 0 p.2) hframe.characteristics.contDiffOn
  have hB := msh_slice_fderiv_contOn (msh_uniqueDiff_profile hT)
    (F := fun p : ℝ × Phase => Φ 0 p.1 p.2) hframe.characteristics.contDiffOn_backward
  have hBc : ContinuousOn (fun q : ℝ × ℝ × Phase => Φ 0 q.2.1 q.2.2)
      (profileTimeInterval T ×ˢ profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    hframe.characteristics.contDiffOn_backward.continuousOn.comp
      (f := fun q : ℝ × ℝ × Phase => ((q.2.1, q.2.2) : ℝ × Phase))
      (by fun_prop : Continuous fun q : ℝ × ℝ × Phase => ((q.2.1, q.2.2) : ℝ × Phase)).continuousOn
      (fun q hq => ⟨hq.2.1, mem_univ _⟩)
  have hMA : ContinuousOn (fun q : ℝ × ℝ × Phase => ((q.1, Φ 0 q.2.1 q.2.2) : ℝ × Phase))
      (profileTimeInterval T ×ˢ profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    ContinuousOn.prodMk continuous_fst.continuousOn hBc
  have hMB : ContinuousOn (fun q : ℝ × ℝ × Phase => ((q.2.1, q.2.2) : ℝ × Phase))
      (profileTimeInterval T ×ˢ profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    (by fun_prop : Continuous fun q : ℝ × ℝ × Phase => ((q.2.1, q.2.2) : ℝ × Phase)).continuousOn
  have hAq : ContinuousOn (fun q : ℝ × ℝ × Phase =>
      fderiv ℝ (fun y : Phase => Φ q.1 0 y) (Φ 0 q.2.1 q.2.2))
      (profileTimeInterval T ×ˢ profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    hA.comp hMA (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hBq : ContinuousOn (fun q : ℝ × ℝ × Phase => fderiv ℝ (fun y : Phase => Φ 0 q.2.1 y) q.2.2)
      (profileTimeInterval T ×ˢ profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    hB.comp hMB (fun q hq => ⟨hq.2.1, mem_univ _⟩)
  refine (hAq.clm_comp hBq).congr fun q hq => ?_
  exact msh_Phi_fderiv_formula hframe hq.1 hq.2.1 q.2.2

end RieszChaos.ProofsB
