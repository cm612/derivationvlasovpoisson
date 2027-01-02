module

public import VPFPChaos.Tracking.H3.Close.Exchange
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.CompactOpen

/-!
# Measurability of the backward gradient and of the canonical path

The joint continuity on the slab of the velocity gradient `Gfun = ∇_v u` and the
joint a.e. measurability of the canonical solution path, used to build a measurable
representative of the H3 exponential weight.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface

namespace VPFPChaos.Tracking.H3Close

/-- Joint continuity on `[0,t] × Phase` of the velocity gradient of a backward test. -/
lemma trkH3_Backward_grad_continuousOn
    {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH3_Backward ν t E u Gfun) :
    ContinuousOn (fun p : ℝ × Phase => Gfun p.1 p.2) (Icc (0 : ℝ) t ×ˢ univ) := by
  let f : (ℝ × Pos) → Pos → ℝ := fun p v => u p.1 (p.2, v)
  let L : (ℝ × Pos) × Pos → ℝ × Phase := fun q => (q.1.1, (q.1.2, q.2))
  let R : ℝ × Phase → (ℝ × Pos) × Pos := fun p => ((p.1, p.2.1), p.2.2)
  have hL : ContDiff ℝ 2 L := by
    dsimp [L]
    fun_prop
  have hU2 : ContDiffOn ℝ 2 (fun q : ℝ × Phase => u q.1 q.2)
      (Icc (0 : ℝ) t ×ˢ (univ : Set Phase)) := hB.contDiffOn
  -- main pipeline
  have hcomp : ContDiffOn ℝ 2 (fun q : (ℝ × Pos) × Pos => u q.1.1 (q.1.2, q.2))
      ((Icc (0 : ℝ) t ×ˢ (univ : Set Pos)) ×ˢ (univ : Set Pos)) := by
    refine hU2.comp hL.contDiffOn ?_
    intro q hq
    simpa [L] using hq.1.1
  have hf : ContDiffOn ℝ 2 (Function.uncurry f)
      ((Icc (0 : ℝ) t ×ˢ (univ : Set Pos)) ×ˢ (univ : Set Pos)) := hcomp
  have hfd := hf.fderiv_right (s := Icc (0 : ℝ) t ×ˢ (univ : Set Pos))
    (u := (univ : Set Pos)) isOpen_univ (n := 1)
  -- gradient as continuous linear map of fderiv
  let G : (Pos →L[ℝ] ℝ) ≃L[ℝ] Pos :=
    (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv
  have hGcont : Continuous G := G.continuous
  have hcont_q : ContinuousOn (fun q : (ℝ × Pos) × Pos => gradient (f q.1) q.2)
      ((Icc (0 : ℝ) t ×ˢ (univ : Set Pos)) ×ˢ (univ : Set Pos)) := by
    have h1 : ContinuousOn (fun q : (ℝ × Pos) × Pos => G (fderiv ℝ (f q.1) q.2))
        ((Icc (0 : ℝ) t ×ˢ (univ : Set Pos)) ×ˢ (univ : Set Pos)) :=
      hGcont.comp_continuousOn hfd.continuousOn
    simpa [G, gradient, f] using h1
  have hR : ContDiff ℝ (⊤ : ℕ∞) R := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => p.1) := by fun_prop
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => p.2.1) := by fun_prop
    have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => p.2.2) := by fun_prop
    exact (h1.prodMk h2).prodMk h3
  have hcompR : ContinuousOn
      (fun p : ℝ × Phase => gradient (f ((p.1, p.2.1))) p.2.2)
      (Icc (0 : ℝ) t ×ˢ (univ : Set Phase)) := by
    refine hcont_q.comp hR.continuous.continuousOn ?_
    intro p hp
    exact ⟨⟨hp.1, trivial⟩, trivial⟩
  have hfun : (fun p : ℝ × Phase => Gfun p.1 p.2) =
      fun p : ℝ × Phase => gradient (f ((p.1, p.2.1))) p.2.2 := by
    funext p
    rw [hB.grad_eq]
  rw [hfun]
  convert hcompR using 1

end VPFPChaos.Tracking.H3Close

namespace VPFPChaos.Tracking.H3Close

/-- Measurability of the uncurried path evaluation `(u, path) ↦ path u`. -/
lemma trkF1_pathVal_uncurry_measurable {Tnn : ℝ≥0} :
    Measurable (Function.uncurry
      (VPFPChaos.Tracking.F1.trkF1_pathVal (Tnn := Tnn))) := by
  classical
  let X := Icc (0 : ℝ) (Tnn : ℝ)
  let Cm := C(X, Phase)
  have heval : Measurable (fun p : X × Cm => p.2 p.1) := by
    have hcont : Continuous (fun p : X × Cm => p.2 p.1) :=
      (continuous_eval (F := Cm) (X := X) (Y := Phase)).comp continuous_swap
    exact hcont.measurable
  have hsum : Measurable (Sum.elim (fun p : X × Cm => p.2 p.1)
      (fun _ : X × Unit => (0 : Phase))) :=
    Measurable.sumElim heval measurable_const
  let e : X × (Cm ⊕ Unit) ≃ᵐ (X × Cm) ⊕ (X × Unit) :=
    MeasurableEquiv.prodSumDistrib X Cm Unit
  have hcomp : Measurable (fun p : X × (Cm ⊕ Unit) =>
      Sum.elim (fun q : X × Cm => q.2 q.1)
        (fun _ : X × Unit => (0 : Phase)) (e p)) :=
    hsum.comp e.measurable
  convert hcomp using 1
  funext p
  rcases p with ⟨u, c | c⟩
  · simp [e, MeasurableEquiv.prodSumDistrib, MeasurableEquiv.prodComm,
      MeasurableEquiv.sumProdDistrib, MeasurableEquiv.sumCongr,
      VPFPChaos.Tracking.F1.trkF1_pathVal]
  · simp [e, MeasurableEquiv.prodSumDistrib, MeasurableEquiv.prodComm,
      MeasurableEquiv.sumProdDistrib, MeasurableEquiv.sumCongr,
      VPFPChaos.Tracking.F1.trkF1_pathVal]

/-- A measurable version of the canonical path, using a measurable choice of
`pathMap`. -/
noncomputable def trkH3_ZcanPathM {n : ℕ} (I : Interaction) (Tnn : ℝ≥0)
    (pm : Config n × Noise n → Fin n → CemPath Tnn)
    (ω : Config n × Noise n) (r : ℝ) : Config n :=
  fun i => if h : r ∈ Icc (0 : ℝ) (Tnn : ℝ) then
    VPFPChaos.Tracking.F1.trkF1_pathVal ⟨r, h⟩ (pm ω i) else 0

/-- Joint measurability of the measurable canonical path. -/
lemma trkH3_ZcanPathM_measurable {n : ℕ} {I : Interaction} {Tnn : ℝ≥0}
    {pm : Config n × Noise n → Fin n → CemPath Tnn} (hpm : Measurable pm) :
    Measurable (Function.uncurry (trkH3_ZcanPathM I Tnn pm)) := by
  classical
  refine measurable_pi_iff.2 fun i => ?_
  let Ω := Config n × Noise n
  let s : Set (Ω × ℝ) := {p | p.2 ∈ Icc (0 : ℝ) (Tnn : ℝ)}
  have hs : MeasurableSet s := measurableSet_Icc.preimage measurable_snd
  let F : s → Phase := fun q =>
    VPFPChaos.Tracking.F1.trkF1_pathVal ⟨q.1.2, q.2⟩
      (pm q.1.1 i)
  have hF : Measurable F := by
    have hval := trkF1_pathVal_uncurry_measurable (Tnn := Tnn)
    have hsub : Measurable (fun q : s =>
        ((⟨q.1.2, q.2⟩ : Icc (0 : ℝ) (Tnn : ℝ)), pm q.1.1 i)) := by
      refine Measurable.prodMk ?_ ?_
      · exact (measurable_snd.comp measurable_subtypeVal).subtype_mk
      · exact (measurable_pi_apply i).comp (hpm.comp
          (measurable_fst.comp measurable_subtypeVal))
    simpa [F, Function.comp_def] using hval.comp hsub
  have hd : Measurable (fun x : Ω × ℝ =>
      if hx : x ∈ s then F ⟨x, hx⟩ else (0 : Phase)) :=
    Measurable.dite (s := s) hF (g := fun _ : {x : Ω × ℝ // x ∉ s} => (0 : Phase)) measurable_const hs
  simpa [Function.uncurry, trkH3_ZcanPathM, s, F] using hd

end VPFPChaos.Tracking.H3Close
