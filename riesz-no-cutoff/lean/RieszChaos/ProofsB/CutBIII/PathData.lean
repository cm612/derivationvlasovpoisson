module

public import RieszChaos.ProofsB.CutBIII.TailDelta
public import RieszChaos.ProofsB.CutBIII.FlowAux
public import RieszChaos.ProofsB.S10.Corrected.Transport
public import RieszChaos.ProofsB.IndependentFlowSupport
public import CoulombCutoff.Infra.VP.BoundsParts.FlowTools

/-!
# Uniform field and flow data for an arbitrary `CutTrial`

Collects the clamped-field regularity, the flow derivative/displacement
bounds and the profile-field bound in one structure.  It is built in both
branches of `CutTrial.regime` (without assuming positivity of the mixture
profile).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S10

/-! ## Field regularity -/

structure CutFieldData (D : CutTrial) where
  CE : ℝ
  hCE0 : 0 ≤ CE
  hfield : ∀ t ∈ profileTimeInterval D.T, ∀ x : Pos,
    ‖rieszField D.α D.g t x‖ ≤ CE
  hfield_cont : ContinuousOn (fun p : ℝ × Pos =>
    rieszField D.α D.g p.1 p.2) (profileTimeInterval D.T ×ˢ (Set.univ : Set Pos))
  KF : ℝ
  hKF0 : 0 ≤ KF
  hdiff : ∀ t ∈ profileTimeInterval D.T, ∀ x : Pos,
    DifferentiableAt ℝ (fun y : Pos => rieszField D.α D.g t y) x
  hderiv : ∀ t ∈ profileTimeInterval D.T, ∀ x : Pos,
    ‖fderiv ℝ (fun y : Pos => rieszField D.α D.g t y) x‖ ≤ KF
  hderiv_cont : ContinuousOn (fun p : ℝ × Pos =>
    fderiv ℝ (fun y : Pos => rieszField D.α D.g p.1 y) p.2)
    (profileTimeInterval D.T ×ˢ (Set.univ : Set Pos))

lemma cutFieldData_nonempty (D : CutTrial) : Nonempty (CutFieldData D) := by
  rcases D.regime with ⟨hFg, hbase, hreg1⟩ | ⟨hm, _⟩
  · obtain ⟨KF, hKF0, hKF⟩ :=
      RieszChaos.ProofsB.exists_rieszFieldDeriv_bound D.hα hbase.toC2
    refine ⟨
      { CE := profileFieldBound hbase
        hCE0 := profileFieldBound_nonneg hbase
        hfield := ?_
        hfield_cont := ?_
        KF := KF
        hKF0 := hKF0
        hdiff := ?_
        hderiv := ?_
        hderiv_cont := ?_ }⟩
    · intro t ht x
      exact norm_rieszField_le_profileFieldBound hbase ht x
    · exact rieszField_continuousOn D.hα hbase.toC2
    · intro t ht x
      exact (RieszChaos.ProofsB.rieszField_hasFDerivAt D.hα hbase.toC2 ht x).differentiableAt
    · intro t ht x
      rw [(RieszChaos.ProofsB.rieszField_hasFDerivAt D.hα hbase.toC2 ht x).fderiv]
      exact hKF t ht x
    · refine (RieszChaos.ProofsB.rieszFieldDeriv_continuousOn D.hα hbase.toC2).congr ?_
      intro p hp
      exact (RieszChaos.ProofsB.rieszField_hasFDerivAt D.hα hbase.toC2 hp.1 p.2).fderiv
  · let hf : FlatProfile D.α D.T D.g := flatProfile_of_cutMixture D.hT hm
    obtain ⟨CE, hCE0, hCE⟩ := zfl_exists_rieszFieldIter_bound D.hα hf 0
    obtain ⟨KF, hKF0, hKF⟩ := RieszChaos.FlatM4.exists_rieszFieldDeriv_bound D.hα hf
    refine ⟨
      { CE := CE
        hCE0 := hCE0
        hfield := ?_
        hfield_cont := ?_
        KF := KF
        hKF0 := hKF0
        hdiff := ?_
        hderiv := ?_
        hderiv_cont := ?_ }⟩
    · intro t ht x
      have h := hCE t ht x
      rwa [norm_iteratedFDeriv_zero] at h
    · exact RieszChaos.FlatM4.rieszField_continuousOn D.hα hf
    · intro t ht x
      exact (RieszChaos.FlatM4.rieszField_hasFDerivAt D.hα hf ht x).differentiableAt
    · intro t ht x
      rw [(RieszChaos.FlatM4.rieszField_hasFDerivAt D.hα hf ht x).fderiv]
      exact hKF t ht x
    · refine (RieszChaos.FlatM4.rieszFieldDeriv_continuousOn D.hα hf).congr ?_
      intro p hp
      exact (RieszChaos.FlatM4.rieszField_hasFDerivAt D.hα hf hp.1 p.2).fderiv

noncomputable def cutFieldData_of_cutTrial (D : CutTrial) : CutFieldData D :=
  Classical.choice (cutFieldData_nonempty D)

/-! ## Flow data derived from the clamped flow -/

lemma clampedField_continuous
    {α T : ℝ} {g : ℝ → Phase → ℝ} (hT : 0 < T)
    (hcont : ContinuousOn (fun p : ℝ × Pos => rieszField α g p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos))) :
    Continuous (fun p : ℝ × Pos => flowClampedRieszField α T g p.1 p.2) := by
  have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
    ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
  have hcomp := ContinuousOn.comp
    (g := fun q : ℝ × Pos => rieszField α g q.1 q.2)
    (f := fun p : ℝ × Pos => (flowClamp T p.1, p.2))
    (t := profileTimeInterval T ×ˢ (Set.univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
    hcont hmap.continuousOn (fun p _ => ⟨flowClamp_mem hT p.1, mem_univ _⟩)
  simpa [flowClampedRieszField, Function.comp_def] using continuousOn_univ.mp hcomp

lemma clampedField_fderiv_continuous
    {α T : ℝ} {g : ℝ → Phase → ℝ} (hT : 0 < T)
    (hderiv_cont : ContinuousOn (fun p : ℝ × Pos =>
      fderiv ℝ (fun y : Pos => rieszField α g p.1 y) p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos))) :
    Continuous (fun p : ℝ × Pos =>
      fderiv ℝ (fun y : Pos => flowClampedRieszField α T g p.1 y) p.2) := by
  have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
    ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
  have hfun : (fun p : ℝ × Pos =>
      fderiv ℝ (fun y : Pos => flowClampedRieszField α T g p.1 y) p.2) =
      fun p : ℝ × Pos =>
        fderiv ℝ (fun y : Pos => rieszField α g (flowClamp T p.1) y) p.2 := by
    funext p
    rfl
  rw [hfun]
  have hcomp := ContinuousOn.comp
    (g := fun q : ℝ × Pos =>
      fderiv ℝ (fun y : Pos => rieszField α g q.1 y) q.2)
    (f := fun p : ℝ × Pos => (flowClamp T p.1, p.2))
    (t := profileTimeInterval T ×ˢ (Set.univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
    hderiv_cont hmap.continuousOn (fun p _ => ⟨flowClamp_mem hT p.1, mem_univ _⟩)
  simpa [Function.comp_def] using continuousOn_univ.mp hcomp

structure CutFlowData (D : CutTrial) where
  CE : ℝ
  hCE0 : 0 ≤ CE
  hfield : ∀ t ∈ profileTimeInterval D.T, ∀ x : Pos,
    ‖rieszField D.α D.g t x‖ ≤ CE
  hfield_cont : ContinuousOn (fun p : ℝ × Pos =>
    rieszField D.α D.g p.1 p.2) (profileTimeInterval D.T ×ˢ (Set.univ : Set Pos))
  Mlip : ℝ
  hMlip0 : 0 ≤ Mlip
  hflow_lip : ∀ r ∈ profileTimeInterval D.T, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
    ∀ z z' : Phase, dist (D.flow.Φ r s z) (D.flow.Φ r s z') ≤ Mlip * dist z z'
  MF : ℝ
  hMF0 : 0 ≤ MF
  hflow_fderiv : ∀ r s : ℝ, |r - s| ≤ D.T + 2 → ∀ z : Phase,
    ‖fderiv ℝ (fun w : Phase => D.flow.Φ r s w) z‖ ≤ MF
  MD : ℝ
  hMD0 : 0 ≤ MD
  hflow_disp : ∀ t s : ℝ, |t - s| ≤ D.T + 2 → ∀ z : Phase,
    ‖D.flow.Φ t s z‖ ≤ MD * (1 + ‖z‖)

noncomputable def cutFlowData_of_cutTrial (D : CutTrial) : CutFlowData D := by
  let fd := cutFieldData_of_cutTrial D
  have hCE0 := fd.hCE0
  have hfield := fd.hfield
  have hfield_cont := fd.hfield_cont
  have hKF0 := fd.hKF0
  have hdiff := fd.hdiff
  have hderiv := fd.hderiv
  have hderiv_cont := fd.hderiv_cont
  have hT := D.hT
  have hEcont := clampedField_continuous (α := D.α) (T := D.T) (g := D.g) hT hfield_cont
  have hEDcont := clampedField_fderiv_continuous (α := D.α) (T := D.T) (g := D.g)
    hT hderiv_cont
  have hEdiff : ∀ t, Differentiable ℝ (flowClampedRieszField D.α D.T D.g t) :=
    fun t x => hdiff (flowClamp D.T t) (flowClamp_mem hT t) x
  let K : NNReal := ⟨max fd.KF 0, le_max_right _ _⟩
  have hKbound : ∀ t x, ‖fderiv ℝ (flowClampedRieszField D.α D.T D.g t) x‖ ≤ (K : ℝ) := by
    intro t x
    have h := hderiv (flowClamp D.T t) (flowClamp_mem hT t) x
    have h1 : fd.KF ≤ max fd.KF 0 := le_max_left _ _
    exact h.trans h1
  have hFc : Continuous (Function.uncurry
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g))) :=
    continuous_uncurry_vlasovField hEcont
  have hFd : ∀ t, Differentiable ℝ
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g) t) := fun t z =>
    (CoulombCutoff.hasFDerivAt_vlasovField (G := flowClampedRieszField D.α D.T D.g)
      (hEdiff t z.1).hasFDerivAt).differentiableAt
  have hDF : Continuous fun p : ℝ × Phase =>
      fderiv ℝ (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g) p.1) p.2 :=
    continuous_fderiv_vlasovField hEdiff hEDcont
  let Kv : NNReal := ⟨1 + (K : ℝ), by positivity⟩
  have hKv : ∀ t z, ‖fderiv ℝ
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g) t) z‖ ≤ (Kv : ℝ) := by
    intro t z
    have h1 := CoulombCutoff.norm_fderiv_vlasovField_le
      (G := flowClampedRieszField D.α D.T D.g) (hEdiff t) z
    have h2 := hKbound t z.1
    have h3 : (Kv : ℝ) = 1 + (K : ℝ) := rfl
    rw [h3]
    linarith
  have hF_lip : ∀ t, LipschitzWith Kv
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g) t) :=
    fun t => CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hFd hKv t
  let MF : ℝ := Real.exp ((Kv : ℝ) * (D.T + 2))
  have hMF0 : 0 ≤ MF := (Real.exp_pos _).le
  have hflow_fderiv : ∀ r s : ℝ, |r - s| ≤ D.T + 2 → ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => D.flow.Φ r s w) z‖ ≤ MF := by
    intro r s hrs z
    have hc := CoulombCutoff.flow_fderiv_continuous_bound hFc hFd hDF hKv D.clamped r s
    exact (hc.2.2 z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrs (by positivity)))
  have hflow_lip : ∀ r ∈ profileTimeInterval D.T, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ∀ z z' : Phase, dist (D.flow.Φ r s z) (D.flow.Φ r s z') ≤ MF * dist z z' := by
    intro r hr s hs z z'
    have h1 := CoulombCutoff.timedepFlow_lipschitz_in_initial hF_lip D.clamped r s z z'
    have hdist : dist (D.flow.Φ r s z) (D.flow.Φ r s z') = ‖D.flow.Φ r s z - D.flow.Φ r s z'‖ := rfl
    have hdiff : |r - s| ≤ D.T + 2 := by
      have hr0 : 0 ≤ r := hr.1
      have hr' : r ≤ D.T + 1 := hr.2
      have hs0 : 0 ≤ s := hs.1
      have hs1 : s ≤ D.T := hs.2
      rw [abs_le]
      constructor <;> linarith
    rw [hdist]
    calc ‖D.flow.Φ r s z - D.flow.Φ r s z'‖
        ≤ Real.exp ((Kv : ℝ) * |r - s|) * ‖z - z'‖ := h1
      _ ≤ Real.exp ((Kv : ℝ) * (D.T + 2)) * ‖z - z'‖ := by
          gcongr
      _ = MF * dist z z' := by rfl
  have hFval := vlasovField_clamped_norm_le (α := D.α) (T := D.T) (g := D.g)
    D.hT hCE0 hfield
  let ex := flow_disp_linear_bound (hφ := D.clamped) (CE := fd.CE)
    hCE0 hFval (L := D.T + 2) (by linarith [D.hT])
  let MD : ℝ := Classical.choose ex
  have hMD0 : 0 ≤ MD := (Classical.choose_spec ex).1
  have hMD : ∀ t s : ℝ, |t - s| ≤ D.T + 2 → ∀ z : Phase,
      ‖D.flow.Φ t s z‖ ≤ MD * (1 + ‖z‖) := (Classical.choose_spec ex).2
  refine
    { CE := fd.CE
      hCE0 := hCE0
      hfield := hfield
      hfield_cont := hfield_cont
      Mlip := MF
      hMlip0 := hMF0
      hflow_lip := hflow_lip
      MF := MF
      hMF0 := hMF0
      hflow_fderiv := hflow_fderiv
      MD := MD
      hMD0 := hMD0
      hflow_disp := hMD }

end RieszChaos.ProofsB.CutBIII
