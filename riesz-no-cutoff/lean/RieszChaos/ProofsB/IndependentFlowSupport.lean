module

public import RieszChaos.Setting.C2Profile
public import RieszChaos.Setting.Linearised
public import RieszChaos.ProofsB.RieszFlowPotential
public import CoulombCutoff.Infra.VP.LocalFlow
public import CoulombCutoff.Infra.VP.BoundsParts.StagesAux
public import CoulombCutoff.Infra.Flow.TimeDependent
public import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Existence of the independent Vlasov characteristic family

From a `StrongProfile` data set we construct a globally defined smooth
two-parameter characteristic family of the Riesz Vlasov field and verify the
`IsVlasovCharacteristicFamily` fields.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos

namespace RieszChaos.ProofsB

/-! ## Generic forward-time smoothness of a time-dependent flow -/

lemma contDiff_timedepFlow_final {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F))
    (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ (K : ℝ))
    {φ : ℝ → ℝ → E → E} (hφ : CoulombCutoff.IsTimeDepFlow F φ) (s : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × E => φ p.1 s p.2) := by
  have hLip := CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hFd hK
  have hdiff : ∀ t, Differentiable ℝ (φ t s) := fun t =>
    (CoulombCutoff.flow_fderiv_continuous_bound hFc hFd hDF hK hφ t s).1
  have hD := CoulombCutoff.continuous_fderiv_timedepFlow_final hFc hFd hDF hK hφ s
  let f₁ : ℝ → E → ℝ →L[ℝ] E := fun t x =>
    (1 : ℝ →L[ℝ] ℝ).smulRight (F t (φ t s x))
  let f₂ : ℝ → E → E →L[ℝ] E := fun t x => fderiv ℝ (φ t s) x
  have hjoinc : Continuous fun p : ℝ × E => φ p.1 s p.2 :=
    (hφ.continuous_joint hLip).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hc₁ : Continuous (Function.uncurry f₁) := by
    have h1 : Continuous fun p : ℝ × E => F p.1 (φ p.1 s p.2) :=
      hFc.comp (continuous_fst.prodMk hjoinc)
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ E 1).continuous.comp h1
  have hc₂ : Continuous (Function.uncurry f₂) := hD
  have hstrict : ∀ p : ℝ × E, HasStrictFDerivAt (fun q : ℝ × E => φ q.1 s q.2)
      ((f₁ p.1 p.2).coprod (f₂ p.1 p.2)) p := by
    intro p
    exact hasStrictFDerivAt_uncurry_coprod (f := fun t x => φ t s x)
      (f₁ := f₁) (f₂ := f₂)
      (Filter.Eventually.of_forall fun v => (hφ.deriv s v.2 v.1).hasFDerivAt)
      (Filter.Eventually.of_forall fun v => (hdiff v.1 v.2).hasFDerivAt)
      hc₁.continuousAt hc₂.continuousAt
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p => (hstrict p).hasFDerivAt.differentiableAt, ?_⟩
  have e : fderiv ℝ (fun q : ℝ × E => φ q.1 s q.2) =
      fun p : ℝ × E => (f₁ p.1 p.2).coprod (f₂ p.1 p.2) := by
    funext p
    exact (hstrict p).hasFDerivAt.fderiv
  rw [e]
  exact (ContinuousLinearMap.coprodEquivL ℝ).continuous.comp (hc₁.prodMk hc₂)

/-! ## The clamped Riesz Vlasov field -/

noncomputable def flowClamp (T t : ℝ) : ℝ := max 0 (min (T + 1) t)

lemma flowClamp_mem {T : ℝ} (hT : 0 < T) (t : ℝ) :
    flowClamp T t ∈ profileTimeInterval T := by
  constructor
  · exact le_max_left _ _
  · have h1 : min (T + 1) t ≤ T + 1 := min_le_left _ _
    have h0 : (0 : ℝ) ≤ T + 1 := by linarith
    exact max_le h0 h1

lemma flowClamp_eq_of_mem {T t : ℝ} (ht : t ∈ profileTimeInterval T) :
    flowClamp T t = t := by
  simp only [flowClamp]
  rw [min_eq_right ht.2, max_eq_right ht.1]

noncomputable def flowClampedRieszField (α T : ℝ) (f : ℝ → Phase → ℝ)
    (t : ℝ) (x : Pos) : Pos :=
  rieszField α f (flowClamp T t) x

lemma continuous_flowClamp (T : ℝ) : Continuous (flowClamp T) := by
  unfold flowClamp
  fun_prop


lemma continuous_uncurry_vlasovField {G : ℝ → Pos → Pos}
    (hG : Continuous fun p : ℝ × Pos => G p.1 p.2) :
    Continuous (Function.uncurry (CoulombCutoff.vlasovField G)) := by
  have hmap : Continuous (fun p : ℝ × Phase => (p.1, p.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have h1 : Continuous (fun p : ℝ × Phase => G p.1 p.2.1) := hG.comp hmap
  have hfun : Function.uncurry (CoulombCutoff.vlasovField G) =
      fun p : ℝ × Phase => (p.2.2, G p.1 p.2.1) := by
    funext p
    simp [Function.uncurry, CoulombCutoff.vlasovField]
  rw [hfun]
  exact continuous_snd.snd.prodMk h1

lemma continuous_fderiv_vlasovField {G : ℝ → Pos → Pos}
    (hGdiff : ∀ t, Differentiable ℝ (G t))
    (hDG : Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) :
    Continuous fun p : ℝ × Phase => fderiv ℝ (CoulombCutoff.vlasovField G p.1) p.2 := by
  have hfun : (fun p : ℝ × Phase => fderiv ℝ (CoulombCutoff.vlasovField G p.1) p.2) =
      fun p : ℝ × Phase => CoulombCutoff.vlasovLinConst +
        CoulombCutoff.vlasovLinPart (fderiv ℝ (G p.1) p.2.1) := by
    funext p
    rw [CoulombCutoff.fderiv_vlasovField_eq (hGdiff p.1)]
  rw [hfun]
  have hmap : Continuous (fun p : ℝ × Phase => (p.1, p.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have hcomp : Continuous fun p : ℝ × Phase => fderiv ℝ (G p.1) p.2.1 :=
    hDG.comp hmap
  exact continuous_const.add (CoulombCutoff.vlasovLinPart.continuous.comp hcomp)

lemma continuous_flow_joint_curried {E : Type*} [TopologicalSpace E]
    {φ : ℝ → ℝ → E → E}
    (h : Continuous fun p : ℝ × ℝ × E => φ p.1 p.2.1 p.2.2) :
    Continuous fun p : (ℝ × ℝ) × E => φ p.1.1 p.1.2 p.2 := by
  have hmap : Continuous (fun p : (ℝ × ℝ) × E => (p.1.1, (p.1.2, p.2))) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  exact h.comp hmap

/-- The characteristic representative also solves the clamped vector
field globally in time. -/
theorem cut_exists_clamped_characteristic {α T : ℝ}
    {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f) :
    ∃ Φ : ℝ → ℝ → Phase → Phase,
      IsVlasovCharacteristicFamily α T f Φ ∧
        Continuous (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2) ∧
        CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ := by
  let B : C2Profile α T f := hf.toBaseProfile.toC2
  let clampT : ℝ → ℝ := flowClamp T
  let G : ℝ → Pos → Pos := fun t x => rieszField α f (clampT t) x
  have hclamp_mem : ∀ t, clampT t ∈ profileTimeInterval T :=
    fun t => flowClamp_mem hf.hT t
  have hclamp_eq : ∀ t ∈ profileTimeInterval T, clampT t = t :=
    fun t ht => flowClamp_eq_of_mem ht
  have hGcont : Continuous (fun p : ℝ × Pos => G p.1 p.2) := by
    have hbase := rieszField_continuousOn hα B
    have hclip : Continuous clampT := continuous_flowClamp T
    have hmap : Continuous (fun p : ℝ × Pos => (clampT p.1, p.2)) :=
      (hclip.comp continuous_fst).prodMk continuous_snd
    have hcomp := ContinuousOn.comp
      (g := fun q : ℝ × Pos => rieszField α f q.1 q.2)
      (f := fun p : ℝ × Pos => (clampT p.1, p.2))
      (t := profileTimeInterval T ×ˢ (univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
      hbase hmap.continuousOn (fun p _ => ⟨hclamp_mem p.1, mem_univ _⟩)
    simpa [G, Function.comp_def] using (continuousOn_univ.mp hcomp)
  have hGderiv : ∀ (t : ℝ) (x : Pos), HasFDerivAt (G t) (rieszFieldDeriv α f (clampT t) x) x :=
    fun t x => rieszField_hasFDerivAt hα B (hclamp_mem t) x
  have hGdiff : ∀ t, Differentiable ℝ (G t) := fun t x => (hGderiv t x).differentiableAt
  have hGfderiv_cont : Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2 := by
    have hfun : (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) =
        fun p : ℝ × Pos => rieszFieldDeriv α f (clampT p.1) p.2 := by
      funext p
      exact (hGderiv p.1 p.2).fderiv
    rw [hfun]
    have hbase := rieszFieldDeriv_continuousOn hα B
    have hclip : Continuous clampT := continuous_flowClamp T
    have hmap : Continuous (fun p : ℝ × Pos => (clampT p.1, p.2)) :=
      (hclip.comp continuous_fst).prodMk continuous_snd
    have hcomp := ContinuousOn.comp
      (g := fun q : ℝ × Pos => rieszFieldDeriv α f q.1 q.2)
      (f := fun p : ℝ × Pos => (clampT p.1, p.2))
      (t := profileTimeInterval T ×ˢ (univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
      hbase hmap.continuousOn (fun p _ => ⟨hclamp_mem p.1, mem_univ _⟩)
    simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)
  obtain ⟨K, hK0, hK⟩ := exists_rieszFieldDeriv_bound hα B
  have hGfderiv_bound : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (G t) x‖ ≤ K := by
    intro t x
    rw [(hGderiv t x).fderiv]
    exact hK (clampT t) (hclamp_mem t) x
  let F : ℝ → Phase → Phase := CoulombCutoff.vlasovField G
  have hFc : Continuous (Function.uncurry F) :=
    continuous_uncurry_vlasovField (G := G) hGcont
  have hFd : ∀ t, Differentiable ℝ (F t) := fun t z =>
    (CoulombCutoff.hasFDerivAt_vlasovField (G := G) (hGdiff t z.1).hasFDerivAt).differentiableAt
  have hDF : Continuous fun p : ℝ × Phase => fderiv ℝ (F p.1) p.2 :=
    continuous_fderiv_vlasovField (G := G) hGdiff hGfderiv_cont
  let Knn : NNReal := ⟨1 + K, by linarith⟩
  have hKb : ∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F t) z‖ ≤ (Knn : ℝ) := by
    intro t z
    have h1 := CoulombCutoff.norm_fderiv_vlasovField_le (G := G) (hGdiff t) z
    have h2 := hGfderiv_bound t z.1
    have h3 : (Knn : ℝ) = 1 + K := rfl
    rw [h3]
    linarith
  have hLip : ∀ t, LipschitzWith Knn (F t) := fun t =>
    CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hFd hKb t
  obtain ⟨φ, hφ⟩ := CoulombCutoff.exists_flow_of_lipschitz_timedep hFc hLip
  have hcont_forward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ p.1 0 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    (contDiff_timedepFlow_final hFc hFd hDF hKb hφ 0).contDiffOn
  have hcont_backward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ 0 p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    (CoulombCutoff.hasFDerivAt_timedepFlow_initial hFc hFd hDF hKb hφ 0).1.contDiffOn
  have hderiv : ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      HasDerivWithinAt (fun r : ℝ => φ r s z)
        (vlasovField α f t (φ t s z)) (profileTimeInterval T) t := by
    intro t ht s hs z
    have hder := hφ.deriv s z t
    have hclamp : clampT t = t := hclamp_eq t ht
    have hval : F t (φ t s z) = vlasovField α f t (φ t s z) := by
      simp [F, CoulombCutoff.vlasovField, G, RieszChaos.vlasovField, hclamp, velocity, position]
    rw [← hval]
    exact hder.hasDerivWithinAt
  have hjoint_cont : Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) :=
    hφ.continuous_joint hLip
  have hjoint_cont' : Continuous (fun p : (ℝ × ℝ) × Phase => φ p.1.1 p.1.2 p.2) :=
    continuous_flow_joint_curried (φ := φ) hjoint_cont
  refine ⟨φ, ?_, hjoint_cont', hφ⟩
  refine
    { identity := fun s hs z => hφ.self s z
      composition := fun t ht s hs r hr z =>
        (CoulombCutoff.timedepFlow_comp hFc hLip hφ t s r z).symm
      contDiffOn := hcont_forward
      contDiffOn_backward := hcont_backward
      deriv := hderiv }


theorem exists_vlasovCharacteristicFamily_of_strongProfile {α T : ℝ}
    {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f) :
    ∃ Φ : ℝ → ℝ → Phase → Phase,
      IsVlasovCharacteristicFamily α T f Φ ∧
        Continuous (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2) := by
  obtain ⟨Φ,hΦ,hC,_⟩ := cut_exists_clamped_characteristic hα hf
  exact ⟨Φ,hΦ,hC⟩

end RieszChaos.ProofsB
