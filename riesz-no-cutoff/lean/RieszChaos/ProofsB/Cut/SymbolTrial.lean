module

public import RieszChaos.ProofsB.Cut.CoulCases
public import RieszChaos.ProofsB.Cut.SymbolRows

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos

namespace RieszChaos.ProofsB

/-- The characteristic representative also solves the clamped vector
field globally in time. -/
theorem cut_symbol_characteristic {α T : ℝ}
    {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : BaseProfile α T f) :
    ∃ Φ : ℝ → ℝ → Phase → Phase,
      IsVlasovCharacteristicFamily α T f Φ ∧
        Continuous (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2) ∧
        CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ := by
  let B : C2Profile α T f := hf.toC2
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


open RieszChaos.Proofs

theorem cut_symbol_trial {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    (hp : UniformPolynomialLogDerivativeBounds T f)
    (a : ℝ → Phase → Pos) (ha : UniformPolynomialSymbolBounds T a)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow 2 (S N)) :
    ∃ D : CutTrial, D.α = 2 ∧ D.row = scalesRowCoulomb ∧ D.T = T ∧ D.g = f ∧
      D.S = S ∧ D.χ = χ ∧ (∀ N, D.F N = f) ∧ (∀ N, D.a N = a) := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  obtain ⟨Φ,hΦ,hC,hclamp⟩ := cut_symbol_characteristic hα hf
  let flow : IndependentVlasovFlow 2 T f := ⟨Φ,hΦ,hC.measurable⟩
  have hb := hf
  have hframe := isVlasovFrame_of_characteristic hα hb flow
  let D : CutTrial := {
    α := 2
    T := T
    g := f
    F := fun _ => f
    a := fun _ => a
    χ := χ
    row := scalesRowCoulomb
    flow := flow
    S := S
    hα := hα
    hrow := Or.inr rfl
    hd := by norm_num [scalesRowCoulomb]
    hχ := hχ
    hS := hS
    hT := hf.hT
    meas := fun _ _ s hs => (hb.schwartz.contDiff s hs).continuous.measurable
    prob := fun _ _ s hs =>
      hframe.isProbabilityMeasure_vlasovMeasure (isProbabilityMeasure_vlasovMeasure_zero hb) hs
    frame := hframe
    clamped := hclamp
    regime := Or.inl ⟨fun _ => rfl,hb,Or.inr ⟨rfl,hp,a,ha,fun _ => rfl⟩⟩ }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

end RieszChaos.ProofsB
