module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.Proofs.VlasovFrame
public import RieszChaos.ProofsB.TwoLaw.ProofsCentring
public import RieszChaos.ProofsB.TwoLaw.RieszFlowPotential

/-! Version for two laws of
`RieszChaos.Proofs.VlasovFrame`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.Proofs

theorem pr_G_continuous_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : GPath α T f) :
    Continuous (fun p : ℝ × Pos => pr_G α T f p.1 p.2) := by
  have hbase := rieszField_continuousOn_gen hα B
  have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
    ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
  have hcomp := ContinuousOn.comp
    (g := fun q : ℝ × Pos => rieszField α f q.1 q.2)
    (f := fun p : ℝ × Pos => (flowClamp T p.1, p.2))
    (t := profileTimeInterval T ×ˢ (univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
    hbase hmap.continuousOn (fun p _ => ⟨flowClamp_mem B.hT p.1, mem_univ _⟩)
  simpa [pr_G, Function.comp_def] using (continuousOn_univ.mp hcomp)

theorem pr_G_hasFDerivAt_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : GPath α T f) (t : ℝ) (x : Pos) :
    HasFDerivAt (pr_G α T f t) (rieszFieldDeriv α f (flowClamp T t) x) x :=
  rieszField_hasFDerivAt_gen hα B (flowClamp_mem B.hT t) x

theorem pr_G_fderiv_continuous_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : GPath α T f) :
    Continuous fun p : ℝ × Pos => fderiv ℝ (pr_G α T f p.1) p.2 := by
  have hfun : (fun p : ℝ × Pos => fderiv ℝ (pr_G α T f p.1) p.2) =
      fun p : ℝ × Pos => rieszFieldDeriv α f (flowClamp T p.1) p.2 := by
    funext p
    exact (pr_G_hasFDerivAt_gen hα B p.1 p.2).fderiv
  rw [hfun]
  have hbase := rieszFieldDeriv_continuousOn_gen hα B
  have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
    ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
  have hcomp := ContinuousOn.comp
    (g := fun q : ℝ × Pos => rieszFieldDeriv α f q.1 q.2)
    (f := fun p : ℝ × Pos => (flowClamp T p.1, p.2))
    (t := profileTimeInterval T ×ˢ (univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
    hbase hmap.continuousOn (fun p _ => ⟨flowClamp_mem B.hT p.1, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)

theorem pr_G_fderiv_bound_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : GPath α T f) :
    ∃ K : NNReal, ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (pr_G α T f t) x‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_rieszFieldDeriv_bound_gen hα B
  refine ⟨⟨K, hK0⟩, fun t x => ?_⟩
  rw [(pr_G_hasFDerivAt_gen hα B t x).fderiv]
  exact hK (flowClamp T t) (flowClamp_mem B.hT t) x

theorem pr_G_lipschitz_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : GPath α T f) :
    ∃ K : NNReal, ∀ t, LipschitzWith K (pr_G α T f t) := by
  obtain ⟨K, hK⟩ := pr_G_fderiv_bound_gen hα B
  refine ⟨K, fun t => CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable
    (F := pr_G α T f) (fun t x => (pr_G_hasFDerivAt_gen hα B t x).differentiableAt) hK t⟩

theorem pr_F_facts_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : GPath α T f) :
    Continuous (Function.uncurry (CoulombCutoff.vlasovField (pr_G α T f))) ∧
    (∀ t, Differentiable ℝ (CoulombCutoff.vlasovField (pr_G α T f) t)) ∧
    Continuous (fun p : ℝ × Phase =>
      fderiv ℝ (CoulombCutoff.vlasovField (pr_G α T f) p.1) p.2) ∧
    ∃ K : NNReal, ∀ (t : ℝ) (z : Phase),
      ‖fderiv ℝ (CoulombCutoff.vlasovField (pr_G α T f) t) z‖ ≤ K := by
  have hGd : ∀ t, Differentiable ℝ (pr_G α T f t) :=
    fun t x => (pr_G_hasFDerivAt_gen hα B t x).differentiableAt
  obtain ⟨K, hK⟩ := pr_G_fderiv_bound_gen hα B
  have hFd : ∀ t, Differentiable ℝ (CoulombCutoff.vlasovField (pr_G α T f) t) := fun t z =>
    (CoulombCutoff.hasFDerivAt_vlasovField (G := pr_G α T f) (hGd t z.1).hasFDerivAt).differentiableAt
  refine ⟨continuous_uncurry_vlasovField (pr_G_continuous_gen hα B), hFd,
    continuous_fderiv_vlasovField hGd (pr_G_fderiv_continuous_gen hα B), 1 + K, fun t z => ?_⟩
  have h1 := CoulombCutoff.norm_fderiv_vlasovField_le (G := pr_G α T f) (hGd t) z
  have h2 := hK t z.1
  push_cast
  linarith

theorem pr_vlasov_characteristics_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : GPath α T f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristicFamily α T f φ ∧
      CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (pr_G α T f)) φ := by
  obtain ⟨hFc, hFd, hDF, K, hKb⟩ := pr_F_facts_gen hα B
  have hLip : ∀ t, LipschitzWith K (CoulombCutoff.vlasovField (pr_G α T f) t) :=
    fun t => CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hFd hKb t
  obtain ⟨φ, hφ⟩ := CoulombCutoff.exists_flow_of_lipschitz_timedep hFc hLip
  refine ⟨φ, ?_, hφ⟩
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
    have hval : CoulombCutoff.vlasovField (pr_G α T f) t (φ t s z) =
        vlasovField α f t (φ t s z) := by
      simp [CoulombCutoff.vlasovField, pr_G, vlasovField, flowClamp_eq_of_mem ht, velocity, position]
    rw [← hval]
    exact hder.hasDerivWithinAt
  refine
    { identity := fun s hs z => hφ.self s z
      composition := fun t ht s hs r hr z =>
        (CoulombCutoff.timedepFlow_comp hFc hLip hφ t s r z).symm
      contDiffOn := hcont_forward
      contDiffOn_backward := hcont_backward
      deriv := hderiv }

theorem pr_flow_measurePreserving_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : GPath α T f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (pr_G α T f)) φ) (t s : ℝ) :
    MeasurePreserving (φ t s) (volume : Measure Phase) volume := by
  obtain ⟨K, hK⟩ := pr_G_lipschitz_gen hα B
  exact CoulombCutoff.vlasovFlow_measurePreserving (pr_G_continuous_gen hα B) hK hφ t s

theorem pr_density_identity_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : GPath α T f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (pr_G α T f)) φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    f 0 z = f t (φ t 0 z) := by
  have hT1 : (0 : ℝ) < T + 1 := by linarith [B.hT]
  have hcurve : ∀ r, HasDerivAt (fun r' => φ r' 0 z)
      (CoulombCutoff.vlasovField (pr_G α T f) r (φ r 0 z)) r := fun r => hφ.deriv 0 z r
  have hcurveC : Continuous (fun r => φ r 0 z) :=
    continuous_iff_continuousAt.2 fun r => (hcurve r).continuousAt
  have hmaps : ∀ r ∈ profileTimeInterval T,
      (r, φ r 0 z) ∈ profileTimeInterval T ×ˢ (univ : Set Phase) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hgC : ContinuousOn (fun r => f r (φ r 0 z)) (profileTimeInterval T) := by
    have hc : Continuous (fun r : ℝ => (r, φ r 0 z)) := continuous_id.prodMk hcurveC
    exact (B.classical.contDiffOn.continuousOn).comp hc.continuousOn hmaps
  have hdiff : ∀ r ∈ profileTimeInterval T,
      HasDerivWithinAt (fun r' => f r' (φ r' 0 z)) 0 (profileTimeInterval T) r := by
    intro r hr
    have hcur : HasDerivWithinAt (fun r' : ℝ => (r', φ r' 0 z))
        ((1 : ℝ), CoulombCutoff.vlasovField (pr_G α T f) r (φ r 0 z))
        (profileTimeInterval T) r :=
      ((hasDerivAt_id r).prodMk (hcurve r)).hasDerivWithinAt
    have hFD := ((B.classical.contDiffOn.differentiableOn (by norm_num))
      (r, φ r 0 z) (hmaps r hr)).hasFDerivWithinAt
    have hcomp := hFD.comp_hasDerivWithinAt r hcur (fun r' hr' => hmaps r' hr')
    have hvec : ((1 : ℝ), CoulombCutoff.vlasovField (pr_G α T f) r (φ r 0 z)) =
        ((1 : ℝ), (velocity (φ r 0 z), rieszField α f r (position (φ r 0 z)))) := by
      simp [CoulombCutoff.vlasovField, pr_G, flowClamp_eq_of_mem hr, velocity, position]
    rw [hvec, B.classical.equation r hr (φ r 0 z)] at hcomp
    exact hcomp
  have hder : ∀ x ∈ Ico (0 : ℝ) (T + 1),
      HasDerivWithinAt (fun r' => f r' (φ r' 0 z)) 0 (Ici x) x := by
    intro x hx
    have hxI : x ∈ profileTimeInterval T := ⟨hx.1, hx.2.le⟩
    refine (hdiff x hxI).mono_of_mem_nhdsWithin ?_
    refine Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) ?_
    intro y hy
    exact ⟨le_trans hx.1 hy.1, hy.2⟩
  have hconst := constant_of_has_deriv_right_zero hgC hder t ht
  have h0 := hφ.self 0 z
  simp only [h0] at hconst
  exact hconst.symm

theorem pr_zero_mem_interval_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (B : GPath α T f) :
    (0 : ℝ) ∈ profileTimeInterval T :=
  ⟨le_refl 0, by linarith [B.hT]⟩

theorem exists_vlasovFrame_proof_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : GPath α T f) (hα : IsRieszExponent α) :
    ∃ Φ : ℝ → ℝ → Phase → Phase, IsVlasovFrame α T f Φ := by
  obtain ⟨φ, hchar, hφ⟩ := pr_vlasov_characteristics_gen hα h
  refine ⟨φ, { characteristics := hchar, pushes_measure := ?_, pushes_measure_backward := ?_ }⟩
  · intro t ht
    exact pr_mp_withDensity (pr_flow_measurePreserving_gen hα h hφ t 0)
      (pr_density_measurable_gen h ht) (fun z => pr_density_identity_gen hα h hφ ht z)
  · intro t ht
    refine pr_mp_withDensity (pr_flow_measurePreserving_gen hα h hφ 0 t)
      (pr_density_measurable_gen h (pr_zero_mem_interval_gen h)) (fun w => ?_)
    have h1 := pr_density_identity_gen hα h hφ ht (φ 0 t w)
    have h2 : φ t 0 (φ 0 t w) = w :=
      (hchar.composition t ht 0 (pr_zero_mem_interval_gen h) t ht w).trans (hchar.identity t ht w)
    rw [h2] at h1
    exact h1.symm

end RieszChaos.Proofs
