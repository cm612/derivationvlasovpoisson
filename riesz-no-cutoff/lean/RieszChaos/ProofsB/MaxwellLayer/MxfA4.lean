module

public import RieszChaos.ProofsB.MaxwellLayer.MxfA3
public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.Proofs.VlasovFrame

/-! # Part A: existence of the Vlasov characteristics of a signed Maxwell profile (`mxf_flow`)

The flow of the clamped Riesz field, from the copies of the `TwoLaw` estimates in `MxfA1`–`MxfA3`
with the Schwartz bounds in place of the sign. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos RieszChaos.ProofsB RieszChaos.Proofs

namespace RieszChaos.ProofsB.Mxw

/-- The exponent `2` is admissible for the Riesz kernel. -/
theorem mxf_isRieszExponent_two : IsRieszExponent 2 := ⟨by norm_num, by norm_num⟩

theorem mxf_pr_G_continuous_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : MxfPath α T f) :
    Continuous (fun p : ℝ × Pos => pr_G α T f p.1 p.2) := by
  have hbase := mxf_rieszField_continuousOn_gen hα B
  have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
    ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
  have hcomp := ContinuousOn.comp
    (g := fun q : ℝ × Pos => rieszField α f q.1 q.2)
    (f := fun p : ℝ × Pos => (flowClamp T p.1, p.2))
    (t := profileTimeInterval T ×ˢ (univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
    hbase hmap.continuousOn (fun p _ => ⟨flowClamp_mem B.hT p.1, mem_univ _⟩)
  simpa [pr_G, Function.comp_def] using (continuousOn_univ.mp hcomp)

theorem mxf_pr_G_hasFDerivAt_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : MxfPath α T f) (t : ℝ) (x : Pos) :
    HasFDerivAt (pr_G α T f t) (rieszFieldDeriv α f (flowClamp T t) x) x :=
  mxf_rieszField_hasFDerivAt_gen hα B (flowClamp_mem B.hT t) x

theorem mxf_pr_G_fderiv_continuous_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : MxfPath α T f) :
    Continuous fun p : ℝ × Pos => fderiv ℝ (pr_G α T f p.1) p.2 := by
  have hfun : (fun p : ℝ × Pos => fderiv ℝ (pr_G α T f p.1) p.2) =
      fun p : ℝ × Pos => rieszFieldDeriv α f (flowClamp T p.1) p.2 := by
    funext p
    exact (mxf_pr_G_hasFDerivAt_gen hα B p.1 p.2).fderiv
  rw [hfun]
  have hbase := mxf_rieszFieldDeriv_continuousOn_gen hα B
  have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
    ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
  have hcomp := ContinuousOn.comp
    (g := fun q : ℝ × Pos => rieszFieldDeriv α f q.1 q.2)
    (f := fun p : ℝ × Pos => (flowClamp T p.1, p.2))
    (t := profileTimeInterval T ×ˢ (univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
    hbase hmap.continuousOn (fun p _ => ⟨flowClamp_mem B.hT p.1, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)

theorem mxf_pr_G_fderiv_bound_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : MxfPath α T f) :
    ∃ K : NNReal, ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (pr_G α T f t) x‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := mxf_exists_rieszFieldDeriv_bound_gen hα B
  refine ⟨⟨K, hK0⟩, fun t x => ?_⟩
  rw [(mxf_pr_G_hasFDerivAt_gen hα B t x).fderiv]
  exact hK (flowClamp T t) (flowClamp_mem B.hT t) x

theorem mxf_pr_G_lipschitz_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : MxfPath α T f) :
    ∃ K : NNReal, ∀ t, LipschitzWith K (pr_G α T f t) := by
  obtain ⟨K, hK⟩ := mxf_pr_G_fderiv_bound_gen hα B
  refine ⟨K, fun t => CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable
    (F := pr_G α T f) (fun t x => (mxf_pr_G_hasFDerivAt_gen hα B t x).differentiableAt) hK t⟩

theorem mxf_pr_F_facts_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : MxfPath α T f) :
    Continuous (Function.uncurry (CoulombCutoff.vlasovField (pr_G α T f))) ∧
    (∀ t, Differentiable ℝ (CoulombCutoff.vlasovField (pr_G α T f) t)) ∧
    Continuous (fun p : ℝ × Phase =>
      fderiv ℝ (CoulombCutoff.vlasovField (pr_G α T f) p.1) p.2) ∧
    ∃ K : NNReal, ∀ (t : ℝ) (z : Phase),
      ‖fderiv ℝ (CoulombCutoff.vlasovField (pr_G α T f) t) z‖ ≤ K := by
  have hGd : ∀ t, Differentiable ℝ (pr_G α T f t) :=
    fun t x => (mxf_pr_G_hasFDerivAt_gen hα B t x).differentiableAt
  obtain ⟨K, hK⟩ := mxf_pr_G_fderiv_bound_gen hα B
  have hFd : ∀ t, Differentiable ℝ (CoulombCutoff.vlasovField (pr_G α T f) t) := fun t z =>
    (CoulombCutoff.hasFDerivAt_vlasovField (G := pr_G α T f) (hGd t z.1).hasFDerivAt).differentiableAt
  refine ⟨continuous_uncurry_vlasovField (mxf_pr_G_continuous_gen hα B), hFd,
    continuous_fderiv_vlasovField hGd (mxf_pr_G_fderiv_continuous_gen hα B), 1 + K, fun t z => ?_⟩
  have h1 := CoulombCutoff.norm_fderiv_vlasovField_le (G := pr_G α T f) (hGd t) z
  have h2 := hK t z.1
  push_cast
  linarith

theorem mxf_pr_vlasov_characteristics_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : MxfPath α T f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristicFamily α T f φ ∧
      CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (pr_G α T f)) φ := by
  obtain ⟨hFc, hFd, hDF, K, hKb⟩ := mxf_pr_F_facts_gen hα B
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

/-- The characteristic family of a Maxwell profile exists on `[0, T+1]`, without a sign of `f`
(TeX 168–171). -/
theorem mxf_flow {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) :
    ∃ Φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristicFamily 2 T f Φ := by
  have hB : MxfPath 2 T f :=
    { hT := h.hT
      classical := h.classical
      schwartz := h.schwartz
      contDiff_two := fun t ht => (h.schwartz.contDiff t ht).of_le (by simp)
      rapid_decay_two := fun n _ k => h.schwartz.bound n k }
  obtain ⟨φ, hφ, -⟩ := mxf_pr_vlasov_characteristics_gen mxf_isRieszExponent_two hB
  exact ⟨φ, hφ⟩

end RieszChaos.ProofsB.Mxw
