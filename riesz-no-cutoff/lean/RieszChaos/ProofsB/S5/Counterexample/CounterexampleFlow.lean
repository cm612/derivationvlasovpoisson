module

public import RieszChaos.ProofsB.S5.Counterexample.GaussFieldSmooth
public import RieszChaos.ProofsB.IndependentFlowSupport

/-!
# A translated Gaussian density and its characteristic flow

We take `f(t,z) = gaussPos(x - t c) gaussPos(v)`. Its spatial density is the
translated Gaussian `gaussPos(y - t c)` and its Riesz field is the translated
Gaussian field `gaussField α (x - t c)`. Since `gaussField` is `C¹` with a
globally bounded derivative, the usual Lipschitz-field flow theorem yields an
`IsVlasovCharacteristicFamily`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace NNReal

namespace S5Counterexample

open RieszChaos RieszChaos.ProofsB RieszChaos.Geometry

/-- The translated Gaussian density on phase space. -/
noncomputable def gaussFlowDensity (c : Pos) (t : ℝ) (z : Phase) : ℝ :=
  gaussPos (position z - t • c) * gaussPos (velocity z)

lemma spatialDensity_gaussFlowDensity (c : Pos) (t : ℝ) (y : Pos) :
    spatialDensity (gaussFlowDensity c) t y = gaussPos (y - t • c) := by
  change (∫ v : Pos, gaussPos (y - t • c) * gaussPos v ∂(volume : Measure Pos)) =
    gaussPos (y - t • c)
  rw [integral_const_mul, gaussPos_integral, mul_one]

lemma rieszField_gaussFlowDensity (α : ℝ) (c : Pos) (t : ℝ) (x : Pos) :
    rieszField α (gaussFlowDensity c) t x = gaussField α (x - t • c) := by
  unfold rieszField gaussField
  simp_rw [spatialDensity_gaussFlowDensity]
  let a : Pos := t • c
  have h := integral_sub_right_eq_self
    (μ := (volume : Measure Pos))
    (fun z : Pos => gaussPos z • rieszKernel α ((x - a) - z)) a
  rw [← h]
  apply integral_congr_ae
  filter_upwards with y
  have hsub : (x - a) - (y - a) = x - y := by abel
  rw [hsub]

/-- The translated Gaussian Riesz field `(t, x) ↦ gaussField α (x - t c)`. -/
noncomputable def gaussFieldTime (α : ℝ) (c : Pos) (t : ℝ) (x : Pos) : Pos :=
  gaussField α (x - t • c)

lemma differentiable_gaussField (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    Differentiable ℝ (gaussField α) :=
  fun x => (gaussField_hasFDerivAt hα1 hα2 x).differentiableAt

lemma continuous_gaussField (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    Continuous (gaussField α) :=
  (differentiable_gaussField α hα1 hα2).continuous

lemma fderiv_gaussFieldTime (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) (c : Pos)
    (t : ℝ) (x : Pos) :
    fderiv ℝ (gaussFieldTime α c t) x = gaussFieldDeriv α (x - t • c) := by
  have hE := gaussField_hasFDerivAt hα1 hα2 (x - t • c)
  have haff : HasFDerivAt (fun y : Pos => y - t • c)
      (ContinuousLinearMap.id ℝ Pos) x :=
    (hasFDerivAt_id x).sub_const (t • c)
  have hcomp := hE.comp x haff
  have hfun : gaussFieldTime α c t = (gaussField α) ∘ (fun y : Pos => y - t • c) := rfl
  rw [hfun, hcomp.fderiv]
  simp

/-- Existence of a global characteristic family for the translated Gaussian
density on the interval `[0,2]` (`T = 1`). -/
theorem exists_gaussFlow_characteristic (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2)
    (c : Pos) :
    ∃ Φ : ℝ → ℝ → Phase → Phase,
      IsVlasovCharacteristicFamily α 1 (gaussFlowDensity c) Φ := by
  let G : ℝ → Pos → Pos := gaussFieldTime α c
  have hEcont : Continuous (gaussField α) := continuous_gaussField α hα1 hα2
  have hmap : Continuous (fun p : ℝ × Pos => p.2 - p.1 • c) := by
    have h1 : Continuous (fun p : ℝ × Pos => p.1 • c) :=
      continuous_fst.smul continuous_const
    exact continuous_snd.sub h1
  have hGcont : Continuous (fun p : ℝ × Pos => G p.1 p.2) := hEcont.comp hmap
  have hEdiff : Differentiable ℝ (gaussField α) := differentiable_gaussField α hα1 hα2
  have hGdiff : ∀ t : ℝ, Differentiable ℝ (G t) := by
    intro t
    have haff : Differentiable ℝ (fun x : Pos => x - t • c) :=
      differentiable_id.sub (differentiable_const _)
    exact hEdiff.comp haff
  have hDGfun : (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) =
      fun p : ℝ × Pos => gaussFieldDeriv α (p.2 - p.1 • c) := by
    funext p
    exact fderiv_gaussFieldTime α hα1 hα2 c p.1 p.2
  have hDGcont : Continuous (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) := by
    rw [hDGfun]
    exact (continuous_gaussFieldDeriv hα1 hα2).comp hmap
  obtain ⟨K0, hK00, hK0⟩ := exists_bound_gaussFieldDeriv hα1 hα2
  let KN : NNReal := ⟨1 + K0, by linarith⟩
  have hKb : ∀ (t : ℝ) (z : Phase),
      ‖fderiv ℝ (CoulombCutoff.vlasovField G t) z‖ ≤ (KN : ℝ) := by
    intro t z
    have h1 := CoulombCutoff.norm_fderiv_vlasovField_le (G := G) (t := t) (hGdiff t) z
    have h2 : ‖fderiv ℝ (G t) z.1‖ ≤ K0 := by
      change ‖fderiv ℝ (gaussFieldTime α c t) z.1‖ ≤ K0
      rw [fderiv_gaussFieldTime α hα1 hα2 c t z.1]
      exact hK0 _
    change ‖fderiv ℝ (CoulombCutoff.vlasovField G t) z‖ ≤ 1 + K0
    linarith
  let F : ℝ → Phase → Phase := CoulombCutoff.vlasovField G
  have hFc : Continuous (Function.uncurry F) :=
    continuous_uncurry_vlasovField (G := G) hGcont
  have hFd : ∀ t, Differentiable ℝ (F t) := fun t z =>
    (CoulombCutoff.hasFDerivAt_vlasovField (G := G) (t := t)
      (hGdiff t z.1).hasFDerivAt).differentiableAt
  have hDF : Continuous fun p : ℝ × Phase => fderiv ℝ (F p.1) p.2 :=
    continuous_fderiv_vlasovField (G := G) hGdiff hDGcont
  have hLip : ∀ t, LipschitzWith KN (F t) := fun t =>
    CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hFd hKb t
  obtain ⟨φ, hφ⟩ := CoulombCutoff.exists_flow_of_lipschitz_timedep hFc hLip
  have hcont_forward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ p.1 0 p.2)
      (profileTimeInterval 1 ×ˢ (univ : Set Phase)) :=
    (contDiff_timedepFlow_final hFc hFd hDF hKb hφ 0).contDiffOn
  have hcont_backward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ 0 p.1 p.2)
      (profileTimeInterval 1 ×ˢ (univ : Set Phase)) :=
    (CoulombCutoff.hasFDerivAt_timedepFlow_initial hFc hFd hDF hKb hφ 0).1.contDiffOn
  have hF_eq : ∀ (t : ℝ) (z : Phase),
      F t z = vlasovField α (gaussFlowDensity c) t z := by
    intro t z
    simp [F, CoulombCutoff.vlasovField, G, gaussFieldTime, vlasovField,
      position, velocity, rieszField_gaussFlowDensity]
  have hderiv : ∀ t ∈ profileTimeInterval 1, ∀ s ∈ profileTimeInterval 1,
      ∀ z : Phase,
      HasDerivWithinAt (fun r : ℝ => φ r s z)
        (vlasovField α (gaussFlowDensity c) t (φ t s z))
        (profileTimeInterval 1) t := by
    intro t ht s hs z
    have hder := hφ.deriv s z t
    have hval : F t (φ t s z) = vlasovField α (gaussFlowDensity c) t (φ t s z) :=
      hF_eq t (φ t s z)
    rw [← hval]
    exact hder.hasDerivWithinAt
  refine ⟨φ, ?_⟩
  refine
    { identity := fun s hs z => hφ.self s z
      composition := fun t ht s hs r hr z =>
        (CoulombCutoff.timedepFlow_comp hFc hLip hφ t s r z).symm
      contDiffOn := hcont_forward
      contDiffOn_backward := hcont_backward
      deriv := hderiv }

end S5Counterexample
