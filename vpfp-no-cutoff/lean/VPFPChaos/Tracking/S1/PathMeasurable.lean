module

public import VPFPChaos.Tracking.Statements
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Block S1: measurable path selection from time slices

If `γ : α → ℝ → Phase` is almost everywhere continuous on `[0,T]` and every time slice
`p ↦ γ p t` is almost everywhere measurable, then there is an almost everywhere measurable
map `g : α → Path T` which agrees with `γ` on `[0,T]` almost everywhere.

The proof uses the Bernstein approximation of continuous maps on the unit interval: for a
continuous map `C(I, Phase)`, its Bernstein approximants are finite combinations of values at
the nodes `k/n`, hence measurable whenever all time slices are; uniform convergence transfers
measurability to the limit.  The rescaling between `I = [0,1]` and `[0,T]` is measurable by
`ContinuousMap.measurable_iff_eval`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S1

open VPFPChaos
open VPFPChaos.Tracking
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval

/-- The map `y ↦ g • const y` from `Phase` to `C(I, Phase)` is Lipschitz with constant
`‖g‖`. -/
theorem continuous_smul_const_unit (g : C(I, ℝ)) :
    Continuous fun y : Phase => g • ContinuousMap.const I y := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖g‖₊) ?_).continuous
  intro y y'
  rw [dist_eq_norm, dist_eq_norm]
  change ‖g • ContinuousMap.const I y - g • ContinuousMap.const I y'‖ ≤
    ‖g‖ * ‖y - y'‖
  rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg g) (norm_nonneg (y - y')))]
  intro u
  change ‖(g • ContinuousMap.const I y - g • ContinuousMap.const I y') u‖ ≤
    ‖g‖ * ‖y - y'‖
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousMap.smul_apply', ContinuousMap.const_apply]
  rw [← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm g u) (norm_nonneg _)

/-- The constant-map embedding `Phase → C(I, Phase)` is continuous. -/
theorem continuous_const_unit : Continuous fun y : Phase => ContinuousMap.const I y := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro y y'
  rw [dist_eq_norm, dist_eq_norm]
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro u
  change ‖(ContinuousMap.const I y - ContinuousMap.const I y') u‖ ≤ (1 : ℝ) * ‖y - y'‖
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousMap.const_apply]
  rw [one_mul]

/-- The finite Bernstein combination map on a finite tuple of phase points. -/
noncomputable def bernsteinCombine (n : ℕ) (v : Fin (n + 1) → Phase) : C(I, Phase) :=
  ∑ k : Fin (n + 1), bernstein n k • ContinuousMap.const I (v k)

/-- `bernsteinCombine` is continuous in the tuple of values. -/
theorem continuous_bernsteinCombine (n : ℕ) :
    Continuous (bernsteinCombine n) := by
  unfold bernsteinCombine
  refine continuous_finsetSum _ fun k _ => ?_
  exact (continuous_smul_const_unit (bernstein n k)).comp (continuous_apply k)

/-- Every evaluation of a map `α → C(I, Phase)` is almost everywhere measurable, then the map
itself is almost everywhere measurable (values in `Phase`). -/
theorem aemeasurable_continuousMap_unit
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → C(I, Phase))
    (hev : ∀ u : I, AEMeasurable (fun p => f p u) μ) :
    AEMeasurable f μ := by
  classical
  have hB : ∀ n : ℕ, AEMeasurable (fun p => bernsteinApproximation n (f p)) μ := by
    intro n
    have htuple : AEMeasurable (fun p => fun k : Fin (n + 1) => f p (bernstein.z (n := n) k)) μ := by
      refine aemeasurable_pi_iff.mpr fun k => ?_
      exact hev (bernstein.z (n := n) k)
    have hcomp := (continuous_bernsteinCombine n).measurable.comp_aemeasurable htuple
    refine hcomp.congr ?_
    filter_upwards with p
    apply ContinuousMap.ext
    intro u
    simp [bernsteinCombine, bernsteinApproximation.apply]
  have hlim : ∀ᵐ p ∂μ, Tendsto (fun n => bernsteinApproximation n (f p)) atTop (𝓝 (f p)) := by
    refine ae_of_all _ fun p => ?_
    exact bernsteinApproximation_uniform (f p)
  exact aemeasurable_of_tendsto_metrizable_ae' hB hlim

/-- Rescaling of a continuous map from `I = [0,1]` to a path on `[0,T]`. -/
noncomputable def unitToPath (T : ℝ) (hT : 0 < T) (f : C(I, Phase)) : Path T :=
  f.comp ⟨fun t : Icc (0 : ℝ) T =>
      ⟨(t : ℝ) / T, by
        constructor
        · exact div_nonneg t.2.1 hT.le
        · rw [div_le_one hT]
          exact t.2.2⟩, by
      exact Continuous.subtype_mk (continuous_subtypeVal.div_const T) _⟩

/-- The rescaling map `C(I, Phase) → Path T` is measurable. -/
theorem measurable_unitToPath (T : ℝ) (hT : 0 < T) : Measurable (unitToPath T hT) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  -- evaluation at `t` after rescaling is evaluation at `t/T`
  have hev : (fun f : C(I, Phase) => unitToPath T hT f t) =
      fun f => f ⟨(t : ℝ) / T, by
        constructor
        · exact div_nonneg t.2.1 hT.le
        · rw [div_le_one hT]; exact t.2.2⟩ := by
    funext f; rfl
  rw [hev]
  exact ContinuousMap.measurable_eval _

/-- **Measurable path selection.**  From a family of paths `γ` that is a.e. continuous on
`[0,T]` with a.e. measurable time slices, one obtains an a.e. measurable map into `Path T`
agreeing with `γ` on `[0,T]` almost everywhere. -/
theorem trkS1_aemeasurable_path_of
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : ℝ} (hT : 0 < T) (γ : α → ℝ → Phase)
    (hcont : ∀ᵐ p ∂μ, ContinuousOn (γ p) (Icc (0 : ℝ) T))
    (hev : ∀ t ∈ Icc (0 : ℝ) T, AEMeasurable (fun p => γ p t) μ) :
    ∃ g : α → Path T, AEMeasurable g μ ∧
      ∀ᵐ p ∂μ, ∀ t : Icc (0 : ℝ) T, g p t = γ p t := by
  classical
  -- Continuous function on the unit interval on the good set; constant elsewhere.
  have hscale_cont : Continuous fun u : I => T * (u : ℝ) :=
    continuous_const.mul continuous_subtypeVal
  have hscale_mem : ∀ u : I, T * (u : ℝ) ∈ Icc (0 : ℝ) T := by
    intro u
    constructor
    · exact mul_nonneg hT.le u.2.1
    · nlinarith [u.2.2]
  let f : α → C(I, Phase) := fun p =>
    if h : ContinuousOn (γ p) (Icc (0 : ℝ) T) then
      ⟨fun u : I => γ p (T * (u : ℝ)), by
        have hc : Continuous (fun u : I => γ p (T * (u : ℝ))) := by
          have hres : Continuous fun x : Icc (0 : ℝ) T => γ p (x : ℝ) :=
            continuousOn_iff_continuous_domRestrict.mp h
          exact hres.comp (hscale_cont.subtype_mk hscale_mem)
        exact hc⟩
    else ContinuousMap.const I (0 : Phase)
  have hgood : ∀ᵐ p ∂μ, ContinuousOn (γ p) (Icc (0 : ℝ) T) := hcont
  have hf_eval : ∀ u : I, AEMeasurable (fun p => f p u) μ := by
    intro u
    have ht : T * (u : ℝ) ∈ Icc (0 : ℝ) T := hscale_mem u
    have h1 : AEMeasurable (fun p => γ p (T * (u : ℝ))) μ := hev _ ht
    have h2 : (fun p => γ p (T * (u : ℝ))) =ᵐ[μ] fun p => f p u := by
      filter_upwards [hgood] with p hp
      simp [f, hp]
    exact (aemeasurable_congr h2).mp h1
  have hf : AEMeasurable f μ := aemeasurable_continuousMap_unit f hf_eval
  let g : α → Path T := fun p => unitToPath T hT (f p)
  have hg : AEMeasurable g μ := (measurable_unitToPath T hT).comp_aemeasurable hf
  refine ⟨g, hg, ?_⟩
  filter_upwards [hgood] with p hp
  intro t
  have hfp : f p = ⟨fun u : I => γ p (T * (u : ℝ)), by
      have hc : Continuous (fun u : I => γ p (T * (u : ℝ))) := by
        have hres : Continuous fun x : Icc (0 : ℝ) T => γ p (x : ℝ) :=
          continuousOn_iff_continuous_domRestrict.mp hp
        exact hres.comp (hscale_cont.subtype_mk hscale_mem)
      exact hc⟩ := by
    simp [f, hp]
  rw [show g p t = f p ⟨(t : ℝ) / T, by
    constructor
    · exact div_nonneg t.2.1 hT.le
    · rw [div_le_one hT]; exact t.2.2⟩ from rfl, hfp]
  simp only [ContinuousMap.coe_mk]
  congr 1
  field_simp [hT.ne']

end VPFPChaos.Tracking.S1
