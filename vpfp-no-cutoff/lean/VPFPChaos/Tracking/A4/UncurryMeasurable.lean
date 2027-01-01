module

public import VPFPChaos.Tracking.A4.FlowAdapter
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Metrizable.Basic

/-!
# A4 support: joint `AEMeasurable` from continuity in the phase variable

A Carathéodory-type measurability lemma: if `u : Z → Ω → Y` is continuous in the
second-countable continuous variable `Z` for every `ω`, and `AEMeasurable` in `ω` for
every `z`, then `(z,ω) ↦ u z ω` is `AEMeasurable` for `ν.prod μ`.  The proof is the
usual simple-function approximation in `z` (as in
`measurable_uncurry_of_continuous_of_measurable`), with a single conull set in `ω`
absorbing the countably many measurable representatives.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

/-- Carathéodory joint `AEMeasurable` version of
`measurable_uncurry_of_continuous_of_measurable`. -/
lemma trkA4_aemeasurable_uncurry_of_continuous_of_aemeasurable
    {Z Ω Y : Type*}
    [TopologicalSpace Z] [TopologicalSpace.MetrizableSpace Z] [MeasurableSpace Z]
    [SecondCountableTopology Z] [OpensMeasurableSpace Z]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [SFinite μ]
    {ν : Measure Z} [SFinite ν]
    [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {u : Z → Ω → Y} (hu_cont : ∀ ω, Continuous fun z => u z ω)
    (h : ∀ z, AEMeasurable (u z) μ) :
    AEMeasurable (Function.uncurry u) (ν.prod μ) := by
  classical
  obtain ⟨t_sf, ht_sf⟩ :
      ∃ t : ℕ → SimpleFunc Z Z, ∀ z ω, Tendsto (fun n => u (t n z) ω) atTop (𝓝 (u z ω)) := by
    have h_str_meas : StronglyMeasurable (id : Z → Z) := stronglyMeasurable_id
    refine ⟨h_str_meas.approx, fun z ω => ?_⟩
    exact ((hu_cont ω).tendsto z).comp (h_str_meas.tendsto_approx z)
  -- measurable representatives of each section
  let g : Z → Ω → Y := fun z => Classical.choose (h z)
  have hg_meas : ∀ z, Measurable (g z) := fun z => (Classical.choose_spec (h z)).1
  have hg_ae : ∀ z, u z =ᵐ[μ] g z := fun z => (Classical.choose_spec (h z)).2
  let V : ℕ → Z × Ω → Y := fun n p => g (t_sf n p.1) p.2
  have hV_meas : ∀ n, Measurable (V n) := by
    intro n
    have h_meas : Measurable fun p : (t_sf n).range × Ω => g (p.1 : Z) p.2 := by
      have hswap :
          (fun p : (t_sf n).range × Ω => g (p.1 : Z) p.2) =
            (fun p : Ω × (t_sf n).range => g (p.2 : Z) p.1) ∘ Prod.swap := rfl
      rw [hswap, @measurable_swap_iff Ω (t_sf n).range Y mΩ]
      exact measurable_from_prod_countable_left (fun z => hg_meas z)
    have hfst_sub : Measurable (fun p : Z × Ω =>
        (⟨t_sf n p.1, SimpleFunc.mem_range_self _ _⟩ : (t_sf n).range)) :=
      ((t_sf n).measurable.comp measurable_fst).subtype_mk
    have hcomp : Measurable (fun p : Z × Ω =>
        ((⟨t_sf n p.1, SimpleFunc.mem_range_self _ _⟩ : (t_sf n).range), p.2)) :=
      hfst_sub.prodMk measurable_snd
    have hfun : V n = (fun p : (t_sf n).range × Ω => g (p.1 : Z) p.2) ∘
        fun p : Z × Ω => (⟨t_sf n p.1, SimpleFunc.mem_range_self _ _⟩, p.2) := by
      funext p; rfl
    rw [hfun]
    exact h_meas.comp hcomp
  -- one conull set in `Ω` where all the finitely/countably many sections agree
  have hpoint_n : ∀ n, ∀ᵐ ω ∂μ, ∀ z ∈ (t_sf n).range, u z ω = g z ω := by
    intro n
    rw [Finset.eventually_all]
    intro z _
    exact hg_ae z
  have hall : ∀ᵐ ω ∂μ, ∀ n, ∀ z ∈ (t_sf n).range, u z ω = g z ω := by
    rw [ae_all_iff]
    exact hpoint_n
  have hgood : ∀ p : Z × Ω,
      (∀ n, ∀ z ∈ (t_sf n).range, u z p.2 = g z p.2) →
        Tendsto (fun n => V n p) atTop (𝓝 (u p.1 p.2)) := by
    intro p hp
    have heq : (fun n => V n p) = fun n => u (t_sf n p.1) p.2 := by
      funext n
      exact (hp n (t_sf n p.1) (SimpleFunc.mem_range_self _ _)).symm
    rw [heq]
    exact ht_sf p.1 p.2
  have hconv_ae : ∀ᵐ p ∂(ν.prod μ),
      Tendsto (fun n => V n p) atTop (𝓝 (u p.1 p.2)) := by
    rw [ae_iff]
    let B : Set Ω := {ω | ¬ ∀ n, ∀ z ∈ (t_sf n).range, u z ω = g z ω}
    have hB : μ B = 0 := (ae_iff.mp hall)
    have hsubset : {p : Z × Ω | ¬ Tendsto (fun n => V n p) atTop (𝓝 (u p.1 p.2))} ⊆
        (Set.univ : Set Z) ×ˢ B := by
      intro p hp
      by_contra hnot
      have hp_good : p.2 ∉ B := fun hmem => hnot ⟨by simp, hmem⟩
      have hp_all : ∀ n, ∀ z ∈ (t_sf n).range, u z p.2 = g z p.2 :=
        not_not.mp hp_good
      exact hp (hgood p hp_all)
    have hnull : (ν.prod μ) ((Set.univ : Set Z) ×ˢ B) = 0 := by
      rw [Measure.prod_prod]
      simp [hB]
    exact measure_mono_null hsubset hnull
  have hV_ae : ∀ n, AEMeasurable (V n) (ν.prod μ) :=
    fun n => (hV_meas n).aemeasurable
  have hres := aemeasurable_of_tendsto_metrizable_ae' (μ := ν.prod μ) hV_ae hconv_ae
  change AEMeasurable (fun x : Z × Ω => u x.1 x.2) (ν.prod μ)
  exact hres

end VPFPChaos.Tracking.A4
