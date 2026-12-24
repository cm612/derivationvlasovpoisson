module
public import ChaosF.Section6.Proofs.ProbeCondition
public import ChaosF.Section6.Proofs.OffsetsToProduct

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem probe_lint_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (g : ι → α → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi fun _ : ι => μ) = ∏ i, ∫⁻ z, g i z ∂μ := by
  classical
  let e := (Fintype.equivFin ι).symm
  let q := MeasurableEquiv.piCongrLeft (fun _ : ι => α) e
  have hq := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  let G : (ι → α) → ℝ≥0∞ := fun x => ∏ i, g i (x i)
  have hG : Measurable G := Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
  calc
    _ = ∫⁻ y, G (q y) ∂(Measure.pi fun _ : Fin (Fintype.card ι) => μ) := (hq.lintegral_comp hG).symm
    _ = ∫⁻ y, ∏ j, g (e j) (y j) ∂(Measure.pi fun _ : Fin (Fintype.card ι) => μ) := by
      apply lintegral_congr
      intro y
      unfold G
      rw [←e.prod_comp (fun i => g i (q y i))]
      congr 1
      funext j
      simp [q,MeasurableEquiv.piCongrLeft]
    _ = ∏ j, ∫⁻ z, g (e j) z ∂μ := op_lint_pi μ _ _ fun j => hg (e j)
    _ = _ := e.prod_comp (fun i => ∫⁻ z, g i z ∂μ)

theorem probe_pi_density {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (g : ι → α → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) (hfin : ∀ i, ∫⁻ z, g i z ∂μ ≠ ∞) :
    Measure.pi (fun i => μ.withDensity (g i)) =
      (Measure.pi fun _ : ι => μ).withDensity (fun x => ∏ i, g i (x i)) := by
  classical
  have : ∀ i, IsFiniteMeasure (μ.withDensity (g i)) := fun i => isFiniteMeasure_withDensity (hfin i)
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  have hind : (Set.univ.pi s).indicator (fun x : ι → α => ∏ i, g i (x i)) =
      fun x => ∏ i, (s i).indicator (g i) (x i) := by
    funext x
    by_cases hx : ∀ i, x i ∈ s i
    · rw [Set.indicator_of_mem (Set.mem_univ_pi.2 hx)]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i) (g i)).symm
    · rw [Set.indicator_of_notMem (fun h => hx (fun i => Set.mem_univ_pi.1 h i))]
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hind, probe_lint_pi μ (fun i => (s i).indicator (g i)) (fun i => (hg i).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

theorem probe_density_event {ι : Type*} [Fintype ι] (g : ι → Pos → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) (hp : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)))
    (K : ℝ≥0∞) (hK : ∀ i x, g i x ≤ K)
    (hunit : ∀ i x, 1 < ‖x‖ → g i x = 0)
    (E : Set (ι → Pos)) (hE : MeasurableSet E) :
    (Measure.pi fun i => volume.withDensity (g i)) E ≤
      K^(Fintype.card ι) * volume (E ∩ {x | ∀ i, ‖x i‖ ≤ 1}) := by
  classical
  have hfin (i : ι) : ∫⁻ z, g i z ≠ ∞ := op_lint_ne_top (hp i).measure_univ
  rw [probe_pi_density volume g hg hfin,withDensity_apply _ hE]
  have hU : MeasurableSet {x : ι → Pos | ∀ i, ‖x i‖ ≤ 1} := by
    rw [show {x : ι → Pos | ∀ i, ‖x i‖ ≤ 1} = ⋂ i, {x | ‖x i‖ ≤ 1} by ext x; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const
  have hbound : ∀ x : ι → Pos, ∏ i, g i (x i) ≤ ({x : ι → Pos | ∀ i, ‖x i‖ ≤ 1} : Set (ι → Pos)).indicator (fun _ => K^(Fintype.card ι)) x := by
    intro x
    by_cases hx : ∀ i, ‖x i‖ ≤ 1
    · rw [indicator_of_mem hx]
      calc
        _ ≤ ∏ _i : ι, K := Finset.prod_le_prod' fun i _ => hK i (x i)
        _ = _ := by simp
    · rw [indicator_of_notMem hx]
      push Not at hx
      obtain ⟨i,hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hunit i (x i) hi)]
  calc
    _ ≤ ∫⁻ x in E, ({x : ι → Pos | ∀ i, ‖x i‖ ≤ 1} : Set (ι → Pos)).indicator (fun _ => K^(Fintype.card ι)) x := lintegral_mono hbound
    _ = _ := by
      rw [lintegral_indicator hU,Measure.restrict_restrict hU,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,inter_comm]
end ChaosF.Proofs
