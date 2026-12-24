module
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Infra.Flow.Probability

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem exit_markov_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hCρ : 0 < Cρ)
    (hβ : 0 < β) (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ)
    (N : ℕ) (hN : 2 ≤ N) (M A T : ℝ) (hA : 0 ≤ A) (ψ : ℝ → Config g N → ℝ≥0∞)
    (hψ : Measurable (fun p : ℝ × Config g N => ψ p.1 p.2))
    (E : Set (Config g N)) (c : ℝ≥0∞)
    (hτ : Measurable (stopTime g s a ρ M A (N:=N)))
    (hE : ∀ Z ∈ E, ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t ≤ stopTime g s a ρ M A Z ∧
      c ≤ ∫⁻ u in Icc 0 t, ψ u (liveFlow g s u Z)) :
    c * initialLaw g β ρ N E ≤
      ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (ψ t) := by
  obtain ⟨hf1, hf2, -, -⟩ := FlowProofs.flow_measurable_proof g hg s N hN
  set F : Config g N → ℝ≥0∞ := fun Z => ∫⁻ u in Icc 0 T,
    Set.indicator {u : ℝ | ENNReal.ofReal u < stopTime g s a ρ M A Z} (fun u => ψ u (liveFlow g s u Z)) u
    with hF
  have hmeas : Measurable (fun p : ℝ × Config g N =>
      Set.indicator {u : ℝ | ENNReal.ofReal u < stopTime g s a ρ M A p.2}
        (fun u => ψ u (liveFlow g s u p.2)) p.1) := by
    have hset : MeasurableSet {p : ℝ × Config g N | ENNReal.ofReal p.1 < stopTime g s a ρ M A p.2} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hτ.comp measurable_snd)
    have : (fun p : ℝ × Config g N =>
      Set.indicator {u : ℝ | ENNReal.ofReal u < stopTime g s a ρ M A p.2}
        (fun u => ψ u (liveFlow g s u p.2)) p.1) =
        Set.indicator {p : ℝ × Config g N | ENNReal.ofReal p.1 < stopTime g s a ρ M A p.2}
          (fun p => ψ p.1 (liveFlow g s p.1 p.2)) := by
      ext p; simp [Set.indicator]
    rw [this]
    exact (hψ.comp (measurable_fst.prodMk hf2)).indicator hset
  have hFm : Measurable F := Measurable.lintegral_prod_left' (μ := volume.restrict (Icc 0 T)) hmeas
  have hsub : E ⊆ {Z | c ≤ F Z} := by
    intro Z hZ
    obtain ⟨t, ht0, htT, hτt, hc⟩ := hE Z hZ
    refine le_trans hc ?_
    rw [setLIntegral_congr (Ico_ae_eq_Icc (μ := volume) (a := 0) (b := t)).symm]
    have h1 : ∫⁻ u in Ico 0 t, ψ u (liveFlow g s u Z) =
        ∫⁻ u in Ico 0 t, Set.indicator {u : ℝ | ENNReal.ofReal u < stopTime g s a ρ M A Z}
          (fun u => ψ u (liveFlow g s u Z)) u := by
      refine setLIntegral_congr_fun measurableSet_Ico (fun u hu => ?_)
      rw [Set.indicator_of_mem]
      show ENNReal.ofReal u < stopTime g s a ρ M A Z
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hu.1, hu.2])).2 hu.2) hτt
    rw [h1]
    refine lintegral_mono_set ?_
    exact Ico_subset_Icc_self.trans (Icc_subset_Icc_right htT)
  calc c * initialLaw g β ρ N E ≤ c * initialLaw g β ρ N {Z | c ≤ F Z} := by gcongr
    _ ≤ ∫⁻ Z, F Z ∂initialLaw g β ρ N := mul_meas_ge_le_lintegral₀ hFm.aemeasurable c
    _ = ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (ψ t) := by
      haveI : IsProbabilityMeasure (initialLaw g β ρ N) :=
        (FlowProofs.laws_probability_proof g hg s β Cρ hβ hCρ ρ heq N hN).1
      rw [hF]
      refine (lintegral_lintegral_swap (μ := initialLaw g β ρ N) (ν := volume.restrict (Icc 0 T))
        (f := fun Z u => Set.indicator {u : ℝ | ENNReal.ofReal u < stopTime g s a ρ M A Z}
          (fun u => ψ u (liveFlow g s u Z)) u) ?_).trans ?_
      · exact (hmeas.comp (measurable_swap)).aemeasurable
      · refine lintegral_congr (fun u => ?_)
        unfold stoppedExpect
        refine lintegral_congr (fun Z => ?_)
        by_cases h : ENNReal.ofReal u < stopTime g s a ρ M A Z <;> simp [Set.indicator, h]

end ThermalChaos.StopProofs
