module
public import RepulsiveChaos.Step.Rest.ExteriorComparison
public import RepulsiveChaos.Step.Rest.ColumnPacking

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Integrate the two actual column packing estimates and enlarge the
geometry constants/exponent once, before choosing N. -/
theorem exterior_secant_all (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) (tuning : StepTuning) (ht : tuning.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata →
      s.δ = δ → s.σ = σ → s.tuning = tuning →
      ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool,
      (∑ i ∈ S, ∫ t in Icc s.a s.b, ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (physical s t) Finset.univ i -
          exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (refStep s back t) Finset.univ i‖) ≤
        C*logScale N^K*(spacingD N)^2*(∑ j, maxStepError s back j) := by
  obtain ⟨Cp,hCp,Kp,Np,hpack⟩ := column_packing_both δ T pad Cdata cdata Cgeom Kgeom hδ hδ' hgeom tuning ht
  let Cg := max Cgeom Cp
  let Kg := max Kgeom Kp
  have hCg : 0 < Cg := hgeom.trans_le (le_max_left _ _)
  obtain ⟨C,hC,hsec⟩ := exterior_secant_both_columns δ σ T pad Cdata cdata Cg Kg χ hχ hδ hδ' hσ hσ' hCg
  refine ⟨C,hC,Kg,max Np 2,?_⟩
  intro N hN s hs hδs hσs htune S hS back
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hL := step_logScale_one_le hN2
  have hS' := small_geometry_mono s S hL (le_max_left Cgeom Cp) (le_max_left Kgeom Kp) hgeom.le hS
  apply hsec N hN2 s hs hδs hσs S hS' back
  intro Y hY j
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  have hside : 0 < stepSide s.tuning N := by unfold stepSide; exact mul_pos hs.2.2.2.2.2.1.1 hD
  have hYc : ContinuousOn Y (Icc s.a s.b) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hY
    rcases hY with rfl|rfl
    · exact (particleFlow_cont_all s.δ s.σ s.initial).continuousOn
    · have hs' := hs
      obtain ⟨_,_,_,_,_,_,hd,htr,_,ha,hb,_⟩ := hs'
      exact continuousOn_pi.mpr fun i => refStep_continuousOn s hd.pad_pos htr.1 ha hb back i
  have hsumI : IntegrableOn (fun t => ∑ i ∈ S.filter (fun i => i≠j),
        charge N/(max (stepSide s.tuning N) (pairDist (Y t) i j))^3) (Icc s.a s.b) := by
    simp_rw [← invCubeEntry_column]
    exact integrable_finsetSum _ (fun i _ => (invCubeEntry_continuousOn s Y hside hYc i j).integrableOn_compact isCompact_Icc)
  have hconstI : IntegrableOn (fun _ : ℝ => Cp*logScale N^Kp) (Icc s.a s.b) :=
    integrableOn_const (by simp)
  have hb := hs.2.2.2.2.2.2.2.2.2.2.1.1
  calc
    _ ≤ ∫ _ in Icc s.a s.b,Cp*logScale N^Kp :=
      setIntegral_mono_on hsumI hconstI measurableSet_Icc (fun t ht' =>
        hpack N ((le_max_left _ _).trans hN) s hs hδs htune S hS back Y hY j t ht')
    _ = (s.b-s.a)*(Cp*logScale N^Kp) := by
      rw [setIntegral_const,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hb),smul_eq_mul]
    _ ≤ spacingD N*(Cp*logScale N^Kp) :=
      mul_le_mul_of_nonneg_right (step_length_le_spacing T pad Cdata cdata s hs) (by positivity)
    _ ≤ spacingD N*(Cg*logScale N^Kg) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hL (le_max_right _ _)) (by positivity) hCg.le) hD.le
    _ = _ := by ring

/-- Exact corrected CP7. The explicit reference-column premise is redundant
because the actual fixed-tuning packing estimates now supply both columns. -/
theorem exterior_secant (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) (tuning : StepTuning) (ht : tuning.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ → s.tuning = tuning →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool,
      (∀ j, (∫ t in Icc s.a s.b, ∑ i ∈ S.filter (fun i => i ≠ j),
        charge N/(max (stepSide s.tuning N) (pairDist (refStep s back t) i j))^3) ≤ Cgeom*spacingD N*logScale N^Kgeom) →
      (∑ i ∈ S, ∫ t in Icc s.a s.b, ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (physical s t) Finset.univ i -
          exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (refStep s back t) Finset.univ i‖) ≤
        C*logScale N^K*(spacingD N)^2*(∑ j, maxStepError s back j) := by
  obtain ⟨C,hC,K,N₀,h⟩ := exterior_secant_all δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom tuning ht
  exact ⟨C,hC,K,N₀,fun N hN s hs hδs hσs htune S hS back _ => h N hN s hs hδs hσs htune S hS back⟩

end RepulsiveChaos.StepRest
