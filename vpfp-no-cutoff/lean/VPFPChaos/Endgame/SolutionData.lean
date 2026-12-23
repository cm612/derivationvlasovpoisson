module

public import VPFPChaos.Endgame.SolutionUniform

/-!
# ENDGAME FILE 2: `solution_data` (blueprint `ENDGAME.md`, `Endgame.lean` lines 165-174)

The constants `T1, Cρ, Cℓ` are chosen first and depend only on `(I, α, Mα, Λ)` (through `B0` of
`data_normB_le`, the `Bd` of `nonlinear_exists`, and the universal constants of `rho_bounds`,
`field_oneField_u`). Every probability solution `(f, E)` on `[0,T] ⊆ [0,T1]` with initial density `fIn`
has `f t = ρ_t`, the density of the B-solution `h` of `nonlinear_exists` (with the periodic extension
`perExt fIn` as initial datum, as in `prob_solution_nonlinear`), by `nonlinear_unique_B`.

The bounds of `OneField`, `PosLaw` and the field are then those of `h`, with the uniform constants.
The marginal identity `margAt (canonicalField f) = f` is obtained from `margAt_fieldOf_eq` and the
congruence `margAt_congr_field` (`canonicalField = fieldOf h` on `[0,T] × Pos` by `canonicalField_eq`).
-/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open VPFPChaos
open scoped NNReal ENNReal

/-- The solution data: `T1 ≤ 1` and the constants `Cρ, Cℓ` of the position law and of the field,
chosen before `T`, `fIn` and `f`. -/
theorem solution_data (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T1 : ℝ≥0) (Cρ Cℓ : ℝ), 0 < T1 ∧ T1 ≤ 1 ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T1 → ∀ fIn : Phase → ℝ,
      IsInitialDensity I.geom α Mα Λ fIn → ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos),
        IsProbSolution I T fIn f E →
        OneField T (canonicalField I f) (fun t => Cℓ * t ^ (-(9 / (2 * 256) : ℝ))) ∧
        (∃ ME : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖canonicalField I f t x‖ ≤ ME) ∧
        (∀ t ∈ Icc (0 : ℝ) T, PosLaw I.geom (marginalX (f t)) Cρ) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x, Integrable (fun y => I.K (x - y)) (marginalX (f t))) ∧
        (∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W → ∀ t ∈ Icc (0 : ℝ) T,
          margAt I T fIn (canonicalField I f) W t = f t) := by
  obtain ⟨B0, hB0, hB⟩ := data_normB_le I α Mα Λ hα
  obtain ⟨T0, hT0, Bd, hex⟩ := nonlinear_exists I B0 hB0
  obtain ⟨Cr, hCr0, hrhoB⟩ := rho_bounds I.geom
  obtain ⟨Cℓ, hCℓ0, hFU⟩ := field_oneField_u I B0 hB0 Bd
  refine ⟨Real.toNNReal T0, Cr * Bd, Cℓ, Real.toNNReal_pos.mpr hT0.1,
    Real.toNNReal_le_one.mpr hT0.2, ?_⟩
  intro T hT0' hTT1 fIn hfI f E hs
  have hTT0 : (T : ℝ) ≤ T0 := by
    have h1 : (T : ℝ) ≤ ((Real.toNNReal T0 : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hTT1
    rwa [Real.coe_toNNReal _ hT0.1.le] at h1
  have hTr : (T : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨NNReal.coe_pos.mpr hT0', hTT0.trans hT0.2⟩
  have hgm : Measurable (perExt I.geom fIn) := perExt_measurable I.geom hfI.1
  have hgper := perExt_periodic I.geom fIn
  have hgB : normB I.geom (perExt I.geom fIn) ≤ ENNReal.ofReal B0 := hB fIn hfI
  have hgfin : normB I.geom (perExt I.geom fIn) < ⊤ := lt_of_le_of_lt hgB ENNReal.ofReal_lt_top
  obtain ⟨h, hhs, hdu0⟩ := hex (perExt I.geom fIn) hgm hgper hgB
  have hh : BSolution I.geom (T : ℝ) h Bd :=
    ⟨hhs.meas, hhs.periodic, fun t ht => hhs.bound t ⟨ht.1, ht.2.trans hTT0⟩⟩
  have hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ (perExt I.geom fIn) (fieldOf I h) h t z :=
    fun t ht => hdu0 t ⟨ht.1, ht.2.trans hTT0⟩
  -- identification `f t = ρ_t` through the uniqueness of B-solutions
  obtain ⟨Bd', h', hh', hfw', hpos', hdu'⟩ :=
    prob_solution_nonlinear I hTr hfI.1 (fun z => hfI.2.1 z) hgfin hs
  have hu := nonlinear_unique_B I (T : ℝ) hTr (perExt I.geom fIn) hgm hgper hgfin hh hh' hdu hdu'
  have hf_eq : ∀ t ∈ Icc (0 : ℝ) T, f t = (volume.restrict I.geom.domain).withDensity
      (fun z => ENNReal.ofReal (h t z)) := by
    intro t ht
    rw [hfw' t ht]
    refine withDensity_congr_ae ?_
    filter_upwards [hu t ht] with z hz
    simp [hz]
  have hnn_h : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain), 0 ≤ h t z := by
    intro t ht
    filter_upwards [hu t ht, hpos' t ht] with z hz hz0
    rw [← hz]
    exact hz0
  have hcan : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, canonicalField I f t x = fieldOf I h t x := by
    intro t ht x
    obtain ⟨hm, hint⟩ := slice_facts I.geom hh ht
    exact canonicalField_eq I h f t (hf_eq t ht) (hnn_h t ht) hm hint x
  have hF : OneField (T : ℝ) (fieldOf I h) (fun t => Cℓ * t ^ (-(9 / (2 * 256) : ℝ))) :=
    hFU hTr hh hgm hgper hgB hdu
  have hFc : OneField (T : ℝ) (canonicalField I f) (fun t => Cℓ * t ^ (-(9 / (2 * 256) : ℝ))) :=
    oneField_congr hF (fun t ht x => hcan t ht x)
  refine ⟨hFc, ?_, ?_, ?_, ?_⟩
  · obtain ⟨CN, hCN0, hfb, -⟩ := field_const I
    refine ⟨CN * max Bd 0, fun t ht x => ?_⟩
    rw [hcan t ht x]
    have hBp0 : 0 ≤ max Bd 0 := le_max_right _ _
    have hb : normB I.geom (h t) ≤ ENNReal.ofReal (max Bd 0) :=
      (hh.bound t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    exact hfb h t (max Bd 0) hBp0 (measurable_slice_of hh.meas t) (hh.periodic t) hb x
  · intro t ht
    rw [hf_eq t ht]
    obtain ⟨hm, hint⟩ := slice_facts I.geom hh ht
    obtain ⟨-, hsum⟩ := rho_facts I hh hCr0 (fun {g} hg hgp => hrhoB hg hgp) ht
    exact posLaw_marginal I.geom hm (hnn_h t ht) hint (le_trans (le_add_left le_rfl) hsum)
  · intro t ht x
    exact integrable_kernel_marginal I hh hTr ht (hf_eq t ht) (hnn_h t ht) x
  · intro W hW t ht
    have hcongr := margAt_congr_field (I := I) T fIn hFc (fun s hs x => hcan s hs x) hW t
    rw [hcongr]
    have hfo := margAt_fieldOf_eq I hα hTr hfI hh hdu hgfin hW t ht
    rw [hfo.1, hf_eq t ht]

end VPFPChaos.Endgame
