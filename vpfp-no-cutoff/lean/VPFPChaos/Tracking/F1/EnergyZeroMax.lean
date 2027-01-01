module

public import VPFPChaos.Tracking.F1.EnergyInitial
public import VPFPChaos.Tracking.F1.EnergyAe
public import VPFPChaos.Tracking.F1.EnergyZero
public import VPFPChaos.Tracking.F1.Existence

/-!
# Block F1: maximal energy estimate at zero diffusivity

At `ν = 0`, the truncated energy is conserved along solutions (`trkF1_nuZeroEnergy`), so the
maximal-energy expectation reduces to the initial energy expectation bound
(`trkF1_initial_energy_le`). This file proves the `ν = 0` case of the F1 energy maximal
estimate, with the exact frozen supremum `⨆ t ∈ Icc 0 T, trkF1_energy N (Z ω) t`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- **Block F1 energy maximal estimate at `ν = 0`.** For every `IsData` datum with zero
diffusivity, every `N ≥ 2`, `N - N^{1/3} ≤ n ≤ N`, and almost-everywhere solution `Z`, the
expected maximal truncated energy on `[0,T]` is bounded uniformly in `N, n, fIn, W, E, γ`. -/
theorem trkF1_energy_max_nuZero {T C0 m κ : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ 0 fIn W E γ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (n : ℕ),
        (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
        ∀ Z : Config n × Noise n → ℝ → Config n,
          (∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N 0 T ω.1 ω.2 (Z ω)) →
          (∫⁻ ω, (⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t)
            ∂(sampleLaw n fIn W)) ≤ ENNReal.ofReal C := by
  classical
  haveI : IsProbabilityMeasure (initialMeasure fIn) := trkF1_initialMeasure_isProb hD.mass
  haveI : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  obtain ⟨C, hCpos, hinit⟩ := trkF1_initial_energy_le (fIn := fIn) hD hm hκ
  refine ⟨C, hCpos, fun N hN n hnlo hnhi Z hZ => ?_⟩
  have hNpos : 0 < N := by omega
  have hnpos : 0 < n := trkF1_n_pos_of_bounds hN hnlo
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  let f : Config n → ℝ≥0∞ := fun z => trkF1_energy N (fun _ : ℝ => z) 0
  have hfmeas : Measurable f := trkF1_energy_config_measurable N 0
  have hZ0 : ∀ᵐ ω ∂P, Z ω 0 = ω.1 := by
    filter_upwards [hZ] with ω hω
    funext i
    refine Prod.ext ?_ ?_
    · have h := hω.position 0 ⟨le_rfl, hT.le⟩ i
      simpa using h
    · have h := hω.velocity 0 ⟨le_rfl, hT.le⟩ i
      simpa using h
  have hsup_eq : ∀ᵐ ω ∂P,
      (⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t) = f ω.1 := by
    filter_upwards [hZ, hZ0] with ω hω hω0
    have hconst := trkF1_nuZeroEnergy hNpos hnpos hT.le hω
    have hsep0 : ∀ i j : Fin n, i ≠ j → ‖(ω.1 i).1 - (ω.1 j).1‖ ≠ 0 := by
      intro i j hij
      have hne : (ω.1 i).1 - (ω.1 j).1 ≠ 0 := by
        rw [← hω0]
        exact sub_ne_zero.mpr (hω.noCollision 0 ⟨le_rfl, hT.le⟩ i j hij)
      exact norm_ne_zero_iff.mpr hne
    have hE0 := trkF1_energy_eq_ofReal N hNpos (Z := fun _ : ℝ => ω.1) (t := 0) hsep0
    have hval : ∀ t ∈ Icc (0 : ℝ) T,
        trkF1_energy N (Z ω) t = ENNReal.ofReal (trkF1_energyReal N (ω.1)) := by
      intro t ht
      have hsep : ∀ i j : Fin n, i ≠ j →
          ‖(Z ω t i).1 - (Z ω t j).1‖ ≠ 0 := by
        intro i j hij
        exact norm_ne_zero_iff.mpr
          (sub_ne_zero.mpr (hω.noCollision t ht i j hij))
      rw [trkF1_energy_eq_ofReal N hNpos (Z := Z ω) (t := t) hsep]
      rw [hconst t ht]
      rw [← hω0]
    change (⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t)
      = trkF1_energy N (fun _ : ℝ => ω.1) 0
    rw [hE0]
    refine le_antisymm ?_ ?_
    · exact iSup₂_le (fun t ht => le_of_eq (hval t ht))
    · have h0 := hval 0 ⟨le_rfl, hT.le⟩
      rw [← h0]
      exact le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) T) =>
        trkF1_energy N (Z ω) t) 0 ⟨le_rfl, hT.le⟩
  have hcongr : (∫⁻ ω, (⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t) ∂P)
      = ∫⁻ ω, f ω.1 ∂P := lintegral_congr_ae hsup_eq
  have hfst : (∫⁻ ω : Config n × Noise n, f ω.1 ∂P)
      = ∫⁻ z : Config n, f z ∂(Measure.pi fun _ : Fin n => initialMeasure fIn) := by
    dsimp [P, sampleLaw]
    have hmeas_f : Measurable (fun ω : Config n × Noise n => f ω.1) :=
      hfmeas.comp measurable_fst
    rw [lintegral_prod _ hmeas_f.aemeasurable]
    haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin n => W) := by infer_instance
    simp [lintegral_const, measure_univ]
  calc (∫⁻ ω, (⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t) ∂P)
      = ∫⁻ ω, f ω.1 ∂P := hcongr
    _ = ∫⁻ z : Config n, f z ∂(Measure.pi fun _ : Fin n => initialMeasure fIn) := hfst
    _ ≤ ENNReal.ofReal C := hinit N hN n hnhi

end VPFPChaos.Tracking.F1
