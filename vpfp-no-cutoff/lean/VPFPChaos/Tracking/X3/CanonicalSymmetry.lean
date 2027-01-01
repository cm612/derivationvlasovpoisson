module

public import VPFPChaos.Tracking.X3.Permutation
public import VPFPChaos.Tracking.Interface.R3
public import VPFPChaos.Tracking.F3.Measurability
public import VPFPChaos.Tracking.F1.PosExistence

/-!
# X3 support: symmetry of the canonical solution and of `dev`

For positive diffusivity the canonical measurable solution is unique almost
everywhere.  Relabelling inputs and particles therefore permutes canonical
solutions, and every almost-everywhere solution of `IsSol` inherits the same
permutation covariance.  Consequently the maximal deviation `trkR3E` of
particle `i` and particle `j` have equal `L^p` moments, and the same holds on
events determined symmetrically by the stopping time.

Main declarations: `trkX3_zcan_equivariant_ae`,
`trkX3_sol_eq_zcan_ae`, `trkX3_path_perm_ae`, `trkX3_dev_perm_ae`,
`trkX3_e_perm_ae`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X3

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface

/-- Almost-everywhere permutation equivariance of the canonical solution. -/
lemma trkX3_zcan_equivariant_ae
    {T C0 m κ ν L0 : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hData : IsData T C0 m κ ν fIn W E γ) (σ : Equiv.Perm (Fin N)) :
    ∀ᵐ ω ∂(sampleLaw N fIn W), ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      VPFPChaos.Tracking.F1.trkF1_Zcan
          (VPFPChaos.Tracking.F1.trkF1_scaledI N N (by omega : 0 < N) (by omega : 0 < N)
            ν (VPFPChaos.Tracking.F3.trkF3_nu_pos_of_inRange hL0 hN hIn))
          ⟨T, hT.le⟩ (trkX3_permSample σ ω) ⟨t, ht⟩ =
        trkX3_permConfig σ (VPFPChaos.Tracking.F1.trkF1_Zcan
          (VPFPChaos.Tracking.F1.trkF1_scaledI N N (by omega : 0 < N) (by omega : 0 < N)
            ν (VPFPChaos.Tracking.F3.trkF3_nu_pos_of_inRange hL0 hN hIn))
          ⟨T, hT.le⟩ ω ⟨t, ht⟩) := by
  have hNpos : 0 < N := by omega
  have hnpos : 0 < N := by omega
  have hνpos : 0 < ν := VPFPChaos.Tracking.F3.trkF3_nu_pos_of_inRange hL0 hN hIn
  have : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Tracking.F3.trkF3_initialMeasure_isProb hData.mass
  obtain ⟨Zpos, hZpos⟩ := VPFPChaos.Tracking.F1.trkF1_exists_pos_of_isData
    N N hNpos hnpos ν hνpos T hT (C₀ := C0) (m := m) (κ := κ) hData
  have hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
    have hnn : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg (by exact_mod_cast (by omega : 0 ≤ N)) _
    linarith
  have hae := VPFPChaos.Tracking.F3.trkF3_canonical_eq_ae
    (T := T) (C0 := C0) (m := m) (κ := κ) (ν := ν) (L0 := L0) (N := N) (n := N)
    (fIn := fIn) (W := W) (E := E) (γ := γ)
    hT hN hL0 hIn hnlow hData hZpos
  have hnoise := VPFPChaos.Tracking.F1.trkF1_ae_noise_zero fIn W hData.wiener N
  filter_upwards [hae, hnoise, hZpos] with ω hω hw0 hsolω
  have hw0perm : ∀ i : Fin N, noiseAt ((trkX3_permSample σ ω).2 i) 0 = 0 := by
    intro i
    exact hw0 (σ i)
  have hsolperm : trkF1_IsSolN N ν T (trkX3_permSample σ ω).1 (trkX3_permSample σ ω).2
      (fun t => trkX3_permConfig σ (Zpos ω t)) :=
    trkX3_isSolN_perm σ hsolω
  intro t ht
  have huniq := VPFPChaos.Tracking.F1.trkF1_Zcan_eq_of_isSolN
    (N := N) (n := N) hNpos hnpos hνpos (Tnn := ⟨T, hT.le⟩) hsolperm hw0perm t ht
  rw [← huniq]
  exact congrArg (fun z : Config N => trkX3_permConfig σ z) (hω t ht)

/-- Every almost-everywhere `IsSol` solution agrees with the canonical solution. -/
lemma trkX3_sol_eq_zcan_ae
    {T C0 m κ ν L0 : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config N × Noise N → ℝ → Config N} (hSol : Solves T ν fIn W Z) :
    ∀ᵐ ω ∂(sampleLaw N fIn W), ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      Z ω t = VPFPChaos.Tracking.F1.trkF1_Zcan
        (VPFPChaos.Tracking.F1.trkF1_scaledI N N (by omega : 0 < N) (by omega : 0 < N)
          ν (VPFPChaos.Tracking.F3.trkF3_nu_pos_of_inRange hL0 hN hIn))
        ⟨T, hT.le⟩ (ω.1, ω.2) ⟨t, ht⟩ := by
  have hZ : ∀ᵐ ω ∂(sampleLaw N fIn W),
      trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) :=
    hSol.mono fun ω hω => (trkX3_isSol_iff_isSolN).mp hω
  have hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
    have hnn : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg (by exact_mod_cast (by omega : 0 ≤ N)) _
    linarith
  exact VPFPChaos.Tracking.F3.trkF3_canonical_eq_ae
    (T := T) (C0 := C0) (m := m) (κ := κ) (ν := ν) (L0 := L0) (N := N) (n := N)
    (fIn := fIn) (W := W) (E := E) (γ := γ)
    hT hN hL0 hIn hnlow hData hZ

/-- Permutation covariance of any almost-everywhere `IsSol` solution. -/
lemma trkX3_path_perm_ae
    {T C0 m κ ν L0 : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config N × Noise N → ℝ → Config N} (hSol : Solves T ν fIn W Z)
    (σ : Equiv.Perm (Fin N)) :
    ∀ᵐ ω ∂(sampleLaw N fIn W), ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      Z (trkX3_permSample σ ω) t = trkX3_permConfig σ (Z ω t) := by
  have hMP := trkX3_measurePreserving_permSample (N := N) hData σ
  have hZeq := trkX3_sol_eq_zcan_ae (N := N) hT hN hL0 hIn hData hSol
  have hZeqperm := hMP.quasiMeasurePreserving.ae hZeq
  have hZcan := trkX3_zcan_equivariant_ae (N := N) hT hN hL0 hIn hData σ
  filter_upwards [hZeq, hZeqperm, hZcan] with ω hω hωp hσ
  intro t ht
  have hp : trkX3_permSampleEquiv σ ω = trkX3_permSample σ ω :=
    trkX3_permSampleEquiv_apply σ ω
  have hωp' : Z (trkX3_permSample σ ω) t =
      VPFPChaos.Tracking.F1.trkF1_Zcan
        (VPFPChaos.Tracking.F1.trkF1_scaledI N N (by omega : 0 < N) (by omega : 0 < N)
          ν (VPFPChaos.Tracking.F3.trkF3_nu_pos_of_inRange hL0 hN hIn))
        ⟨T, hT.le⟩ (trkX3_permSample σ ω) ⟨t, ht⟩ := by
    rw [← hp]
    exact hωp t ht
  have h1 := hωp'
  have h2 : VPFPChaos.Tracking.F1.trkF1_Zcan
        (VPFPChaos.Tracking.F1.trkF1_scaledI N N (by omega : 0 < N) (by omega : 0 < N)
          ν (VPFPChaos.Tracking.F3.trkF3_nu_pos_of_inRange hL0 hN hIn))
        ⟨T, hT.le⟩ (trkX3_permSample σ ω) ⟨t, ht⟩ =
      trkX3_permConfig σ (VPFPChaos.Tracking.F1.trkF1_Zcan
        (VPFPChaos.Tracking.F1.trkF1_scaledI N N (by omega : 0 < N) (by omega : 0 < N)
          ν (VPFPChaos.Tracking.F3.trkF3_nu_pos_of_inRange hL0 hN hIn))
        ⟨T, hT.le⟩ (ω.1, ω.2) ⟨t, ht⟩) := hσ t ht
  have h3 : trkX3_permConfig σ (VPFPChaos.Tracking.F1.trkF1_Zcan
        (VPFPChaos.Tracking.F1.trkF1_scaledI N N (by omega : 0 < N) (by omega : 0 < N)
          ν (VPFPChaos.Tracking.F3.trkF3_nu_pos_of_inRange hL0 hN hIn))
        ⟨T, hT.le⟩ (ω.1, ω.2) ⟨t, ht⟩) =
      trkX3_permConfig σ (Z ω t) :=
    congrArg (trkX3_permConfig σ) (hω t ht).symm
  exact h1.trans (h2.trans h3)

/-- Relabelling permutes the deviation `dev` of particle `i` to particle `σ i`. -/
lemma trkX3_dev_perm_ae
    {T C0 m κ ν L0 : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config N × Noise N → ℝ → Config N} (hSol : Solves T ν fIn W Z)
    (σ : Equiv.Perm (Fin N)) :
    ∀ᵐ ω ∂(sampleLaw N fIn W), ∀ (i : Fin N) (t : ℝ), t ∈ Icc (0 : ℝ) T →
      dev Z γ (trkX3_permSample σ ω) i t = dev Z γ ω (σ i) t := by
  have hpath := trkX3_path_perm_ae (N := N) hT hN hL0 hIn hData hSol σ
  filter_upwards [hpath] with ω hω i t ht
  unfold dev dPhase
  rw [hω t ht]
  simp [trkX3_permSample, trkX3_permConfig]

/-- Relabelling permutes the maximal deviation `trkR3E` of particle `i`. -/
lemma trkX3_e_perm_ae
    {T C0 m κ ν L0 : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config N × Noise N → ℝ → Config N} (hSol : Solves T ν fIn W Z)
    (σ : Equiv.Perm (Fin N)) :
    ∀ᵐ ω ∂(sampleLaw N fIn W), ∀ i : Fin N,
      trkR3E N Z γ (trkX3_permSample σ ω) i T =
        trkR3E N Z γ ω (σ i) T := by
  have hdev := trkX3_dev_perm_ae (N := N) hT hN hL0 hIn hData hSol σ
  filter_upwards [hdev] with ω hω i
  unfold trkR3E
  exact iSup_congr fun t => iSup_congr fun ht => hω i t ht

end VPFPChaos.Tracking.X3
