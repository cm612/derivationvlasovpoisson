module

public import VPFPChaos.Tracking.X2.X2MeshCond

/-!
# X2: conditional MGF bounds for the component and energy martingales

This module discharges the geometric and measurability hypotheses of
`trkX2_condMGF_cut` for the two square-root functionals `sqrt(H_J)` and
`sqrt(1+E)`, using the smooth compactly supported cutoffs and the local `C²`
regularity away from collisions.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.Interface
  VPFPChaos.Tracking.S1 CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- On an open box in `Config N`, all distinct particles are at distinct positions. -/
lemma trkX2_openBox_noCollision {N : ℕ} {n : ℕ} {z : Config N}
    (hz : trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z) :
    ∀ i j : Fin N, i ≠ j → (z i).1 ≠ (z j).1 := by
  intro i j hij heq
  have h := hz.2.2 i j hij
  rw [heq, sub_self, norm_zero] at h
  have hpos := trkX2_cutρ_pos n
  linarith

/-- Generic conditional MGF bound for a fixed component `H_J`. -/
theorem trkX2_condMGF_H
    {T C0 m κ L0 ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {Eref : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} (hN : 2 ≤ N) (hRange : InRange L0 ν N)
    (lam : ℝ) (J : Finset (Fin N)) (s t : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Integrable (fun ω => Real.exp (lam * trkX2_martWin ν (fun z => Real.sqrt (trkX2_H N J z))
        (fun u ω' => trkX2_canZ (wholeI ν hν) T hT
          (Measure.pi fun _ : Fin N => initialMeasure fIn)
          (by infer_instance) W hData.wiener ω' (u : ℝ))
        s t ω)) (sampleLaw N fIn W) ∧
    ((sampleLaw N fIn W)[
        fun ω => Real.exp (lam * trkX2_martWin ν (fun z => Real.sqrt (trkX2_H N J z))
          (fun u ω' => trkX2_canZ (wholeI ν hν) T hT
            (Measure.pi fun _ : Fin N => initialMeasure fIn)
            (by infer_instance) W hData.wiener ω' (u : ℝ))
          s t ω) |
        VPFPChaos.Dynkin.filt (U := Config N) (N := N) (Real.toNNReal s)])
      ≤ᵐ[sampleLaw N fIn W] fun _ => Real.exp (ν * lam ^ 2 * (1 : ℝ) * (t - s)) := by
  refine trkX2_condMGF_cut (T := T) (C0 := C0) (m := m) (κ := κ) (L0 := L0) (ν := ν)
    hT hm hκ hν hν1 hData hN hRange (lam := lam)
    (f := fun z => Real.sqrt (trkX2_H N J z)) (carre := trkX2_carreH N J)
    (Crate := 1) (by norm_num) ?_ ?_ ?_
    (g := fun n => trkX2_Hcut N J (trkX2_cutρ n) (trkX2_cutM n) (trkX2_cutR n))
    (rate := fun n z β => trkX2_rateH N J (trkX2_cutρ n) (trkX2_cutM n) (trkX2_cutR n)
      ν lam z β)
    ?_ ?_ ?_ ?_ ?_ s t hs0 hst htT (trkX2_measurable_carreH N J)
  · intro z
    exact ⟨trkX2_carreH_nonneg N J z, trkX2_carreH_le_one N J z⟩
  · intro n z hz
    have hno := trkX2_openBox_noCollision hz
    exact trkX2_genK_continuousAt_of_contDiffAt (σ := ν)
      (trkX2_sqrt_H_contDiffAt J hno) (trkX2_forceC_continuousAt hno)
  · intro n z hz
    exact trkX2_carreH_continuousAt N J (trkX2_openBox_noCollision hz)
  · intro n
    exact trkX2_Hcut_contDiff N J (trkX2_cutρ_pos n)
  · intro n
    exact trkX2_Hcut_hasCompactSupport N J _ _ _
  · intro n z hz
    exact trkX2_Hcut_eq_sqrt N J (trkX2_cutR_nonneg n) (trkX2_cutM_pos n)
      (trkX2_cutρ_pos n) (trkX2_openBox_subset_goodBox hz)
  · intro n z β hz
    exact trkX2_rateH_eq_openBox N J (trkX2_cutR_nonneg n) (trkX2_cutM_pos n)
      (trkX2_cutρ_pos n) hz ν lam β
  · intro n z β
    exact trkX2_genK_expCut_H N J (trkX2_cutρ_pos n) ν lam z β

/-- Generic conditional MGF bound for the total energy `sqrt(1 + E)`. -/
theorem trkX2_condMGF_E
    {T C0 m κ L0 ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {Eref : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} (hN : 2 ≤ N) (hRange : InRange L0 ν N)
    (lam : ℝ) (s t : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Integrable (fun ω => Real.exp (lam * trkX2_martWin ν (fun z => Real.sqrt (1 + trkX2_energyR N z))
        (fun u ω' => trkX2_canZ (wholeI ν hν) T hT
          (Measure.pi fun _ : Fin N => initialMeasure fIn)
          (by infer_instance) W hData.wiener ω' (u : ℝ))
        s t ω)) (sampleLaw N fIn W) ∧
    ((sampleLaw N fIn W)[
        fun ω => Real.exp (lam * trkX2_martWin ν (fun z => Real.sqrt (1 + trkX2_energyR N z))
          (fun u ω' => trkX2_canZ (wholeI ν hν) T hT
            (Measure.pi fun _ : Fin N => initialMeasure fIn)
            (by infer_instance) W hData.wiener ω' (u : ℝ))
          s t ω) |
        VPFPChaos.Dynkin.filt (U := Config N) (N := N) (Real.toNNReal s)])
      ≤ᵐ[sampleLaw N fIn W] fun _ => Real.exp (ν * lam ^ 2 * (1 / (N : ℝ)) * (t - s)) := by
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  refine trkX2_condMGF_cut (T := T) (C0 := C0) (m := m) (κ := κ) (L0 := L0) (ν := ν)
    hT hm hκ hν hν1 hData hN hRange (lam := lam)
    (f := fun z => Real.sqrt (1 + trkX2_energyR N z)) (carre := trkX2_carreE N)
    (Crate := 1 / (N : ℝ)) (by positivity) ?_ ?_ ?_
    (g := fun n => trkX2_Ecut N (trkX2_cutρ n) (trkX2_cutM n) (trkX2_cutR n))
    (rate := fun n z β => trkX2_rateE N (trkX2_cutρ n) (trkX2_cutM n) (trkX2_cutR n)
      ν lam z β)
    ?_ ?_ ?_ ?_ ?_ s t hs0 hst htT (trkX2_measurable_carreE hNpos)
  · intro z
    exact ⟨trkX2_carreE_nonneg N z, trkX2_carreE_le_inv N hNpos z⟩
  · intro n z hz
    have hno := trkX2_openBox_noCollision hz
    exact trkX2_genK_continuousAt_of_contDiffAt (σ := ν)
      (trkX2_sqrt_energy_contDiffAt hno) (trkX2_forceC_continuousAt hno)
  · intro n z hz
    exact trkX2_carreE_continuousAt hNpos (trkX2_openBox_noCollision hz)
  · intro n
    exact trkX2_Ecut_contDiff N (trkX2_cutρ_pos n)
  · intro n
    exact trkX2_Ecut_hasCompactSupport N _ _ _
  · intro n z hz
    exact trkX2_Ecut_eq_sqrt N (trkX2_cutR_nonneg n) (trkX2_cutM_pos n)
      (trkX2_cutρ_pos n) (trkX2_openBox_subset_goodBox hz)
  · intro n z β hz
    exact trkX2_rateE_eq_openBox N (trkX2_cutR_nonneg n) (trkX2_cutM_pos n)
      (trkX2_cutρ_pos n) hz ν lam β
  · intro n z β
    exact trkX2_genK_expCut_E N (trkX2_cutρ_pos n) ν lam z β

end VPFPChaos.Tracking.X2
