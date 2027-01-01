module

public import VPFPChaos.Tracking.F1LastStopsAux
public import VPFPChaos.Tracking.F1EnergyMeas
public import VPFPChaos.Tracking.F1.Existence

/-!
# Block F1: the last three stops cost `O(1/N)` given the maximal energy bound

This file proves the elementary reduction from the F1 maximal-energy estimate
`∫⁻ ω, ⨆ t ∈ [0,T], trkF1_energy N (Z ω) t ≤ C` and the initial spatial tail
to the probability bound for the last three stop conditions of `trkF1All`.
It is a partial F1 increment: the positive-diffusivity maximal-energy estimate
itself is not proved here.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Markov bound for the energy supremum event. -/
lemma trkF1_measure_energy_sup_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 0 < N) {Ce : ℝ} (hCe : 0 ≤ Ce) {E : Ω → ℝ≥0∞}
    (hEmeas : AEMeasurable E P) (hE : ∫⁻ ω, E ω ∂P ≤ ENNReal.ofReal Ce) :
    P {ω | ENNReal.ofReal (N : ℝ) ≤ E ω} ≤ ENNReal.ofReal (Ce / (N : ℝ)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmarkov := mul_meas_ge_le_lintegral₀ hEmeas (ENNReal.ofReal (N : ℝ))
  have hle : ENNReal.ofReal (N : ℝ) * P {ω | ENNReal.ofReal (N : ℝ) ≤ E ω} ≤
      ENNReal.ofReal Ce := hmarkov.trans hE
  have hN0 : ENNReal.ofReal (N : ℝ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hNr
  have hmulright : ENNReal.ofReal (N : ℝ) * P {ω | ENNReal.ofReal (N : ℝ) ≤ E ω} ≤
      ENNReal.ofReal (N : ℝ) * ENNReal.ofReal (Ce / (N : ℝ)) := by
    rw [← ENNReal.ofReal_mul hNr.le]
    have heq : (N : ℝ) * (Ce / (N : ℝ)) = Ce := by field_simp [hNr.ne']
    rw [heq]
    exact hle
  exact (ENNReal.mul_le_mul_iff_right hN0 ENNReal.ofReal_ne_top).mp hmulright

/-- Initial-position tail `O(1/N)` for the F1 last-stop estimate, with a constant depending
only on `T, C0, m, κ` (not on `N, n, ν` or the data). -/
lemma trkF1_position_tail_O1N (T C0 m κ : ℝ) (hm : 3 < m) (hκ : 0 < κ) :
    ∃ Ctail : ℝ, 0 ≤ Ctail ∧
      ∀ {N n : ℕ} {ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
        {Eref : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase},
        IsData T C0 m κ ν fIn W Eref γ → 2 ≤ N → (n : ℝ) ≤ (N : ℝ) →
        (sampleLaw n fIn W) {ω : Config n × Noise n |
            ∃ i : Fin n, (N : ℝ) ^ (trkF1_J m) / 2 ≤ ‖(ω.1 i).1‖}
          ≤ ENNReal.ofReal (Ctail / (N : ℝ)) := by
  classical
  obtain ⟨Cρ, hCρ, hρunif⟩ := trkF1_rho_uniform_bound C0 hκ m
  let V : ℝ := volume.real (Metric.ball (0 : Pos) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  let Ctail : ℝ := Cρ * (3 * V * (4 : ℝ) ^ (m - 3) / (m - 3))
  have hpow4 : 0 ≤ (4 : ℝ) ^ (m - 3) := Real.rpow_nonneg (by norm_num) _
  have hmm : 0 < m - 3 := by linarith
  have hCtail : 0 ≤ Ctail := by
    dsimp [Ctail]
    have h3V : 0 ≤ 3 * V := by positivity
    positivity
  refine ⟨Ctail, hCtail, ?_⟩
  intro N n ν fIn W Eref γ hD hN hnhi
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hJg2 : (2 : ℝ) < trkF1_J m := by
    unfold trkF1_J
    have hpos : 0 < 2 / (m - 3) := div_pos (by norm_num) hmm
    linarith
  have hR : (2 : ℝ) ≤ (N : ℝ) ^ (trkF1_J m) / 2 := by
    have hsq : ((2 : ℝ) ^ 2) ≤ (N : ℝ) ^ 2 := by
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hN : (2 : ℝ) ≤ N) 2
    have h2J : (N : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) ^ (trkF1_J m) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (le_of_lt hJg2)
    have h2J' : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (trkF1_J m) := by
      simpa using h2J
    norm_num at hsq
    have hstepA : (2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
      have h := div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 2)
      norm_num at h
      exact h
    have hstepB : (N : ℝ) ^ 2 / 2 ≤ (N : ℝ) ^ (trkF1_J m) / 2 :=
      div_le_div_of_nonneg_right h2J' (by norm_num)
    exact le_trans hstepA hstepB
  have hWprob : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1 := hD.mass
  have hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) := fun x => hρunif hD x
  have htail := trkF1_sampleLaw_position_tail (n := n) (fIn := fIn) (W := W)
    hmass hD.measurable hCρ hm hρ (R := (N : ℝ) ^ (trkF1_J m) / 2) hR
  refine htail.trans ?_
  apply ENNReal.ofReal_le_ofReal
  let J : ℝ := trkF1_J m
  have hpow : (((N : ℝ) ^ J) / 4) ^ (3 - m) =
      (4 : ℝ) ^ (m - 3) * (N : ℝ) ^ (J * (3 - m)) := by
    have h4 : (0 : ℝ) ≤ 4 := by norm_num
    have hx : 0 ≤ (N : ℝ) ^ J := Real.rpow_nonneg hNr.le _
    rw [show ((N : ℝ) ^ J) / 4 = ((N : ℝ) ^ J) * (4 : ℝ)⁻¹ by ring]
    rw [Real.mul_rpow hx (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
    rw [← Real.rpow_mul hNr.le J (3 - m)]
    have h14 : ((4 : ℝ)⁻¹) ^ (3 - m) = (4 : ℝ) ^ (m - 3) := by
      rw [show (3 - m : ℝ) = -(m - 3) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹) (m - 3)]
      rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4) (m - 3), inv_inv]
    rw [h14]
    ring
  have harg : (((N : ℝ) ^ J) / 2) / 2 = ((N : ℝ) ^ J) / 4 := by ring
  have hstep1 : (n : ℝ) * (Cρ * (3 * V *
        (((((N : ℝ) ^ J) / 2) / 2) ^ (3 - m) / (m - 3))))
      ≤ (N : ℝ) * (Cρ * (3 * V *
        (((4 : ℝ) ^ (m - 3) * (N : ℝ) ^ (J * (3 - m))) / (m - 3)))) := by
    rw [harg, hpow]
    have hCρ0 : 0 ≤ Cρ := hCρ
    have h3V : 0 ≤ 3 * V := by positivity
    have hpow4' : 0 ≤ (4 : ℝ) ^ (m - 3) := hpow4
    have hpowN : 0 ≤ (N : ℝ) ^ (J * (3 - m)) := Real.rpow_nonneg hNr.le _
    have hden : 0 < m - 3 := hmm
    gcongr
  have hstep2 : (N : ℝ) * (Cρ * (3 * V *
        (((4 : ℝ) ^ (m - 3) * (N : ℝ) ^ (J * (3 - m))) / (m - 3))))
      = Ctail * ((N : ℝ) * (N : ℝ) ^ (J * (3 - m))) := by
    dsimp [Ctail]
    field_simp [hmm.ne']
  have hexp : (N : ℝ) * (N : ℝ) ^ (J * (3 - m)) ≤ (N : ℝ)⁻¹ := by
    have h1 : (N : ℝ) * (N : ℝ) ^ (J * (3 - m)) =
        (N : ℝ) ^ (1 + J * (3 - m)) := by
      rw [Real.rpow_add hNr 1 (J * (3 - m)), Real.rpow_one]
    rw [h1]
    have hinv : (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg hNr.le, Real.rpow_one]
    rw [hinv]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hJm : J * (m - 3) = 2 * m - 4 := by
      dsimp [J, trkF1_J]
      field_simp [hmm.ne']
      ring
    have hJ3 : J * (3 - m) = -(J * (m - 3)) := by ring
    rw [hJ3, hJm]
    linarith
  have hstep3 : Ctail * ((N : ℝ) * (N : ℝ) ^ (J * (3 - m))) ≤
      Ctail * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hexp hCtail
  have hfinal : Ctail * (N : ℝ)⁻¹ = Ctail / (N : ℝ) := by rw [div_eq_mul_inv]
  exact ((hstep1.trans (le_of_eq hstep2)).trans hstep3).trans (le_of_eq hfinal)

/-- **Block F1, last three stops `O(1/N)`** assuming the F1 maximal-energy estimate
and the a.e. measurability of its supremum.  The constant is independent of `b, N, ν, n`
and the data. -/
theorem trkF1_last_stops_bound
    {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (M0 Ce : ℝ) (hCe : 0 ≤ Ce) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℝ), 0 < b →
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → 0 ≤ ν → ν ≤ 1 →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
        (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        IsData T C0 m κ ν fIn W E γ →
      ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) →
        (n : ℝ) ≤ (N : ℝ) →
      ∀ (Z : Config n × Noise n → ℝ → Config n),
        (∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω)) →
        (∫⁻ ω : Config n × Noise n,
            (⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t) ∂(sampleLaw n fIn W))
          ≤ ENNReal.ofReal Ce →
        (sampleLaw n fIn W) {ω : Config n × Noise n |
            trkF1_initOK N M0 (fun i : Fin n => (ω.1 i).1) ∧
            ∃ t ∈ Icc (0 : ℝ) T, trkF1_lastBad m N (Z ω) t}
          ≤ ENNReal.ofReal (C / (N : ℝ)) := by
  classical
  obtain ⟨Ctail, hCtail, hCtailbound⟩ := trkF1_position_tail_O1N T C0 m κ hm hκ
  let N0 : ℕ := max 2 (Nat.ceil (2 * T))
  let C : ℝ := max (N0 : ℝ) (Ce + Ctail + 1)
  have hN0nat : 2 ≤ N0 := le_max_left 2 (Nat.ceil (2 * T))
  have hN0r : (2 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hN0nat
  have hCpos : 0 < C := by
    have hle : (N0 : ℝ) ≤ C := le_max_left _ _
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro b _hb N ν hN hν0 hν1 fIn W E γ hD n hnlo hnhi Z hZ hE
  classical
  haveI hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkF1_initialMeasure_isProb hD.mass
  haveI hWprob : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hnpos : 0 < n := trkF1_n_pos_of_bounds hN hnlo
  have hEmeas : AEMeasurable (fun ω : Config n × Noise n =>
      ⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t) (sampleLaw n fIn W) :=
    trkF1_energy_sup_aemeasurable (ν := ν) hT hD.wiener hν0 hNpos hnpos hZ
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  haveI hPprob : IsProbabilityMeasure P := by
    dsimp [P, sampleLaw]
    infer_instance
  let A : Set (Config n × Noise n) := {ω |
    trkF1_initOK N M0 (fun i : Fin n => (ω.1 i).1) ∧
      ∃ t ∈ Icc (0 : ℝ) T, trkF1_lastBad m N (Z ω) t}
  let Esup : Set (Config n × Noise n) := {ω |
    ENNReal.ofReal (N : ℝ) ≤ ⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t}
  let Einit : Set (Config n × Noise n) := {ω |
    ∃ i : Fin n, (N : ℝ) ^ (trkF1_J m) / 2 ≤ ‖(ω.1 i).1‖}
  let Gc : Set (Config n × Noise n) := {ω |
    ¬ (trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) ∧ ∀ i : Fin n, noiseAt (ω.2 i) 0 = 0)}
  have hGc_zero : P Gc = 0 := by
    have hgood : ∀ᵐ ω ∂P,
        trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) ∧ ∀ i : Fin n, noiseAt (ω.2 i) 0 = 0 := by
      refine hZ.and ?_
      exact trkF1_ae_noise_zero fIn W hD.wiener n
    rw [ae_iff] at hgood
    simpa [P, Gc] using hgood
  have hEsup_bound : P Esup ≤ ENNReal.ofReal (Ce / (N : ℝ)) := by
    have h := trkF1_measure_energy_sup_le (P := P) (N := N) hNpos hCe
      (E := fun ω : Config n × Noise n => ⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t)
      (by simpa [P] using hEmeas) (by simpa [P] using hE)
    simpa [P, Esup] using h
  have hEinit_bound : P Einit ≤ ENNReal.ofReal (Ctail / (N : ℝ)) := by
    simpa [P, Einit] using hCtailbound (N := N) (n := n) (ν := ν) (fIn := fIn)
      (W := W) (Eref := E) (γ := γ) hD hN hnhi
  by_cases hNlarge : N0 ≤ N
  · -- large `N`: energy and initial-position tails
    have hTN : T * (N : ℝ) ≤ (N : ℝ) ^ (trkF1_J m) / 2 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hJg2 : (2 : ℝ) < trkF1_J m := by
        unfold trkF1_J
        have hpos : 0 < 2 / (m - 3) := div_pos (by norm_num) (by linarith)
        linarith
      have h2J : (N : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) ^ (trkF1_J m) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (le_of_lt hJg2)
      have h2J' : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (trkF1_J m) := by simpa using h2J
      have hNge2T : 2 * T ≤ (N : ℝ) := by
        have hceil : 2 * T ≤ (Nat.ceil (2 * T) : ℝ) := Nat.le_ceil _
        have hle : (Nat.ceil (2 * T) : ℝ) ≤ (N : ℝ) := by
          have hleNat : Nat.ceil (2 * T) ≤ N :=
            le_trans (le_max_right 2 (Nat.ceil (2 * T))) hNlarge
          exact_mod_cast hleNat
        linarith
      have hTN2 : T * (N : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by nlinarith [hNge2T, hNr]
      have hdiv := div_le_div_of_nonneg_right h2J' (by norm_num : (0 : ℝ) ≤ 2)
      exact hTN2.trans hdiv
    have hA_le_union : P A ≤ P Esup + (P Einit + P Gc) := by
      have hcover : A ⊆ Esup ∪ (Einit ∪ Gc) := by
        intro ω hω
        by_cases hgoodw : trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) ∧
            ∀ i : Fin n, noiseAt (ω.2 i) 0 = 0
        · rcases hgoodw with ⟨hsolw, hw0w⟩
          rcases hω with ⟨_, t, ht, hbad⟩
          by_cases hEsup : ω ∈ Esup
          · exact Or.inl hEsup
          · by_cases hEinit : ω ∈ Einit
            · exact Or.inr (Or.inl hEinit)
            · exfalso
              have hElt : (⨆ s ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) s) <
                  ENNReal.ofReal (N : ℝ) := lt_of_not_ge hEsup
              have hZ0 : Z ω 0 = ω.1 := by
                funext j
                have hp0 := hsolw.position 0 ⟨le_rfl, hT.le⟩ j
                have hv0 := hsolw.velocity 0 ⟨le_rfl, hT.le⟩ j
                simp only [intervalIntegral.integral_same, add_zero] at hp0 hv0
                rw [hw0w j, smul_zero, add_zero] at hv0
                exact Prod.ext hp0 hv0
              unfold trkF1_lastBad at hbad
              rcases hbad with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hij, hd⟩
              · have hge := trkF1_energy_ge_of_speed hNpos (Z := Z ω) (t := t) (i := i) hi
                have hle : trkF1_energy N (Z ω) t ≤
                    ⨆ s ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) s :=
                  le_iSup₂ (f := fun s (_ : s ∈ Icc (0 : ℝ) T) => trkF1_energy N (Z ω) s) t ht
                exact not_lt_of_ge (le_trans hge hle) hElt
              · have hinit_lt : ‖(Z ω 0 i).1‖ < (N : ℝ) ^ (trkF1_J m) / 2 := by
                  have hnot : ¬ (N : ℝ) ^ (trkF1_J m) / 2 ≤ ‖(ω.1 i).1‖ :=
                    fun hle => hEinit ⟨i, hle⟩
                  rw [hZ0]
                  exact lt_of_not_ge hnot
                have hbound := trkF1_position_bound_of_energy_sup_lt hNpos hT.le
                  hsolw hw0w hElt hTN t ht i hinit_lt
                exact not_le_of_gt hbound hi
              · have hge := trkF1_energy_ge_of_close hNpos (Z := Z ω) (t := t)
                  (i := i) (j := j) hij hd
                have hle : trkF1_energy N (Z ω) t ≤
                    ⨆ s ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) s :=
                  le_iSup₂ (f := fun s (_ : s ∈ Icc (0 : ℝ) T) => trkF1_energy N (Z ω) s) t ht
                exact not_lt_of_ge (le_trans hge hle) hElt
        · exact Or.inr (Or.inr hgoodw)
      have h1 := measure_mono (μ := P) hcover
      have h2 := measure_union_le (μ := P) Esup (Einit ∪ Gc)
      have h3 := measure_union_le (μ := P) Einit Gc
      calc P A ≤ P (Esup ∪ (Einit ∪ Gc)) := h1
        _ ≤ P Esup + P (Einit ∪ Gc) := h2
        _ ≤ P Esup + (P Einit + P Gc) := by gcongr
    have hsum : P Esup + (P Einit + P Gc) ≤
        ENNReal.ofReal (Ce / (N : ℝ)) + (ENNReal.ofReal (Ctail / (N : ℝ)) + 0) := by
      rw [hGc_zero]
      gcongr
    have hcombine : ENNReal.ofReal (Ce / (N : ℝ)) +
        (ENNReal.ofReal (Ctail / (N : ℝ)) + 0) ≤ ENNReal.ofReal (C / (N : ℝ)) := by
      rw [add_zero]
      rw [← ENNReal.ofReal_add (div_nonneg hCe hNr.le) (div_nonneg hCtail hNr.le)]
      apply ENNReal.ofReal_le_ofReal
      have hCge : Ce + Ctail ≤ C := by
        dsimp [C]
        linarith [le_max_right (N0 : ℝ) (Ce + Ctail + 1)]
      have hdivle : (Ce + Ctail) / (N : ℝ) ≤ C / (N : ℝ) :=
        div_le_div_of_nonneg_right hCge hNr.le
      simpa [add_div] using hdivle
    exact (hA_le_union.trans hsum).trans hcombine
  · -- small `N`: absorb the trivial probability bound `≤ 1`
    have hNleN0 : N ≤ N0 := Nat.le_of_lt (lt_of_not_ge hNlarge)
    have hNC : (N : ℝ) ≤ C := by
      have hle1 : (N : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hNleN0
      exact hle1.trans (le_max_left _ _)
    have hdiv1 : (1 : ℝ) ≤ C / (N : ℝ) := by
      rw [le_div_iff₀ hNr]
      simpa using hNC
    calc P A ≤ P univ := measure_mono (subset_univ A)
      _ = 1 := measure_univ
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (C / (N : ℝ)) := ENNReal.ofReal_le_ofReal hdiv1


end VPFPChaos.Tracking.F1
