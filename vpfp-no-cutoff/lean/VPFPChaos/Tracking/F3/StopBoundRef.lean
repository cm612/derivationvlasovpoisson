module

public import VPFPChaos.Tracking.F3.StopMeshRef
public import VPFPChaos.Tracking.F3.Measurability

/-!
# Block F3: `RefData` + time-Hölder variant of the `eq:stop` measure bound

Assembles the pathwise mesh cover of `{τ ≤ T}` with the initial, last-stop, time-zero and
mesh-survival probability bounds to obtain `ℙ(τ ≤ T) ≤ C / N`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Topology

/-- The mesh step is `N^{-5} = (N^5)^{-1}` and is positive for `N ≥ 2`. -/
lemma trkF3_meshStep_eq_inv_pow_ref (N : ℕ) :
    trkF3_meshStep N = ((N : ℝ) ^ 5)⁻¹ := by
  dsimp [trkF3_meshStep]
  rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg N),
    Real.rpow_natCast]

/-- The mesh step is positive for `N ≥ 2`. -/
lemma trkF3_meshStep_pos_ref {N : ℕ} (hN : 2 ≤ N) : 0 < trkF3_meshStep N := by
  rw [trkF3_meshStep_eq_inv_pow_ref]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  positivity

/-- Elementary bound `⌈T/h⌉ · N^{-10} ≤ (T+2)/N` for `h = N^{-5}` and `N ≥ 2`. -/
lemma trkF3_mesh_count_bound_ref (T : ℝ) (hT : 0 < T) {N : ℕ} (hN : 2 ≤ N) :
    ((trkF3_meshCount T N : ℝ) * (N : ℝ) ^ (-10 : ℝ)) ≤ (T + 2) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hstep : 0 < trkF3_meshStep N := trkF3_meshStep_pos_ref hN
  let K : ℕ := trkF3_meshCount T N
  have hKlt : (K : ℝ) < T / trkF3_meshStep N + 1 := by
    dsimp [K, trkF3_meshCount]
    exact Nat.ceil_lt_add_one (div_pos hT hstep).le
  have hdiv : T / trkF3_meshStep N = T * (N : ℝ) ^ 5 := by
    rw [trkF3_meshStep_eq_inv_pow_ref]
    field_simp [hNpos.ne']
  have hKle : (K : ℝ) * (N : ℝ) ^ (-10 : ℝ) ≤
      (T * (N : ℝ) ^ 5 + 1) * (N : ℝ) ^ (-10 : ℝ) := by
    rw [hdiv] at hKlt
    refine mul_le_mul_of_nonneg_right (le_of_lt hKlt) (Real.rpow_nonneg hNpos.le _)
  have hN5 : (0 : ℝ) < (N : ℝ) ^ 5 := by positivity
  have hpow1 : (N : ℝ) ^ (-10 : ℝ) = ((N : ℝ) ^ 10)⁻¹ := by
    rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNpos.le,
      Real.rpow_natCast]
  have hpow2 : (N : ℝ) ^ (-5 : ℝ) = ((N : ℝ) ^ 5)⁻¹ := by
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNpos.le,
      Real.rpow_natCast]
  have hexpand : (T * (N : ℝ) ^ 5 + 1) * (N : ℝ) ^ (-10 : ℝ) =
      T * (N : ℝ) ^ (-5 : ℝ) + (N : ℝ) ^ (-10 : ℝ) := by
    rw [hpow1, hpow2]
    field_simp [hNpos.ne']
  have hterm1 : T * (N : ℝ) ^ (-5 : ℝ) ≤ T / (N : ℝ) := by
    rw [hpow2]
    have hinv_le : ((N : ℝ) ^ 5)⁻¹ ≤ (N : ℝ)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hNpos]
      simpa using pow_le_pow_right₀ hN1 (by norm_num : 1 ≤ 5)
    have := mul_le_mul_of_nonneg_left hinv_le hT.le
    simpa [div_eq_mul_inv] using this
  have hterm2 : (N : ℝ) ^ (-10 : ℝ) ≤ 1 / (N : ℝ) := by
    rw [hpow1, one_div]
    have hinv_le : ((N : ℝ) ^ 10)⁻¹ ≤ (N : ℝ)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hNpos]
      simpa using pow_le_pow_right₀ hN1 (by norm_num : 1 ≤ 10)
    exact hinv_le
  calc (K : ℝ) * (N : ℝ) ^ (-10 : ℝ)
      ≤ (T * (N : ℝ) ^ 5 + 1) * (N : ℝ) ^ (-10 : ℝ) := hKle
    _ = T * (N : ℝ) ^ (-5 : ℝ) + (N : ℝ) ^ (-10 : ℝ) := hexpand
    _ ≤ T / (N : ℝ) + 1 / (N : ℝ) := add_le_add hterm1 hterm2
    _ = (T + 1) / (N : ℝ) := by ring
    _ ≤ (T + 2) / (N : ℝ) := by
        have hNpos' : (0 : ℝ) < N := hNpos
        gcongr
        linarith


/-- Every mesh index below `trkF3_meshCount T N` gives a time in `[0,T]`. -/
lemma trkF3_mesh_point_mem_ref {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 2 ≤ N) {k : ℕ}
    (hk : k < trkF3_meshCount T N) :
    (k : ℝ) * trkF3_meshStep N ∈ Icc (0 : ℝ) T := by
  have hstep : 0 < trkF3_meshStep N := trkF3_meshStep_pos_ref hN
  have hKpos : 0 < trkF3_meshCount T N := by
    dsimp [trkF3_meshCount]
    exact Nat.ceil_pos.mpr (div_pos hT hstep)
  have hlt : trkF3_meshCount T N - 1 < Nat.ceil (T / trkF3_meshStep N) := by
    have h := Nat.sub_one_lt (show trkF3_meshCount T N ≠ 0 by omega)
    simpa [trkF3_meshCount] using h
  have hKm1 : ((trkF3_meshCount T N - 1 : ℕ) : ℝ) < T / trkF3_meshStep N :=
    Nat.lt_ceil.mp hlt
  have hklem : k ≤ trkF3_meshCount T N - 1 := by omega
  have hkcast : (k : ℝ) ≤ ((trkF3_meshCount T N - 1 : ℕ) : ℝ) := by
    exact_mod_cast hklem
  have hmul : (k : ℝ) * trkF3_meshStep N ≤
      ((trkF3_meshCount T N - 1 : ℕ) : ℝ) * trkF3_meshStep N :=
    mul_le_mul_of_nonneg_right hkcast hstep.le
  have hltT : ((trkF3_meshCount T N - 1 : ℕ) : ℝ) * trkF3_meshStep N < T :=
    (lt_div_iff₀ hstep).mp hKm1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact ⟨mul_nonneg hk0 hstep.le, le_of_lt (lt_of_le_of_lt hmul hltT)⟩

/-- **`eq:stop` from the F1, time-zero, modulus and survival inputs**. -/
theorem trkF3_stop_bound_of_inputs_ref
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    {C₀' : ℝ} (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (CS : ℝ) (hCS : 0 ≤ CS)
    (hTime : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω))
    {b M0 Cmod C1 C2 Czero : ℝ} (hb : 0 < b) (hM0 : 0 < M0)
    (hCmod : 0 ≤ Cmod) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hCzero : 0 ≤ Czero)
    (hinit : (sampleLaw n fIn W)
       {ω : Config n × Noise n | ¬ trkF1_initOK N M0 (fun i : Fin n => (Z ω 0 i).1)}
       ≤ ENNReal.ofReal (C1 / (N : ℝ)))
    (hlast : (sampleLaw n fIn W)
       {ω : Config n × Noise n | trkF1_initOK N M0 (fun i : Fin n => (Z ω 0 i).1) ∧
         ∃ t ∈ Icc (0 : ℝ) T, trkF1_lastBad m N (Z ω) t}
       ≤ ENNReal.ofReal (C2 / (N : ℝ)))
    (hzero : (sampleLaw n fIn W)
       {ω : Config n × Noise n | trkF1_initOK N M0 (fun i : Fin n => (Z ω 0 i).1) ∧
         ∃ i : Fin n, trkF1_B b N ≤
           ‖trkF1_c φ (trkF1_a N) N E (Z ω) 0 i‖}
       ≤ ENNReal.ofReal (Czero / (N : ℝ)))
    (hsurv : ∀ s ∈ Icc (0 : ℝ) T,
       (sampleLaw n fIn W) {ω : Config n × Noise n |
         trkF3_survBad φ m N b M0 T E (Z ω) s}
       ≤ ENNReal.ofReal ((N : ℝ) ^ (-10 : ℝ)))
    (hmod : ∀ᵐ ω ∂(sampleLaw n fIn W),
       trkF3_modulusOK φ m N b M0 T E Cmod (Z ω))
    (hmodsmall : Cmod * ((N : ℝ) * (trkF1_a N) ^ (-(3 : ℝ)) * trkF3_meshStep N +
        (trkF3_meshStep N) ^ (1 / 4 : ℝ)) ≤ trkF1_B b N / 2) :
    (sampleLaw n fIn W) {ω : Config n × Noise n |
        trkF1_tau φ m N b M0 T E (Z ω) ≤ T}
      ≤ ENNReal.ofReal ((C1 + C2 + Czero + T + 2) / (N : ℝ)) := by
  classical
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  have hνpos : 0 < ν := trkF3_nu_pos_of_inRange hL0 hN hIn
  have hν0 : 0 ≤ ν := hνpos.le
  have hν1 : ν ≤ 1 := hIn.2
  have hnpos : 0 < n := trkF3_n_pos_of_lower hN hnlow
  let Ebad : Set (Config n × Noise n) :=
    {ω | ¬ (trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) ∧
      trkF3_modulusOK φ m N b M0 T E Cmod (Z ω))}
  let Ainit : Set (Config n × Noise n) :=
    {ω | ¬ trkF1_initOK N M0 (fun i : Fin n => (Z ω 0 i).1)}
  let Alast : Set (Config n × Noise n) :=
    {ω | trkF1_initOK N M0 (fun i : Fin n => (Z ω 0 i).1) ∧
      ∃ t ∈ Icc (0 : ℝ) T, trkF1_lastBad m N (Z ω) t}
  let Azero : Set (Config n × Noise n) :=
    {ω | trkF1_initOK N M0 (fun i : Fin n => (Z ω 0 i).1) ∧
      ∃ i : Fin n, trkF1_B b N ≤
        ‖trkF1_c φ (trkF1_a N) N E (Z ω) 0 i‖}
  let Bmesh : ℕ → Set (Config n × Noise n) := fun k =>
    {ω | trkF3_survBad φ m N b M0 T E (Z ω) ((k : ℝ) * trkF3_meshStep N)}
  let Amesh : Set (Config n × Noise n) :=
    ⋃ k ∈ Finset.range (trkF3_meshCount T N), Bmesh k
  let Stau : Set (Config n × Noise n) :=
    {ω | trkF1_tau φ m N b M0 T E (Z ω) ≤ T}
  have hcover : Stau ⊆ Ebad ∪ (Ainit ∪ (Alast ∪ (Azero ∪ Amesh))) := by
    intro ω hω
    by_cases hgood : trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) ∧
        trkF3_modulusOK φ m N b M0 T E Cmod (Z ω)
    · rcases hgood with ⟨hsol, hmodω⟩
      have hcov := trkF3_stop_pathwise_cover_ref T C0 m κ hT hm hκ hφ hν0 hν1 hData
        CS hCS hTime hN hnpos (b := b) (M0 := M0) (Cmod := Cmod) hb hCmod hsol hmodω hmodsmall hω
      rcases hcov with hfail | ⟨hinit, hrest⟩
      · exact Or.inr (Or.inl hfail)
      · rcases hrest with hlast | hc0 | ⟨k, hkK, hsurv_k⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hinit, hlast⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hinit, hc0⟩)))
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          simp only [Amesh, Bmesh, Set.mem_iUnion]
          exact ⟨k, Finset.mem_range.mpr hkK, hsurv_k⟩
    · exact Or.inl hgood
  have hEbad_zero : P Ebad = 0 := by
    have hgood : ∀ᵐ ω ∂P,
        trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) ∧
          trkF3_modulusOK φ m N b M0 T E Cmod (Z ω) := hZ.and hmod
    rw [ae_iff] at hgood
    simpa [P, Ebad] using hgood
  have hAmesh : P Amesh ≤ ENNReal.ofReal ((T + 2) / (N : ℝ)) := by
    have hbi := measure_biUnion_finset_le (μ := P)
      (Finset.range (trkF3_meshCount T N)) Bmesh
    have hsum_le : ∑ k ∈ Finset.range (trkF3_meshCount T N), P (Bmesh k) ≤
        ∑ _k ∈ Finset.range (trkF3_meshCount T N),
          ENNReal.ofReal ((N : ℝ) ^ (-10 : ℝ)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      exact hsurv ((k : ℝ) * trkF3_meshStep N)
        (trkF3_mesh_point_mem_ref hT hN (Finset.mem_range.mp hk))
    have hsum_const : ∑ _k ∈ Finset.range (trkF3_meshCount T N),
          ENNReal.ofReal ((N : ℝ) ^ (-10 : ℝ)) =
        ENNReal.ofReal ((trkF3_meshCount T N : ℝ) * (N : ℝ) ^ (-10 : ℝ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hreal := trkF3_mesh_count_bound_ref T hT hN
    refine (hbi.trans (hsum_le.trans (le_of_eq hsum_const))).trans ?_
    exact ENNReal.ofReal_le_ofReal hreal
  have hcoverM : P Stau ≤
      P Ebad + (P Ainit + (P Alast + (P Azero + P Amesh))) := by
    refine (measure_mono hcover).trans ?_
    have h1 := measure_union_le (μ := P) Ebad
      (Ainit ∪ (Alast ∪ (Azero ∪ Amesh)))
    have h2 := measure_union_le (μ := P) Ainit (Alast ∪ (Azero ∪ Amesh))
    have h3 := measure_union_le (μ := P) Alast (Azero ∪ Amesh)
    have h4 := measure_union_le (μ := P) Azero Amesh
    calc P (Ebad ∪ (Ainit ∪ (Alast ∪ (Azero ∪ Amesh))))
        ≤ P Ebad + P (Ainit ∪ (Alast ∪ (Azero ∪ Amesh))) := h1
      _ ≤ P Ebad + (P Ainit + P (Alast ∪ (Azero ∪ Amesh))) := by
          gcongr
      _ ≤ P Ebad + (P Ainit + (P Alast + P (Azero ∪ Amesh))) := by
          gcongr
      _ ≤ P Ebad + (P Ainit + (P Alast + (P Azero + P Amesh))) := by
          gcongr
  have hinner : P Ebad + (P Ainit + (P Alast + (P Azero + P Amesh))) ≤
      ENNReal.ofReal (C1 / (N : ℝ)) +
        (ENNReal.ofReal (C2 / (N : ℝ)) +
          (ENNReal.ofReal (Czero / (N : ℝ)) +
            ENNReal.ofReal ((T + 2) / (N : ℝ)))) := by
    rw [hEbad_zero, zero_add]
    have hAinit_le : P Ainit ≤ ENNReal.ofReal (C1 / (N : ℝ)) := by
      simpa [P, Ainit] using hinit
    have hAlast_le : P Alast ≤ ENNReal.ofReal (C2 / (N : ℝ)) := by
      simpa [P, Alast] using hlast
    have hAzero_le : P Azero ≤ ENNReal.ofReal (Czero / (N : ℝ)) := by
      simpa [P, Azero] using hzero
    gcongr
  have hcombine : ENNReal.ofReal (C1 / (N : ℝ)) +
        (ENNReal.ofReal (C2 / (N : ℝ)) +
          (ENNReal.ofReal (Czero / (N : ℝ)) +
            ENNReal.ofReal ((T + 2) / (N : ℝ)))) =
      ENNReal.ofReal ((C1 + C2 + Czero + T + 2) / (N : ℝ)) := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h1 : 0 ≤ C1 / (N : ℝ) := div_nonneg hC1 hNpos.le
    have h2 : 0 ≤ C2 / (N : ℝ) := div_nonneg hC2 hNpos.le
    have h3 : 0 ≤ Czero / (N : ℝ) := div_nonneg hCzero hNpos.le
    have h4 : 0 ≤ (T + 2) / (N : ℝ) := div_nonneg (by linarith) hNpos.le
    rw [← ENNReal.ofReal_add h3 h4, ← ENNReal.ofReal_add h2 (add_nonneg h3 h4),
      ← ENNReal.ofReal_add h1 (add_nonneg h2 (add_nonneg h3 h4))]
    congr 1
    ring
  exact (hcoverM.trans hinner).trans (le_of_eq hcombine)

end VPFPChaos.Tracking.F3
