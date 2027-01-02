module

public import VPFPChaos.Tracking.H4.Close.BJ5
public import VPFPChaos.Tracking.H4.Close.BJ2
public import VPFPChaos.Tracking.H4.Close.BDual

/-!
# Pointwise flux bound for J (item 4)

For fixed `s ∈ [0,t]`, `‖J s i z‖ ≤ 3 · M(z)` for a.e. `z`, where
`M = B · h_k + e^L · A_k` (lintegral form), via the dual lemma applied to the three
coordinates of `J` tested against `ψ e_l`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- Finite total mass of a density at level `l`. -/
theorem trkH4b_hdens_lint_lt_top (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n l : ℕ} (hl : l ≤ n)
    (α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} (Z : Config n × Noise n → ℝ → Config n)
    (t s : ℝ) [IsFiniteMeasure (trkH4_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s)]
    {D : ℝ≥0∞}
    (hle : trkH4_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s
      ≤ D • (volume : Measure (Fin l → Phase))) :
    ∫⁻ z, ENNReal.ofReal (trkH4_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z)
      ∂(volume : Measure (Fin l → Phase)) < ⊤ := by
  have hrep := trkH4b_rep (trkH4_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s) hle
  have hu : trkH4_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s Set.univ
      = ∫⁻ x, ENNReal.ofReal (trkH4_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s x)
        ∂(volume : Measure (Fin l → Phase)) := by
    conv_lhs => rw [hrep]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  rw [← hu]
  exact measure_lt_top _ _

/-- The Euclidean norm on `Pos` is bounded by the sum of the three coordinates. -/
theorem trkH4b_norm_le_three (v : Pos) :
    ‖v‖ ≤ |inner ℝ v (trkH4d_e 0)| + |inner ℝ v (trkH4d_e 1)| + |inner ℝ v (trkH4d_e 2)| := by
  have hsq : ‖v‖ ^ 2 = ∑ l : Fin 3, inner ℝ v (trkH4d_e l) * inner ℝ v (trkH4d_e l) := by
    rw [← real_inner_self_eq_norm_sq, trkH4d_inner_eq_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [real_inner_comm]
  rw [Fin.sum_univ_three] at hsq
  have ha0 := abs_mul_abs_self (inner ℝ v (trkH4d_e 0) : ℝ)
  have ha1 := abs_mul_abs_self (inner ℝ v (trkH4d_e 1) : ℝ)
  have ha2 := abs_mul_abs_self (inner ℝ v (trkH4d_e 2) : ℝ)
  have hS : 0 ≤ |inner ℝ v (trkH4d_e 0)| + |inner ℝ v (trkH4d_e 1)| + |inner ℝ v (trkH4d_e 2)| := by
    positivity
  have hsq2 : ‖v‖ ^ 2 ≤ (|inner ℝ v (trkH4d_e 0)| + |inner ℝ v (trkH4d_e 1)|
      + |inner ℝ v (trkH4d_e 2)|) ^ 2 := by
    nlinarith [mul_nonneg (abs_nonneg (inner ℝ v (trkH4d_e 0))) (abs_nonneg (inner ℝ v (trkH4d_e 1))),
      mul_nonneg (abs_nonneg (inner ℝ v (trkH4d_e 1))) (abs_nonneg (inner ℝ v (trkH4d_e 2))),
      mul_nonneg (abs_nonneg (inner ℝ v (trkH4d_e 0))) (abs_nonneg (inner ℝ v (trkH4d_e 2)))]
  nlinarith [norm_nonneg v]

/-- The lintegral majorant `B · h_k + e^L · A_k` of the flux at fixed `s`. -/
noncomputable def trkH4b_Mmaj (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n k : ℕ} (hkn : k ≤ n) (hk1 : k + 1 ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ) (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos)) (Z : Config n × Noise n → ℝ → Config n) (t s L : ℝ) (i : Fin k) :
    (Fin k → Phase) → ℝ≥0∞ :=
  fun z => ENNReal.ofReal (trkH2_B b N)
      * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s z)
    + ENNReal.ofReal (Real.exp L)
      * trkH4b_Ak φ N i (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s) z

/-- Pointwise flux bound on `J` (item 4), in lintegral form. -/
theorem trkH4b_J_ae (φ : Pos → ℝ) (hφ : trkH2_Mollifier φ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n k : ℕ} (hkn : k ≤ n) (hk1 : k + 1 ≤ n) (hN : 2 ≤ N) (hnN : n ≤ N)
    (hB0 : 0 ≤ trkH2_B b N)
    (α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    {ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    [IsProbabilityMeasure (initialMeasure fIn)]
    (hν : 0 < ν) (hT : 0 ≤ T) (hW : IsWienerMeasure W)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t s L : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (htT : t ≤ T)
    (hL : ∀ z : Phase, |α * (u s z - mfun t)| ≤ L)
    [IsFiniteMeasure (trkH4_hk φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s)]
    [IsFiniteMeasure (trkH4_hk φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s)]
    {D₀ D₁ : ℝ≥0∞}
    (hle0 : trkH4_hk φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s
      ≤ D₀ • (volume : Measure (Fin k → Phase)))
    (hle1 : trkH4_hk φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
      ≤ D₁ • (volume : Measure (Fin (k + 1) → Phase)))
    (hZmAll : ∀ j : Fin n, AEMeasurable (fun ω => Z ω s j) (sampleLaw n fIn W))
    (hWm0 : AEMeasurable (fun ω => ENNReal.ofReal
      (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)) (sampleLaw n fIn W))
    (hWm1 : AEMeasurable (fun ω => ENNReal.ofReal
      (trkH4_weight φ m N b M0 T E (k + 1) hk1 α u Gfun mfun Z t s ω)) (sampleLaw n fIn W))
    (i : Fin k) {J : (Fin k → Phase) → Pos} (hJm : Measurable J) {Mb : ℝ}
    (hJb : ∀ z, ‖J z‖ ≤ Mb)
    (hflux : ∀ Ψ : (Fin k → Phase) → Pos, Continuous Ψ → HasCompactSupport Ψ →
      ∫ z, inner ℝ (J z) (Ψ z) = trkH4c_fluxVec φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s i Ψ) :
    ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      ENNReal.ofReal ‖J z‖ ≤ 3 * trkH4b_Mmaj φ m N b M0 T E hkn hk1 α u Gfun mfun fIn W Z t s L i z := by
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T := hs.2.trans htT
  have hdk : Measurable (fun z => ENNReal.ofReal
      (trkH4_hdens φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s z)) :=
    trkH4b_hdens_measurable φ m N b M0 T E hkn α u Gfun mfun fIn W Z t s
  have hh1 : Measurable (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s) :=
    ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  have hA := trkH4b_Ak_measurable φ hφ N (by omega) i hh1
  set M := trkH4b_Mmaj φ m N b M0 T E hkn hk1 α u Gfun mfun fIn W Z t s L i with hM
  have hMm : Measurable M :=
    (measurable_const.mul hdk).add (measurable_const.mul hA)
  have hcB : ENNReal.ofReal (trkH2_B b N) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcL : ENNReal.ofReal (Real.exp L) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 := trkH4b_hdens_lint_lt_top φ m N b M0 T E hkn α u Gfun mfun Z t s hle0
  have h2 := trkH4b_Ak_lint_lt_top φ hφ m N b M0 T E hk1 hN α u Gfun mfun hν hT hW hs htT hle1
    hZmAll hWm1 hZ i
  have hMint : ∫⁻ z, M z < ⊤ := by
    rw [hM]
    unfold trkH4b_Mmaj
    have hf1 : AEMeasurable (fun z => ENNReal.ofReal (trkH2_B b N)
        * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s z))
        (volume : Measure (Fin k → Phase)) :=
      (measurable_const.mul hdk).aemeasurable
    rw [lintegral_add_left' hf1,
      lintegral_const_mul' _ _ hcB, lintegral_const_mul' _ _ hcL]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2⟩
  have hMfin : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)), M z < ⊤ := ae_lt_top hMm hMint.ne
  have hFint : Integrable (fun z => (M z).toReal) (volume : Measure (Fin k → Phase)) :=
    integrable_toReal_of_lintegral_ne_top hMm.aemeasurable hMint.ne
  have hFloc : LocallyIntegrable (fun z => (M z).toReal) (volume : Measure (Fin k → Phase)) :=
    hFint.locallyIntegrable
  -- the test inequality, in terms of `ψ` and each coordinate of `J`
  have htest : ∀ l : Fin 3, ∀ ψ : (Fin k → Phase) → ℝ, Continuous ψ → HasCompactSupport ψ →
      (∀ z, 0 ≤ ψ z) →
      |∫ z, inner ℝ (J z) (trkH4d_e l) * ψ z| ≤ ∫ z, (M z).toReal * ψ z := by
    intro l ψ hψc hψs hψ0
    obtain ⟨C, hC⟩ := hψc.bounded_above_of_compact_support hψs
    have hψm : Measurable ψ := hψc.measurable
    have hRHS : ∫⁻ z, ENNReal.ofReal (ψ z) * M z < ⊤ := by
      have hle : ∫⁻ z, ENNReal.ofReal (ψ z) * M z ≤ ∫⁻ z, ENNReal.ofReal C * M z :=
        lintegral_mono fun z => mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hC z)))
          zero_le
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hle
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMint)
    have hLHS := trkH4b_flux_lint φ hφ m N b M0 T E hkn hk1 hN hnN hB0 α u Gfun mfun hν hT hW
      hZ hs htT hL hle0 hle1 hZmAll hWm0 hWm1 i hψm hψ0
    have hconv : ∫⁻ ω, ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
        * ψ (fun j : Fin k => Z ω s (Fin.castLE hkn j))
        * trkH4b_fluxMaj φ b N hkn i (Z ω s)) ∂(sampleLaw n fIn W)
        = ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
        * ψ (fun a : Fin k => Z ω s (Fin.castLE hkn a)) * trkH4b_fluxMaj φ b N hkn i (Z ω s))
        ∂(sampleLaw n fIn W) :=
      lintegral_congr fun ω => by rw [trkH4b_weight_eq φ m N b M0 T E hkn α u Gfun mfun]
    have hlt : ∫⁻ ω, ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
        * ψ (fun j : Fin k => Z ω s (Fin.castLE hkn j))
        * trkH4b_fluxMaj φ b N hkn i (Z ω s)) ∂(sampleLaw n fIn W) < ⊤ := by
      rw [hconv]
      exact lt_of_le_of_lt hLHS hRHS
    have h1' := trkH4b_flux_test hkn hs0 hsT i J hflux ψ hψc hψs hψ0 l hlt.ne
    have h2' : (∫⁻ ω, ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
        * ψ (fun j : Fin k => Z ω s (Fin.castLE hkn j))
        * trkH4b_fluxMaj φ b N hkn i (Z ω s)) ∂(sampleLaw n fIn W)).toReal
        ≤ (∫⁻ z, ENNReal.ofReal (ψ z) * M z).toReal :=
      ENNReal.toReal_mono hRHS.ne (by rw [hconv]; exact hLHS)
    have h3 : ∫ z, (M z).toReal * ψ z = (∫⁻ z, ENNReal.ofReal (ψ z) * M z).toReal := by
      have hg : ∀ z, (M z).toReal * ψ z = (ENNReal.ofReal (ψ z) * M z).toReal := fun z => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hψ0 z)]
        ring
      simp only [hg]
      exact integral_toReal ((ENNReal.measurable_ofReal.comp hψm).mul hMm).aemeasurable
        (by filter_upwards [hMfin] with z hz
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz)
    rw [h3]
    exact le_trans h1' h2'
  have hmeas : ∀ l : Fin 3, Measurable (fun z => inner ℝ (J z) (trkH4d_e l)) := fun l =>
    ((continuous_id.inner continuous_const).measurable).comp hJm
  have hloc : ∀ l : Fin 3, LocallyIntegrable (fun z => inner ℝ (J z) (trkH4d_e l))
      (volume : Measure (Fin k → Phase)) := fun l =>
    trkH4b_locInt_of_bdd volume (hmeas l) (M := Mb) fun z => by
      have := abs_real_inner_le_norm (J z) (trkH4d_e l)
      rw [trkH4d_e_norm, mul_one] at this
      exact this.trans (hJb z)
  have hpoint : ∀ l : Fin 3, ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      |inner ℝ (J z) (trkH4d_e l)| ≤ (M z).toReal := by
    intro l
    have hneg : ∀ ψ : (Fin k → Phase) → ℝ, Continuous ψ → HasCompactSupport ψ →
        (∀ z, 0 ≤ ψ z) → ∫ z, (-inner ℝ (J z) (trkH4d_e l)) * ψ z ≤ ∫ z, (M z).toReal * ψ z :=
      fun ψ hψc hψs hψ0 => by
        have e1 : ∫ z, (-inner ℝ (J z) (trkH4d_e l)) * ψ z
            = -∫ z, inner ℝ (J z) (trkH4d_e l) * ψ z := by
          simp only [neg_mul, integral_neg]
        rw [e1]
        exact le_trans (neg_le_abs _) (htest l ψ hψc hψs hψ0)
    have hd1 := trkH4b_dual (volume : Measure (Fin k → Phase)) (fun _ => (0 : Phase))
      (hloc l) hFloc (fun ψ hψc hψs hψ0 => le_trans (le_abs_self _) (htest l ψ hψc hψs hψ0))
    have hd2 := trkH4b_dual (volume : Measure (Fin k → Phase)) (fun _ => (0 : Phase))
      (hloc l).neg hFloc hneg
    filter_upwards [hd1, hd2] with z h1 h2
    simp only [Pi.neg_apply] at h2
    exact abs_le.2 ⟨by linarith, h1⟩
  have hall : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ l : Fin 3,
      |inner ℝ (J z) (trkH4d_e l)| ≤ (M z).toReal := ae_all_iff.2 hpoint
  filter_upwards [hall, hMfin] with z hz hMz
  have hnorm : ‖J z‖ ≤ 3 * (M z).toReal := by
    have := trkH4b_norm_le_three (J z)
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    linarith
  calc ENNReal.ofReal ‖J z‖ ≤ ENNReal.ofReal (3 * (M z).toReal) := ENNReal.ofReal_le_ofReal hnorm
    _ = 3 * M z := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hMz.ne]

end VPFPChaos.Tracking.H4.Close
