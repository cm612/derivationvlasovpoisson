module

public import VPFPChaos.Tracking.H3.Close.H3UniformMGF
public import VPFPChaos.Tracking.H3MGFBound

/-!
# Block H3: the initial bound at `α = ± a²` from centred moments

This module combines `H3MGFBound.trkH3_mgf_of_moments` with
`H3InitialMGFMain.trkH3Close_initial_alpha_of_mgf_uniform`.  It replaces the exponential-moment
hypothesis of the initial-bound theorem by the three explicit moment inputs used in
the paper: integrability and vanishing of the centred mean, integrability and a
bound `Cmom / a` for the second moment, and a uniform first-moment bound `K`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

variable {C₀' : ℝ}

/-- The `IsData` tail bound makes the initial density integrable on phase space. -/
lemma trkH3CloseU_trkH3_fIn_integrable {T C0 m κ ν : ℝ} {N : ℕ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : Interface.trkP3_RefData T C0 m κ ν C₀' N fIn W E γ) (hm : 3 < m) (hκ : 0 < κ) :
    Integrable fIn volume := by
  have hC0pos : 0 < C0 := trkH3_init0_C0_pos hD
  have hJ := trkH3_init0_integrable_jap (m := m) hm
  have hG := trkH3_init0_integrable_gaussian (κ := κ / 2) (by positivity)
  have hmul : Integrable (fun z : Pos × Pos =>
      (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
      (volume : Measure (Pos × Pos)) := by
    have h := hJ.mul_prod hG
    refine h.congr (ae_of_all _ fun z => ?_)
    have harg : -(2 * (κ / 2)) * ‖z.2‖ ^ 2 = -(κ * ‖z.2‖ ^ 2) := by ring
    simp only [harg]
  have hmaj : Integrable (fun z : Phase =>
      C0 * ((1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))) volume :=
    hmul.const_mul C0
  refine Integrable.mono' hmaj hD.measurable.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  have hb := hD.bound z
  have hnorm : ‖fIn z‖ = fIn z := Real.norm_of_nonneg (hD.nonneg z)
  rw [hnorm]
  calc fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)) := hb
    _ = C0 * ((1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2))) := by ring

/-- **H3 initial bound at `α = ± a²` from centred moments.**  The exponential-moment
hypothesis in `trkH3Close_initial_alpha_of_mgf_uniform` is replaced by integrability and
vanishing of the centred mean, a second-moment bound `Cmom / a`, and a uniform
first-moment bound `K`. -/
theorem trkH3Close_initial_alpha_of_moments_uniform
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    (M0 : ℝ) (hM0 : 0 < M0)
    (Cmom K : ℝ) (hCmom : 0 ≤ Cmom) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℝ), 0 < b →
      ∀ (L0 : ℝ), 2 * b + 1 < L0 →
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        ∀ (C₀' : ℝ), 0 < C₀' →
        Interface.trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
      ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
      ∀ Z : Config n × Noise n → ℝ → Config n,
        (∀ᵐ ω ∂(sampleLaw n fIn W), Interface.trkH3_IsSolN N ν T ω.1 ω.2 (Z ω)) →
      ∀ (q : ℕ), 4 ≤ q → q = Interface.trkH3_q N →
      ∀ (lam : ℝ → ℝ), (∀ s ∈ Icc (0 : ℝ) T, 0 < lam s) →
      lam 0 < min (κ / 2) (1 / 2) →
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
      ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos),
        Interface.trkH3_Backward ν t E u Gfun →
      ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
        (∀ z : Phase, u t z = Interface.trkH3_Ja φ (Interface.trkH3_a N) y0 z.1 jc0) →
        (∀ r ∈ Icc (0 : ℝ) T, mfun r = Interface.trkH3_m φ (Interface.trkH3_a N) fIn W γ r y0 jc0) →
      ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
        (α = (Interface.trkH3_a N) ^ 2 ∨ α = -((Interface.trkH3_a N) ^ 2)) →
        (Integrable (fun z : Phase => (u 0 z - mfun t) * fIn z) volume) →
        (Integrable (fun z : Phase => (u 0 z - mfun t) ^ 2 * fIn z) volume) →
        (∫ z : Phase, (u 0 z - mfun t) * fIn z = 0) →
        (∫ z : Phase, (u 0 z - mfun t) ^ 2 * fIn z ≤ Cmom / Interface.trkH3_a N) →
        (∀ z : Phase, |α * (u 0 z - mfun t)| ≤ K) →
        Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
          C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / Interface.trkH3_a N) := by
  classical
  obtain ⟨C, hCpos, hC⟩ :=
    trkH3Close_initial_alpha_of_mgf_uniform T C0 m κ hT hm hκ φ hφ M0 hM0
      (Real.exp K * Cmom) (mul_nonneg (Real.exp_pos K).le hCmom)
  refine ⟨C, hCpos, ?_⟩
  intro b hb L0 hL0 N ν hN hrange fIn W E γ C₀' hC₀' hD n hnlo hnhi Z hZ q hq4 hqeq
    lam hlam hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk α hα
    hX_int hX2_int hmean hL2 hsup
  have ha : 0 < Interface.trkH3_a N := trkH3_a_pos hN
  have hf_int : Integrable fIn volume := trkH3CloseU_trkH3_fIn_integrable hD hm hκ
  have hL2' : ∫ z : Phase, (u 0 z - mfun t) ^ 2 * fIn z ≤ Cmom / Interface.trkH3_a N := hL2
  have hKα : 0 ≤ Real.exp K * (Cmom / Interface.trkH3_a N) * α ^ 2 := by
    have hdiv : 0 ≤ Cmom / Interface.trkH3_a N := div_nonneg hCmom ha.le
    positivity
  have hMGF := trkH3_mgf_of_moments (α := α) (K := K) (C := Cmom / Interface.trkH3_a N)
    (f := fIn) (X := fun z : Phase => u 0 z - mfun t)
    hf_int hD.nonneg hD.mass hX_int hX2_int hmean hL2' hK hKα hsup
  have hExpEq : Real.exp K * (Cmom / Interface.trkH3_a N) * α ^ 2 =
      (Real.exp K * Cmom) * α ^ 2 / Interface.trkH3_a N := by
    field_simp [ha.ne']
  have hMGF' : (∫⁻ z : Phase,
        ENNReal.ofReal (Real.exp (α * (u 0 z - mfun t))) *
          ENNReal.ofReal (fIn z) ∂volume) ≤
      ENNReal.ofReal (Real.exp ((Real.exp K * Cmom) * α ^ 2 / Interface.trkH3_a N)) := by
    refine hMGF.trans_eq ?_
    rw [hExpEq]
  exact hC b hb L0 hL0 N ν hN hrange fIn W E γ C₀' hC₀' hD n hnlo hnhi Z hZ q hq4 hqeq
    lam hlam hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk α hα hMGF'

end VPFPChaos.Tracking.H3
