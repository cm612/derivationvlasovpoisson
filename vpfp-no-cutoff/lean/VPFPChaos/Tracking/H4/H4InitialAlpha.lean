module

public import VPFPChaos.Tracking.H4.H4InitialTransfer
public import VPFPChaos.Tracking.H3MGFInitial
public import VPFPChaos.Tracking.H3InitialAlphaMain

/-!
# Block H4: the initial-bound premise at `α = ± a²` from centred moments

`H4InitialTransfer` supplies the H4 initial bound at `α = 0` for every `k ≤ n` and at
the top index `k = n` for every allowed `α`.  This file transfers the H3 initial bound
of `H3MGFInitial.trkH3_initial_alpha_q4_of_moments` to the H4 interface, giving the
`α = ± a²` initial bound for every `k ≤ n` under the centred-moment hypotheses
`∫ (u 0 - m_t) f_in = 0`, `∫ (u 0 - m_t)² f_in ≤ Cmom / a` and
`|α (u 0 - m_t)| ≤ K`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

variable {C₀' : ℝ}

/-- **H4 initial-bound premise at `α = ± a²` for every `k ≤ n`, from centred
moments.** -/
theorem trkH4_initial_alpha_q4_of_moments
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ)
    (M0 : ℝ) (hM0 : 0 < M0)
    (Cmom K : ℝ) (hCmom : 0 ≤ Cmom) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℝ), 0 < b →
      ∀ (L0 : ℝ), 2 * b + 1 < L0 →
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        Interface.trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
      ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
      ∀ Z : Config n × Noise n → ℝ → Config n,
        (∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω)) →
      ∀ (q : ℕ), 4 ≤ q → q = trkH4_q N →
      ∀ (lam : ℝ → ℝ), (∀ s ∈ Icc (0 : ℝ) T, 0 < lam s) →
      lam 0 < min (κ / 2) (1 / 2) →
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
      ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos),
        trkH4_Backward ν t E u Gfun →
      ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
        (∀ z : Phase, u t z = trkH4_Ja φ (trkH4_a N) y0 z.1 jc0) →
        (∀ r ∈ Icc (0 : ℝ) T,
          mfun r = trkH4_m φ (trkH4_a N) fIn W γ r y0 jc0) →
      ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
        (α = (trkH4_a N) ^ 2 ∨ α = -((trkH4_a N) ^ 2)) →
        (Integrable (fun z : Phase => (u 0 z - mfun t) * fIn z) volume) →
        (Integrable (fun z : Phase => (u 0 z - mfun t) ^ 2 * fIn z) volume) →
        (∫ z : Phase, (u 0 z - mfun t) * fIn z = 0) →
        (∫ z : Phase, (u 0 z - mfun t) ^ 2 * fIn z ≤ Cmom / trkH4_a N) →
        (∀ z : Phase, |α * (u 0 z - mfun t)| ≤ K) →
        trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
          C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / trkH4_a N) := by
  have hφ3 : trkH3_Mollifier φ :=
    ⟨hφ.nonneg, hφ.radial, hφ.contDiff, hφ.support, hφ.integral⟩
  obtain ⟨C, hCpos, hC⟩ :=
    H3.trkH3_initial_alpha_q4_of_moments T C0 m κ hT hm hκ φ hφ3 M0 hM0 Cmom K hCmom hK
  refine ⟨C, hCpos, ?_⟩
  intro b hb L0 hL0 N ν hN hrange fIn W E γ hD n hnlo hnhi Z hZ q hq4 hqeq
      lam hlam hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk α hα
      hX_int hX2_int hmean hL2 hsup
  have hq3 : q = trkH3_q N := by rw [hqeq, trkH4_q_eq]
  have hZ3 : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω) :=
    hZ.mono fun ω hω => (trkH4_IsSolN_iff_trkH3_IsSolN N ν T ω.1 ω.2 (Z ω)).mp hω
  have hB3 : trkH3_Backward ν t E u Gfun :=
    (trkH4_Backward_iff_trkH3_Backward ν t E u Gfun).mp hB
  have hu3 : ∀ z : Phase, u t z = trkH3_Ja φ (trkH3_a N) y0 z.1 jc0 := by
    intro z
    rw [← trkH4_Ja_eq_trkH3_Ja, ← trkH4_a_eq]
    exact hu z
  have hmf3 : ∀ r ∈ Icc (0 : ℝ) T,
      mfun r = trkH3_m φ (trkH3_a N) fIn W γ r y0 jc0 := by
    intro r hr
    rw [← trkH4_m_eq_trkH3_m, ← trkH4_a_eq]
    exact hmf r hr
  have hα3 : α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2) := by
    simpa only [trkH4_a_eq] using hα
  have hL23 : ∫ z : Phase, (u 0 z - mfun t) ^ 2 * fIn z ≤ Cmom / trkH3_a N := by
    simpa only [trkH4_a_eq] using hL2
  have h3 := hC b hb L0 hL0 N ν hN hrange fIn W E γ hD n hnlo hnhi Z hZ3
    q hq4 hq3 lam hlam hlam0 t ht u Gfun hB3 y0 jc0 mfun hu3 hmf3 k hk α hα3
    hX_int hX2_int hmean hL23 hsup
  have hYeq := trkH4_Y_eq_trkH3_Y (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
    (T := T) (E := E) (k := k) (hk := hk) (q := q) (α := α) (u := u)
    (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W) (Z := Z) (lam := lam)
    (t := t) (s := 0)
  rw [hYeq, trkH4_a_eq]
  exact h3



/-- **H4 initial-bound premise for every `k ≤ n` and every allowed `α`**, from centred
moments.  This packages `trkH4_initial_zero_q4` and the `α = ± a²` bound above with a
single constant, which is the form used by the H4 comparison conjunct. -/
theorem trkH4_initial_all_q4_of_moments
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ)
    (M0 : ℝ) (hM0 : 0 < M0)
    (Cmom K : ℝ) (hCmom : 0 ≤ Cmom) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℝ), 0 < b →
      ∀ (L0 : ℝ), 2 * b + 1 < L0 →
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        Interface.trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
      ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
      ∀ Z : Config n × Noise n → ℝ → Config n,
        (∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω)) →
      ∀ (q : ℕ), 4 ≤ q → q = trkH4_q N →
      ∀ (lam : ℝ → ℝ), (∀ s ∈ Icc (0 : ℝ) T, 0 < lam s) →
      lam 0 < min (κ / 2) (1 / 2) →
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
      ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos),
        trkH4_Backward ν t E u Gfun →
      ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
        (∀ z : Phase, u t z = trkH4_Ja φ (trkH4_a N) y0 z.1 jc0) →
        (∀ r ∈ Icc (0 : ℝ) T,
          mfun r = trkH4_m φ (trkH4_a N) fIn W γ r y0 jc0) →
      (Integrable (fun z : Phase => (u 0 z - mfun t) * fIn z) volume) →
      (Integrable (fun z : Phase => (u 0 z - mfun t) ^ 2 * fIn z) volume) →
      (∫ z : Phase, (u 0 z - mfun t) * fIn z = 0) →
      (∫ z : Phase, (u 0 z - mfun t) ^ 2 * fIn z ≤ Cmom / trkH4_a N) →
      (∀ z : Phase, |(trkH4_a N) ^ 2 * (u 0 z - mfun t)| ≤ K) →
      ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
        (α = 0 ∨ α = (trkH4_a N) ^ 2 ∨ α = -((trkH4_a N) ^ 2)) →
        trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
          C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / trkH4_a N) := by
  obtain ⟨Cz, hCzpos, hCz⟩ := trkH4_initial_zero_q4 T C0 m κ hT hm hκ φ hφ M0 hM0
  obtain ⟨Ca, hCapos, hCa⟩ :=
    trkH4_initial_alpha_q4_of_moments T C0 m κ hT hm hκ φ hφ M0 hM0 Cmom K hCmom hK
  refine ⟨max Cz Ca, by positivity, ?_⟩
  intro b hb L0 hL0 N ν hN hrange fIn W E γ hD n hnlo hnhi Z hZ q hq4 hqeq
      lam hlam hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf
      hX_int hX2_int hmean hL2 hsupBase k hk α hα
  have hCz_le : Cz ≤ max Cz Ca := le_max_left _ _
  have hCa_le : Ca ≤ max Cz Ca := le_max_right _ _
  have hpow_mono : ∀ {C C' : ℝ}, 0 ≤ C → C ≤ C' → ∀ k : ℕ, C ^ k ≤ C' ^ k := by
    intro C C' hC hCC' k
    exact pow_le_pow_left₀ hC hCC' k
  rcases hα with hα0 | hαpos | hαneg
  · subst α
    have hz := hCz b hb L0 hL0 N ν hN hrange fIn W E γ hD n hnlo hnhi Z hZ q hq4 hqeq
      lam hlam hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk 0 (Or.inl rfl) rfl
    have hexp0 : Cz * (N : ℝ) * (0 : ℝ) ^ 2 / trkH4_a N = 0 := by ring
    have hexp0' : max Cz Ca * (N : ℝ) * (0 : ℝ) ^ 2 / trkH4_a N = 0 := by ring
    have hz' : Cz ^ k ≤ (max Cz Ca) ^ k := hpow_mono hCzpos.le hCz_le k
    have h1 : trkH4_Y φ m N b M0 T E k hk q 0 u Gfun mfun fIn W Z lam t 0 ≤
        Cz ^ k * Real.exp 0 := by simpa [hexp0] using hz
    have h2 : Cz ^ k * Real.exp 0 ≤ (max Cz Ca) ^ k * Real.exp 0 := by
      refine mul_le_mul_of_nonneg_right hz' (Real.exp_pos 0).le
    have h3 : Cz ^ k * Real.exp 0 = Cz ^ k := by simp
    have h4 : (max Cz Ca) ^ k * Real.exp 0 = (max Cz Ca) ^ k := by simp
    calc trkH4_Y φ m N b M0 T E k hk q 0 u Gfun mfun fIn W Z lam t 0
        ≤ Cz ^ k * Real.exp 0 := h1
      _ ≤ (max Cz Ca) ^ k * Real.exp 0 := h2
      _ = (max Cz Ca) ^ k := h4
      _ = (max Cz Ca) ^ k * 1 := (mul_one _).symm
      _ = (max Cz Ca) ^ k * Real.exp (max Cz Ca * (N : ℝ) * (0 : ℝ) ^ 2 / trkH4_a N) := by
          rw [hexp0', Real.exp_zero]
  · have hsupα : ∀ z : Phase, |α * (u 0 z - mfun t)| ≤ K := by
      intro z
      have h := hsupBase z
      rw [hαpos]
      simpa only [mul_assoc] using h
    have ha := hCa b hb L0 hL0 N ν hN hrange fIn W E γ hD n hnlo hnhi Z hZ q hq4 hqeq
      lam hlam hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk α (Or.inl hαpos)
      hX_int hX2_int hmean hL2 hsupα
    have hpow : Ca ^ k ≤ (max Cz Ca) ^ k := hpow_mono hCapos.le hCa_le k
    have hexp_le : Real.exp (Ca * (N : ℝ) * α ^ 2 / trkH4_a N) ≤
        Real.exp (max Cz Ca * (N : ℝ) * α ^ 2 / trkH4_a N) := by
      refine Real.exp_le_exp.mpr ?_
      have ha_pos : 0 < trkH4_a N := by
        rw [trkH4_a_eq]; exact H3.trkH3_a_pos hN
      have hcoef : 0 ≤ (N : ℝ) * α ^ 2 / trkH4_a N :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg α)) ha_pos.le
      have := mul_le_mul_of_nonneg_right hCa_le hcoef
      convert this using 1 <;> ring
    have hmono : Ca ^ k * Real.exp (Ca * (N : ℝ) * α ^ 2 / trkH4_a N) ≤
        (max Cz Ca) ^ k * Real.exp (max Cz Ca * (N : ℝ) * α ^ 2 / trkH4_a N) := by
      refine mul_le_mul hpow hexp_le (Real.exp_pos _).le (pow_nonneg (le_trans hCapos.le hCa_le) k)
    exact ha.trans hmono
  · have hsupα : ∀ z : Phase, |α * (u 0 z - mfun t)| ≤ K := by
      intro z
      have h := hsupBase z
      rw [hαneg]
      have harg : -((trkH4_a N) ^ 2) * (u 0 z - mfun t) =
          -((trkH4_a N) ^ 2 * (u 0 z - mfun t)) := by ring
      rw [harg, abs_neg]
      exact h
    have ha := hCa b hb L0 hL0 N ν hN hrange fIn W E γ hD n hnlo hnhi Z hZ q hq4 hqeq
      lam hlam hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk α (Or.inr hαneg)
      hX_int hX2_int hmean hL2 hsupα
    have ha_pos : 0 < trkH4_a N := by
      rw [trkH4_a_eq]; exact H3.trkH3_a_pos hN
    have hpow : Ca ^ k ≤ (max Cz Ca) ^ k := hpow_mono hCapos.le hCa_le k
    have hexp_le : Real.exp (Ca * (N : ℝ) * α ^ 2 / trkH4_a N) ≤
        Real.exp (max Cz Ca * (N : ℝ) * α ^ 2 / trkH4_a N) := by
      refine Real.exp_le_exp.mpr ?_
      have hcoef : 0 ≤ (N : ℝ) * α ^ 2 / trkH4_a N :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg α)) ha_pos.le
      have := mul_le_mul_of_nonneg_right hCa_le hcoef
      convert this using 1 <;> ring
    have hmono : Ca ^ k * Real.exp (Ca * (N : ℝ) * α ^ 2 / trkH4_a N) ≤
        (max Cz Ca) ^ k * Real.exp (max Cz Ca * (N : ℝ) * α ^ 2 / trkH4_a N) := by
      refine mul_le_mul hpow hexp_le (Real.exp_pos _).le (pow_nonneg (le_trans hCapos.le hCa_le) k)
    exact ha.trans hmono

/-- **H4 initial-bound premise at `α = ± a²` for every `k ≤ n`, from a uniform
backward-test bound.** -/
theorem trkH4_initial_alpha_q4_of_bound
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ)
    (M0 : ℝ) (hM0 : 0 < M0)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℝ), 0 < b →
      ∀ (L0 : ℝ), 2 * b + 1 < L0 →
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        Interface.trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
      ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
      ∀ Z : Config n × Noise n → ℝ → Config n,
        (∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω)) →
      ∀ (q : ℕ), 4 ≤ q → q = trkH4_q N →
      ∀ (lam : ℝ → ℝ), (∀ s ∈ Icc (0 : ℝ) T, 0 < lam s) →
      lam 0 < min (κ / 2) (1 / 2) →
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
      ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos),
        trkH4_Backward ν t E u Gfun →
      ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
        (∀ z : Phase, u t z = trkH4_Ja φ (trkH4_a N) y0 z.1 jc0) →
        (∀ r ∈ Icc (0 : ℝ) T,
          mfun r = trkH4_m φ (trkH4_a N) fIn W γ r y0 jc0) →
      ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
        (α = (trkH4_a N) ^ 2 ∨ α = -((trkH4_a N) ^ 2)) →
        (∀ z : Phase, |u 0 z - mfun t| ≤ K * trkH4_a N) →
        trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
          C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / trkH4_a N) := by
  have hφ3 : trkH3_Mollifier φ :=
    ⟨hφ.nonneg, hφ.radial, hφ.contDiff, hφ.support, hφ.integral⟩
  obtain ⟨C, hCpos, hC⟩ :=
    H3.trkH3_initial_alpha_q4 T C0 m κ hT hm hκ φ hφ3 M0 hM0 K hK
  refine ⟨C, hCpos, ?_⟩
  intro b hb L0 hL0 N ν hN hrange fIn W E γ hD n hnlo hnhi Z hZ q hq4 hqeq
      lam hlam hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk α hα hbound
  have hq3 : q = trkH3_q N := by rw [hqeq, trkH4_q_eq]
  have hZ3 : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω) :=
    hZ.mono fun ω hω => (trkH4_IsSolN_iff_trkH3_IsSolN N ν T ω.1 ω.2 (Z ω)).mp hω
  have hB3 : trkH3_Backward ν t E u Gfun :=
    (trkH4_Backward_iff_trkH3_Backward ν t E u Gfun).mp hB
  have hu3 : ∀ z : Phase, u t z = trkH3_Ja φ (trkH3_a N) y0 z.1 jc0 := by
    intro z
    rw [← trkH4_Ja_eq_trkH3_Ja, ← trkH4_a_eq]
    exact hu z
  have hmf3 : ∀ r ∈ Icc (0 : ℝ) T,
      mfun r = trkH3_m φ (trkH3_a N) fIn W γ r y0 jc0 := by
    intro r hr
    rw [← trkH4_m_eq_trkH3_m, ← trkH4_a_eq]
    exact hmf r hr
  have hα3 : α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2) := by
    simpa only [trkH4_a_eq] using hα
  have hbound3 : ∀ z : Phase, |u 0 z - mfun t| ≤ K * trkH3_a N := by
    simpa only [trkH4_a_eq] using hbound
  have h3 := hC b hb L0 hL0 N ν hN hrange fIn W E γ hD n hnlo hnhi Z hZ3
    q hq4 hq3 lam hlam hlam0 t ht u Gfun hB3 y0 jc0 mfun hu3 hmf3 hbound3
    k hk α hα3
  have hYeq := trkH4_Y_eq_trkH3_Y (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
    (T := T) (E := E) (k := k) (hk := hk) (q := q) (α := α) (u := u)
    (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W) (Z := Z) (lam := lam)
    (t := t) (s := 0)
  rw [hYeq, trkH4_a_eq]
  exact h3

end VPFPChaos.Tracking.H4
