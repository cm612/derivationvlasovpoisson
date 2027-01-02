module

public import VPFPChaos.Tracking.H3.H3InitialZeroMain
public import VPFPChaos.Tracking.H3.H3InitialTop
public import VPFPChaos.Tracking.Interface.H4

/-!
# Transfer of the H3 initial bounds to the H4 interface

The H4 interface repeats the H3 definitions under `trkH4_` names. This file records the
definitional identifications between the H3 and H4 interfaces and transfers the proved
`α = 0` and top-index initial bounds to the `trkH4_Y` initial-bound premise of `trkH4All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

variable {C₀' : ℝ}

/-- `trkH4_L` agrees with `trkH3_L`. -/
lemma trkH4_L_eq (N : ℕ) : trkH4_L N = trkH3_L N := by
  simp only [trkH4_L, trkH3_L]

/-- `trkH4_a` agrees with `trkH3_a`. -/
lemma trkH4_a_eq (N : ℕ) : trkH4_a N = trkH3_a N := by
  simp only [trkH4_a, trkH3_a, trkH4_L_eq]

/-- `trkH4_B` agrees with `trkH3_B`. -/
lemma trkH4_B_eq (b : ℝ) (N : ℕ) : trkH4_B b N = trkH3_B b N := by
  simp only [trkH4_B, trkH3_B, trkH4_a_eq, trkH4_L_eq]

/-- `trkH4_J` agrees with `trkH3_J`. -/
lemma trkH4_J_eq (m : ℝ) : trkH4_J m = trkH3_J m := by
  simp only [trkH4_J, trkH3_J]

/-- `trkH4_q` agrees with `trkH3_q`. -/
lemma trkH4_q_eq (N : ℕ) : trkH4_q N = trkH3_q N := by
  simp only [trkH4_q, trkH3_q, trkH4_L_eq]

/-- `trkH4_IsSolN` is `trkH3_IsSolN`. -/
lemma trkH4_IsSolN_iff_trkH3_IsSolN (N : ℕ) (ν T : ℝ) {n : ℕ}
    (z0 : Config n) (w : Fin n → C(ℝ≥0, Pos)) (Z : ℝ → Config n) :
    trkH4_IsSolN N ν T z0 w Z ↔ trkH3_IsSolN N ν T z0 w Z := by
  constructor
  · intro h
    refine ⟨h.continuousOn, h.noCollision, h.position, ?_⟩
    simpa only [trkH4_forceN, trkH3_forceN] using h.velocity
  · intro h
    refine ⟨h.continuousOn, h.noCollision, h.position, ?_⟩
    simpa only [trkH4_forceN, trkH3_forceN] using h.velocity

/-- `trkH4_Backward` is `trkH3_Backward`. -/
lemma trkH4_Backward_iff_trkH3_Backward (ν t : ℝ) (E : ℝ → Pos → Pos)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) :
    trkH4_Backward ν t E u Gfun ↔ trkH3_Backward ν t E u Gfun := by
  constructor
  · intro h
    exact ⟨h.contDiffOn, h.contDiff_z, h.deriv_bounded_z, h.pde, h.grad_eq, h.u_bounded,
      h.grad_bounded, h.phase_reg⟩
  · intro h
    exact ⟨h.contDiffOn, h.contDiff_z, h.deriv_bounded_z, h.pde, h.grad_eq, h.u_bounded,
      h.grad_bounded, h.phase_reg⟩

/-- `trkH4_Ja` agrees with `trkH3_Ja`. -/
lemma trkH4_Ja_eq_trkH3_Ja (φ : Pos → ℝ) (a : ℝ) (y x : Pos) (jc : Fin 3) :
    trkH4_Ja φ a y x jc = trkH3_Ja φ a y x jc := by
  simp only [trkH4_Ja, trkH3_Ja, trkH4_kernelConv, trkH3_kernelConv,
    trkH4_phiA, trkH3_phiA]

/-- `trkH4_rho` agrees with `trkH3_rho`. -/
lemma trkH4_rho_eq_trkH3_rho (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) :
    trkH4_rho fIn W γ t = trkH3_rho fIn W γ t := by
  simp only [trkH4_rho, trkH3_rho]

/-- `trkH4_m` agrees with `trkH3_m`. -/
lemma trkH4_m_eq_trkH3_m (φ : Pos → ℝ) (a : ℝ) (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos)) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (t : ℝ) (y : Pos) (jc : Fin 3) :
    trkH4_m φ a fIn W γ t y jc = trkH3_m φ a fIn W γ t y jc := by
  simp only [trkH4_m, trkH3_m, trkH4_Ja_eq_trkH3_Ja, trkH4_rho_eq_trkH3_rho]

/-- `trkH4_Y` agrees with `trkH3_Y`. -/
lemma trkH4_Y_eq_trkH3_Y (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ) :
    trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s =
      trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s := by
  simp only [trkH4_Y, trkH3_Y, trkH4_hdens, trkH3_hdens, trkH4_hk, trkH3_hk,
    trkH4_weight, trkH3_weight, trkH4_chi, trkH3_chi, trkH4_tau, trkH3_tau,
    trkH4_bad, trkH3_bad, trkH4_c, trkH3_c, trkH4_D, trkH3_D, trkH4_Ka, trkH3_Ka,
    trkH4_kernelConv, trkH3_kernelConv, trkH4_phi2, trkH3_phi2,
    trkH4_phiA, trkH3_phiA, trkH4_Hk, trkH3_Hk, trkH4_Wcal, trkH3_Wcal,
    trkH4_g, trkH3_g, trkH4_a, trkH3_a, trkH4_L, trkH3_L, trkH4_J, trkH3_J,
    trkH4_B, trkH3_B, trkH4_initOK, trkH3_initOK, trkH4_invLen, trkH3_invLen]
  rfl

/-- **H4 initial-bound premise at `α = 0` for every `k ≤ n`.** -/
theorem trkH4_initial_zero_q4
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ)
    (M0 : ℝ) (hM0 : 0 < M0) :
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
        (α = 0 ∨ α = (trkH4_a N) ^ 2 ∨ α = -((trkH4_a N) ^ 2)) →
        α = 0 →
        trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
          C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / trkH4_a N) := by
  have hφ3 : trkH3_Mollifier φ :=
    ⟨hφ.nonneg, hφ.radial, hφ.contDiff, hφ.support, hφ.integral⟩
  obtain ⟨C, hCpos, hC⟩ := H3.trkH3_initial_zero_q4 T C0 m κ hT hm hκ φ hφ3 M0 hM0
  refine ⟨C, hCpos, ?_⟩
  intro b hb L0 hL0 N ν hN hrange fIn W E γ hD n hnlo hnhi Z hZ q hq4 hqeq
      lam hlam hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk α hα hα0
  subst α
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
  have h3 := hC b hb L0 hL0 N ν hN hrange fIn W E γ hD n hnlo hnhi Z hZ3
    q hq4 hq3 lam hlam hlam0 t ht u Gfun hB3 y0 jc0 mfun hu3 hmf3 k hk 0
    (Or.inl rfl) rfl
  have h3' : trkH3_Y φ m N b M0 T E k hk q 0 u Gfun mfun fIn W Z lam t 0 ≤ C ^ k := by
    simpa using h3
  have hYeq := trkH4_Y_eq_trkH3_Y (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
    (T := T) (E := E) (k := k) (hk := hk) (q := q) (α := 0) (u := u)
    (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W) (Z := Z) (lam := lam)
    (t := t) (s := 0)
  rw [hYeq]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have harg_nonneg : 0 ≤ C * (N : ℝ) * (0 : ℝ) ^ 2 / trkH4_a N := by
    have ha4 : 0 < trkH4_a N := by
      rw [trkH4_a_eq]; exact H3.trkH3_a_pos hN
    positivity
  have hexp1 : 1 ≤ Real.exp (C * (N : ℝ) * (0 : ℝ) ^ 2 / trkH4_a N) := by
    have h := Real.add_one_le_exp (C * (N : ℝ) * (0 : ℝ) ^ 2 / trkH4_a N)
    linarith
  exact h3'.trans (le_mul_of_one_le_right (pow_nonneg hCpos.le k) hexp1)


/-- **H4 initial-bound premise at the top index `k = n`, for every allowed `α`.** -/
theorem trkH4_initial_top_q4
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ)
    (M0 : ℝ) (hM0 : 0 < M0) :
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
      ∀ (k : ℕ) (hk : k ≤ n), k = n →
      ∀ (α : ℝ),
        (α = 0 ∨ α = (trkH4_a N) ^ 2 ∨ α = -((trkH4_a N) ^ 2)) →
        trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
          C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / trkH4_a N) := by
  have hφ3 : trkH3_Mollifier φ :=
    ⟨hφ.nonneg, hφ.radial, hφ.contDiff, hφ.support, hφ.integral⟩
  obtain ⟨C, hCpos, hC⟩ := H3.trkH3_initial_top_q4 T C0 m κ hT hm hκ φ hφ3 M0 hM0
  refine ⟨C, hCpos, ?_⟩
  intro b hb L0 hL0 N ν hN hrange fIn W E γ hD n hnlo hnhi Z hZ q hq4 hqeq
      lam hlam hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk hkn α hα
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
  have hα3 : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2) := by
    simpa only [trkH4_a_eq] using hα
  have h3 := hC b hb L0 hL0 N ν hN hrange fIn W E γ hD n hnlo hnhi Z hZ3
    q hq4 hq3 lam hlam hlam0 t ht u Gfun hB3 y0 jc0 mfun hu3 hmf3 k hk hkn α hα3
  have hYeq := trkH4_Y_eq_trkH3_Y (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
    (T := T) (E := E) (k := k) (hk := hk) (q := q) (α := α) (u := u)
    (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W) (Z := Z) (lam := lam)
    (t := t) (s := 0)
  rw [hYeq, trkH4_a_eq]
  exact h3

end VPFPChaos.Tracking.H4
