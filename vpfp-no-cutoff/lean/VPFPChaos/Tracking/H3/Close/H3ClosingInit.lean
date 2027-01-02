module

public import VPFPChaos.Tracking.H3.Close.H3Residuals
public import VPFPChaos.Tracking.H3.Close.H3UniformZero
public import VPFPChaos.Tracking.H3.Close.H3UniformTop
public import VPFPChaos.Tracking.H3.Close.H3UniformMoments
public import VPFPChaos.Tracking.H3.Close.H3ClosingAux
public import VPFPChaos.Tracking.H3.H3InitialTop
public import VPFPChaos.Tracking.H3InitialAlphaMain
public import VPFPChaos.Tracking.H3MGFInitial
public import VPFPChaos.Tracking.P3ANormClause
public import VPFPChaos.Tracking.P3ProjectionClause

/-!
# H3 closing: initial bound, projection and `A`-norm conjuncts

Assembles the first, second and fourth conjuncts of `Interface.trkH3All`
from the uniform centred-moment residual `trkH3Close_MomentInput` and the
weighted-moment finiteness residual `trkH3Close_FiniteInput`.  The initial rate
`lam0` is fixed before the constant, which is then chosen before `b`, `L0`, `N`, `ν`,
`C₀'` and the data.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3

/-- Monotonicity of the initial-bound right-hand side in the constant. -/
lemma trkH3Close_init_rhs_mono {C Ci N α a : ℝ} {k : ℕ} (hCi : 0 < Ci) (hle : Ci ≤ C)
    (hN : 0 ≤ N) (ha : 0 < a) :
    Ci ^ k * Real.exp (Ci * N * α ^ 2 / a) ≤
      C ^ k * Real.exp (C * N * α ^ 2 / a) := by
  have hpow : Ci ^ k ≤ C ^ k := pow_le_pow_left₀ hCi.le hle k
  have hexp : Real.exp (Ci * N * α ^ 2 / a) ≤
      Real.exp (C * N * α ^ 2 / a) := by
    apply Real.exp_le_exp.mpr
    have hcoef : 0 ≤ N * α ^ 2 / a := by positivity
    have h1 := mul_le_mul_of_nonneg_right hle hcoef
    calc Ci * N * α ^ 2 / a = Ci * (N * α ^ 2 / a) := by ring
      _ ≤ C * (N * α ^ 2 / a) := h1
      _ = C * N * α ^ 2 / a := by ring
  have hC0 : 0 < C := lt_of_lt_of_le hCi hle
  exact mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg hC0.le k)

/-- First, second and fourth conjuncts of `trkH3All` from the moment and
finiteness residuals. -/
theorem trkH3Close_part_init
    (hMom : trkH3Close_MomentInput) (hFin : trkH3Close_FiniteInput) :
    ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkH3_Mollifier φ →
    ∀ (M0 : ℝ), 0 < M0 →
    ∀ (lam0 : ℝ), 0 < lam0 → lam0 < min (κ / 2) (1 / 2) →
    ∃ C : ℝ, 0 < C ∧ 1 ≤ C ∧
    ∀ (b : ℝ), 0 < b → ∃ (L0 : ℝ), 2 * b + 1 < L0 ∧
    ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
    ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
      (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
    ∀ (C₀' : ℝ), 0 < C₀' →
      trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
    ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
    ∀ Z : Config n × Noise n → ℝ → Config n,
      (∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω)) →
    ∀ (q : ℕ), q = trkH3_q N →
    ∀ (lam : ℝ → ℝ), trkH4_lamODE lam T → lam 0 = lam0 →
    ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
    ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos), trkH3_Backward ν t E u Gfun →
    ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
      (∀ z : Phase, u t z = trkH3_Ja φ (trkH3_a N) y0 z.1 jc0) →
      (∀ r ∈ Icc (0 : ℝ) T, mfun r = trkH3_m φ (trkH3_a N) fIn W γ r y0 jc0) →
    ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
      (α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2)) →
      (trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
          C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / trkH3_a N)) ∧
      (∀ s ∈ Icc (0 : ℝ) t, ∀ (j : ℕ), (j = 1 ∨ j = 2) → ∀ (hkj : k + j ≤ n)
          (Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ),
        trkH3_projection φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s C j hkj Φ) ∧
      (trkH3_A_norm φ N q ≤
          ENNReal.ofReal (C * (trkH3_a N) ^ (1 - 3 / (q : ℝ))) ∧
        (trkH3_a N) ^ (1 - 3 / (q : ℝ)) ≤ C * trkH3_a N) := by
  intro T C0 m κ hT hm hκ φ hφ M0 hM0 lam0 hlam0pos hlam0lt
  obtain ⟨Cz, hCzpos, hZero⟩ :=
    trkH3Close_initial_zero_uniform T C0 m κ hT hm hκ φ hφ M0 hM0
  obtain ⟨Ct, hCtpos, hTop⟩ :=
    trkH3Close_initial_top_uniform T C0 m κ hT hm hκ φ hφ M0 hM0
  obtain ⟨Cmom, K, hCmom, hK, hMomB⟩ :=
    hMom T C0 m κ hT hm hκ φ hφ M0 hM0 lam0 hlam0pos hlam0lt
  obtain ⟨Ca, hCapos, hAlpha⟩ :=
    trkH3Close_initial_alpha_of_moments_uniform T C0 m κ hT hm hκ φ hφ M0 hM0
      Cmom K hCmom hK
  obtain ⟨Can, hCanpos, hAn⟩ := trkP3_ANorm_clause_repaired φ hφ
  obtain ⟨Lbig, hLbigpos, hBig⟩ := trkKit_inRange_large 27
  let C : ℝ := max (max Cz Ct) (max (max Ca Can) 1)
  have hCzle : Cz ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCtle : Ct ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCale : Ca ≤ C :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hCanle : Can ≤ C :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hC1 : 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hC1
  refine ⟨C, hCpos, hC1, fun b hb => ?_⟩
  obtain ⟨L0m, hL0m, hMomB'⟩ := hMomB b hb
  obtain ⟨L0f, hL0f, hFinB'⟩ :=
    (hFin T C0 m κ hT hm hκ φ hφ M0 hM0 lam0 hlam0pos hlam0lt) b hb
  obtain ⟨L0an, hL0an, hAnB⟩ := hAn b hb
  let L0 : ℝ := max (max L0m L0f) (max L0an Lbig)
  have hL0mle : L0m ≤ L0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL0fle : L0f ≤ L0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL0anle : L0an ≤ L0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hLbigle : Lbig ≤ L0 := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨L0, by linarith, ?_⟩
  intro N ν hN hrange fIn W E γ C₀' hC₀' hD n hnlo hnhi Z hZ q hqeq
    lam hlam hlam0eq t ht u Gfun hB y0 jc0 mfun hu hmf k hk α hα
  have hlam0 : lam 0 < min (κ / 2) (1 / 2) := by rwa [hlam0eq]
  have hrange_m : InRange L0m ν N := trkH3Close_inRange_mono hL0mle hrange
  have hrange_f : InRange L0f ν N := trkH3Close_inRange_mono hL0fle hrange
  have hrange_an : InRange L0an ν N := trkH3Close_inRange_mono hL0anle hrange
  have hN27 : 27 ≤ N := hBig hN (trkH3Close_inRange_mono hLbigle hrange)
  have hq4 : 4 ≤ q := by rw [hqeq]; exact trkP3_q_ge_four_of_ge hN27
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have ha_pos : 0 < trkH3_a N := trkH3_a_pos hN
  have hN1 : 1 ≤ N := by omega
  -- `α = 0`
  have hinit_zero : ∀ hα0 : α = 0,
      trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
        C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / trkH3_a N) := by
    intro hα0
    have h0 := hZero b hb L0 (by linarith) N ν hN hrange fIn W E γ C₀' hC₀' hD n hnlo hnhi
      Z hZ q hq4 hqeq lam hlam.1 hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk α hα hα0
    exact h0.trans (trkH3Close_init_rhs_mono hCzpos hCzle hNnonneg ha_pos)
  -- `k = n`: every `α`
  have hinit_top : k = n →
      trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
        C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / trkH3_a N) := by
    intro hkn
    have ht0 := hTop b hb L0 (by linarith) N ν hN hrange fIn W E γ C₀' hC₀' hD n hnlo hnhi
      Z hZ q hq4 hqeq lam hlam.1 hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk hkn α hα
    exact ht0.trans (trkH3Close_init_rhs_mono hCtpos hCtle hNnonneg ha_pos)
  -- `α = ± a²` and `k < n`: centred moments
  have hinit_alpha : (α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2)) →
      trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
        C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / trkH3_a N) := by
    intro hαpm
    have hmom := hMomB' N ν hN hrange_m fIn W E γ C₀' hC₀' hD n hnlo hnhi
      Z hZ q hqeq lam hlam hlam0eq t ht u Gfun hB y0 jc0 mfun hu hmf
    obtain ⟨hXint, hX2int, hmean, hL2, hsup0⟩ := hmom
    have hsup : ∀ z : Phase, |α * (u 0 z - mfun t)| ≤ K := by
      intro z
      rcases hαpm with hαp | hαn
      · rw [hαp]; exact hsup0 z
      · simpa [hαn] using hsup0 z
    have ha0 := hAlpha b hb L0 (by linarith) N ν hN hrange fIn W E γ C₀' hC₀' hD n hnlo hnhi
      Z hZ q hq4 hqeq lam hlam.1 hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk α hαpm
      hXint hX2int hmean hL2 hsup
    exact ha0.trans (trkH3Close_init_rhs_mono hCapos hCale hNnonneg ha_pos)
  have hinit : trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
      C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / trkH3_a N) := by
    by_cases hkn : k = n
    · exact hinit_top hkn
    · rcases hα with hα0 | hαp | hαn
      · exact hinit_zero hα0
      · exact hinit_alpha (Or.inl hαp)
      · exact hinit_alpha (Or.inr hαn)
  refine ⟨hinit, ?_, ?_⟩
  · intro s hs j hj hkj Φ
    have hfin := hFinB' N ν hN hrange_f fIn W E γ C₀' hC₀' hD n hnlo hnhi
      Z hZ q hqeq lam hlam hlam0eq t ht u Gfun hB y0 jc0 mfun hu hmf s hs
      (k + j) hkj α hα
    exact trkP3_H3_projection_of_finite (φ := φ) hφ (m := m) (N := N) hN
      (b := b) (M0 := M0) (T := T) (E := E) (n := n) (k := k) hk
      (j := j) hkj hqeq (α := α) (u := u) (Gfun := Gfun) (mfun := mfun)
      (fIn := fIn) (W := W) (Z := Z) (lam := lam) (t := t) (s := s)
      hlam ht hs C hC1 hfin Φ
  · have hAnN := hAnB N ν hN hrange_an q hqeq
    refine ⟨hAnN.1.trans ?_, hAnN.2.trans ?_⟩
    · refine ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_right hCanle (Real.rpow_nonneg ha_pos.le _)
    · exact mul_le_mul_of_nonneg_right hCanle ha_pos.le

end VPFPChaos.Tracking.H3Close
