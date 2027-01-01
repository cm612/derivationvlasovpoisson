module

public import VPFPChaos.Tracking.H3.Close.H3UniformZero
public import VPFPChaos.Tracking.H3.H3InitialZeroMain

/-!
# Block H3: the initial bound for all `α` at the top index `k = n`

At `k = n` the exterior sum in the H3 weight is empty, so at time `0` the weight is just
the stopping indicator `χ₀`, independent of `α`.  Hence the `α = 0` initial bound of
`H3InitialZeroMain` implies the first conjunct of `trkH3All` for every allowed `α`
when `k = n`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

variable {C₀' : ℝ}

/-- At time `0`, for `k = n` the H3 weight does not depend on `α`. -/
lemma trkH3CloseU_trkH3_weight_zero_eq_of_k_eq_n (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (hkn : k = n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : Config n × Noise n → ℝ → Config n) (t : ℝ) (ω : Config n × Noise n) :
    Interface.trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t 0 ω =
      Interface.trkH3_weight φ m N b M0 T E k hk 0 u Gfun mfun Z t 0 ω := by
  subst k
  unfold Interface.trkH3_weight
  have hsum : (∑ j : Fin n, if n ≤ (j : ℕ) then
      (u 0 (Z ω 0 j) - mfun t) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    have hj := j.isLt
    omega
  have hint : (∫ r in (0 : ℝ)..0, ∑ j : Fin n,
      inner ℝ (Interface.trkH3_c φ (Interface.trkH3_a N) N E (Z ω) r j)
        (Gfun r (Z ω r j))) = 0 := by
    simp
  rw [hsum, hint]
  simp

/-- The weighted marginal `h_k(0)` at `k = n` does not depend on `α`. -/
lemma trkH3CloseU_trkH3_hk_zero_eq_of_k_eq_n (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (hkn : k = n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t : ℝ) :
    Interface.trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0 =
      Interface.trkH3_hk φ m N b M0 T E k hk 0 u Gfun mfun fIn W Z t 0 := by
  unfold Interface.trkH3_hk
  congr 1
  congr 1
  funext ω
  rw [trkH3CloseU_trkH3_weight_zero_eq_of_k_eq_n φ m N b M0 T E k hk hkn α u Gfun mfun Z t ω]

/-- **H3 initial bound at the top index `k = n`, for every allowed `α`.** -/
theorem trkH3Close_initial_top_uniform
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    (M0 : ℝ) (hM0 : 0 < M0) :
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
        (∀ r ∈ Icc (0 : ℝ) T,
          mfun r = Interface.trkH3_m φ (Interface.trkH3_a N) fIn W γ r y0 jc0) →
      ∀ (k : ℕ) (hk : k ≤ n), k = n →
      ∀ (α : ℝ),
        (α = 0 ∨ α = (Interface.trkH3_a N) ^ 2 ∨ α = -((Interface.trkH3_a N) ^ 2)) →
        Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
          C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / Interface.trkH3_a N) := by
  obtain ⟨C, hCpos, hC⟩ := trkH3Close_initial_zero_uniform T C0 m κ hT hm hκ φ hφ M0 hM0
  refine ⟨C, hCpos, ?_⟩
  intro b hb L0 hL0 N ν hN hrange fIn W E γ C₀' hC₀' hD n hnlo hnhi Z hZ q hq4 hqeq
      lam hlam hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk hkn α hα
  have hzero := hC b hb L0 hL0 N ν hN hrange fIn W E γ C₀' hC₀' hD n hnlo hnhi Z hZ
    q hq4 hqeq lam hlam hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf k hk 0 (Or.inl rfl) rfl
  have hzero' : Interface.trkH3_Y φ m N b M0 T E k hk q 0 u Gfun mfun fIn W Z lam t 0 ≤
      C ^ k := by simpa using hzero
  have hYeq : Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 =
      Interface.trkH3_Y φ m N b M0 T E k hk q 0 u Gfun mfun fIn W Z lam t 0 := by
    unfold Interface.trkH3_Y Interface.trkH3_hdens
    rw [trkH3CloseU_trkH3_hk_zero_eq_of_k_eq_n φ m N b M0 T E k hk hkn α u Gfun mfun fIn W Z t]
  rw [hYeq]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have harg_nonneg : 0 ≤ C * (N : ℝ) * α ^ 2 / Interface.trkH3_a N := by
    have ha : 0 < Interface.trkH3_a N := trkH3_a_pos hN
    have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
    positivity
  have hexp1 : 1 ≤ Real.exp (C * (N : ℝ) * α ^ 2 / Interface.trkH3_a N) := by
    have h := Real.add_one_le_exp (C * (N : ℝ) * α ^ 2 / Interface.trkH3_a N)
    linarith
  exact hzero'.trans (le_mul_of_one_le_right (pow_nonneg hCpos.le k) hexp1)

end VPFPChaos.Tracking.H3
