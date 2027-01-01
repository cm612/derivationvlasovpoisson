module

public import VPFPChaos.Tracking.Interface.H4
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Block H4: the comparison conclusion at `k = 0` and `α = 0`

At `k = 0` and `α = 0` the scalar source in `trkH4_Yineq` vanishes identically, so the
integrated inequality says that `Y₀^q` is nonincreasing.  Together with the initial
bound `Y₀(0) ≤ 1` this gives `Y₀(r) ≤ 1 = exp (0 * l r + j r)`; the ODE for `j` at
`α = 0` is `j' = 0` with `j(0) = 0`.  This proves the `k' = 0`, `α = 0` case of the
comparison conjunct of `trkH4All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- `trkH4_Y` is nonnegative. -/
lemma trkH4_Y_nonneg (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ) :
    0 ≤ trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s := by
  unfold trkH4_Y
  have hInt : 0 ≤ ∫ z : Fin k → Phase,
      (Real.exp (lam s * trkH4_Hk φ N k z) *
          trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ q *
        trkH4_Wcal m q k z := by
    refine integral_nonneg fun z => ?_
    have hdens : 0 ≤ trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z :=
      ENNReal.toReal_nonneg
    have hexp : 0 ≤ Real.exp (lam s * trkH4_Hk φ N k z) *
        trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z :=
      mul_nonneg (Real.exp_pos _).le hdens
    have hW : 0 ≤ trkH4_Wcal m q k z := by
      unfold trkH4_Wcal
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (pow_nonneg hexp q) hW
  exact Real.rpow_nonneg hInt _

/-- **H4 comparison at `k' = 0`, `α = 0`.**  Under the two comparison premises of
`trkH4All` (`trkH4_Yineq` for all `k' ≤ n` and the initial bound for all `k' ≤ n`), the
comparison conclusion holds at `k' = 0` when `α = 0`, for every `C1, C2, l, j` satisfying
the ODE hypotheses of the interface. -/
theorem trkP3_comparison_zero_alpha_zero
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ) (M0 : ℝ) (hM0 : 0 < M0)
    (b : ℝ) (hb : 0 < b) (L0 : ℝ) (hL0 : 2 * b + 1 < L0)
    (N : ℕ) (ν : ℝ) (hN : 2 ≤ N) (hrange : InRange L0 ν N)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    {C₀' : ℝ} (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (n : ℕ) (hnlo : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hnhi : (n : ℝ) ≤ (N : ℝ))
    (Z : Config n × Noise n → ℝ → Config n)
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω))
    (q : ℕ) (hqeq : q = trkH4_q N)
    (lam : ℝ → ℝ) (hlam : trkH4_lamODE lam T)
    (hlam0 : lam 0 < min (κ / 2) (1 / 2))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
    (hB : trkH4_Backward ν t E u Gfun)
    (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ)
    (hu : ∀ z : Phase, u t z = trkH4_Ja φ (trkH4_a N) y0 z.1 jc0)
    (hmf : ∀ r ∈ Icc (0 : ℝ) T,
      mfun r = trkH4_m φ (trkH4_a N) fIn W γ r y0 jc0)
    (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (hαdisj : α = 0 ∨ α = (trkH4_a N) ^ 2 ∨ α = -((trkH4_a N) ^ 2))
    (hα0 : α = 0)
    (hk0 : 0 ≤ n)
    (C : ℝ) (hCpos : 0 < C)
    (hYineq : ∀ (k' : ℕ) (hk' : k' ≤ n),
      trkH4_Yineq φ m N ν b M0 T E k' hk' q α C u Gfun mfun fIn W Z lam t)
    (hInit : ∀ (k' : ℕ) (hk' : k' ≤ n),
      trkH4_Y φ m N b M0 T E k' hk' q α u Gfun mfun fIn W Z lam t 0 ≤
        C ^ k' * Real.exp (C * (N : ℝ) * α ^ 2 / trkH4_a N))
    (C1 C2 : ℝ)
    (l j : ℝ → ℝ) (hl0 : l 0 = Real.log C)
    (hj0 : j 0 = C * (N : ℝ) * α ^ 2 / trkH4_a N)
    (hODE : ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivAt l (C1 + C2 * |α| * (trkH4_B b N + trkH4_a N) * trkH4_U Gfun r) r ∧
      HasDerivAt j (C2 * (N : ℝ) * (|α| * trkH4_a N * trkH4_gj m q 1 (lam T) Gfun r +
        ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun r)) r)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) :
    trkH4_Y φ m N b M0 T E 0 hk0 q α u Gfun mfun fIn W Z lam t r ≤
      Real.exp ((0 : ℝ) * l r + j r) := by
  subst α
  have hq_ne : q ≠ 0 := by
    have hLpos : 0 < trkH4_L N := by
      unfold trkH4_L
      apply Real.log_pos
      have hexp : (1 : ℝ) < Real.exp 1 := by
        have h := Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num)
        simpa using h
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
      linarith
    have hceil : 0 < trkH4_q N := by
      unfold trkH4_q
      exact Nat.ceil_pos.mpr hLpos
    rw [← hqeq] at hceil
    omega
  have hY0r_nn : 0 ≤ trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t r :=
    trkH4_Y_nonneg φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t r
  have hY00_nn : 0 ≤ trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t 0 :=
    trkH4_Y_nonneg φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t 0
  have hInit0 : trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t 0 ≤
      C ^ 0 * Real.exp (C * (N : ℝ) * (0 : ℝ) ^ 2 / trkH4_a N) :=
    hInit 0 hk0
  have hInit0' : trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t 0 ≤ 1 := by
    simpa using hInit0
  have hYineq0 := hYineq 0 hk0
  unfold trkH4_Yineq at hYineq0
  have hineq := hYineq0 0 r le_rfl hr.1 hr.2
  dsimp only at hineq
  have hineq' : (trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t r) ^ q -
      (trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t 0) ^ q ≤ 0 := by
    have h := hineq
    simp only [if_pos rfl, abs_zero, zero_mul, Nat.cast_zero, zero_add] at h
    simpa using h
  have hq_le : (trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t r) ^ q ≤
      (trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t 0) ^ q := by
    linarith
  have hY00_q_le : (trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t 0) ^ q ≤ 1 := by
    have hpow := pow_le_pow_left₀ hY00_nn hInit0' q
    simpa using hpow
  have hY0r_q_le : (trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t r) ^ q ≤
      (1 : ℝ) ^ q := by
    rw [one_pow]
    exact hq_le.trans hY00_q_le
  have hY0r_le : trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t r ≤ 1 := by
    have h := le_of_pow_le_pow_left₀ hq_ne zero_le_one hY0r_q_le
    simpa using h
  have hcontj : ContinuousOn j (Icc (0 : ℝ) T) := fun s hs =>
    (hODE s hs).2.continuousAt.continuousWithinAt
  have hderivj : ∀ s ∈ Ico (0 : ℝ) T, HasDerivWithinAt j 0 (Set.Ici s) s := by
    intro s hs
    have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le⟩
    have hd : HasDerivAt j 0 s := by
      have h := (hODE s hsIcc).2
      simpa using h
    exact hd.hasDerivWithinAt
  have hj_eq : ∀ s ∈ Icc (0 : ℝ) T, j s = j 0 :=
    constant_of_has_deriv_right_zero hcontj hderivj
  have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans ht.2⟩
  have hjr : j r = 0 := by
    rw [hj_eq r hrT, hj0]
    simp
  simpa [hjr] using hY0r_le

end VPFPChaos.Tracking.H4
