module

public import VPFPChaos.Tracking.H4.H4ComparisonCore
public import VPFPChaos.Tracking.H4.H4ZeroCase
public import VPFPChaos.Tracking.H4.H4WeightBounds
public import VPFPChaos.Tracking.H4.H4Smallness
public import VPFPChaos.Tracking.Interface.H4

/-!
# H4 comparison bridge to the repaired interface definitions

This file connects the abstract descending comparison `trkH4_comparison_descending`
to the concrete `trkH4_Yc`, `trkH4_Yineq` and source integrands of `Interface.H4`.

Main declarations: `trkH4_Yc_eq_of_le`, `trkH4_Yc_zero_of_lt`,
`trkH4_Yc_nonneg`, `trkH4_Yineq_integrand_eq`, `trkH4_comparison_interface`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- For `k ≤ n`, `trkH4_Yc` is `trkH4_Y`. -/
lemma trkH4_Yc_eq_of_le (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t r : ℝ) :
    trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t r =
      trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t r := by
  unfold trkH4_Yc
  rw [dif_pos hk]

/-- For `k > n`, `trkH4_Yc` vanishes. -/
lemma trkH4_Yc_zero_of_lt (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hkn : n < k) (q : ℕ) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t r : ℝ) :
    trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t r = 0 := by
  unfold trkH4_Yc
  rw [dif_neg (by omega)]

/-- `trkH4_Yc` is nonnegative. -/
lemma trkH4_Yc_nonneg (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (q : ℕ) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t r : ℝ) :
    0 ≤ trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t r := by
  by_cases hk : k ≤ n
  · rw [trkH4_Yc_eq_of_le φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t r]
    exact trkH4_Y_nonneg φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t r
  · have hkn : n < k := by omega
    rw [trkH4_Yc_zero_of_lt φ m N b M0 T E k hkn q α u Gfun mfun fIn W Z lam t r]

/-- The integrand of `trkH4_Yineq` equals `trkH4_compIntegrand` with `Y = trkH4_Yc`. -/
lemma trkH4_Yineq_integrand_eq (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (ν b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (α C : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t v : ℝ) :
    (q : ℝ) * (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t v) ^ (q - 1) *
        (if k = 0 then
          C * (N : ℝ) * |α| * trkH4_a N *
              trkH4_gj m q 1 (lam T) Gfun v *
                trkH4_Yc φ m N b M0 T E (k + 2) q α u Gfun mfun fIn W Z lam t v
            + C * (N : ℝ) * ν * α ^ 2 *
              trkH4_gj m q 2 (lam T) Gfun v *
                trkH4_Yc φ m N b M0 T E (k + 1) q α u Gfun mfun fIn W Z lam t v
         else
           C * (k : ℝ) * (1 + (q : ℝ) * (trkH4_B b N) ^ 2 / ν
              + |α| * trkH4_B b N * trkH4_U Gfun v) *
              trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t v
            + C * (k : ℝ) * ((q : ℝ) * (trkH4_a N) ^ 2 / ν) *
                (trkH4_Yc φ m N b M0 T E (k + 1) q α u Gfun mfun fIn W Z lam t v) ^ 2 /
                  trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t v
            + C * (k : ℝ) * |α| * trkH4_a N * trkH4_U Gfun v *
                trkH4_Yc φ m N b M0 T E (k + 1) q α u Gfun mfun fIn W Z lam t v
            + C * (N : ℝ) * |α| * trkH4_a N *
                trkH4_gj m q 1 (lam T) Gfun v *
                trkH4_Yc φ m N b M0 T E (k + 2) q α u Gfun mfun fIn W Z lam t v
            + C * (N : ℝ) * ν * α ^ 2 *
                trkH4_gj m q 2 (lam T) Gfun v *
                trkH4_Yc φ m N b M0 T E (k + 1) q α u Gfun mfun fIn W Z lam t v) =
      trkH4_compIntegrand C (N : ℝ) ν α (trkH4_a N) (trkH4_B b N) q
        (trkH4_U Gfun) (trkH4_gj m q 1 (lam T) Gfun)
        (trkH4_gj m q 2 (lam T) Gfun)
        (fun k' r' => trkH4_Yc φ m N b M0 T E k' q α u Gfun mfun fIn W Z lam t r') k v := by
  unfold trkH4_compIntegrand trkH4_compSource
  dsimp only
  rw [trkH4_Yc_eq_of_le φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t v]
  split_ifs with hk0
  · subst k
    simp
  · ring_nf

/-- **H4 comparison conjunct** in interface form, from `trkH4_Yineq` for all `k' ≤ n`,
the initial bounds, and the explicit smallness/`l ≤ l_*`/bound/integrability inputs. -/
theorem trkH4_comparison_interface
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ) (M0 : ℝ) (hM0 : 0 < M0)
    (C : ℝ) (hC1 : 1 ≤ C)
    (b : ℝ) (hb : 0 < b) (L0 : ℝ) (hL0 : 2 * b + 1 < L0)
    (N : ℕ) (hN : 2 ≤ N) (ν : ℝ) (hRange : InRange L0 ν N)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    {C₀' : ℝ} (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (n : ℕ) (hnlo : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hnhi : (n : ℝ) ≤ (N : ℝ))
    (Z : Config n × Noise n → ℝ → Config n)
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω))
    (q : ℕ) (hq4 : 4 ≤ q) (hqeq : q = trkH4_q N)
    (lam : ℝ → ℝ) (hlam : trkH4_lamODE lam T)
    (hlam0 : lam 0 < min (κ / 2) (1 / 2))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
    (hBck : trkH4_Backward ν t E u Gfun)
    (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ)
    (hu : ∀ z : Phase, u t z = trkH4_Ja φ (trkH4_a N) y0 z.1 jc0)
    (hmf : ∀ r ∈ Icc (0 : ℝ) T,
      mfun r = trkH4_m φ (trkH4_a N) fIn W γ r y0 jc0)
    (k₀ : ℕ) (hk₀ : k₀ ≤ n) (α : ℝ)
    (hαdisj : α = 0 ∨ α = (trkH4_a N) ^ 2 ∨ α = -((trkH4_a N) ^ 2))
    (hYineqAll : ∀ (k' : ℕ) (hk' : k' ≤ n),
      trkH4_Yineq φ m N ν b M0 T E k' hk' q α C u Gfun mfun fIn W Z lam t)
    (hInitAll : ∀ (k' : ℕ) (hk' : k' ≤ n),
      trkH4_Y φ m N b M0 T E k' hk' q α u Gfun mfun fIn W Z lam t 0 ≤
        C ^ k' * Real.exp (C * (N : ℝ) * α ^ 2 / trkH4_a N))
    (hsmallB : (q : ℝ) * (trkH4_B b N) ^ 2 / ν ≤ 1)
    (C1 C2 : ℝ)
    (h3C : 3 * C < C1)
    (hC1cond : C * (1 + (q : ℝ) * (trkH4_B b N) ^ 2 / ν) < C1)
    (hC2cond : 3 * C * Real.exp (2 * (Real.log C + C1 * T + 1)) < C2)
    (hsmallA : (q : ℝ) * (trkH4_a N) ^ 2 *
      Real.exp (2 * (Real.log C + C1 * T + 1)) / ν ≤ 1)
    (lfun jfun : ℝ → ℝ)
    (hl0 : lfun 0 = Real.log C)
    (hj0 : jfun 0 = C * (N : ℝ) * α ^ 2 / trkH4_a N)
    (hODE : ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivAt lfun (C1 + C2 * |α| * (trkH4_B b N + trkH4_a N) * trkH4_U Gfun r) r ∧
      HasDerivAt jfun (C2 * (N : ℝ) * (|α| * trkH4_a N * trkH4_gj m q 1 (lam T) Gfun r +
        ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun r)) r)
    (hU_int : IntervalIntegrable (trkH4_U Gfun) volume 0 t)
    (hU_bound : C2 * |α| * (trkH4_B b N + trkH4_a N) *
      (∫ v in (0 : ℝ)..t, trkH4_U Gfun v) ≤ 1)
    (hFint : ∀ (k' : ℕ) (hk' : k' ≤ n),
      IntervalIntegrable (fun v : ℝ => trkH4_compIntegrand C (N : ℝ) ν α
        (trkH4_a N) (trkH4_B b N) q (trkH4_U Gfun)
        (trkH4_gj m q 1 (lam T) Gfun) (trkH4_gj m q 2 (lam T) Gfun)
        (fun k'' r' => trkH4_Yc φ m N b M0 T E k'' q α u Gfun mfun fIn W Z lam t r')
        k' v) volume 0 t) :
    ∀ (k' : ℕ) (hk' : k' ≤ n), ∀ r ∈ Icc (0 : ℝ) t,
      trkH4_Y φ m N b M0 T E k' hk' q α u Gfun mfun fIn W Z lam t r ≤
        Real.exp ((k' : ℝ) * lfun r + jfun r) := by
  classical
  have hνpos : 0 < ν := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hpow : 0 < (N : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hexp : 0 < Real.exp (L0 * (trkH4_L N) ^ (1 / 3 : ℝ)) := Real.exp_pos _
    exact lt_of_lt_of_le (mul_pos hpow hexp) hRange.1
  have ha_pos : 0 < trkH4_a N := by
    rw [trkH4_a_eq]; exact H3.trkH3_a_pos hN
  have hB_pos : 0 < trkH4_B b N := by
    unfold trkH4_B
    positivity
  obtain ⟨M, hM⟩ := hBck.grad_bounded
  have hMnn : 0 ≤ M := le_trans (norm_nonneg (Gfun 0 0)) (hM 0 ⟨le_rfl, ht.1⟩ 0)
  have hlamT_pos : 0 < lam T := by
    have hT0' : (0 : ℝ) ≤ T := le_trans ht.1 ht.2
    exact hlam.1 T ⟨hT0', le_rfl⟩
  let Wint : ℝ := ∫ z : Phase, trkH4_w m (lam T) z
  have hWint_nn : 0 ≤ Wint := trkH4_weight_integral_nonneg m (lam T)
  let qpr : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  have hqpr_pos : 0 < qpr := by
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
      linarith
    exact div_pos (by exact_mod_cast (by omega : 0 < q)) hq1
  let Mg1 : ℝ := M ^ 1 * Wint ^ (1 / qpr : ℝ)
  let Mg2 : ℝ := M ^ 2 * Wint ^ (1 / qpr : ℝ)
  have hMg1_nn : 0 ≤ Mg1 :=
    mul_nonneg (pow_nonneg hMnn 1) (Real.rpow_nonneg hWint_nn _)
  have hMg2_nn : 0 ≤ Mg2 :=
    mul_nonneg (pow_nonneg hMnn 2) (Real.rpow_nonneg hWint_nn _)
  have hU_bdd_t : ∀ r ∈ Icc (0 : ℝ) t, trkH4_U Gfun r ≤ M := by
    intro r hr
    unfold trkH4_U
    exact Real.sSup_le (fun y hy => by
      rcases hy with ⟨z, rfl⟩
      exact hM r hr z) hMnn
  have hg1_bdd_t : ∀ r ∈ Icc (0 : ℝ) t,
      trkH4_gj m q 1 (lam T) Gfun r ≤ Mg1 := by
    intro r hr
    have h := trkH4_gj_le_of_pointwise (m := m) (lamStar := lam T) (M := M)
      (q := q) (j := 1) (G := Gfun r) hm hlamT_pos hMnn (by omega : 2 ≤ q)
      (fun z => hM r hr z)
    have hqexp : (1 / qpr : ℝ) = ((q : ℝ) - 1) / (q : ℝ) := by
      dsimp [qpr]
      field_simp [hqpr_pos.ne']
    simpa [trkH4_gj, Mg1, Wint, hqexp] using h
  have hg2_bdd_t : ∀ r ∈ Icc (0 : ℝ) t,
      trkH4_gj m q 2 (lam T) Gfun r ≤ Mg2 := by
    intro r hr
    have h := trkH4_gj_le_of_pointwise (m := m) (lamStar := lam T) (M := M)
      (q := q) (j := 2) (G := Gfun r) hm hlamT_pos hMnn (by omega : 2 ≤ q)
      (fun z => hM r hr z)
    have hqexp : (1 / qpr : ℝ) = ((q : ℝ) - 1) / (q : ℝ) := by
      dsimp [qpr]
      field_simp [hqpr_pos.ne']
    simpa [trkH4_gj, Mg2, Wint, hqexp] using h
  let Y : ℕ → ℝ → ℝ := fun k r =>
    trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t r
  have hY_nn : ∀ k r, 0 ≤ Y k r := by
    intro k r
    exact trkH4_Yc_nonneg φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t r
  have hY_zero : ∀ k, n < k → ∀ r, Y k r = 0 := by
    intro k hkn r
    exact trkH4_Yc_zero_of_lt φ m N b M0 T E k hkn q α u Gfun mfun fIn W Z lam t r
  have hYineq : ∀ k (hk : k ≤ n), ∀ s r : ℝ, 0 ≤ s → s ≤ r → r ≤ t →
      Y k r ^ q - Y k s ^ q ≤
        ∫ v in s..r, trkH4_compIntegrand C (N : ℝ) ν α (trkH4_a N)
          (trkH4_B b N) q (trkH4_U Gfun)
          (trkH4_gj m q 1 (lam T) Gfun) (trkH4_gj m q 2 (lam T) Gfun) Y k v := by
    intro k hk s r hs hsr hrt
    have h := hYineqAll k hk
    unfold trkH4_Yineq at h
    have h1 := h s r hs hsr hrt
    dsimp only at h1
    have hLHSr : Y k r = trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t r := by
      dsimp [Y]
      exact trkH4_Yc_eq_of_le φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t r
    have hLHSs : Y k s = trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s := by
      dsimp [Y]
      exact trkH4_Yc_eq_of_le φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s
    have hInt : (∫ v in s..r,
          (q : ℝ) * (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t v) ^ (q - 1) *
            (if k = 0 then
              C * (N : ℝ) * |α| * trkH4_a N *
                  trkH4_gj m q 1 (lam T) Gfun v *
                    trkH4_Yc φ m N b M0 T E (k + 2) q α u Gfun mfun fIn W Z lam t v
                + C * (N : ℝ) * ν * α ^ 2 *
                  trkH4_gj m q 2 (lam T) Gfun v *
                    trkH4_Yc φ m N b M0 T E (k + 1) q α u Gfun mfun fIn W Z lam t v
             else
               C * (k : ℝ) * (1 + (q : ℝ) * (trkH4_B b N) ^ 2 / ν
                  + |α| * trkH4_B b N * trkH4_U Gfun v) *
                  trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t v
                + C * (k : ℝ) * ((q : ℝ) * (trkH4_a N) ^ 2 / ν) *
                    (trkH4_Yc φ m N b M0 T E (k + 1) q α u Gfun mfun fIn W Z lam t v) ^ 2 /
                      trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t v
                + C * (k : ℝ) * |α| * trkH4_a N * trkH4_U Gfun v *
                    trkH4_Yc φ m N b M0 T E (k + 1) q α u Gfun mfun fIn W Z lam t v
                + C * (N : ℝ) * |α| * trkH4_a N *
                    trkH4_gj m q 1 (lam T) Gfun v *
                    trkH4_Yc φ m N b M0 T E (k + 2) q α u Gfun mfun fIn W Z lam t v
                + C * (N : ℝ) * ν * α ^ 2 *
                    trkH4_gj m q 2 (lam T) Gfun v *
                    trkH4_Yc φ m N b M0 T E (k + 1) q α u Gfun mfun fIn W Z lam t v)) =
        ∫ v in s..r, trkH4_compIntegrand C (N : ℝ) ν α (trkH4_a N)
          (trkH4_B b N) q (trkH4_U Gfun)
          (trkH4_gj m q 1 (lam T) Gfun) (trkH4_gj m q 2 (lam T) Gfun) Y k v := by
      refine intervalIntegral.integral_congr ?_
      intro v _
      exact trkH4_Yineq_integrand_eq φ m N ν b M0 T E k hk q α C
        u Gfun mfun fIn W Z lam t v
    rw [← hLHSr, ← hLHSs] at h1
    rw [hInt] at h1
    exact h1
  have hInit : ∀ k (hk : k ≤ n), Y k 0 ≤ C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / trkH4_a N) := by
    intro k hk
    have h := hInitAll k hk
    have hY0 : Y k 0 = trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 := by
      dsimp [Y]
      exact trkH4_Yc_eq_of_le φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0
    rwa [hY0]
  have hODE_t : ∀ r ∈ Icc (0 : ℝ) t,
      HasDerivAt lfun (C1 + C2 * |α| * (trkH4_B b N + trkH4_a N) * trkH4_U Gfun r) r ∧
      HasDerivAt jfun (C2 * (N : ℝ) * (|α| * trkH4_a N * trkH4_gj m q 1 (lam T) Gfun r +
        ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun r)) r := by
    intro r hr
    exact hODE r ⟨hr.1, le_trans hr.2 ht.2⟩
  have hCpos' : 0 < C := by linarith
  have hC2pos' : 0 < C2 := by
    have hpos : 0 < 3 * C * Real.exp (2 * (Real.log C + C1 * T + 1)) := by positivity
    linarith
  have hA_nn : 0 ≤ C2 * |α| * (trkH4_B b N + trkH4_a N) := by
    have : 0 ≤ |α| := abs_nonneg α
    positivity
  have hU_nn_t : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ trkH4_U Gfun r := by
    intro r _
    unfold trkH4_U
    refine Real.sSup_nonneg ?_
    intro x hx
    rcases hx with ⟨z, rfl⟩
    exact norm_nonneg _
  have hl_t := trkH4_l_le_lstar (C1 := C1) (C2 := C2) (C := C) (α := α)
    (a := trkH4_a N) (B := trkH4_B b N) (T := t) (lfun := lfun)
    (U := trkH4_U Gfun) ht.1 (by linarith : 0 < C1) hA_nn hl0 (fun r hr => (hODE_t r hr).1) hU_nn_t hU_int hU_bound
  have hl_le_t : ∀ r ∈ Icc (0 : ℝ) t, lfun r ≤ Real.log C + C1 * T + 1 := by
    intro r hr
    have h1 := hl_t r hr
    have h2 : C1 * t ≤ C1 * T := mul_le_mul_of_nonneg_left ht.2 (by linarith : (0:ℝ) ≤ C1)
    linarith
  have hFint' : ∀ k (hk : k ≤ n),
      IntervalIntegrable (fun v : ℝ => trkH4_compIntegrand C (N : ℝ) ν α
        (trkH4_a N) (trkH4_B b N) q (trkH4_U Gfun)
        (trkH4_gj m q 1 (lam T) Gfun) (trkH4_gj m q 2 (lam T) Gfun) Y k v)
        volume 0 t := by
    intro k hk
    have h := hFint k hk
    exact h
  have hU_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ trkH4_U Gfun r := by
    intro r _
    unfold trkH4_U
    refine Real.sSup_nonneg ?_
    intro x hx
    rcases hx with ⟨z, rfl⟩
    exact norm_nonneg _
  have hg1_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ trkH4_gj m q 1 (lam T) Gfun r := by
    intro r _
    unfold trkH4_gj
    refine Real.rpow_nonneg (integral_nonneg fun z => ?_) _
    refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ?_
    unfold trkH4_w
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hg2_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ trkH4_gj m q 2 (lam T) Gfun r := by
    intro r _
    unfold trkH4_gj
    refine Real.rpow_nonneg (integral_nonneg fun z => ?_) _
    refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ?_
    unfold trkH4_w
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hdesc := trkH4_comparison_descending (n := n) (q := q) hq4 hN
    (ν := ν) (C := C) (α := α) (a := trkH4_a N) (B := trkH4_B b N)
    (t := t) (T := T) hνpos hC1 ha_pos.le hB_pos.le ht
    Y hY_nn hY_zero (trkH4_U Gfun)
    (trkH4_gj m q 1 (lam T) Gfun) (trkH4_gj m q 2 (lam T) Gfun)
    hU_nn hg1_nn hg2_nn M Mg1 Mg2 hMnn hMg1_nn hMg2_nn hU_bdd_t hg1_bdd_t hg2_bdd_t
    C1 C2 h3C hC1cond hC2cond hsmallB hsmallA
    lfun jfun hl0 hj0 hODE_t hl_le_t hInit hYineq hFint'
  intro k hk r hr
  have h := hdesc k hk r hr
  have hYeq : Y k r = trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t r :=
    trkH4_Yc_eq_of_le φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t r
  rwa [hYeq] at h

end VPFPChaos.Tracking.H4
