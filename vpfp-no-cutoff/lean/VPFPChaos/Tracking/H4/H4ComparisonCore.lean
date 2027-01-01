module
public import VPFPChaos.Tracking.H4.H4Support
public import VPFPChaos.Tracking.H4.H4InitialTransfer
public import VPFPChaos.Tracking.H4.H4CompSource
public import VPFPChaos.Tracking.H4.H4BarrierMeas
public import VPFPChaos.Tracking.Interface.H4
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
/-!
# H4 descending comparison from the integrated `Y_k` inequality
Abstract descending comparison: under `trkH4_source_le`, smallness
`q B^2 / ν ≤ 1`, `q a^2 exp (2 l_*) / ν ≤ 1` and `l ≤ l_*`, the integrated
`Y_k` inequality implies `Y_k (r) ≤ exp (k l r + j r)`.  The barrier
`trkH4_barrier_l1` needs no time continuity of `Y_k`, only source integrability.
Main declaration: `trkH4_comparison_descending`.
-/
@[expose] public section
namespace VPFPChaos.Tracking.H4
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
/-- **H4 descending comparison from `trkH4_Yineq`.**  Abstract family form: all
quantities are functions of the time variable `v`; `Y k v` is the `k`-th weighted
norm.  The conclusion is the descending comparison with `exp (k l + j)` on `[0,t]`. -/
theorem trkH4_comparison_descending
    {n : ℕ} {q : ℕ} (hq4 : 4 ≤ q)
    {N : ℕ} (hN : 2 ≤ N) {ν C α a B t T : ℝ}
    (hν : 0 < ν) (hC1 : 1 ≤ C) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (ht : t ∈ Icc (0 : ℝ) T)
    (Y : ℕ → ℝ → ℝ)
    (hY_nn : ∀ k : ℕ, ∀ r : ℝ, 0 ≤ Y k r)
    (hY_zero : ∀ k : ℕ, n < k → ∀ r : ℝ, Y k r = 0)
    (U g1 g2 : ℝ → ℝ)
    (hU_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ U r)
    (hg1_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ g1 r)
    (hg2_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ g2 r)
    (MU Mg1 Mg2 : ℝ) (hMU : 0 ≤ MU) (hMg1 : 0 ≤ Mg1) (hMg2 : 0 ≤ Mg2)
    (hU_bdd : ∀ r ∈ Icc (0 : ℝ) t, U r ≤ MU)
    (hg1_bdd : ∀ r ∈ Icc (0 : ℝ) t, g1 r ≤ Mg1)
    (hg2_bdd : ∀ r ∈ Icc (0 : ℝ) t, g2 r ≤ Mg2)
    (C1 C2 : ℝ)
    (h3C : 3 * C < C1)
    (hC1cond : C * (1 + (q : ℝ) * B ^ 2 / ν) < C1)
    (hC2cond : 3 * C * Real.exp (2 * (Real.log C + C1 * T + 1)) < C2)
    (hsmallB : (q : ℝ) * B ^ 2 / ν ≤ 1)
    (hsmallA : (q : ℝ) * a ^ 2 * Real.exp (2 * (Real.log C + C1 * T + 1)) / ν ≤ 1)
    (lfun jfun : ℝ → ℝ)
    (hl0 : lfun 0 = Real.log C)
    (hj0 : jfun 0 = C * (N : ℝ) * α ^ 2 / a)
    (hODE : ∀ r ∈ Icc (0 : ℝ) t,
      HasDerivAt lfun (C1 + C2 * |α| * (B + a) * U r) r ∧
      HasDerivAt jfun (C2 * (N : ℝ) * (|α| * a * g1 r + ν * α ^ 2 * g2 r)) r)
    (hl_le : ∀ r ∈ Icc (0 : ℝ) t, lfun r ≤ Real.log C + C1 * T + 1)
    (hInit : ∀ k : ℕ, k ≤ n →
      Y k 0 ≤ C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / a))
    (hYineq : ∀ k : ℕ, k ≤ n → ∀ s r : ℝ, 0 ≤ s → s ≤ r → r ≤ t →
      Y k r ^ q - Y k s ^ q ≤
        ∫ v in s..r, trkH4_compIntegrand C (N : ℝ) ν α a B q U g1 g2 Y k v)
    (hFint : ∀ k : ℕ, k ≤ n →
      IntervalIntegrable
        (fun v : ℝ => trkH4_compIntegrand C (N : ℝ) ν α a B q U g1 g2 Y k v)
        volume 0 t) :
    ∀ k : ℕ, k ≤ n → ∀ r ∈ Icc (0 : ℝ) t,
      Y k r ≤ Real.exp ((k : ℝ) * lfun r + jfun r) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne : q ≠ 0 := by omega
  have hq1 : 1 ≤ q := by omega
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := hqpos.le
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 0 ≤ N)
  have hCpos : 0 < C := by linarith
  have hC1pos : 0 < C1 := by linarith
  have hC2pos : 0 < C2 := by
    have hpos : 0 < 3 * C * Real.exp (2 * (Real.log C + C1 * T + 1)) := by positivity
    linarith
  have hC2_nn : 0 ≤ C2 := hC2pos.le
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hT0 : 0 ≤ T := le_trans ht0 htT
  have hlstar_nn : 0 ≤ Real.log C + C1 * T + 1 := by
    have hlog : 0 ≤ Real.log C := Real.log_nonneg hC1
    nlinarith [hC1pos, hT0]
  have hCe2star : C * Real.exp (2 * (Real.log C + C1 * T + 1)) ≤ C2 := by
    have h3Cpos : 0 < 3 * C := by linarith
    have h := hC2cond
    nlinarith
  -- The derivative coefficients of `l` and `j`.
  let lp : ℝ → ℝ := fun r => C1 + C2 * |α| * (B + a) * U r
  let jp : ℝ → ℝ := fun r => C2 * (N : ℝ) * (|α| * a * g1 r + ν * α ^ 2 * g2 r)
  have hODE' : ∀ r ∈ Icc (0 : ℝ) t, HasDerivAt lfun (lp r) r ∧ HasDerivAt jfun (jp r) r := by
    intro r hr
    simpa [lp, jp] using hODE r hr
  have hlp_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ lp r := by
    intro r hr
    have h1 := hU_nn r hr; have habs : 0 ≤ |α| := abs_nonneg α
    have hBa : 0 ≤ B + a := add_nonneg hB ha; dsimp [lp]; positivity
  have hjp_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ jp r := by
    intro r hr
    have h1 := hg1_nn r hr; have h2 := hg2_nn r hr
    have habs : 0 ≤ |α| := abs_nonneg α; have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
    dsimp [jp]; positivity
  -- Bounds for the derivatives on `[0,T]`.
  let Lbd : ℝ := C1 + C2 * |α| * (B + a) * MU
  let Jbd : ℝ := C2 * (N : ℝ) * (|α| * a * Mg1 + ν * α ^ 2 * Mg2)
  have hLbd_nn : 0 ≤ Lbd := by
    have habs : 0 ≤ |α| := abs_nonneg α; have hBa : 0 ≤ B + a := add_nonneg hB ha
    dsimp [Lbd]; positivity
  have hJbd_nn : 0 ≤ Jbd := by
    have habs : 0 ≤ |α| := abs_nonneg α; have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
    dsimp [Jbd]; positivity
  have hlp_le : ∀ r ∈ Icc (0 : ℝ) t, lp r ≤ Lbd := by
    intro r hr
    have habs : 0 ≤ |α| := abs_nonneg α; have hBa : 0 ≤ B + a := add_nonneg hB ha
    have hU := hU_bdd r hr; dsimp [lp, Lbd]
    have hmono : C2 * |α| * (B + a) * U r ≤ C2 * |α| * (B + a) * MU :=
      mul_le_mul_of_nonneg_left hU (by positivity)
    linarith
  have hjp_le : ∀ r ∈ Icc (0 : ℝ) t, jp r ≤ Jbd := by
    intro r hr
    have h1 := hg1_bdd r hr; have h2 := hg2_bdd r hr
    have habs : 0 ≤ |α| := abs_nonneg α; have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
    have hA1 : |α| * a * g1 r ≤ |α| * a * Mg1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hA2 : ν * α ^ 2 * g2 r ≤ ν * α ^ 2 * Mg2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    dsimp [jp, Jbd]
    exact mul_le_mul_of_nonneg_left (add_le_add hA1 hA2) (by positivity)
  -- Initial bound at every `k ≤ n`.
  have hInitPow : ∀ k : ℕ, k ≤ n →
      Y k 0 ^ q ≤
        Real.exp ((q : ℝ) * ((k : ℝ) * lfun 0 + jfun 0)) := by
    intro k hk
    have hpow := pow_le_pow_left₀ (hY_nn k 0) (hInit k hk) q
    have heq : (C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / a)) ^ q =
        Real.exp ((q : ℝ) * ((k : ℝ) * lfun 0 + jfun 0)) := by
      rw [hl0, hj0, mul_pow]
      have hCk : (C ^ k) ^ q = Real.exp (((k * q : ℕ) : ℝ) * Real.log C) := by
        rw [← pow_mul]
        conv_lhs => rw [← Real.exp_log hCpos]
        rw [← Real.exp_natCast_mul (k * q) (Real.log C)]
      have hE : (Real.exp (C * (N : ℝ) * α ^ 2 / a)) ^ q =
          Real.exp ((q : ℝ) * (C * (N : ℝ) * α ^ 2 / a)) := by
        rw [← Real.exp_natCast_mul q (C * (N : ℝ) * α ^ 2 / a)]
      rw [hCk, hE, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rwa [heq] at hpow
  -- The descending induction.
  have hdesc : ∀ d : ℕ, ∀ k : ℕ, n - k = d → k ≤ n →
      ∀ r ∈ Icc (0 : ℝ) t, Y k r ≤ Real.exp ((k : ℝ) * lfun r + jfun r) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k hd hk
      -- Bounds for the two higher indices.
      have hb1 : ∀ r ∈ Icc (0 : ℝ) t,
          Y (k + 1) r ≤ Real.exp (((k + 1 : ℕ) : ℝ) * lfun r + jfun r) := by
        by_cases hk1 : k + 1 ≤ n
        · have hd1 : n - (k + 1) = d - 1 := by omega
          have hlt : d - 1 < d := by omega
          exact ih (d - 1) hlt (k + 1) hd1 hk1
        · intro r _
          have hkn : n < k + 1 := by omega
          rw [hY_zero (k + 1) hkn r]
          exact (Real.exp_pos _).le
      have hb2 : ∀ r ∈ Icc (0 : ℝ) t,
          Y (k + 2) r ≤ Real.exp (((k + 2 : ℕ) : ℝ) * lfun r + jfun r) := by
        by_cases hk2 : k + 2 ≤ n
        · have hd2 : n - (k + 2) = d - 2 := by omega
          have hlt : d - 2 < d := by omega
          exact ih (d - 2) hlt (k + 2) hd2 hk2
        · intro r _
          have hkn : n < k + 2 := by omega
          rw [hY_zero (k + 2) hkn r]
          exact (Real.exp_pos _).le
      -- Local barrier functions for this index `k`.
      let ufun : ℝ → ℝ := fun r => (Y k r) ^ q
      let cfun : ℝ → ℝ := fun r => (q : ℝ) * ((k : ℝ) * lfun r + jfun r)
      let cpfun : ℝ → ℝ := fun r => (q : ℝ) * ((k : ℝ) * lp r + jp r)
      let Ffun : ℝ → ℝ := fun r =>
        trkH4_compIntegrand C (N : ℝ) ν α a B q U g1 g2 Y k r
      let Kc : ℝ := (q : ℝ) * ((k : ℝ) * Lbd + Jbd)
      have hKc_nn : 0 ≤ Kc := by
        dsimp [Kc]
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [hq_nn, hLbd_nn, hJbd_nn, mul_nonneg hk_nn hLbd_nn]
      have hc_deriv : ∀ x ∈ Icc (0 : ℝ) t, HasDerivAt cfun (cpfun x) x := by
        intro x hx
        have hld := (hODE' x hx).1
        have hjd := (hODE' x hx).2
        have hlin : HasDerivAt (fun r : ℝ => (k : ℝ) * lfun r + jfun r)
            ((k : ℝ) * lp x + jp x) x :=
          (hld.const_mul (k : ℝ)).add hjd
        have hscaled : HasDerivAt (fun r : ℝ => (q : ℝ) * ((k : ℝ) * lfun r + jfun r))
            ((q : ℝ) * ((k : ℝ) * lp x + jp x)) x :=
          hlin.const_mul (q : ℝ)
        simpa [cfun, cpfun] using hscaled
      have hc_cont : ContinuousOn cfun (Icc (0 : ℝ) t) :=
        fun x hx => (hc_deriv x hx).continuousAt.continuousWithinAt
      have hc'_nn : ∀ x ∈ Icc (0 : ℝ) t, 0 ≤ cpfun x := by
        intro x hx
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h1 := hlp_nn x hx
        have h2 := hjp_nn x hx
        dsimp [cpfun]
        positivity
      have hc'_bound : ∀ x ∈ Icc (0 : ℝ) t, |cpfun x| ≤ Kc := by
        intro x hx
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h1 := hlp_le x hx
        have h2 := hjp_le x hx
        have hcpnn : 0 ≤ cpfun x := hc'_nn x hx
        rw [abs_of_nonneg hcpnn]
        dsimp [cpfun, Kc]
        have hsum : (k : ℝ) * lp x + jp x ≤ (k : ℝ) * Lbd + Jbd := by
          have hm := mul_le_mul_of_nonneg_left h1 hk_nn
          linarith
        exact mul_le_mul_of_nonneg_left hsum hq_nn
      have hu_nn : ∀ x ∈ Icc (0 : ℝ) t, 0 ≤ ufun x := by
        intro x _
        exact pow_nonneg (hY_nn k x) _
      have hu0 : ufun 0 ≤ Real.exp (cfun 0) := by
        have h := hInitPow k hk
        simpa [ufun, cfun] using h
      have hF_int_bar : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
          IntervalIntegrable Ffun volume a b := by
        intro a b ha0 hab hbt
        have hbase : IntervalIntegrable Ffun volume 0 t := hFint k hk
        refine hbase.mono_set ?_
        rw [uIcc_of_le hab, uIcc_of_le ht0]
        intro x hx
        exact ⟨le_trans ha0 hx.1, le_trans hx.2 hbt⟩
      have hint_bar : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
          ufun b - ufun a ≤ ∫ x in a..b, Ffun x := by
        intro a b ha0 hab hbt
        exact hYineq k hk a b ha0 hab hbt
      have hfinal_bar : ∀ r ∈ Icc (0 : ℝ) t, ufun r ≤ Real.exp (cfun r) →
          Y k r ≤ Real.exp ((k : ℝ) * lfun r + jfun r) := by
        intro r hr hbar
        have hpow := hbar
        dsimp [ufun, cfun] at hpow
        rw [Real.exp_natCast_mul q ((k : ℝ) * lfun r + jfun r)] at hpow
        exact le_of_pow_le_pow_left₀ hq_ne (Real.exp_pos _).le hpow
      -- Split off the direct `k = 0`, `α = 0` case.
      by_cases hk0 : k = 0
      · subst k
        by_cases hα0 : α = 0
        · -- Direct monotonicity at `k = 0`, `α = 0`.
          subst α
          intro r hr
          have hcontj : ContinuousOn jfun (Icc (0 : ℝ) t) := by
            intro x hx
            exact (hODE' x hx).2.continuousAt.continuousWithinAt
          have hderivj : ∀ x ∈ Ico (0 : ℝ) t, HasDerivWithinAt jfun 0 (Ici x) x := by
            intro x hx
            have hd := (hODE' x ⟨hx.1, hx.2.le⟩).2
            have hjp0 : jp x = 0 := by simp [jp]
            rw [← hjp0]
            exact hd.hasDerivWithinAt
          have hj_const : ∀ x ∈ Icc (0 : ℝ) t, jfun x = jfun 0 :=
            constant_of_has_deriv_right_zero hcontj hderivj
          have hj0_zero : jfun 0 = 0 := by
            rw [hj0]
            simp
          have hineq := hYineq 0 (by omega) 0 r le_rfl hr.1 hr.2
          simp [trkH4_compIntegrand, trkH4_compSource] at hineq
          have hInit0 : Y 0 0 ≤ 1 := by
            have h := hInit 0 (by omega)
            simpa using h
          have hY00pow : Y 0 0 ^ q ≤ 1 := by
            have := pow_le_pow_left₀ (hY_nn 0 0) hInit0 q
            simpa using this
          have hYrpow : Y 0 r ^ q ≤ 1 := by
            have := hineq.trans hY00pow
            simpa using this
          have hYr : Y 0 r ≤ 1 :=
            le_of_pow_le_pow_left₀ hq_ne zero_le_one (by simpa using hYrpow)
          have hjr : jfun r = 0 := by
            rw [hj_const r hr, hj0_zero]
          simpa [hjr] using hYr
        · -- `k = 0`, `α ≠ 0`: barrier with the explicit pointwise source bound.
          have hF_le : ∀ x ∈ Icc (0 : ℝ) t,
              Real.exp (cfun x) < ufun x → Ffun x ≤ cpfun x * ufun x := by
            intro x hx hsup
            have hsup0 : Real.exp (jfun x) < Y 0 x := by
              dsimp [ufun, cfun] at hsup
              have hsup' : Real.exp ((q : ℝ) * jfun x) < Y 0 x ^ q := by
                simpa using hsup
              rw [Real.exp_natCast_mul q (jfun x)] at hsup'
              exact lt_of_pow_lt_pow_left₀ q (hY_nn 0 x) hsup'
            have hY0pos : 0 < Y 0 x := lt_trans (Real.exp_pos _) hsup0
            have hY1le : Y 1 x ≤ Real.exp (lfun x) * Y 0 x := by
              calc Y 1 x ≤ Real.exp (((1 : ℕ) : ℝ) * lfun x + jfun x) := by
                    simpa using hb1 x hx
                _ = Real.exp (lfun x) * Real.exp (jfun x) := by
                    rw [← Real.exp_add]; congr 1; ring
                _ ≤ Real.exp (lfun x) * Y 0 x :=
                    mul_le_mul_of_nonneg_left hsup0.le (Real.exp_pos _).le
            have hY2le : Y 2 x ≤ Real.exp (2 * lfun x) * Y 0 x := by
              calc Y 2 x ≤ Real.exp (((1 + 1 : ℕ) : ℝ) * lfun x + jfun x) := by
                    simpa using hb2 x hx
                _ = Real.exp (2 * lfun x) * Real.exp (jfun x) := by
                    rw [show (((1 + 1 : ℕ) : ℝ) * lfun x + jfun x) =
                      2 * lfun x + jfun x by ring, Real.exp_add]
                _ ≤ Real.exp (2 * lfun x) * Y 0 x :=
                    mul_le_mul_of_nonneg_left hsup0.le (Real.exp_pos _).le
            have hle := hl_le x hx
            have h2l : Real.exp (2 * lfun x) ≤ Real.exp (2 * (Real.log C + C1 * T + 1)) :=
              Real.exp_le_exp.mpr (by linarith)
            have h1l : Real.exp (lfun x) ≤ Real.exp (2 * (Real.log C + C1 * T + 1)) :=
              Real.exp_le_exp.mpr (by linarith)
            have hCe2 : C * Real.exp (2 * lfun x) ≤ C2 :=
              (mul_le_mul_of_nonneg_left h2l hCpos.le).trans hCe2star
            have hCe : C * Real.exp (lfun x) ≤ C2 :=
              (mul_le_mul_of_nonneg_left h1l hCpos.le).trans hCe2star
            have hsrc := trkH4_k0_source_le (q := q) (C := C) (N := (N : ℝ)) (ν := ν)
              (α := α) (a := a) (g1 := g1 x) (g2 := g2 x) (Y0 := Y 0 x)
              (Y1 := Y 1 x) (Y2 := Y 2 x) (C2 := C2)
              (eL := Real.exp (lfun x)) (e2L := Real.exp (2 * lfun x))
              hN_nn hν.le ha (hg1_nn x hx) (hg2_nn x hx)
              (hY_nn 0 x) hCpos.le hq_nn hq1 hY1le hY2le hCe hCe2
            have hcomp : trkH4_compSource C (N : ℝ) ν α a B q U g1 g2 Y 0 x =
                C * (N : ℝ) * |α| * a * g1 x * Y 2 x +
                  C * (N : ℝ) * ν * α ^ 2 * g2 x * Y 1 x := by
              simp [trkH4_compSource]
            have hF_eq : Ffun x = (q : ℝ) * (Y 0 x) ^ (q - 1) *
                (C * (N : ℝ) * |α| * a * g1 x * Y 2 x +
                  C * (N : ℝ) * ν * α ^ 2 * g2 x * Y 1 x) := by
              simp [Ffun, trkH4_compIntegrand, hcomp]
            have hcp_eq : cpfun x = (q : ℝ) * (C2 * (N : ℝ) *
                (|α| * a * g1 x + ν * α ^ 2 * g2 x)) := by
              dsimp [cpfun, lp, jp]
              ring
            rw [hF_eq, hcp_eq]
            simpa [ufun] using hsrc
          have hbar := trkH4_barrier_l1 (u := ufun) (c := cfun) (c' := cpfun)
            (F := Ffun) (T := t) (K := Kc) ht0 hKc_nn hc_cont hc_deriv hc'_nn
            hc'_bound hu_nn hu0 hint_bar hF_le hF_int_bar
          intro r hr
          exact hfinal_bar r hr (hbar r hr)
      · -- `k > 0`: barrier with `trkH4_source_le`.
        have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hF_le : ∀ x ∈ Icc (0 : ℝ) t,
            Real.exp (cfun x) < ufun x → Ffun x ≤ cpfun x * ufun x := by
          intro x hx hsup
          have hsupY : Real.exp ((k : ℝ) * lfun x + jfun x) < Y k x := by
            dsimp [ufun, cfun] at hsup
            rw [Real.exp_natCast_mul q ((k : ℝ) * lfun x + jfun x)] at hsup
            exact lt_of_pow_lt_pow_left₀ q (hY_nn k x) hsup
          have hYpos : 0 < Y k x := lt_trans (Real.exp_pos _) hsupY
          have hY1le : Y (k + 1) x ≤ Real.exp (lfun x) * Y k x := by
            have hstep : Y (k + 1) x ≤
                Real.exp (((k + 1 : ℕ) : ℝ) * lfun x + jfun x) := hb1 x hx
            have hcast : (((k + 1 : ℕ) : ℝ) * lfun x + jfun x) =
                lfun x + ((k : ℝ) * lfun x + jfun x) := by push_cast; ring
            calc Y (k + 1) x
                ≤ Real.exp (((k + 1 : ℕ) : ℝ) * lfun x + jfun x) := hstep
              _ = Real.exp (lfun x) * Real.exp ((k : ℝ) * lfun x + jfun x) := by
                  rw [hcast, Real.exp_add]
              _ ≤ Real.exp (lfun x) * Y k x :=
                  mul_le_mul_of_nonneg_left hsupY.le (Real.exp_pos _).le
          have hY2le : Y (k + 2) x ≤ Real.exp (2 * lfun x) * Y k x := by
            have hstep : Y (k + 2) x ≤
                Real.exp (((k + 2 : ℕ) : ℝ) * lfun x + jfun x) := hb2 x hx
            have hcast : (((k + 2 : ℕ) : ℝ) * lfun x + jfun x) =
                2 * lfun x + ((k : ℝ) * lfun x + jfun x) := by push_cast; ring
            calc Y (k + 2) x
                ≤ Real.exp (((k + 2 : ℕ) : ℝ) * lfun x + jfun x) := hstep
              _ = Real.exp (2 * lfun x) * Real.exp ((k : ℝ) * lfun x + jfun x) := by
                  rw [hcast, Real.exp_add]
              _ ≤ Real.exp (2 * lfun x) * Y k x :=
                  mul_le_mul_of_nonneg_left hsupY.le (Real.exp_pos _).le
          have hsrc := P4.trkH4_source_le (C := C) (q := (q : ℝ)) (a := a) (B := B)
            (U := U x) (g1 := g1 x) (g2 := g2 x) (N := (N : ℝ)) (ν := ν)
            (l := lfun x) (lstar := Real.log C + C1 * T + 1) (α := α) (k := (k : ℝ))
            (Y := Y k x) (Y1 := Y (k + 1) x) (Y2 := Y (k + 2) x)
            (C1 := C1) (C2 := C2)
            hC1 hq_nn hk_nn hN_nn ha hB (hU_nn x hx) (hg1_nn x hx) (hg2_nn x hx)
            hν hYpos (hY_nn (k + 1) x) (hY_nn (k + 2) x)
            hlstar_nn (hl_le x hx) hY1le hY2le hsmallB hsmallA h3C hC1cond hC2cond
          have hcomp : trkH4_compSource C (N : ℝ) ν α a B q U g1 g2 Y k x =
              C * (k : ℝ) * (1 + (q : ℝ) * B ^ 2 / ν + |α| * B * U x) * Y k x
                + C * (k : ℝ) * ((q : ℝ) * a ^ 2 / ν) * ((Y (k + 1) x) ^ 2 / Y k x)
                + C * (k : ℝ) * |α| * a * U x * Y (k + 1) x
                + C * (N : ℝ) * |α| * a * g1 x * Y (k + 2) x
                + C * (N : ℝ) * ν * α ^ 2 * g2 x * Y (k + 1) x := by
            simp [trkH4_compSource, hk0]
          have hF_eq : Ffun x = (q : ℝ) * (Y k x) ^ (q - 1) *
              (C * (k : ℝ) * (1 + (q : ℝ) * B ^ 2 / ν + |α| * B * U x) * Y k x
                + C * (k : ℝ) * ((q : ℝ) * a ^ 2 / ν) * ((Y (k + 1) x) ^ 2 / Y k x)
                + C * (k : ℝ) * |α| * a * U x * Y (k + 1) x
                + C * (N : ℝ) * |α| * a * g1 x * Y (k + 2) x
                + C * (N : ℝ) * ν * α ^ 2 * g2 x * Y (k + 1) x) := by
            simp [Ffun, trkH4_compIntegrand, hcomp]
          have hfac_nn : 0 ≤ (q : ℝ) * (Y k x) ^ (q - 1) :=
            mul_nonneg hq_nn (pow_nonneg (hY_nn k x) _)
          have hmul := mul_le_mul_of_nonneg_left hsrc hfac_nn
          have hcp_eq : cpfun x = (q : ℝ) *
              ((k : ℝ) * (C1 + C2 * |α| * (B + a) * U x) +
                C2 * (N : ℝ) * (|α| * a * g1 x + ν * α ^ 2 * g2 x)) := by
            dsimp [cpfun, lp, jp]
          have hpowY : (Y k x) ^ (q - 1) * Y k x = (Y k x) ^ q := by
            rw [← pow_succ, Nat.sub_add_cancel hq1]
          have hcpny : cpfun x * ufun x = (q : ℝ) *
              ((k : ℝ) * (C1 + C2 * |α| * (B + a) * U x) +
                C2 * (N : ℝ) * (|α| * a * g1 x + ν * α ^ 2 * g2 x)) * (Y k x) ^ q := by
            rw [hcp_eq]
          rw [hF_eq, hcpny]
          calc (q : ℝ) * (Y k x) ^ (q - 1) *
                (C * (k : ℝ) * (1 + (q : ℝ) * B ^ 2 / ν + |α| * B * U x) * Y k x
                  + C * (k : ℝ) * ((q : ℝ) * a ^ 2 / ν) * ((Y (k + 1) x) ^ 2 / Y k x)
                  + C * (k : ℝ) * |α| * a * U x * Y (k + 1) x
                  + C * (N : ℝ) * |α| * a * g1 x * Y (k + 2) x
                  + C * (N : ℝ) * ν * α ^ 2 * g2 x * Y (k + 1) x)
              ≤ (q : ℝ) * (Y k x) ^ (q - 1) *
                  (((k : ℝ) * (C1 + C2 * |α| * (B + a) * U x) +
                    C2 * (N : ℝ) * (|α| * a * g1 x + ν * α ^ 2 * g2 x)) * Y k x) := hmul
            _ = (q : ℝ) *
                  ((k : ℝ) * (C1 + C2 * |α| * (B + a) * U x) +
                    C2 * (N : ℝ) * (|α| * a * g1 x + ν * α ^ 2 * g2 x)) *
                  (Y k x) ^ q := by
                calc (q : ℝ) * (Y k x) ^ (q - 1) *
                      (((k : ℝ) * (C1 + C2 * |α| * (B + a) * U x) +
                        C2 * (N : ℝ) * (|α| * a * g1 x + ν * α ^ 2 * g2 x)) * Y k x)
                    = (q : ℝ) *
                        ((k : ℝ) * (C1 + C2 * |α| * (B + a) * U x) +
                          C2 * (N : ℝ) * (|α| * a * g1 x + ν * α ^ 2 * g2 x)) *
                        ((Y k x) ^ (q - 1) * Y k x) := by
                        ring
                  _ = (q : ℝ) *
                        ((k : ℝ) * (C1 + C2 * |α| * (B + a) * U x) +
                          C2 * (N : ℝ) * (|α| * a * g1 x + ν * α ^ 2 * g2 x)) *
                        (Y k x) ^ q := by rw [hpowY]
        have hbar := trkH4_barrier_l1 (u := ufun) (c := cfun) (c' := cpfun)
          (F := Ffun) (T := t) (K := Kc) ht0 hKc_nn hc_cont hc_deriv hc'_nn
          hc'_bound hu_nn hu0 hint_bar hF_le hF_int_bar
        intro r hr
        exact hfinal_bar r hr (hbar r hr)
  intro k hk r hr
  exact hdesc (n - k) k rfl hk r hr
end VPFPChaos.Tracking.H4
