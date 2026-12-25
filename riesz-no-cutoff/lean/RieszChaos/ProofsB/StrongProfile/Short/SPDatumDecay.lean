module

public import RieszChaos.ProofsB.StrongProfile.SFTransportBounds
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Derivative decay of the Gaussian datum

The Gaussian test datum `spDatum` of `SFGauss.lean` has derivatives of every
order decaying faster than any polynomial.  We first prove a
polynomial-times-Gaussian bound by induction on the derivative order, using
`fderiv spRaw z = spRaw z • (-spDQ z)` with `spDQ` linear in `z`, and then
convert it to arbitrary Japanese-bracket decay `⟨z⟩^{-q}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos

/-- The continuous linear functional `dQ(z)` where `Q(z)=|z|²`. -/
noncomputable def spDQ (z : Phase) : Phase →L[ℝ] ℝ :=
  (2 : ℕ) • ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) +
    (2 : ℕ) • ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos))

/-- `spDQ` as a continuous linear map of `z`. -/
noncomputable def spDQL : Phase →L[ℝ] (Phase →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := spDQ
      map_add' := by
        intro z z'
        apply ContinuousLinearMap.ext
        intro w
        simp [spDQ, innerSL_apply_apply]
        ring
      map_smul' := by
        intro c z
        apply ContinuousLinearMap.ext
        intro w
        simp [spDQ, innerSL_apply_apply]
        ring }

lemma spDQ_eq_spDQL (z : Phase) : spDQ z = spDQL z := rfl

/-- The derivative of the unnormalised Gaussian `spRaw`. -/
lemma spRaw_hasFDerivAt (z : Phase) :
    HasFDerivAt spRaw (spRaw z • (-spDQ z)) z := by
  have h1 : HasFDerivAt (fun w : Phase => ‖w.1‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))) z :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos) (F := Pos) (p := z)).norm_sq
  have h2 : HasFDerivAt (fun w : Phase => ‖w.2‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos))) z :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := Pos) (F := Pos) (p := z)).norm_sq
  have hQ : HasFDerivAt (fun w : Phase => ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) (spDQ z) z := by
    change HasFDerivAt (fun w : Phase => ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) +
        (2 : ℕ) • ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos))) z
    exact h1.add h2
  have hexp := (Real.hasDerivAt_exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))).comp_hasFDerivAt z hQ.neg
  have hsp : HasFDerivAt spRaw
      (Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) • (-spDQ z)) z := by
    change HasFDerivAt (fun x : Phase => Real.exp (-(‖x.1‖ ^ 2 + ‖x.2‖ ^ 2))) _ z
    simpa [Function.comp_def, add_comm, add_left_comm, add_assoc] using hexp
  simpa [spRaw] using hsp

/-- Iterated derivative bounds for the linear map `spDQ`. -/
lemma spDQ_iteratedFDeriv_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (z : Phase),
      ‖iteratedFDeriv ℝ k spDQ z‖ ≤ C * (1 + phaseNormSq z) := by
  set C : ℝ := ‖spDQL‖ + 1 with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun k z => ?_⟩
  have hQ0 : 0 ≤ phaseNormSq z := phaseNormSq_nonneg z
  have hbase : 1 ≤ 1 + phaseNormSq z := by linarith
  have hz : ‖z‖ ≤ 1 + phaseNormSq z := by
    have hsq : ‖z‖ ^ 2 ≤ phaseNormSq z := norm_sq_le_phaseNormSq z
    have h0 : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith [sq_nonneg (‖z‖ - 1), hsq]
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have h1 : ‖spDQ z‖ ≤ ‖spDQL‖ * ‖z‖ := by
      calc ‖spDQ z‖ = ‖spDQL z‖ := by rw [spDQ_eq_spDQL]
        _ ≤ ‖spDQL‖ * ‖z‖ := ContinuousLinearMap.le_opNorm spDQL z
    have h2 : ‖spDQL‖ * ‖z‖ ≤ C * (1 + phaseNormSq z) := by
      have hle1 : ‖spDQL‖ ≤ C := by simp [C]
      have hle2 : 0 ≤ ‖z‖ := norm_nonneg z
      calc ‖spDQL‖ * ‖z‖ ≤ C * ‖z‖ := mul_le_mul_of_nonneg_right hle1 hle2
        _ ≤ C * (1 + phaseNormSq z) := mul_le_mul_of_nonneg_left hz hC0
    exact h1.trans h2
  | succ k =>
    have hfd : fderiv ℝ spDQ = fun _ : Phase => spDQL := by
      funext w
      have heq : spDQ = fun y : Phase => spDQL y := funext spDQ_eq_spDQL
      rw [heq]
      exact (spDQL.hasFDerivAt (x := w)).fderiv
    rw [← norm_iteratedFDeriv_fderiv]
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero, hfd]
      simp only
      have hle1 : ‖spDQL‖ ≤ C := by simp [C]
      calc ‖spDQL‖ = ‖spDQL‖ * 1 := (mul_one _).symm
        _ ≤ C * (1 + phaseNormSq z) :=
            mul_le_mul hle1 hbase zero_le_one hC0
    | succ k =>
      have hzero : iteratedFDeriv ℝ (k + 1) (fderiv ℝ spDQ) z = 0 := by
        rw [hfd, iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Phase)
          (F := (Phase →L[ℝ] (Phase →L[ℝ] ℝ))) (by omega : k + 1 ≠ 0) spDQL]
        simp
      rw [hzero, norm_zero]
      exact mul_nonneg hC0 (by linarith)

/-- Iterated derivative bounds for `spRaw`: polynomial growth times
half-Gaussian decay, uniformly in the derivative order up to `n`. -/
theorem spRaw_iteratedFDeriv_le_all (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ n, ∀ z : Phase,
      ‖iteratedFDeriv ℝ i spRaw z‖ ≤
        C * (1 + phaseNormSq z) ^ i * Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by
  induction n with
  | zero =>
    refine ⟨1, by norm_num, fun i hi z => ?_⟩
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (spRaw_pos z).le,
      pow_zero, mul_one]
    have hQ0 : 0 ≤ phaseNormSq z := phaseNormSq_nonneg z
    have hexp : spRaw z ≤ Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by
      rw [spRaw]
      apply Real.exp_le_exp.mpr
      simp only [phaseNormSq_def]
      nlinarith [hQ0]
    simpa using hexp
  | succ n ih =>
    obtain ⟨C0, hC00, hC0⟩ := ih
    obtain ⟨CD, hCD0, hCD⟩ := spDQ_iteratedFDeriv_le
    set C : ℝ := max C0 (max ((n + 1 : ℝ) * (2 ^ n : ℝ) * C0 * CD) 1) with hCdef
    have hC0le : C0 ≤ C := le_max_left _ _
    have hCnonneg : 0 ≤ C := le_trans hC00 hC0le
    have hCbig : (n + 1 : ℝ) * (2 ^ n : ℝ) * C0 * CD ≤ C := by
      calc (n + 1 : ℝ) * (2 ^ n : ℝ) * C0 * CD
          ≤ max ((n + 1 : ℝ) * (2 ^ n : ℝ) * C0 * CD) 1 := le_max_left _ _
        _ ≤ C := le_max_right _ _
    refine ⟨C, hCnonneg, fun i hi z => ?_⟩
    have hQ0 : 0 ≤ phaseNormSq z := phaseNormSq_nonneg z
    have hbase : 1 ≤ 1 + phaseNormSq z := by linarith
    have hexp0 : 0 ≤ Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := (Real.exp_pos _).le
    by_cases hle : i ≤ n
    · have h := hC0 i hle z
      have hstep : C0 * (1 + phaseNormSq z) ^ i * Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) ≤
          C * (1 + phaseNormSq z) ^ i * Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC0le (pow_nonneg (by linarith) i)) hexp0
      exact h.trans hstep
    · have hi_eq : i = n + 1 := by omega
      subst i
      rw [← norm_iteratedFDeriv_fderiv]
      have hfd : fderiv ℝ spRaw = fun y : Phase => spRaw y • (-spDQ y) := by
        funext y
        exact (spRaw_hasFDerivAt y).fderiv
      rw [hfd]
      have hspDQneg_contDiff :
          ContDiff ℝ (∞ : ℕ∞ω) (fun y : Phase => -spDQ y) := by
        have hc : ContDiff ℝ (∞ : ℕ∞ω) spDQ := by
          have heq : spDQ = fun y : Phase => spDQL y := funext spDQ_eq_spDQL
          rw [heq]
          exact spDQL.contDiff
        exact hc.neg
      have hsm := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (E := Phase) (F := Phase →L[ℝ] ℝ)
        (f := spRaw) (g := fun y : Phase => -spDQ y) (N := (∞ : ℕ∞ω))
        spRaw_contDiff hspDQneg_contDiff z (by simp : ((n : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j spRaw z‖ *
            ‖iteratedFDeriv ℝ (n - j) (fun y : Phase => -spDQ y) z‖ ≤
          (n.choose j : ℝ) * C0 * CD * (1 + phaseNormSq z) ^ (n + 1) *
            Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by
        intro j hj
        have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 := hC0 j hjle z
        have h2 : ‖iteratedFDeriv ℝ (n - j) (fun y : Phase => -spDQ y) z‖ ≤
            CD * (1 + phaseNormSq z) := by
          have hneg : iteratedFDeriv ℝ (n - j) (fun y : Phase => -spDQ y) z =
              - iteratedFDeriv ℝ (n - j) spDQ z := by
            simpa only [Pi.neg_def] using
              (iteratedFDeriv_neg_apply (𝕜 := ℝ) (i := n - j) (f := spDQ) (x := z))
          rw [hneg, norm_neg]
          exact hCD (n - j) z
        have hpowj : (1 + phaseNormSq z) ^ j * (1 + phaseNormSq z) ≤
            (1 + phaseNormSq z) ^ (n + 1) := by
          have heq : (1 + phaseNormSq z) ^ j * (1 + phaseNormSq z) =
              (1 + phaseNormSq z) ^ (j + 1) := by rw [pow_succ]
          rw [heq]
          exact pow_le_pow_right₀ hbase (by omega)
        have hchoose0 : 0 ≤ (n.choose j : ℝ) := by positivity
        calc (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j spRaw z‖ *
              ‖iteratedFDeriv ℝ (n - j) (fun y : Phase => -spDQ y) z‖
            ≤ (n.choose j : ℝ) * (C0 * (1 + phaseNormSq z) ^ j *
                Real.exp (-(1 / 2 : ℝ) * phaseNormSq z)) *
              (CD * (1 + phaseNormSq z)) := by
                gcongr
            _ = ((n.choose j : ℝ) * C0 * CD) *
                ((1 + phaseNormSq z) ^ j * (1 + phaseNormSq z)) *
                Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by ring
            _ ≤ ((n.choose j : ℝ) * C0 * CD) * (1 + phaseNormSq z) ^ (n + 1) *
                Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by
                gcongr
            _ = (n.choose j : ℝ) * C0 * CD * (1 + phaseNormSq z) ^ (n + 1) *
                Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by ring
      have hsum := Finset.sum_le_sum hterm
      have hbinom : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) = (2 : ℝ) ^ n := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
        norm_num
      have hsum_eq : ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * C0 * CD * (1 + phaseNormSq z) ^ (n + 1) *
            Real.exp (-(1 / 2 : ℝ) * phaseNormSq z)) =
          (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) * C0 * CD *
            (1 + phaseNormSq z) ^ (n + 1) *
            Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by
        symm
        calc (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) * C0 * CD *
              (1 + phaseNormSq z) ^ (n + 1) *
              Real.exp (-(1 / 2 : ℝ) * phaseNormSq z)
            = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * C0) * CD *
              (1 + phaseNormSq z) ^ (n + 1) *
              Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by rw [Finset.sum_mul]
          _ = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * C0 * CD) *
              (1 + phaseNormSq z) ^ (n + 1) *
              Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by rw [Finset.sum_mul]
          _ = (∑ j ∈ Finset.range (n + 1),
                (n.choose j : ℝ) * C0 * CD * (1 + phaseNormSq z) ^ (n + 1)) *
              Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by rw [Finset.sum_mul]
          _ = ∑ j ∈ Finset.range (n + 1),
                (n.choose j : ℝ) * C0 * CD * (1 + phaseNormSq z) ^ (n + 1) *
              Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by rw [Finset.sum_mul]
      have hbound : ‖iteratedFDeriv ℝ n (fun y : Phase => spRaw y • (-spDQ y)) z‖ ≤
          ((n + 1 : ℝ) * (2 ^ n : ℝ) * C0 * CD) * (1 + phaseNormSq z) ^ (n + 1) *
            Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by
        calc ‖iteratedFDeriv ℝ n (fun y : Phase => spRaw y • (-spDQ y)) z‖
            ≤ ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j spRaw z‖ *
                ‖iteratedFDeriv ℝ (n - j) (fun y : Phase => -spDQ y) z‖ := hsm
          _ ≤ ∑ j ∈ Finset.range (n + 1),
              ((n.choose j : ℝ) * C0 * CD * (1 + phaseNormSq z) ^ (n + 1) *
                Real.exp (-(1 / 2 : ℝ) * phaseNormSq z)) := hsum
          _ = (2 : ℝ) ^ n * C0 * CD * (1 + phaseNormSq z) ^ (n + 1) *
                Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by
              rw [hsum_eq, hbinom]
          _ ≤ ((n + 1 : ℝ) * (2 ^ n : ℝ) * C0 * CD) * (1 + phaseNormSq z) ^ (n + 1) *
                Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by
              have hpow0 : 0 ≤ (1 + phaseNormSq z) ^ (n + 1) := pow_nonneg (by linarith) _
              have hfac : (2 : ℝ) ^ n * C0 * CD ≤ (n + 1 : ℝ) * (2 ^ n : ℝ) * C0 * CD := by
                have h2n : 0 ≤ (2 : ℝ) ^ n * C0 * CD := by positivity
                have hn1 : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
                calc (2 : ℝ) ^ n * C0 * CD = 1 * ((2 : ℝ) ^ n * C0 * CD) := (one_mul _).symm
                  _ ≤ (n + 1 : ℝ) * ((2 : ℝ) ^ n * C0 * CD) :=
                      mul_le_mul_of_nonneg_right hn1 h2n
                  _ = (n + 1 : ℝ) * (2 ^ n : ℝ) * C0 * CD := by ring
              calc (2 : ℝ) ^ n * C0 * CD * (1 + phaseNormSq z) ^ (n + 1) *
                    Real.exp (-(1 / 2 : ℝ) * phaseNormSq z)
                  = ((2 : ℝ) ^ n * C0 * CD) *
                      ((1 + phaseNormSq z) ^ (n + 1) *
                        Real.exp (-(1 / 2 : ℝ) * phaseNormSq z)) := by ring
                _ ≤ ((n + 1 : ℝ) * (2 ^ n : ℝ) * C0 * CD) *
                      ((1 + phaseNormSq z) ^ (n + 1) *
                        Real.exp (-(1 / 2 : ℝ) * phaseNormSq z)) :=
                    mul_le_mul_of_nonneg_right hfac (mul_nonneg hpow0 hexp0)
                _ = ((n + 1 : ℝ) * (2 ^ n : ℝ) * C0 * CD) * (1 + phaseNormSq z) ^ (n + 1) *
                      Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by ring
      have hfinal : ((n + 1 : ℝ) * (2 ^ n : ℝ) * C0 * CD) ≤ C := by
        simpa using hCbig
      exact hbound.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfinal (pow_nonneg (by linarith) (n + 1))) hexp0)

/-- `(1+x)^M ≤ 2^M (1 + x^M)` on the nonnegative half-line. -/
lemma one_add_pow_le_two_pow_mul (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ M ≤ 2 ^ M * (1 + x ^ M) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    have h1x : 0 ≤ 1 + x := by linarith
    have hxM : 0 ≤ x ^ M := pow_nonneg hx M
    have hstep := mul_le_mul_of_nonneg_right ih h1x
    have hprod : 0 ≤ (x ^ M - 1) * (x - 1) := by
      rcases le_total (1 : ℝ) x with h | h
      · exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ h)) (sub_nonneg.mpr h)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hx h)) (sub_nonpos.mpr h)
    have hcmp : (1 + x ^ M) * (1 + x) ≤ 2 * (1 + x ^ (M + 1)) := by
      rw [pow_succ]
      nlinarith
    calc (1 + x) ^ (M + 1) = (1 + x) ^ M * (1 + x) := pow_succ _ _
      _ ≤ 2 ^ M * (1 + x ^ M) * (1 + x) := hstep
      _ = 2 ^ M * ((1 + x ^ M) * (1 + x)) := by ring
      _ ≤ 2 ^ M * (2 * (1 + x ^ (M + 1))) :=
          mul_le_mul_of_nonneg_left hcmp (by positivity)
      _ = 2 ^ (M + 1) * (1 + x ^ (M + 1)) := by ring

/-- Elementary bound: polynomial times exponential is bounded on the
nonnegative half-line. -/
lemma exists_pow_mul_exp_neg_le (M : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ M * Real.exp (-c * x) ≤ C := by
  -- the function `x^M exp(-c x)` tends to zero at infinity
  have hlim : Tendsto (fun x : ℝ => x ^ M * Real.exp (-c * x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => y ^ M * Real.exp (-y)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M
    have hmul : Tendsto (fun x : ℝ => c * x) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hc (tendsto_id)
    have h2 : Tendsto (fun x : ℝ => (c * x) ^ M * Real.exp (-(c * x))) atTop (𝓝 0) :=
      h1.comp hmul
    have h3 : Tendsto (fun x : ℝ => ((c * x) ^ M * Real.exp (-(c * x))) / c ^ M)
        atTop (𝓝 0) := by
      have := h2.div_const (c ^ M)
      simpa using this
    refine h3.congr' (Filter.Eventually.of_forall fun x => ?_)
    have hcM : c ^ M ≠ 0 := pow_ne_zero M hc.ne'
    rw [mul_pow]
    field_simp [hcM]
  -- hence `(1+x)^M exp(-c x)` also tends to zero
  have hlim1 : Tendsto (fun x : ℝ => Real.exp (-c * x)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ => c * x) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hc (tendsto_id)
    have h := (Real.tendsto_exp_atTop.comp hmul).inv_tendsto_atTop
    refine h.congr' (Filter.Eventually.of_forall fun x => ?_)
    change (Real.exp (c * x))⁻¹ = Real.exp (-c * x)
    rw [← Real.exp_neg]
    congr 1
    ring
  have hlim2 : Tendsto (fun x : ℝ => (1 + x) ^ M * Real.exp (-c * x)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun x : ℝ => (2 ^ M : ℝ) * (x ^ M * Real.exp (-c * x)) +
        (2 ^ M : ℝ) * Real.exp (-c * x)) atTop (𝓝 0) := by
      have h := (hlim.const_mul (2 ^ M : ℝ)).add (hlim1.const_mul (2 ^ M : ℝ))
      simpa using h
    refine squeeze_zero' ?_ ?_ hsum
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      have h1x : 0 ≤ 1 + x := by linarith
      have hpow : (1 + x) ^ M ≤ (2 ^ M) * (1 + x ^ M) :=
        one_add_pow_le_two_pow_mul M hx
      have h2 : (1 + x) ^ M * Real.exp (-c * x) ≤
          (2 ^ M * (1 + x ^ M)) * Real.exp (-c * x) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      calc (1 + x) ^ M * Real.exp (-c * x)
          ≤ (2 ^ M * (1 + x ^ M)) * Real.exp (-c * x) := h2
        _ = (2 ^ M : ℝ) * (x ^ M * Real.exp (-c * x)) +
            (2 ^ M : ℝ) * Real.exp (-c * x) := by ring
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlim2 1 one_pos
  let g : ℝ → ℝ := fun x => (1 + x) ^ M * Real.exp (-c * x)
  have hgc : Continuous g := by fun_prop
  have hR0 : 0 ≤ max 0 R := le_max_left _ _
  have hne : (Set.Icc 0 (max 0 R)).Nonempty := ⟨0, le_rfl, hR0⟩
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hgc.continuousOn
  let C : ℝ := max (g xm) 1
  have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_right _ _)
  refine ⟨C, hC0, fun x hx => ?_⟩
  by_cases hxR : x ≤ R
  · have hxmem : x ∈ Set.Icc 0 (max 0 R) := ⟨hx, hxR.trans (le_max_right _ _)⟩
    have hle : g x ≤ g xm := hmax hxmem
    exact hle.trans (le_max_left _ _)
  · have hxR' : R ≤ x := le_of_not_ge hxR
    have hdist := hR x hxR'
    have hg0 : 0 ≤ g x := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hg0] at hdist
    exact (le_of_lt hdist).trans (le_max_right _ _)

/-- Every derivative of `spRaw` decays faster than any polynomial weight. -/
theorem spRaw_iteratedFDeriv_decay (n : ℕ) (q : ℝ) (_hq : 0 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ n spRaw z‖ ≤ C * japaneseBracket z ^ (-q) := by
  obtain ⟨C0, hC00, hC0⟩ := spRaw_iteratedFDeriv_le_all n
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (n : ℝ) + q / 2 ≤ (M : ℝ) :=
    ⟨Nat.ceil ((n : ℝ) + q / 2), Nat.le_ceil _⟩
  obtain ⟨C1, hC10, hC1⟩ := exists_pow_mul_exp_neg_le M (c := 1 / 2) (by norm_num)
  let C : ℝ := C0 * C1
  have hC0' : 0 ≤ C := mul_nonneg hC00 hC10
  refine ⟨C, hC0', fun z => ?_⟩
  have hQ0 : 0 ≤ phaseNormSq z := phaseNormSq_nonneg z
  have hbase : 1 ≤ 1 + phaseNormSq z := by linarith
  have hpos : 0 < 1 + phaseNormSq z := by linarith
  have hjb_rpow : japaneseBracket z ^ (-q) = (1 + phaseNormSq z) ^ (-q / 2) := by
    rw [japaneseBracket, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + phaseNormSq z)]
    congr 1
    ring
  have hnat : (1 + phaseNormSq z) ^ n = (1 + phaseNormSq z) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
  have hpoly : (1 + phaseNormSq z) ^ (n : ℝ) * (1 + phaseNormSq z) ^ (q / 2) ≤
      (1 + phaseNormSq z) ^ M := by
    rw [← Real.rpow_add hpos, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hbase hM
  have hexpbound : (1 + phaseNormSq z) ^ M * Real.exp (-(1 / 2) * phaseNormSq z) ≤ C1 :=
    hC1 (phaseNormSq z) hQ0
  have h1 : ((1 + phaseNormSq z) ^ n * Real.exp (-(1 / 2 : ℝ) * phaseNormSq z)) *
      (1 + phaseNormSq z) ^ (q / 2) ≤ C1 := by
    calc ((1 + phaseNormSq z) ^ n * Real.exp (-(1 / 2 : ℝ) * phaseNormSq z)) *
          (1 + phaseNormSq z) ^ (q / 2)
        = ((1 + phaseNormSq z) ^ (n : ℝ) * (1 + phaseNormSq z) ^ (q / 2)) *
            Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by
          rw [hnat]; ring
      _ ≤ (1 + phaseNormSq z) ^ M * Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ ≤ C1 := hexpbound
  have hp0 : 0 < (1 + phaseNormSq z) ^ (q / 2) := Real.rpow_pos_of_pos hpos _
  have hmain : (1 + phaseNormSq z) ^ n * Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) ≤
      C1 * (1 + phaseNormSq z) ^ (-q / 2) := by
    rw [show -q / 2 = -(q / 2) by ring, Real.rpow_neg hpos.le,
      ← div_eq_mul_inv, le_div_iff₀ hp0]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1
  calc ‖iteratedFDeriv ℝ n spRaw z‖
      ≤ C0 * (1 + phaseNormSq z) ^ n * Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := hC0 n le_rfl z
    _ = C0 * ((1 + phaseNormSq z) ^ n * Real.exp (-(1 / 2 : ℝ) * phaseNormSq z)) := by ring
    _ ≤ C0 * (C1 * (1 + phaseNormSq z) ^ (-q / 2)) :=
        mul_le_mul_of_nonneg_left hmain hC00
    _ = C * japaneseBracket z ^ (-q) := by
        rw [hjb_rpow]
        simp only [C]
        ring

/-- Every derivative of `spDatum` decays faster than any polynomial weight. -/
theorem spDatum_iteratedFDeriv_decay (n : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ n spDatum z‖ ≤ C * japaneseBracket z ^ (-q) := by
  obtain ⟨C0, hC00, hC0⟩ := spRaw_iteratedFDeriv_decay n q hq
  let c : ℝ := (Real.pi ^ (3 : ℝ))⁻¹
  have hc0 : 0 ≤ c := by
    have : 0 ≤ Real.pi ^ (3 : ℝ) := (Real.rpow_pos_of_pos Real.pi_pos 3).le
    simp only [c]
    positivity
  refine ⟨c * C0, mul_nonneg hc0 hC00, fun z => ?_⟩
  have hsm : iteratedFDeriv ℝ n spDatum z =
      c • iteratedFDeriv ℝ n spRaw z := by
    have hc : ContDiffAt ℝ (n : ℕ∞ω) spRaw z :=
      spRaw_contDiff.contDiffAt.of_le (by simp)
    have hfun : spDatum = fun w : Phase => c * spRaw w := rfl
    rw [hfun]
    exact iteratedFDeriv_const_smul_apply' (a := c) (i := n) (x := z) hc
  rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
  calc c * ‖iteratedFDeriv ℝ n spRaw z‖
      ≤ c * (C0 * japaneseBracket z ^ (-q)) := mul_le_mul_of_nonneg_left (hC0 z) hc0
    _ = c * C0 * japaneseBracket z ^ (-q) := by ring

end RieszChaos.I1
