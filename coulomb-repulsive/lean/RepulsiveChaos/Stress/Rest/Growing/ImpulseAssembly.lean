module

public import RepulsiveChaos.Stress.Rest.Growing.ImpulseSeries
public import RepulsiveChaos.Stress.Rest.Growing.ImpulseShell
public import RepulsiveChaos.Stress.Rest.Budgets
public import RepulsiveChaos.Stress.Rest.ActionBound
public import RepulsiveChaos.Stress.Pressure

/-! # Growing impulse: the pointwise dyadic decomposition (blueprint `G2(c)`).

For a pair with `r = relR`, `v = ‖relV‖ ≥ 0`, the force `F(r) v` is bounded by the budget integrand
`F(r) v min(1,v)` plus finitely many dyadic shell terms `4 F(u_k) v 1_{S_k}` and two tail terms. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter

theorem impulse_dimForce_nonneg (p : StressParams) (hlam : 0 ≤ p.lam) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ dimForce p r := dimForce_nonneg hlam hr

/-- On a dyadic shell `(u/2, u]` the force is at most `4 Cg²` times its value at `u`. -/
theorem impulse_dimForce_shell_le (p : StressParams) (hlam : 0 ≤ p.lam) (hσ0 : 0 < p.sigma) (hs1 : p.sigma < 1)
    {u r : ℝ} (hu : 0 < u) (hr : u/2 < r) (hru : r ≤ u) :
    dimForce p r ≤ 4 * ProfileFamily.Cg ^ 2 * dimForce p u := by
  have hr0 : 0 < r := by linarith
  have hCg1 : (1:ℝ) ≤ ProfileFamily.Cg := ProfileFamily.one_le
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le hCg1
  have h1 : r^(1-p.sigma) ≤ u^(1-p.sigma) := Real.rpow_le_rpow hr0.le hru (by linarith)
  have h2 : r^(-2:ℝ) ≤ 4 * u^(-2:ℝ) := by
    rw [Real.rpow_neg hr0.le, Real.rpow_neg hu.le, Real.rpow_two, Real.rpow_two]
    have hr2 : 0 < r^2 := by positivity
    have hu2 : 0 < u^2 := by positivity
    have hle : u^2 ≤ 4 * r^2 := by nlinarith
    rw [← sub_nonneg]
    have e : 4 * (u^2)⁻¹ - (r^2)⁻¹ = (4 * r^2 - u^2) / (u^2 * r^2) := by
      field_simp
    rw [e]
    apply div_nonneg
    · linarith
    · positivity
  have hmin : ∀ A B C D : ℝ, A ≤ C → B ≤ 4 * D → 0 ≤ C → 0 ≤ D → min A B ≤ 4 * min C D := by
    intro A B C D hAC hBD hC hD
    rcases le_total C D with h | h
    · rw [min_eq_left h]
      have := min_le_left A B
      linarith
    · rw [min_eq_right h]
      have := min_le_right A B
      linarith
  have hm := hmin _ _ _ _ h1 h2 (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hu.le _)
  have e1 := dimForce_le_env hσ0 hs1 hlam hr0
  have e2 := env_le_dimForce hσ0 hs1 hlam hu
  have e3 : p.lam * min (u^(1-p.sigma)) (u^(-2:ℝ)) ≤ ProfileFamily.Cg * dimForce p u := by
    have := mul_le_mul_of_nonneg_left e2 hCg.le
    rwa [← mul_assoc, mul_inv_cancel₀ hCg.ne', one_mul] at this
  have e4 := mul_le_mul_of_nonneg_left hm hlam
  have e5 := mul_le_mul_of_nonneg_left (e4.trans (by linarith : p.lam * (4 * min (u^(1-p.sigma)) (u^(-2:ℝ))) ≤ 4 * (ProfileFamily.Cg * dimForce p u))) hCg.le
  calc dimForce p r ≤ ProfileFamily.Cg * (p.lam * min (r^(1-p.sigma)) (r^(-2:ℝ))) := e1
    _ ≤ ProfileFamily.Cg * (4 * (ProfileFamily.Cg * dimForce p u)) := e5
    _ = 4 * ProfileFamily.Cg ^ 2 * dimForce p u := by ring

/-- Small radii: `F(r) ≤ Cg λ ρ^{1-σ}` for `0 ≤ r ≤ ρ`, `0 < ρ`. -/
theorem impulse_dimForce_le_small (p : StressParams) (hlam : 0 ≤ p.lam) (hσ0 : 0 < p.sigma) (hs1 : p.sigma < 1)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ) (hrρ : r ≤ ρ) :
    dimForce p r ≤ ProfileFamily.Cg * (p.lam * ρ^(1-p.sigma)) := by
  have hC := zero_le_one.trans (ProfileFamily.one_le (self := inferInstance))
  rcases hr.eq_or_lt with h | h
  · subst h
    unfold dimForce
    rw [ProfileFamily.zero _ _ hs1.ne]
    simpa using mul_nonneg hC (mul_nonneg hlam (Real.rpow_nonneg hρ.le _))
  · refine (dimForce_le_pow hσ0 hs1 hlam h).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr hrρ (by linarith)) hlam) hC

/-- Large radii: `F(r) ≤ Cg λ R^{-2}` for `R ≤ r`. -/
theorem impulse_dimForce_le_large (p : StressParams) (hlam : 0 ≤ p.lam) (hσ0 : 0 < p.sigma) (hs1 : p.sigma < 1)
    {r R : ℝ} (hR : 0 < R) (hRr : R ≤ r) : dimForce p r ≤ ProfileFamily.Cg * (p.lam * R^(-2:ℝ)) := by
  have hC := zero_le_one.trans (ProfileFamily.one_le (self := inferInstance))
  refine (dimForce_le_inv_sq hσ0 hs1 hlam (hR.trans_le hRr)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  apply mul_le_mul_of_nonneg_left _ hlam
  rw [Real.rpow_neg (hR.le.trans hRr), Real.rpow_neg hR.le, Real.rpow_two, Real.rpow_two]
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- A threshold index `M` making the two tails small: `T q^M ≤ 1` and `T (2^M)^{-2} ≤ 1`,
with `q = (1/2)^{1-σ}`. -/
theorem impulse_tail_M (σ T : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 0 ≤ T) :
    ∃ M : ℕ, T * ((1/2:ℝ)^(1-σ))^M ≤ 1 ∧ T * ((2:ℝ)^M)^(-2:ℝ) ≤ 1 := by
  have hq0 : (0:ℝ) < (1/2:ℝ)^(1-σ) := by positivity
  have hq1 : (1/2:ℝ)^(1-σ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  obtain ⟨M1, hM1⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/(T+1) by positivity) hq1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt T (show (1:ℝ) < 2 by norm_num)
  refine ⟨M1 + n, ?_, ?_⟩
  · have hmono : ((1/2:ℝ)^(1-σ))^(M1 + n) ≤ ((1/2:ℝ)^(1-σ))^M1 :=
      pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_right _ _)
    have h1 : T * ((1/2:ℝ)^(1-σ))^(M1 + n) ≤ T * (1/(T+1)) :=
      mul_le_mul_of_nonneg_left (hmono.trans hM1.le) hT
    have h2 : T * (1/(T+1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      linarith
    exact h1.trans h2
  · have hX : T < (2:ℝ)^(M1+n) := hn.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
    have hXpos : (0:ℝ) < (2:ℝ)^(M1+n) := by positivity
    rw [Real.rpow_neg hXpos.le, Real.rpow_two]
    have hX1 : (1:ℝ) ≤ (2:ℝ)^(M1+n) := one_le_pow₀ (by norm_num)
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith

/-- Budget integrand of one pair: `F(r) v min(1,v)`. -/
noncomputable def impWg (p : StressParams) (r v : ℝ) : ℝ := dimForce p r * v * min 1 v

/-- Indicator of one dyadic shell `(u/2, u]` with `|v| ≤ 1`, weighted by `v`. -/
noncomputable def impShellFn (u r v : ℝ) : ℝ := if u/2 < r ∧ r ≤ u ∧ |v| ≤ 1 then v else 0

/-- Small tail indicator `r ≤ ρ`, `|v| ≤ 1`. -/
noncomputable def impTailS (ρ r v : ℝ) : ℝ := if r ≤ ρ ∧ |v| ≤ 1 then 1 else 0

/-- Large tail indicator `R < r`, `|v| ≤ 1`. -/
noncomputable def impTailB (R r v : ℝ) : ℝ := if R < r ∧ |v| ≤ 1 then 1 else 0

/-- The non-budget part of the pointwise decomposition, with `M` shells on each side of `1`. -/
noncomputable def impHb (p : StressParams) (M : ℕ) (r v : ℝ) : ℝ :=
  (∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) * impShellFn ((1/2:ℝ)^k) r v) +
  (∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) * impShellFn ((2:ℝ)^(k+1)) r v) +
  ProfileFamily.Cg * (p.lam * ((1/2:ℝ)^M)^(1-p.sigma)) * impTailS ((1/2:ℝ)^M) r v +
  ProfileFamily.Cg * (p.lam * ((2:ℝ)^M)^(-2:ℝ)) * impTailB ((2:ℝ)^M) r v

theorem impulse_pointwise (p : StressParams) (hlam : 0 ≤ p.lam) (hσ0 : 0 < p.sigma) (hs1 : p.sigma < 1) (M : ℕ)
    {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) :
    dimForce p r * v ≤ impWg p r v + impHb p M r v := by
  have hF : 0 ≤ dimForce p r := impulse_dimForce_nonneg p hlam r hr
  have hW : 0 ≤ impWg p r v := by
    unfold impWg
    exact mul_nonneg (mul_nonneg hF hv) (le_min zero_le_one hv)
  have hS1 : 0 ≤ ∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) * impShellFn ((1/2:ℝ)^k) r v :=
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (by positivity)
      (impulse_dimForce_nonneg p hlam _ (by positivity)))
      (by unfold impShellFn; split_ifs <;> linarith)
  have hS2 : 0 ≤ ∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) * impShellFn ((2:ℝ)^(k+1)) r v :=
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (by positivity)
      (impulse_dimForce_nonneg p hlam _ (by positivity)))
      (by unfold impShellFn; split_ifs <;> linarith)
  have hCg0 : (0:ℝ) ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
  have hT1 : 0 ≤ ProfileFamily.Cg * (p.lam * ((1/2:ℝ)^M)^(1-p.sigma)) * impTailS ((1/2:ℝ)^M) r v := by
    apply mul_nonneg (mul_nonneg hCg0 (mul_nonneg hlam (Real.rpow_nonneg (by positivity) _)))
    unfold impTailS; split_ifs <;> norm_num
  have hT2 : 0 ≤ ProfileFamily.Cg * (p.lam * ((2:ℝ)^M)^(-2:ℝ)) * impTailB ((2:ℝ)^M) r v := by
    apply mul_nonneg (mul_nonneg hCg0 (mul_nonneg hlam (Real.rpow_nonneg (by positivity) _)))
    unfold impTailB; split_ifs <;> norm_num
  unfold impHb
  by_cases hv1 : 1 < v
  · have habs : ¬ |v| ≤ 1 := by
      rw [abs_of_nonneg hv]; exact not_le.2 hv1
    have hmin : min 1 v = 1 := min_eq_left hv1.le
    simp only [impShellFn, impTailS, impTailB, habs, and_false, if_false, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add]
    unfold impWg
    rw [hmin, mul_one]
  · have hv1' : v ≤ 1 := not_lt.1 hv1
    have habs : |v| ≤ 1 := by rw [abs_of_nonneg hv]; exact hv1'
    have hFv : dimForce p r * v ≤ dimForce p r := mul_le_of_le_one_right hF hv1'
    by_cases hrρ : r ≤ (1/2:ℝ)^M
    · have h1 := impulse_dimForce_le_small p hlam hσ0 hs1 hr (by positivity) hrρ
      have hind : impTailS ((1/2:ℝ)^M) r v = 1 := by
        unfold impTailS; exact if_pos ⟨hrρ, habs⟩
      rw [hind]
      linarith
    · by_cases hr1 : r ≤ 1
      · obtain ⟨k, hk, hks1, hks2⟩ := cover_small_shells M r (not_le.1 hrρ) hr1
        have hpos : (0:ℝ) < (1/2:ℝ)^k := by positivity
        have hFr := impulse_dimForce_shell_le p hlam hσ0 hs1 hpos hks1 hks2
        have hterm : 4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) * impShellFn ((1/2:ℝ)^k) r v
            = 4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) * v := by
          unfold impShellFn; rw [if_pos ⟨hks1, hks2, habs⟩]
        have hsingle : 4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) * impShellFn ((1/2:ℝ)^k) r v ≤
            ∑ j ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^j) * impShellFn ((1/2:ℝ)^j) r v :=
          Finset.single_le_sum (f := fun j => 4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^j) * impShellFn ((1/2:ℝ)^j) r v)
            (fun j _ => mul_nonneg (mul_nonneg (by positivity)
              (impulse_dimForce_nonneg p hlam _ (by positivity)))
              (by unfold impShellFn; split_ifs <;> linarith)) (Finset.mem_range.2 hk)
        have h3 : dimForce p r * v ≤ 4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) * v :=
          mul_le_mul_of_nonneg_right hFr hv
        linarith
      · by_cases hrR : (2:ℝ)^M < r
        · have h1 := impulse_dimForce_le_large p hlam hσ0 hs1 (by positivity : (0:ℝ) < (2:ℝ)^M) hrR.le
          have hind : impTailB ((2:ℝ)^M) r v = 1 := by
            unfold impTailB; exact if_pos ⟨hrR, habs⟩
          rw [hind]
          linarith
        · have hr1' : 1 < r := not_le.1 hr1
          have hrR' : r ≤ (2:ℝ)^M := not_lt.1 hrR
          obtain ⟨k, hk, hks1, hks2⟩ := cover_large_shells M r hr1' hrR'
          have hpos : (0:ℝ) < (2:ℝ)^(k+1) := by positivity
          have hFr := impulse_dimForce_shell_le p hlam hσ0 hs1 hpos hks1 hks2
          have hterm : 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) * impShellFn ((2:ℝ)^(k+1)) r v
              = 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) * v := by
            unfold impShellFn; rw [if_pos ⟨hks1, hks2, habs⟩]
          have hsingle : 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) * impShellFn ((2:ℝ)^(k+1)) r v ≤
              ∑ j ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(j+1)) * impShellFn ((2:ℝ)^(j+1)) r v :=
            Finset.single_le_sum
              (f := fun j => 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(j+1)) * impShellFn ((2:ℝ)^(j+1)) r v)
              (fun j _ => mul_nonneg (mul_nonneg (by positivity)
                (impulse_dimForce_nonneg p hlam _ (by positivity)))
                (by unfold impShellFn; split_ifs <;> linarith)) (Finset.mem_range.2 hk)
          have h3 : dimForce p r * v ≤ 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) * v :=
            mul_le_mul_of_nonneg_right hFr hv
          linarith

/-- Pair sums are additive in the pair function. -/
theorem impulse_pairSum_add {n : ℕ} (a : StressPaths n) (f g : ℝ → ℝ → ℝ) (t : ℝ) :
    pressurePairSum a (fun r v => f r v + g r v) t =
      pressurePairSum a f t + pressurePairSum a g t := by
  unfold pressurePairSum
  simp only [Finset.sum_add_distrib]

/-- Pair sums commute with constant factors. -/
theorem impulse_pairSum_smul {n : ℕ} (a : StressPaths n) (c : ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) :
    pressurePairSum a (fun r v => c * f r v) t = c * pressurePairSum a f t := by
  unfold pressurePairSum
  simp only [Finset.mul_sum]

/-- Pair sums commute with finite sums of pair functions. -/
theorem impulse_pairSum_sum {n : ℕ} (a : StressPaths n) (s : Finset ℕ) (h : ℕ → ℝ → ℝ → ℝ)
    (t : ℝ) :
    pressurePairSum a (fun r v => ∑ k ∈ s, h k r v) t = ∑ k ∈ s, pressurePairSum a (h k) t := by
  unfold pressurePairSum
  calc ∑ i, ∑ j ∈ Finset.Ioi i, ∑ k ∈ s, h k (relR a t i j) ‖relV a t i j‖
      = ∑ i, ∑ k ∈ s, ∑ j ∈ Finset.Ioi i, h k (relR a t i j) ‖relV a t i j‖ :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k ∈ s, ∑ i, ∑ j ∈ Finset.Ioi i, h k (relR a t i j) ‖relV a t i j‖ := Finset.sum_comm

/-- The pair sum of `impHb` is a combination of the pair sums of its shell and tail pieces. -/
theorem impulse_pairSum_impHb {n : ℕ} (a : StressPaths n) (p : StressParams) (M : ℕ) (t : ℝ) :
    pressurePairSum a (impHb p M) t =
      (∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) * pressurePairSum a (impShellFn ((1/2:ℝ)^k)) t) +
      (∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) * pressurePairSum a (impShellFn ((2:ℝ)^(k+1))) t) +
      ProfileFamily.Cg * (p.lam * ((1/2:ℝ)^M)^(1-p.sigma)) * pressurePairSum a (impTailS ((1/2:ℝ)^M)) t +
      ProfileFamily.Cg * (p.lam * ((2:ℝ)^M)^(-2:ℝ)) * pressurePairSum a (impTailB ((2:ℝ)^M)) t := by
  have e : impHb p M = fun r v =>
      ((∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) * impShellFn ((1/2:ℝ)^k) r v) +
      (∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) * impShellFn ((2:ℝ)^(k+1)) r v) +
      ProfileFamily.Cg * (p.lam * ((1/2:ℝ)^M)^(1-p.sigma)) * impTailS ((1/2:ℝ)^M) r v +
      ProfileFamily.Cg * (p.lam * ((2:ℝ)^M)^(-2:ℝ)) * impTailB ((2:ℝ)^M) r v) := rfl
  rw [e, impulse_pairSum_add, impulse_pairSum_add, impulse_pairSum_add,
    impulse_pairSum_sum, impulse_pairSum_sum, impulse_pairSum_smul, impulse_pairSum_smul]
  simp only [impulse_pairSum_smul]

theorem impulse_rpow_pow (M : ℕ) (σ : ℝ) :
    ((1/2:ℝ)^M)^(1-σ) = ((1/2:ℝ)^(1-σ))^M := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((1/2:ℝ)^(1-σ)),
    ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- `√λ · log(2N) ≤ 2^{δ/2}/(δ/2)` when `λ ≤ N^{-δ}`. -/
theorem impulse_sqrt_logScale (N : ℕ) (δ lam : ℝ) (hN : 1 ≤ (N:ℝ)) (hδ : 0 < δ) (hl0 : 0 ≤ lam)
    (hl : lam ≤ (N:ℝ)^(-δ)) :
    Real.sqrt lam * logScale N ≤ (2:ℝ)^(δ/2) / (δ/2) := by
  have hN0 : (0:ℝ) < N := by linarith
  have hX0 : 0 < (N:ℝ)^(δ/2) := Real.rpow_pos_of_pos hN0 _
  have hX2 : ((N:ℝ)^(δ/2))^2 = (N:ℝ)^δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    push_cast
    ring
  have hNδ : (N:ℝ)^(-δ) * (N:ℝ)^δ = 1 := by
    rw [← Real.rpow_add hN0, neg_add_cancel, Real.rpow_zero]
  have hprod : (Real.sqrt lam * (N:ℝ)^(δ/2))^2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hl0, hX2]
    calc lam * (N:ℝ)^δ ≤ (N:ℝ)^(-δ) * (N:ℝ)^δ :=
          mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hN0.le _)
      _ = 1 := hNδ
  have hy0 : 0 ≤ Real.sqrt lam * (N:ℝ)^(δ/2) := mul_nonneg (Real.sqrt_nonneg _) hX0.le
  have hy : Real.sqrt lam * (N:ℝ)^(δ/2) ≤ 1 := by nlinarith
  have hlog : Real.log (2 * (N:ℝ)) ≤ (2 * (N:ℝ))^(δ/2) / (δ/2) :=
    Real.log_le_rpow_div (by positivity) (half_pos hδ)
  have hsplit : (2 * (N:ℝ))^(δ/2) = (2:ℝ)^(δ/2) * (N:ℝ)^(δ/2) :=
    Real.mul_rpow (by norm_num) hN0.le
  rw [hsplit] at hlog
  unfold logScale
  have hc : 0 ≤ (2:ℝ)^(δ/2) / (δ/2) :=
    div_nonneg (Real.rpow_nonneg (by norm_num) _) (half_pos hδ).le
  calc Real.sqrt lam * Real.log (2 * (N:ℝ))
      ≤ Real.sqrt lam * ((2:ℝ)^(δ/2) * (N:ℝ)^(δ/2) / (δ/2)) :=
        mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
    _ = (2:ℝ)^(δ/2) / (δ/2) * (Real.sqrt lam * (N:ℝ)^(δ/2)) := by ring
    _ ≤ (2:ℝ)^(δ/2) / (δ/2) * 1 := mul_le_mul_of_nonneg_left hy hc
    _ = (2:ℝ)^(δ/2) / (δ/2) := mul_one _

theorem impulse_F_sqrt (u F : ℝ) (hu : 0 < u) (hF : 0 < F) :
    F * Real.sqrt (u / F) = Real.sqrt (u * F) := by
  have e : u * F = (u / F) * F^2 := by field_simp
  rw [e, Real.sqrt_mul (div_nonneg hu.le hF.le), Real.sqrt_sq hF.le]
  ring

theorem impulse_shell_eq {n : ℕ} (a : StressPaths n) (u t : ℝ) :
    pressurePairSum a (impShellFn u) t =
      ∑ i, ∑ j ∈ Finset.Ioi i,
        (if u/2 < relR a t i j ∧ relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1 then ‖relV a t i j‖ else 0) := by
  simp only [pressurePairSum, impShellFn, abs_norm]

theorem impulse_pair_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (g : ℝ → ℝ → ℝ) (hg : Measurable (fun z : ℝ × ℝ => g z.1 z.2)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ r v, ‖g r v‖ ≤ A) : IntegrableOn (pressurePairSum a g) (Icc 0 p.T) :=
  pressure_pairSum_integrable p a ha p.T ⟨ha.valid.2.2.1, le_rfl⟩ g hg A hA hb

theorem impulse_shell_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (u : ℝ) : IntegrableOn (pressurePairSum a (impShellFn u)) (Icc 0 p.T) := by
  refine impulse_pair_integrable p a ha _ ?_ 1 zero_le_one ?_
  · have hset : MeasurableSet {z : ℝ × ℝ | u/2 < z.1 ∧ z.1 ≤ u ∧ |z.2| ≤ 1} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const))
    unfold impShellFn
    exact Measurable.ite hset measurable_snd measurable_const
  · intro r v
    unfold impShellFn
    split_ifs with h
    · rw [Real.norm_eq_abs]; exact h.2.2
    · simp

theorem impulse_tailS_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (ρ : ℝ) : IntegrableOn (pressurePairSum a (impTailS ρ)) (Icc 0 p.T) := by
  refine impulse_pair_integrable p a ha _ ?_ 1 zero_le_one ?_
  · have hset : MeasurableSet {z : ℝ × ℝ | z.1 ≤ ρ ∧ |z.2| ≤ 1} :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)
    unfold impTailS
    exact Measurable.ite hset measurable_const measurable_const
  · intro r v
    unfold impTailS
    split_ifs <;> simp

theorem impulse_tailB_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (R : ℝ) : IntegrableOn (pressurePairSum a (impTailB R)) (Icc 0 p.T) := by
  refine impulse_pair_integrable p a ha _ ?_ 1 zero_le_one ?_
  · have hset : MeasurableSet {z : ℝ × ℝ | R < z.1 ∧ |z.2| ≤ 1} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)
    unfold impTailB
    exact Measurable.ite hset measurable_const measurable_const
  · intro r v
    unfold impTailB
    split_ifs <;> simp

/-- A pair sum of a function with values in `[0,1]` is at most `n²` pointwise. -/
theorem impulse_pairSum_le_sq {n : ℕ} (a : StressPaths n) (g : ℝ → ℝ → ℝ)
    (hg0 : ∀ r v, 0 ≤ g r v) (hg1 : ∀ r v, g r v ≤ 1) (t : ℝ) :
    0 ≤ pressurePairSum a g t ∧ pressurePairSum a g t ≤ (n:ℝ)^2 := by
  constructor
  · unfold pressurePairSum
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hg0 _ _
  · unfold pressurePairSum
    have hrow : ∀ i : Fin n, ∑ j ∈ Finset.Ioi i, g (relR a t i j) ‖relV a t i j‖ ≤ (n:ℝ) := by
      intro i
      calc ∑ j ∈ Finset.Ioi i, g (relR a t i j) ‖relV a t i j‖
          ≤ ∑ j ∈ Finset.Ioi i, (1:ℝ) := Finset.sum_le_sum fun j _ => hg1 _ _
        _ ≤ ∑ _j : Fin n, (1:ℝ) := Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le_one
        _ = (n:ℝ) := by simp
    calc ∑ i, ∑ j ∈ Finset.Ioi i, g (relR a t i j) ‖relV a t i j‖
        ≤ ∑ _i : Fin n, (n:ℝ) := Finset.sum_le_sum fun i _ => hrow i
      _ = (n:ℝ)^2 := by simp [sq]

/-- Integral of a bounded `[0,1]`-valued pair sum over `[0,T]` is at most `T k²`. -/
theorem impulse_pair_int_le {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (g : ℝ → ℝ → ℝ) (hg0 : ∀ r v, 0 ≤ g r v) (hg1 : ∀ r v, g r v ≤ 1) :
    ∫ t in Icc 0 p.T, pressurePairSum a g t ≤ p.T * (p.k:ℝ)^2 := by
  have hnk : (n:ℝ) ≤ (p.k:ℝ) := by exact_mod_cast ha.count
  have hsq : (n:ℝ)^2 ≤ (p.k:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnk 2
  have hc : ∫ t in Icc 0 p.T, (p.k:ℝ)^2 = p.T * (p.k:ℝ)^2 := by
    rw [MeasureTheory.setIntegral_const]
    simp [Real.volume_real_Icc_of_le ha.valid.2.2.1]
  rw [← hc]
  exact integral_mono_of_nonneg
    (ae_of_all _ fun t => (impulse_pairSum_le_sq a g hg0 hg1 t).1)
    (integrableOn_const (by simp) (by simp))
    (ae_of_all _ fun t => (impulse_pairSum_le_sq a g hg0 hg1 t).2.trans hsq)

set_option maxHeartbeats 400000 in
/-- (G2) Full impulse bound: the total pair force integral over `[0,T]` is at most `C √λ k²`
when the stress action is at most `K k`. The constant depends only on `D, Δ, σ, B, K`. -/
theorem full_impulse_bound (D Delta sigma B K : ℝ) (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma)
    (hsigma' : sigma < 1) (hB : 0 ≤ B) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      stressJ p a p.T < ⊤ → stressJReal p a p.T ≤ K * p.k →
      (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖) ≤
        C * Real.sqrt p.lam * (p.k : ℝ) ^ 2 := by
  obtain ⟨Cw, hCw, N₀, hbud⟩ := stress_three_budgets D Delta sigma B hDelta hD hsigma hsigma' hB
  obtain ⟨Cs, hCs, hshell⟩ := shell_slow_bound sigma hsigma hsigma'
  obtain ⟨Cd, hCd, hdyad⟩ := dyadic_amp_sum sigma hsigma hsigma'
  have hL0 : 0 ≤ (2:ℝ)^(Delta/2) / (Delta/2) :=
    div_nonneg (Real.rpow_nonneg (by norm_num) _) (half_pos hDelta).le
  have hCg1 : (1:ℝ) ≤ ProfileFamily.Cg := ProfileFamily.one_le
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le hCg1
  refine ⟨ProfileFamily.Cg * (Cw * ((2:ℝ)^(Delta/2) / (Delta/2)) * K^2) + 4 * ProfileFamily.Cg ^ 2 * (Cs * Cd * K^2) + 2 * ProfileFamily.Cg, ?_, N₀, ?_⟩
  · have h1 : 0 ≤ Cw * ((2:ℝ)^(Delta/2) / (Delta/2)) * K^2 :=
      mul_nonneg (mul_nonneg hCw.le hL0) (sq_nonneg K)
    positivity
  intro n p a hfix hN ha hJfin hJK
  have hfix2 := hfix
  obtain ⟨hpD, hpDel, hpσ, hpB⟩ := hfix
  obtain ⟨hN2, hk1, hT0, hD0, hδ0, hσ0, hσ1, hlam0, hB0, hkT, hkl⟩ := ha.valid
  have hlam : 0 ≤ p.lam := hlam0.le
  have hJ0 : 0 ≤ stressJReal p a p.T := by
    unfold stressJReal; exact ENNReal.toReal_nonneg
  have hJsq : (stressJReal p a p.T)^2 ≤ (K * p.k)^2 := pow_le_pow_left₀ hJ0 hJK 2
  have hkR : (1:ℝ) ≤ p.k := by exact_mod_cast hk1
  have hNR : (1:ℝ) ≤ (p.N:ℝ) := by exact_mod_cast (by omega : 1 ≤ p.N)
  have hNδ : (p.N:ℝ)^(-p.delta) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNR (by linarith)
  have hlamN : p.lam ≤ (p.N:ℝ)^(-p.delta) := by nlinarith
  have hsqrt_le : Real.sqrt p.lam * logScale p.N ≤ (2:ℝ)^(p.delta/2) / (p.delta/2) :=
    impulse_sqrt_logScale p.N p.delta p.lam hNR hδ0 hlam hlamN
  rw [hpDel] at hsqrt_le
  have hsq : Real.sqrt p.lam * Real.sqrt p.lam = p.lam := Real.mul_self_sqrt hlam
  have hsqrt0 : 0 ≤ Real.sqrt p.lam := Real.sqrt_nonneg _
  have hL0' : 0 ≤ (2:ℝ)^(Delta/2) / (Delta/2) := hL0
  -- Budget term
  have hbW := (hbud p a hfix2 hN ha p.T ⟨hT0, le_rfl⟩).2.1
  have hWbound : budgetW p a p.T ≤
      ProfileFamily.Cg * (Cw * ((2:ℝ)^(Delta/2) / (Delta/2)) * Real.sqrt p.lam * (K * p.k)^2) := by
    have e : Cw * logScale p.N * p.lam * (stressJReal p a p.T)^2 =
        Cw * (Real.sqrt p.lam * logScale p.N) * Real.sqrt p.lam * (stressJReal p a p.T)^2 := by
      linear_combination (-(Cw * logScale p.N * (stressJReal p a p.T)^2)) * hsq
    have h1 : Cw * (Real.sqrt p.lam * logScale p.N) * Real.sqrt p.lam * (stressJReal p a p.T)^2 ≤
        Cw * ((2:ℝ)^(Delta/2) / (Delta/2)) * Real.sqrt p.lam * (stressJReal p a p.T)^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hCw.le) hsqrt0)
        (sq_nonneg _)
    have h2 : Cw * ((2:ℝ)^(Delta/2) / (Delta/2)) * Real.sqrt p.lam * (stressJReal p a p.T)^2 ≤
        Cw * ((2:ℝ)^(Delta/2) / (Delta/2)) * Real.sqrt p.lam * (K * p.k)^2 :=
      mul_le_mul_of_nonneg_left hJsq (mul_nonneg (mul_nonneg hCw.le hL0') hsqrt0)
    have hX : budgetW p a p.T ≤ Cw * ((2:ℝ)^(Delta/2) / (Delta/2)) * Real.sqrt p.lam * (K * p.k)^2 := by
      linarith [hbW, e, h1, h2]
    refine hX.trans ?_
    have hX0 : 0 ≤ Cw * ((2:ℝ)^(Delta/2) / (Delta/2)) * Real.sqrt p.lam * (K * p.k)^2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hCw.le hL0') hsqrt0) (sq_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.2 hCg1) hX0]
  -- Shell terms, one dyadic shell at a time
  have hterm : ∀ u : ℝ, 0 < u →
      4 * ProfileFamily.Cg ^ 2 * dimForce p u * (∫ t in Icc 0 p.T, pressurePairSum a (impShellFn u) t) ≤
        4 * ProfileFamily.Cg ^ 2 * Cs * (stressJReal p a p.T)^2 * Real.sqrt (u * dimForce p u) := by
    intro u hu
    have hF : 0 < dimForce p u := dimForce_pos hσ0 hσ1 hlam0 hu
    have h := hshell p a hpσ ha p.T ⟨hT0, le_rfl⟩ hJfin u hu
    have hI : (∫ t in Icc 0 p.T, pressurePairSum a (impShellFn u) t) =
        ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
          (if u/2 < relR a t i j ∧ relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1 then ‖relV a t i j‖ else 0) :=
      integral_congr_ae (ae_of_all _ fun t => impulse_shell_eq a u t)
    have h' : (∫ t in Icc 0 p.T, pressurePairSum a (impShellFn u) t) ≤
        Cs * (stressJReal p a p.T)^2 * Real.sqrt (u / dimForce p u) := by
      rw [hI]; exact h
    calc 4 * ProfileFamily.Cg ^ 2 * dimForce p u * (∫ t in Icc 0 p.T, pressurePairSum a (impShellFn u) t)
        ≤ 4 * ProfileFamily.Cg ^ 2 * dimForce p u * (Cs * (stressJReal p a p.T)^2 * Real.sqrt (u / dimForce p u)) :=
          mul_le_mul_of_nonneg_left h' (by positivity)
      _ = 4 * ProfileFamily.Cg ^ 2 * Cs * (stressJReal p a p.T)^2 * (dimForce p u * Real.sqrt (u / dimForce p u)) := by ring
      _ = 4 * ProfileFamily.Cg ^ 2 * Cs * (stressJReal p a p.T)^2 * Real.sqrt (u * dimForce p u) := by
          rw [impulse_F_sqrt u _ hu hF]
  -- Tail index
  obtain ⟨M, hM1, hM2⟩ := impulse_tail_M p.sigma (p.T * Real.sqrt p.lam) hσ0 hσ1
    (mul_nonneg hT0 hsqrt0)
  have hM1' : p.T * Real.sqrt p.lam * ((1/2:ℝ)^M)^(1-p.sigma) ≤ 1 := by
    rw [impulse_rpow_pow]; exact hM1
  have hM2' : p.T * Real.sqrt p.lam * ((2:ℝ)^M)^(-2:ℝ) ≤ 1 := hM2
  -- Tail integrals
  have hTS := impulse_pair_int_le p a ha (impTailS ((1/2:ℝ)^M))
    (fun r v => by unfold impTailS; split_ifs <;> norm_num)
    (fun r v => by unfold impTailS; split_ifs <;> norm_num)
  have hTB := impulse_pair_int_le p a ha (impTailB ((2:ℝ)^M))
    (fun r v => by unfold impTailB; split_ifs <;> norm_num)
    (fun r v => by unfold impTailB; split_ifs <;> norm_num)
  have hcS : 0 ≤ p.lam * ((1/2:ℝ)^M)^(1-p.sigma) :=
    mul_nonneg hlam (Real.rpow_nonneg (by positivity) _)
  have hcB : 0 ≤ p.lam * ((2:ℝ)^M)^(-2:ℝ) :=
    mul_nonneg hlam (Real.rpow_nonneg (by positivity) _)
  have htS : p.lam * ((1/2:ℝ)^M)^(1-p.sigma) *
      (∫ t in Icc 0 p.T, pressurePairSum a (impTailS ((1/2:ℝ)^M)) t) ≤
        Real.sqrt p.lam * (p.k:ℝ)^2 := by
    calc p.lam * ((1/2:ℝ)^M)^(1-p.sigma) *
          (∫ t in Icc 0 p.T, pressurePairSum a (impTailS ((1/2:ℝ)^M)) t)
        ≤ p.lam * ((1/2:ℝ)^M)^(1-p.sigma) * (p.T * (p.k:ℝ)^2) :=
          mul_le_mul_of_nonneg_left hTS hcS
      _ = Real.sqrt p.lam * (p.k:ℝ)^2 * (p.T * Real.sqrt p.lam * ((1/2:ℝ)^M)^(1-p.sigma)) := by
          linear_combination (-(((1/2:ℝ)^M)^(1-p.sigma) * p.T * (p.k:ℝ)^2)) * hsq
      _ ≤ Real.sqrt p.lam * (p.k:ℝ)^2 * 1 :=
          mul_le_mul_of_nonneg_left hM1' (by positivity)
      _ = Real.sqrt p.lam * (p.k:ℝ)^2 := mul_one _
  have htB : p.lam * ((2:ℝ)^M)^(-2:ℝ) *
      (∫ t in Icc 0 p.T, pressurePairSum a (impTailB ((2:ℝ)^M)) t) ≤
        Real.sqrt p.lam * (p.k:ℝ)^2 := by
    calc p.lam * ((2:ℝ)^M)^(-2:ℝ) *
          (∫ t in Icc 0 p.T, pressurePairSum a (impTailB ((2:ℝ)^M)) t)
        ≤ p.lam * ((2:ℝ)^M)^(-2:ℝ) * (p.T * (p.k:ℝ)^2) :=
          mul_le_mul_of_nonneg_left hTB hcB
      _ = Real.sqrt p.lam * (p.k:ℝ)^2 * (p.T * Real.sqrt p.lam * ((2:ℝ)^M)^(-2:ℝ)) := by
          linear_combination (-(((2:ℝ)^M)^(-2:ℝ) * p.T * (p.k:ℝ)^2)) * hsq
      _ ≤ Real.sqrt p.lam * (p.k:ℝ)^2 * 1 :=
          mul_le_mul_of_nonneg_left hM2' (by positivity)
      _ = Real.sqrt p.lam * (p.k:ℝ)^2 := mul_one _
  have htS' : ProfileFamily.Cg * (p.lam * ((1/2:ℝ)^M)^(1-p.sigma)) *
      (∫ t in Icc 0 p.T, pressurePairSum a (impTailS ((1/2:ℝ)^M)) t) ≤
        ProfileFamily.Cg * (Real.sqrt p.lam * (p.k:ℝ)^2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htS hCg.le
  have htB' : ProfileFamily.Cg * (p.lam * ((2:ℝ)^M)^(-2:ℝ)) *
      (∫ t in Icc 0 p.T, pressurePairSum a (impTailB ((2:ℝ)^M)) t) ≤
        ProfileFamily.Cg * (Real.sqrt p.lam * (p.k:ℝ)^2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htB hCg.le
  -- Pointwise decomposition of the pair force
  have hpt : ∀ t, pressurePairSum a (fun r v => dimForce p r * v) t ≤
      pressurePairSum a (impWg p) t + pressurePairSum a (impHb p M) t := by
    intro t
    simp only [pressurePairSum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    exact impulse_pointwise p hlam hσ0 hσ1 M (norm_nonneg _) (norm_nonneg _)
  have hfnn : ∀ t, 0 ≤ pressurePairSum a (fun r v => dimForce p r * v) t := by
    intro t
    unfold pressurePairSum
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (impulse_dimForce_nonneg p hlam _ (norm_nonneg _)) (norm_nonneg _)
  have hWint : IntegrableOn (pressurePairSum a (impWg p)) (Icc 0 p.T) :=
    (StressRest.budget_integrable p a ha).1
  have hWeq : budgetW p a p.T = ∫ t in Icc 0 p.T, pressurePairSum a (impWg p) t := rfl
  -- Integrability of the non-budget part
  have I1 : IntegrableOn (fun t => ∑ k ∈ Finset.range M,
      4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) * pressurePairSum a (impShellFn ((1/2:ℝ)^k)) t) (Icc 0 p.T) :=
    integrable_finsetSum _ fun k _ => Integrable.const_mul (impulse_shell_integrable p a ha _) _
  have I2 : IntegrableOn (fun t => ∑ k ∈ Finset.range M,
      4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) * pressurePairSum a (impShellFn ((2:ℝ)^(k+1))) t) (Icc 0 p.T) :=
    integrable_finsetSum _ fun k _ => Integrable.const_mul (impulse_shell_integrable p a ha _) _
  have I3 : IntegrableOn (fun t => ProfileFamily.Cg * (p.lam * ((1/2:ℝ)^M)^(1-p.sigma)) *
      pressurePairSum a (impTailS ((1/2:ℝ)^M)) t) (Icc 0 p.T) :=
    Integrable.const_mul (impulse_tailS_integrable p a ha _) _
  have I4 : IntegrableOn (fun t => ProfileFamily.Cg * (p.lam * ((2:ℝ)^M)^(-2:ℝ)) *
      pressurePairSum a (impTailB ((2:ℝ)^M)) t) (Icc 0 p.T) :=
    Integrable.const_mul (impulse_tailB_integrable p a ha _) _
  have hHbInt : IntegrableOn (pressurePairSum a (impHb p M)) (Icc 0 p.T) := by
    have e : (pressurePairSum a (impHb p M)) = fun t => (∑ k ∈ Finset.range M,
        4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) * pressurePairSum a (impShellFn ((1/2:ℝ)^k)) t) +
        (∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) *
          pressurePairSum a (impShellFn ((2:ℝ)^(k+1))) t) +
        ProfileFamily.Cg * (p.lam * ((1/2:ℝ)^M)^(1-p.sigma)) * pressurePairSum a (impTailS ((1/2:ℝ)^M)) t +
        ProfileFamily.Cg * (p.lam * ((2:ℝ)^M)^(-2:ℝ)) * pressurePairSum a (impTailB ((2:ℝ)^M)) t := by
      funext t
      exact impulse_pairSum_impHb a p M t
    rw [e]
    exact ((I1.add I2).add I3).add I4
  -- The integral of the non-budget part
  have hHbEq : (∫ t in Icc 0 p.T, pressurePairSum a (impHb p M) t) =
      (∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) *
        (∫ t in Icc 0 p.T, pressurePairSum a (impShellFn ((1/2:ℝ)^k)) t)) +
      (∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) *
        (∫ t in Icc 0 p.T, pressurePairSum a (impShellFn ((2:ℝ)^(k+1))) t)) +
      ProfileFamily.Cg * (p.lam * ((1/2:ℝ)^M)^(1-p.sigma)) *
        (∫ t in Icc 0 p.T, pressurePairSum a (impTailS ((1/2:ℝ)^M)) t) +
      ProfileFamily.Cg * (p.lam * ((2:ℝ)^M)^(-2:ℝ)) *
        (∫ t in Icc 0 p.T, pressurePairSum a (impTailB ((2:ℝ)^M)) t) := by
    simp only [impulse_pairSum_impHb]
    have J12 : IntegrableOn (fun t => (∑ k ∈ Finset.range M,
        4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) * pressurePairSum a (impShellFn ((1/2:ℝ)^k)) t) +
        (∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) *
          pressurePairSum a (impShellFn ((2:ℝ)^(k+1))) t)) (Icc 0 p.T) := I1.add I2
    have J123 : IntegrableOn (fun t => (∑ k ∈ Finset.range M,
        4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) * pressurePairSum a (impShellFn ((1/2:ℝ)^k)) t) +
        (∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) *
          pressurePairSum a (impShellFn ((2:ℝ)^(k+1))) t) +
        ProfileFamily.Cg * (p.lam * ((1/2:ℝ)^M)^(1-p.sigma)) * pressurePairSum a (impTailS ((1/2:ℝ)^M)) t) (Icc 0 p.T) :=
      J12.add I3
    rw [integral_add J123 I4, integral_add J12 I3, integral_add I1 I2]
    rw [integral_finsetSum (Finset.range M)
      (f := fun k t => 4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) * pressurePairSum a (impShellFn ((1/2:ℝ)^k)) t)
      (fun k _ => Integrable.const_mul (impulse_shell_integrable p a ha _) _)]
    rw [integral_finsetSum (Finset.range M)
      (f := fun k t => 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) * pressurePairSum a (impShellFn ((2:ℝ)^(k+1))) t)
      (fun k _ => Integrable.const_mul (impulse_shell_integrable p a ha _) _)]
    simp only [integral_const_mul]
  -- Shell sums
  have hS1 : (∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((1/2:ℝ)^k) *
        (∫ t in Icc 0 p.T, pressurePairSum a (impShellFn ((1/2:ℝ)^k)) t)) ≤
      4 * ProfileFamily.Cg ^ 2 * Cs * (stressJReal p a p.T)^2 *
        ∑ k ∈ Finset.range M, Real.sqrt ((1/2:ℝ)^k * dimForce p ((1/2:ℝ)^k)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hterm _ (by positivity)
  have hS2 : (∑ k ∈ Finset.range M, 4 * ProfileFamily.Cg ^ 2 * dimForce p ((2:ℝ)^(k+1)) *
        (∫ t in Icc 0 p.T, pressurePairSum a (impShellFn ((2:ℝ)^(k+1))) t)) ≤
      4 * ProfileFamily.Cg ^ 2 * Cs * (stressJReal p a p.T)^2 *
        ∑ k ∈ Finset.range M, Real.sqrt ((2:ℝ)^(k+1) * dimForce p ((2:ℝ)^(k+1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hterm _ (by positivity)
  have hdy := hdyad p hpσ hlam M
  have hJc : 0 ≤ 4 * ProfileFamily.Cg ^ 2 * Cs * (stressJReal p a p.T)^2 := by positivity
  have hSsum : 4 * ProfileFamily.Cg ^ 2 * Cs * (stressJReal p a p.T)^2 *
        (∑ k ∈ Finset.range M, Real.sqrt ((1/2:ℝ)^k * dimForce p ((1/2:ℝ)^k))) +
      4 * ProfileFamily.Cg ^ 2 * Cs * (stressJReal p a p.T)^2 *
        (∑ k ∈ Finset.range M, Real.sqrt ((2:ℝ)^(k+1) * dimForce p ((2:ℝ)^(k+1)))) ≤
      4 * ProfileFamily.Cg ^ 2 * Cs * (K * p.k)^2 * (Cd * Real.sqrt p.lam) := by
    have h1 : 4 * ProfileFamily.Cg ^ 2 * Cs * (stressJReal p a p.T)^2 *
        (∑ k ∈ Finset.range M, Real.sqrt ((1/2:ℝ)^k * dimForce p ((1/2:ℝ)^k)) +
          ∑ k ∈ Finset.range M, Real.sqrt ((2:ℝ)^(k+1) * dimForce p ((2:ℝ)^(k+1)))) ≤
        4 * ProfileFamily.Cg ^ 2 * Cs * (stressJReal p a p.T)^2 * (Cd * Real.sqrt p.lam) :=
      mul_le_mul_of_nonneg_left hdy hJc
    have h2 : 4 * ProfileFamily.Cg ^ 2 * Cs * (stressJReal p a p.T)^2 * (Cd * Real.sqrt p.lam) ≤
        4 * ProfileFamily.Cg ^ 2 * Cs * (K * p.k)^2 * (Cd * Real.sqrt p.lam) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJsq (by positivity))
        (mul_nonneg hCd.le hsqrt0)
    nlinarith [h1, h2]
  -- Assembly
  have hWeq' : budgetW p a p.T ≤ ProfileFamily.Cg * (Cw * ((2:ℝ)^(Delta/2) / (Delta/2)) * Real.sqrt p.lam * (K * p.k)^2) :=
    hWbound
  have hA := integral_mono_of_nonneg
    (f := fun t => pressurePairSum a (fun r v => dimForce p r * v) t)
    (g := fun t => pressurePairSum a (impWg p) t + pressurePairSum a (impHb p M) t)
    (ae_of_all _ fun t => hfnn t) (hWint.add hHbInt) (ae_of_all _ hpt)
  rw [integral_add hWint hHbInt] at hA
  have hfin : ProfileFamily.Cg * (Cw * ((2:ℝ)^(Delta/2) / (Delta/2)) * Real.sqrt p.lam * (K * p.k)^2) +
      4 * ProfileFamily.Cg ^ 2 * Cs * (K * p.k)^2 * (Cd * Real.sqrt p.lam) + 2 * (ProfileFamily.Cg * (Real.sqrt p.lam * (p.k:ℝ)^2)) =
      (ProfileFamily.Cg * (Cw * ((2:ℝ)^(Delta/2) / (Delta/2)) * K^2) + 4 * ProfileFamily.Cg ^ 2 * (Cs * Cd * K^2) + 2 * ProfileFamily.Cg) * Real.sqrt p.lam * (p.k:ℝ)^2 := by
    ring
  have hfinal : (∫ t in Icc 0 p.T, pressurePairSum a (fun r v => dimForce p r * v) t) ≤
      (ProfileFamily.Cg * (Cw * ((2:ℝ)^(Delta/2) / (Delta/2)) * K^2) + 4 * ProfileFamily.Cg ^ 2 * (Cs * Cd * K^2) + 2 * ProfileFamily.Cg) * Real.sqrt p.lam * (p.k:ℝ)^2 := by
    rw [← hfin]
    linarith [hA, hWbound, hWeq, hHbEq, hS1, hS2, hSsum, htS', htB']
  -- match the statement's integrand
  have hstmt : (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖) =
      ∫ t in Icc 0 p.T, pressurePairSum a (fun r v => dimForce p r * v) t := rfl
  rw [hstmt]
  exact hfinal

end RepulsiveChaos
