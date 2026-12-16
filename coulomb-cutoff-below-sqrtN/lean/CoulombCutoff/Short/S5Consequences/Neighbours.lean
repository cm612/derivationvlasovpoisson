module

public import CoulombCutoff.Short.S5Consequences.Transfer
public import CoulombCutoff.Short.S2Log.Bounds
public import CoulombCutoff.Short.S3Product.Parameter
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-!
# Remark 6, first half: neighbours and the sum `∑_{i<j} H_ij ≲ N² r³`

Realises the estimate "Under the product law `E ∑_{i<j} H_ij ≲ N² r³` by `eq:bounds`. With
parameter `A` all velocities are `O_A(p)` and each particle has `O_A(N r³ + p)` neighbours by
Bernstein. Since `p³ = o(N² ε³)`, `eq:disjoint` gives `∑_{i<j} H_ij ≲_A N² r³` with parameter
`A`. The same expectation bound follows for the actual particles by transfer, using
Cauchy-Schwarz and `|V_i(t)| ≤ |V_i(0)| + C_T ε⁻²` on the exception" (rev4 L768-781, R4.5.2,
Q12; node A.S5.6).

Lean form: `pairH`, `pairSum` define `H_ij = (1 + |v_i| + |v_j|) 1_{|x_i - x_j| ≤ 2r}` and
`∑_{i<j} H_ij`; `velocity_param_le`, `neighbour_count_param_le`, `neighbour_sum_param_le` are the
three product-law statements with parameter `A` (`ParamExceptional`), in the order of the proof;
`neighbour_sum_le` is the expectation bound for the interacting particles at a fixed time.
Routes: Bernstein (A.I6.1, `bernstein_sum_le_param`) for the velocities (exponential moment of
`f_t`) and for the neighbour counts (conditional on the row centre); `disjoint_tuples_bound`
(A.S3.1) with `r = 2` for the pair sum, with `p³ = N^{21/50} = o(N² ε³) = N^{47/100}`;
A.S5.1 and the deterministic bound `|V_i(t)| ≤ |V_i(0)| + C_T ε⁻²` for the transfer.
Differs from the paper: for all `r ∈ [ε, 1]` simultaneously with one exceptional set per `r`
(the statement is for each fixed `r`); `N₀`, `C_A` depend on `A, c', C` only; the expectation is
a `lintegral`; the field/decay bounds are the bundle `VPBounds` (`eq:bounds`, A.S2.1).

Main declarations: `pairH`, `pairSum`, `velocity_param_le`, `neighbour_count_param_le`,
`neighbour_sum_param_le`, `neighbour_sum_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `H_ij = (1 + |v_i| + |v_j|) 1_{|x_i - x_j| ≤ 2r}` (rev4 L772; A.S5.6). -/
noncomputable def pairH {N : ℕ} (r : ℝ) (Z : Config N) (i j : Fin N) : ℝ :=
  (1 + ‖(Z i).2‖ + ‖(Z j).2‖) * if ‖(Z i).1 - (Z j).1‖ ≤ 2 * r then 1 else 0

/-- `∑_{i<j} H_ij` (rev4 L773; A.S5.6). -/
noncomputable def pairSum {N : ℕ} (r : ℝ) (Z : Config N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, pairH r Z i j

/-- Velocities are `O_A(p)` with parameter `A` under the product law (Bernstein; A.S5.6). -/
theorem velocity_param_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), VPBounds ω f t c' C →
        ParamExceptional A N (vlasovMeasure f t) {Z | ∃ i, C_A * pScale N < ‖(Z i).2‖} := by
  intro ω A hA
  set K : ℝ := Real.log (max C 1) with hK
  have hK0 : 0 ≤ K := Real.log_nonneg (le_max_right _ _)
  refine ⟨1, (A + 8 + K) / c', ?_⟩
  intro N hN f t hb
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hp1 := one_le_pScale hN
  have hlog := log_le_eight_mul_pScale hN
  set R := (A + 8 + K) / c' * pScale N with hR
  have hset : {Z : Config N | ∃ i, R < ‖(Z i).2‖} = ⋃ i : Fin N,
      (fun Z : Config N => Z i) ⁻¹' {z : Phase | R < ‖z.2‖} := by
    ext Z; simp
  unfold ParamExceptional
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have hone : ∀ i : Fin N, Measure.pi (fun _ : Fin N => vlasovMeasure f t)
      ((fun Z : Config N => Z i) ⁻¹' {z : Phase | R < ‖z.2‖}) =
      vlasovMeasure f t {z | R < ‖z.2‖} := by
    intro i
    have := vlasovMeasure_isProbability hb
    exact (measurePreserving_eval (fun _ : Fin N => vlasovMeasure f t) i).measure_preimage
      (measurableSet_lt measurable_const measurable_snd.norm).nullMeasurableSet
  simp only [hone]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul' le_rfl (vlasovMeasure_vel_tail_le hb hc' R)).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hNpos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hCK : C ≤ Real.exp K := by
    rw [hK, Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))]; exact le_max_left _ _
  have hNe : (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log hNpos).symm
  have hcR : c' * R = (A + 8 + K) * pScale N := by rw [hR]; field_simp
  have hexp : (N : ℝ) * (Real.exp (-(c' * R)) * Real.exp K) ≤ Real.exp (-(A * pScale N)) := by
    rw [hNe, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hcR]
    nlinarith [mul_nonneg hK0 (sub_nonneg.2 hp1)]
  calc (N : ℝ) * (Real.exp (-(c' * R)) * C) ≤ N * (Real.exp (-(c' * R)) * Real.exp K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCK (Real.exp_pos _).le) hNpos.le
    _ ≤ _ := hexp

/-- Each particle has `O_A(N r³ + p)` neighbours within `2r`, with parameter `A`, for
`r ∈ [ε, 1]` (Bernstein conditionally on the row centre; A.S5.6). -/
theorem neighbour_count_param_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), VPBounds ω f t c' C →
        ∀ r ∈ Set.Icc (shortCutoff N) 1,
          ParamExceptional A N (vlasovMeasure f t)
            {Z | ∃ i : Fin N, C_A * ((N : ℝ) * r ^ 3 + pScale N) <
              ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ ≤ 2 * r)).card : ℝ)} := by
  intro ω A hA
  obtain ⟨Mb, hMb, hball⟩ := ball_mass_le (C := C) hc'
  refine ⟨1, 16 * Mb + 2 * A + 16, ?_⟩
  intro N hN f t hb r hr
  have := vlasovMeasure_isProbability hb
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hp1 := one_le_pScale hN
  have hlog := log_le_eight_mul_pScale hN
  have hr0 : 0 ≤ r := (shortCutoff_pos hN).le.trans hr.1
  set h : Phase → Phase → ℝ := fun z z' => if ‖z.1 - z'.1‖ ≤ 2 * r then 1 else 0 with hhdef
  have hh : Measurable (Function.uncurry h) := by
    have hs : MeasurableSet {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r} :=
      (isClosed_le (by fun_prop) continuous_const).measurableSet
    exact Measurable.ite hs measurable_const measurable_const
  have h0 : ∀ z z', h z z' ∈ Set.Icc (0 : ℝ) 1 := fun z z' => by
    simp only [hhdef]; split_ifs <;> norm_num
  have hCm : ∀ z, (N : ℝ) * ∫ z', h z z' ∂(vlasovMeasure f t) ≤ N * (Mb * (2 * r) ^ 3) := by
    intro z
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (hball ω f t hb z.1 (2 * r) (by positivity)))
      hNpos.le
    refine integral_congr_ae (ae_of_all _ fun z' => ?_)
    have hd : dist z'.1 z.1 = ‖z.1 - z'.1‖ := by rw [dist_eq_norm, norm_sub_rev]
    by_cases hc : ‖z.1 - z'.1‖ ≤ 2 * r
    · simp [hhdef, hc, Metric.mem_closedBall, hd]
    · simp [hhdef, hc, Metric.mem_closedBall, hd]
  have key := pi_row_union_nonneg (vlasovMeasure f t) hN h hh 1 one_pos h0 _ hCm
    (A * pScale N) (by nlinarith)
  unfold ParamExceptional
  refine le_trans (measure_mono fun Z hZ => ?_) key
  obtain ⟨i, hi⟩ := hZ
  refine ⟨i, ?_⟩
  have hcard : ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ ≤ 2 * r)).card : ℝ)
      = ∑ k ∈ Finset.univ.erase i, h (Z i) (Z k) := by
    rw [Finset.card_filter, Nat.cast_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [hhdef, ne_eq, not_true_eq_false, false_and, ite_false, Nat.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    by_cases hc : ‖(Z i).1 - (Z k).1‖ ≤ 2 * r <;> simp [hki, hc]
  rw [hcard] at hi
  refine le_trans ?_ hi.le
  have hr3 : 0 ≤ (N : ℝ) * r ^ 3 := by positivity
  nlinarith [mul_nonneg hMb hr3]

/-- **Remark 6 (a), product law with parameter `A`** (rev4 L773-777; A.S5.6): for
`r ∈ [ε, 1]`, `∑_{i<j} H_ij ≤ C_A N² r³` outside a set of mass `≤ e^{-A p}`. -/
theorem neighbour_sum_param_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), VPBounds ω f t c' C →
        ∀ r ∈ Set.Icc (shortCutoff N) 1,
          ParamExceptional A N (vlasovMeasure f t)
            {Z | C_A * ((N : ℝ) ^ 2 * r ^ 3) < pairSum r Z} := by
  sorry

/-- **Remark 6 (a), interacting particles** (rev4 L777-780; A.S5.6): for `r ∈ [ε, 1]` and
`t ∈ [0, T]`, `E ∑_{i<j} H_ij(Z(t)) ≲_T N² r³`, with `C` depending only on `ω, T, c, M, B`. -/
theorem neighbour_sum_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
          ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ r ∈ Set.Icc (shortCutoff N) 1,
            ∫⁻ Z₀, ENNReal.ofReal (pairSum r (Φ t Z₀)) ∂(initialLaw fin N) ≤
              ENNReal.ofReal (C * ((N : ℝ) ^ 2 * r ^ 3)) := by
  sorry

end CoulombCutoff
