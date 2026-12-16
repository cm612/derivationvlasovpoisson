module

public import CoulombCutoff.Short.S5Consequences.Transfer
public import CoulombCutoff.Short.S2Log.Bounds
public import CoulombCutoff.Short.S3Product.Parameter
public import CoulombCutoff.Short.S2Log.Velocities
public import CoulombCutoff.Short.S2Log.Bootstrap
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

/-- Under a product law, `E[G(Z_a) 1_{|x_a - x_b| ≤ ρ}] ≤ β ∫ G` for `a ≠ b`, if every
spatial ball of radius `ρ` has mass `≤ β`. -/
theorem lintegral_pi_ball_le (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ} {a b : Fin N}
    (hab : a ≠ b) {ρ : ℝ} {β : ENNReal}
    (hB : ∀ x : Pos, ∫⁻ z', ENNReal.ofReal (if ‖x - z'.1‖ ≤ ρ then 1 else 0) ∂μ ≤ β)
    (G : Phase → ENNReal) (hG : Measurable G) :
    ∫⁻ Z, G (Z a) * ENNReal.ofReal (if ‖(Z a).1 - (Z b).1‖ ≤ ρ then 1 else 0)
        ∂Measure.pi (fun _ : Fin N => μ) ≤ β * ∫⁻ z, G z ∂μ := by
  set g : Phase → (Fin N → Phase) → ENNReal := fun z Z =>
    G z * ENNReal.ofReal (if ‖z.1 - (Z b).1‖ ≤ ρ then 1 else 0) with hgdef
  have hgm : Measurable (Function.uncurry g) := by
    have hs : MeasurableSet {q : Phase × (Fin N → Phase) | ‖q.1.1 - (q.2 b).1‖ ≤ ρ} :=
      (isClosed_le (by fun_prop) continuous_const).measurableSet
    exact (hG.comp measurable_fst).mul
      (Measurable.ite hs measurable_const measurable_const).ennreal_ofReal
  have e := lintegral_pi_centre μ a g hgm
  simp only [hgdef] at e
  rw [e]
  have hin : ∀ z, ∫⁻ Z, G z * ENNReal.ofReal
      (if ‖z.1 - (Function.update Z a z b).1‖ ≤ ρ then 1 else 0) ∂Measure.pi (fun _ : Fin N => μ)
      ≤ G z * β := by
    intro z
    have hba : b ≠ a := hab.symm
    simp only [Function.update_of_ne hba]
    have hm : Measurable fun w : Phase => ENNReal.ofReal (if ‖z.1 - w.1‖ ≤ ρ then 1 else 0) :=
      (Measurable.ite ((isClosed_le (by fun_prop) continuous_const).measurableSet)
        measurable_const measurable_const).ennreal_ofReal
    have hm' : Measurable fun Z : Fin N → Phase =>
        ENNReal.ofReal (if ‖z.1 - (Z b).1‖ ≤ ρ then 1 else 0) := hm.comp (measurable_pi_apply b)
    rw [lintegral_const_mul _ hm',
      lintegral_pi_eval μ b (fun w => ENNReal.ofReal (if ‖z.1 - w.1‖ ≤ ρ then 1 else 0)) hm]
    exact mul_le_mul_right (hB z.1) _
  calc ∫⁻ z, ∫⁻ Z, G z * ENNReal.ofReal
        (if ‖z.1 - (Function.update Z a z b).1‖ ≤ ρ then 1 else 0) ∂Measure.pi (fun _ : Fin N => μ) ∂μ
      ≤ ∫⁻ z, G z * β ∂μ := lintegral_mono hin
    _ = β * ∫⁻ z, G z ∂μ := by rw [lintegral_mul_const _ hG, mul_comm]

/-- The velocity moment `∫ |v| dμ_t ≤ |C| / c'` (from the exponential moment of `eq:bounds`). -/
theorem lintegral_norm_vel_le {ω : ℝ} {f : ℝ → Phase → ℝ} {t c' C : ℝ}
    (hb : VPBounds ω f t c' C) (hc' : 0 < c') :
    ∫⁻ z, ENNReal.ofReal ‖z.2‖ ∂(vlasovMeasure f t) ≤ ENNReal.ofReal (|C| / c') := by
  unfold vlasovMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hb.continuous_f.measurable.ennreal_ofReal
    (measurable_snd.norm.ennreal_ofReal)]
  calc _ ≤ ∫⁻ z, ENNReal.ofReal c'⁻¹ * ENNReal.ofReal (Real.exp (c' * ‖z.2‖) * f t z) := by
        refine lintegral_mono fun z => ?_
        simp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (hb.pos z).le, ← ENNReal.ofReal_mul (inv_nonneg.2 hc'.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : c' * ‖z.2‖ ≤ Real.exp (c' * ‖z.2‖) := by
          linarith [Real.add_one_le_exp (c' * ‖z.2‖)]
        have h2 : ‖z.2‖ ≤ c'⁻¹ * Real.exp (c' * ‖z.2‖) := by
          rw [le_inv_mul_iff₀ hc']; exact h1
        have hf := (hb.pos z).le
        nlinarith
    _ = ENNReal.ofReal c'⁻¹ * ∫⁻ z, ENNReal.ofReal (Real.exp (c' * ‖z.2‖) * f t z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c'⁻¹ * ENNReal.ofReal C := mul_le_mul_right hb.exp_moment _
    _ ≤ ENNReal.ofReal (|C| / c') := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc'.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (le_abs_self C) (inv_nonneg.2 hc'.le)

/-- Ball masses under `μ_t` in `lintegral` form. -/
theorem lintegral_ball_ind_le {c' C : ℝ} (hc' : 0 < c') :
    ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ), VPBounds ω f t c' C →
      ∀ (x : Pos) (ρ : ℝ), 0 ≤ ρ →
        ∫⁻ z', ENNReal.ofReal (if ‖x - z'.1‖ ≤ ρ then 1 else 0) ∂(vlasovMeasure f t) ≤
          ENNReal.ofReal (Mb * ρ ^ 3) := by
  obtain ⟨Mb, hMb, hball⟩ := ball_mass_le (C := C) hc'
  refine ⟨Mb, hMb, fun ω f t hb x ρ hρ => ?_⟩
  have := vlasovMeasure_isProbability hb
  have hm : Measurable fun w : Phase => (if ‖x - w.1‖ ≤ ρ then (1 : ℝ) else 0) :=
    Measurable.ite ((isClosed_le (by fun_prop) continuous_const).measurableSet)
      measurable_const measurable_const
  have hint : Integrable (fun w : Phase => (if ‖x - w.1‖ ≤ ρ then (1 : ℝ) else 0))
      (vlasovMeasure f t) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun w => by split_ifs <;> simp)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w => by
    show (0 : ℝ) ≤ if ‖x - w.1‖ ≤ ρ then 1 else 0
    split_ifs <;> simp)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (hball ω f t hb x ρ hρ))
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have hd : dist w.1 x = ‖x - w.1‖ := by rw [dist_eq_norm, norm_sub_rev]
  by_cases hc : ‖x - w.1‖ ≤ ρ
  · simp [hc, Metric.mem_closedBall, hd]
  · simp [hc, Metric.mem_closedBall, hd]

/-- Incident sum over ordered pairs containing `i`, for a symmetric non-negative `F`. -/
theorem tuple2_incident_le {N : ℕ} (F : Fin N → Fin N → ℝ) (h0 : ∀ a b, 0 ≤ F a b)
    (hs : ∀ a b, F a b = F b a) (i : Fin N) :
    ∑ T ∈ (tuples N 2).filter (fun I => ∃ a, I a = i), F (T 0) (T 1) ≤
      2 * ∑ b ∈ Finset.univ.erase i, F i b := by
  classical
  rw [Finset.sum_filter]
  have e1 : ∀ T : Fin 2 → Fin N, (if ∃ a, T a = i then F (T 0) (T 1) else 0) =
      (fun a b => if a = i ∨ b = i then F a b else 0) (T 0) (T 1) := by
    intro T; simp only [Fin.exists_fin_two]
  rw [Finset.sum_congr rfl (fun T _ => e1 T),
    sum_tuples_two (fun a b => if a = i ∨ b = i then F a b else 0)]
  have hle : ∀ a, ∀ b ∈ Finset.univ.erase a, (if a = i ∨ b = i then F a b else 0) ≤
      (if a = i then F a b else 0) + (if b = i then F a b else 0) := by
    intro a b _
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb, h0]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum (hle a)).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]
  have t1 : ∑ a, ∑ b ∈ Finset.univ.erase a, (if a = i then F a b else 0) =
      ∑ b ∈ Finset.univ.erase i, F i b := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro a _ hai; simp [hai]
  have t2 : ∑ a, ∑ b ∈ Finset.univ.erase a, (if b = i then F a b else 0) =
      ∑ b ∈ Finset.univ.erase i, F i b := by
    have : ∀ a, ∑ b ∈ Finset.univ.erase a, (if b = i then F a b else 0) =
        if a ∈ Finset.univ.erase i then F i a else 0 := by
      intro a
      rw [Finset.sum_ite_eq']
      by_cases hai : a = i
      · subst hai; simp
      · simp [hai, Ne.symm hai, hs a i]
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_ite_mem, Finset.univ_inter]
  rw [t1, t2]; ring

/-- **Remark 6 (a), product law with parameter `A`** (rev4 L773-777; A.S5.6): for
`r ∈ [ε, 1]`, `∑_{i<j} H_ij ≤ C_A N² r³` outside a set of mass `≤ e^{-A p}`. -/
theorem neighbour_sum_param_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), VPBounds ω f t c' C →
        ∀ r ∈ Set.Icc (shortCutoff N) 1,
          ParamExceptional A N (vlasovMeasure f t)
            {Z | C_A * ((N : ℝ) ^ 2 * r ^ 3) < pairSum r Z} := by
  intro ω A hA
  obtain ⟨N₁, Cv, hv⟩ := velocity_param_le c' C hc' ω (A + 1) (by linarith)
  obtain ⟨N₂, Cn, hn⟩ := neighbour_count_param_le c' C hc' ω (A + 1) (by linarith)
  obtain ⟨Mb, hMb, hB⟩ := lintegral_ball_ind_le (C := C) hc'
  set q : ℝ := |C| / c' with hq
  have hq0 : 0 ≤ q := by positivity
  set E₂ : ℝ := 8 * Mb * (1 + 2 * q) with hE₂
  have hE₂0 : 0 ≤ E₂ := by positivity
  set C_A : ℝ := 2 * Real.exp 1 * E₂ + 1 with hCA
  have hCA1 : 1 ≤ C_A := by
    have : 0 ≤ 2 * Real.exp 1 * E₂ := by positivity
    linarith
  set K : ℝ := 8 * (A + 2) * (1 + 2 * |Cv|) * |Cn| with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ A + 2 := by linarith
    positivity
  have hev : ∀ᶠ N : ℕ in Filter.atTop, max (2 * K) 2 ≤ (N : ℝ) ^ (1 / 20 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (max N₁ N₂) (max N₃ 1), C_A, ?_⟩
  intro N hN f t hb r hr
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN1' : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have := vlasovMeasure_isProbability hb
  set μ := vlasovMeasure f t with hμ
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  have hx0 : (0 : ℝ) < N := by linarith
  have hp1 : 1 ≤ pScale N := one_le_pScale hN1'
  have hgrow := hN₃ N hN3
  have hε := shortCutoff_pos hN1'
  have hr0 : 0 < r := hε.trans_le hr.1
  -- rpow facts
  have hpx : pScale N = (N : ℝ) ^ (7 / 50 : ℝ) := rfl
  have hp2 : pScale N ^ 2 = (N : ℝ) ^ (14 / 50 : ℝ) := by
    rw [hpx, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hp3 : pScale N ^ 3 = (N : ℝ) ^ (21 / 50 : ℝ) := by
    rw [hpx, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hε3 : (N : ℝ) ^ 2 * shortCutoff N ^ 3 = (N : ℝ) ^ (47 / 100 : ℝ) := by
    unfold shortCutoff
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hx0.le, ← Real.rpow_natCast (N : ℝ) 2,
      ← Real.rpow_add hx0]; norm_num
  have hpge : (N : ℝ) ^ (1 / 20 : ℝ) ≤ pScale N :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have h2K : 2 * K ≤ (N : ℝ) ^ (1 / 20 : ℝ) := (le_max_left _ _).trans hgrow
  have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := (le_max_right _ _).trans hgrow
  have hga : 2 * K * pScale N ^ 2 ≤ N := by
    calc 2 * K * pScale N ^ 2 ≤ (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (14 / 50 : ℝ) := by
          rw [hp2]; exact mul_le_mul_of_nonneg_right h2K (by positivity)
      _ = (N : ℝ) ^ (33 / 100 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = N := Real.rpow_one _
  have hgb : 2 * K * pScale N ^ 3 ≤ (N : ℝ) ^ 2 * r ^ 3 := by
    calc 2 * K * pScale N ^ 3 ≤ (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (21 / 50 : ℝ) := by
          rw [hp3]; exact mul_le_mul_of_nonneg_right h2K (by positivity)
      _ = (N : ℝ) ^ 2 * shortCutoff N ^ 3 := by rw [hε3, ← Real.rpow_add hx0]; norm_num
      _ ≤ (N : ℝ) ^ 2 * r ^ 3 := by gcongr; exact hr.1
  -- the kernel
  set hk : Phase → Phase → ℝ := fun z z' =>
    (1 + ‖z.2‖ + ‖z'.2‖) * if ‖z.1 - z'.1‖ ≤ 2 * r then 1 else 0 with hkdef
  have hind0 : ∀ z z' : Phase, 0 ≤ (if ‖z.1 - z'.1‖ ≤ 2 * r then (1 : ℝ) else 0) := fun z z' => by
    split_ifs <;> norm_num
  have hk0 : ∀ z z', 0 ≤ hk z z' := fun z z' => mul_nonneg (by positivity) (hind0 z z')
  have hind_symm : ∀ z z' : Phase, (if ‖z.1 - z'.1‖ ≤ 2 * r then (1 : ℝ) else 0) =
      if ‖z'.1 - z.1‖ ≤ 2 * r then 1 else 0 := fun z z' => by rw [norm_sub_rev]
  have hk_symm : ∀ z z', hk z z' = hk z' z := fun z z' => by
    simp only [hkdef]; rw [hind_symm]; ring
  have hindm : Measurable fun q : Phase × Phase =>
      (if ‖q.1.1 - q.2.1‖ ≤ 2 * r then (1 : ℝ) else 0) :=
    Measurable.ite ((isClosed_le (by fun_prop) continuous_const).measurableSet)
      measurable_const measurable_const
  have hkm : Measurable (Function.uncurry hk) :=
    (by fun_prop : Measurable fun q : Phase × Phase => 1 + ‖q.1.2‖ + ‖q.2.2‖).mul hindm
  obtain ⟨Kf, hKfdef⟩ : ∃ Kf : (Fin 2 → Fin N) → (Fin 2 → Phase) → ℝ,
      Kf = fun _ y => hk (y 0) (y 1) := ⟨_, rfl⟩
  have hKm : ∀ I, Measurable (Kf I) := by
    intro I
    have hp : Measurable fun y : Fin 2 → Phase => (y 0, y 1) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have := hkm.comp hp
    rw [hKfdef]; exact this
  have hK0 : ∀ I y, 0 ≤ Kf I y := fun I y => by rw [hKfdef]; exact hk0 _ _
  -- the number of blocks
  set n : ℕ := ⌈(A + 1) * pScale N⌉₊ with hndef
  have hnge : (A + 1) * pScale N ≤ n := Nat.le_ceil _
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ (A + 1) * pScale N :=
      one_le_mul_of_one_le_of_one_le (by linarith) hp1
    have : (1 : ℝ) ≤ n := le_trans h1 hnge
    exact_mod_cast this
  have hnle : (n : ℝ) ≤ (A + 2) * pScale N := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (A + 1) * pScale N by positivity)
    have e : (A + 2) * pScale N = (A + 1) * pScale N + pScale N := by ring
    rw [e]; linarith
  set u : ℝ := C_A * ((N : ℝ) ^ 2 * r ^ 3) with hudef
  have hu : 0 < u := by positivity
  -- expectation
  have hpair : ∀ a b : Fin N, a ≠ b →
      ∫⁻ Z, ENNReal.ofReal (hk (Z a) (Z b)) ∂Measure.pi (fun _ : Fin N => μ) ≤
        ENNReal.ofReal (r ^ 3 * E₂) := by
    intro a b hab
    have hB' : ∀ x : Pos, ∫⁻ z', ENNReal.ofReal (if ‖x - z'.1‖ ≤ 2 * r then 1 else 0) ∂μ ≤
        ENNReal.ofReal (Mb * (2 * r) ^ 3) := fun x => hB ω f t hb x (2 * r) (by positivity)
    have hsplit : ∀ Z : Fin N → Phase, ENNReal.ofReal (hk (Z a) (Z b)) =
        ENNReal.ofReal (1 + ‖(Z a).2‖) *
            ENNReal.ofReal (if ‖(Z a).1 - (Z b).1‖ ≤ 2 * r then 1 else 0) +
          ENNReal.ofReal ‖(Z b).2‖ *
            ENNReal.ofReal (if ‖(Z b).1 - (Z a).1‖ ≤ 2 * r then 1 else 0) := by
      intro Z
      rw [hind_symm (Z b) (Z a), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hind0 _ _))
          (mul_nonneg (norm_nonneg _) (hind0 _ _))]
      congr 1; simp only [hkdef]; ring
    simp_rw [hsplit]
    have hm1 : Measurable fun Z : Fin N → Phase => ENNReal.ofReal (1 + ‖(Z a).2‖) *
        ENNReal.ofReal (if ‖(Z a).1 - (Z b).1‖ ≤ 2 * r then 1 else 0) := by
      have : Measurable fun Z : Fin N → Phase => (Z a, Z b) :=
        (measurable_pi_apply a).prodMk (measurable_pi_apply b)
      exact ((by fun_prop : Measurable fun Z : Fin N → Phase => 1 + ‖(Z a).2‖).ennreal_ofReal).mul
        (hindm.comp this).ennreal_ofReal
    rw [lintegral_add_left hm1]
    have hG1 : Measurable fun z : Phase => ENNReal.ofReal (1 + ‖z.2‖) := by fun_prop
    have hG2 : Measurable fun z : Phase => ENNReal.ofReal ‖z.2‖ := by fun_prop
    have i1 := lintegral_pi_ball_le μ hab hB' _ hG1
    have i2 := lintegral_pi_ball_le μ hab.symm hB' _ hG2
    have hv1 : ∫⁻ z, ENNReal.ofReal ‖z.2‖ ∂μ ≤ ENNReal.ofReal q := lintegral_norm_vel_le hb hc'
    have hv2 : ∫⁻ z, ENNReal.ofReal (1 + ‖z.2‖) ∂μ ≤ ENNReal.ofReal (1 + q) := by
      have e : ∀ z : Phase, ENNReal.ofReal (1 + ‖z.2‖) = 1 + ENNReal.ofReal ‖z.2‖ := fun z => by
        rw [ENNReal.ofReal_add zero_le_one (norm_nonneg _), ENNReal.ofReal_one]
      simp_rw [e]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        ENNReal.ofReal_add zero_le_one hq0, ENNReal.ofReal_one]
      exact add_le_add le_rfl hv1
    calc _ ≤ ENNReal.ofReal (Mb * (2 * r) ^ 3) * ENNReal.ofReal (1 + q) +
          ENNReal.ofReal (Mb * (2 * r) ^ 3) * ENNReal.ofReal q :=
          add_le_add (i1.trans (mul_le_mul_right hv2 _)) (i2.trans (mul_le_mul_right hv1 _))
      _ = ENNReal.ofReal (r ^ 3 * E₂) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; simp only [hE₂]; ring
  have hE : ∑ I ∈ tuples N 2, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
      ∂Measure.pi (fun _ : Fin N => μ) ≤ ENNReal.ofReal ((N : ℝ) ^ 2 * r ^ 3 * E₂) := by
    calc _ ≤ ∑ _I ∈ tuples N 2, ENNReal.ofReal (r ^ 3 * E₂) := by
          refine Finset.sum_le_sum fun I hI => ?_
          have hinj : Function.Injective I := (Finset.mem_filter.1 hI).2
          rw [hKfdef]
          exact hpair (I 0) (I 1) (fun h => by simpa using hinj h)
      _ = ((tuples N 2).card : ENNReal) * ENNReal.ofReal (r ^ 3 * E₂) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N ^ 2 : ℕ) : ENNReal) * ENNReal.ofReal (r ^ 3 * E₂) := by
          gcongr
          calc (tuples N 2).card ≤ (Finset.univ : Finset (Fin 2 → Fin N)).card :=
                Finset.card_filter_le _ _
            _ = N ^ 2 := by simp
      _ = _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; ring
  have hratio : 2 * ((N : ℝ) ^ 2 * r ^ 3 * E₂) ≤ Real.exp (-1) * u := by
    have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have hX : 0 ≤ (N : ℝ) ^ 2 * r ^ 3 := by positivity
    have e : Real.exp (-1) * u = 2 * ((N : ℝ) ^ 2 * r ^ 3 * E₂) +
        Real.exp (-1) * ((N : ℝ) ^ 2 * r ^ 3) := by
      simp only [hudef, hCA]; linear_combination (2 * E₂ * ((N : ℝ) ^ 2 * r ^ 3)) * he
    have : 0 ≤ Real.exp (-1) * ((N : ℝ) ^ 2 * r ^ 3) := mul_nonneg (Real.exp_pos _).le hX
    linarith
  have key := exp_event_le μ (r := 2) (by norm_num) Kf hKm hK0 n hn1 u hu _ hE hratio
  -- the inclusion
  set S1 : Set (Config N) := {Z | ∃ i, Cv * pScale N < ‖(Z i).2‖} with hS1
  set S2 : Set (Config N) := {Z | ∃ i : Fin N, Cn * ((N : ℝ) * r ^ 3 + pScale N) <
      ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ ≤ 2 * r)).card : ℝ)}
    with hS2
  set S3 : Set (Config N) := {Z | u ≤ ∑ I ∈ tuples N 2, (fun _ _ => (1 : ℝ)) I Z *
      Kf I (fun a => Z (I a)) ∧ ∀ i : Fin N, 2 * ((2 : ℕ) : ℝ) * n *
        (∑ I ∈ (tuples N 2).filter (fun I => ∃ a, I a = i),
          (fun _ _ => (1 : ℝ)) I Z * Kf I (fun a => Z (I a))) ≤ u} with hS3
  have hsub : {Z : Config N | C_A * ((N : ℝ) ^ 2 * r ^ 3) < pairSum r Z} ⊆ S1 ∪ S2 ∪ S3 := by
    intro Z hZ
    by_cases h1 : Z ∈ S1
    · exact Or.inl (Or.inl h1)
    by_cases h2 : Z ∈ S2
    · exact Or.inl (Or.inr h2)
    right
    simp only [hS1, hS2, Set.mem_ofPred_eq, not_exists, not_lt] at h1 h2
    have hvel : ∀ i, ‖(Z i).2‖ ≤ |Cv| * pScale N := fun i =>
      (h1 i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have htot : ∑ I ∈ tuples N 2, (fun _ _ => (1 : ℝ)) I Z * Kf I (fun a => Z (I a)) =
        ∑ a, ∑ b ∈ Finset.univ.erase a, hk (Z a) (Z b) := by
      simp only [one_mul, hKfdef]
      exact sum_tuples_two (fun a b => hk (Z a) (Z b))
    refine ⟨?_, fun i => ?_⟩
    · rw [htot]
      have hZ' : u < pairSum r Z := hZ
      refine hZ'.le.trans ?_
      unfold pairSum pairH
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun b _ _ => hk0 _ _
      intro b hb
      exact Finset.mem_erase.2 ⟨(Finset.mem_Ioi.1 hb).ne', Finset.mem_univ _⟩
    · have hinc : ∑ I ∈ (tuples N 2).filter (fun I => ∃ a, I a = i),
          (fun _ _ => (1 : ℝ)) I Z * Kf I (fun a => Z (I a)) ≤
          2 * ∑ b ∈ Finset.univ.erase i, hk (Z i) (Z b) := by
        simp only [one_mul, hKfdef]
        exact tuple2_incident_le (fun a b => hk (Z a) (Z b)) (fun a b => hk0 _ _)
          (fun a b => hk_symm _ _) i
      have hrow : ∑ b ∈ Finset.univ.erase i, hk (Z i) (Z b) ≤
          (1 + 2 * |Cv| * pScale N) * (|Cn| * ((N : ℝ) * r ^ 3 + pScale N)) := by
        have hcard : ((Finset.univ.filter
            (fun j : Fin N => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ ≤ 2 * r)).card : ℝ)
            = ∑ k ∈ Finset.univ.erase i, (if ‖(Z i).1 - (Z k).1‖ ≤ 2 * r then (1 : ℝ) else 0) := by
          rw [Finset.card_filter, Nat.cast_sum]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [ne_eq, not_true_eq_false, false_and, ite_false, Nat.cast_zero, zero_add]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k ≠ i := Finset.ne_of_mem_erase hk
          by_cases hc : ‖(Z i).1 - (Z k).1‖ ≤ 2 * r <;> simp [hki, hc]
        calc ∑ b ∈ Finset.univ.erase i, hk (Z i) (Z b)
            ≤ ∑ b ∈ Finset.univ.erase i, (1 + 2 * |Cv| * pScale N) *
                (if ‖(Z i).1 - (Z b).1‖ ≤ 2 * r then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun b _ => ?_
              simp only [hkdef]
              refine mul_le_mul_of_nonneg_right ?_ (hind0 _ _)
              linarith [hvel i, hvel b]
          _ = (1 + 2 * |Cv| * pScale N) * ((Finset.univ.filter
                (fun j : Fin N => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ ≤ 2 * r)).card : ℝ) := by
              rw [hcard, Finset.mul_sum]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ((h2 i).trans ?_) (by positivity)
              exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have hS : 0 ≤ ∑ I ∈ (tuples N 2).filter (fun I => ∃ a, I a = i),
          (fun _ _ => (1 : ℝ)) I Z * Kf I (fun a => Z (I a)) :=
        Finset.sum_nonneg fun I _ => by simp only [one_mul]; exact hK0 _ _
      -- arithmetic
      have hX : 0 ≤ (N : ℝ) * r ^ 3 := by positivity
      have hp0 : 0 ≤ pScale N := by linarith
      have hA2 : 0 ≤ A + 2 := by linarith
      have hc1 : 1 + 2 * |Cv| * pScale N ≤ (1 + 2 * |Cv|) * pScale N := by
        have e : (1 + 2 * |Cv|) * pScale N = pScale N + 2 * |Cv| * pScale N := by ring
        rw [e]; linarith
      have hbig : 2 * ((2 : ℕ) : ℝ) * n * (2 * ((1 + 2 * |Cv| * pScale N) *
          (|Cn| * ((N : ℝ) * r ^ 3 + pScale N)))) ≤
          K * pScale N ^ 2 * ((N : ℝ) * r ^ 3 + pScale N) := by
        have e1 : (n : ℝ) * (1 + 2 * |Cv| * pScale N) ≤ (A + 2) * pScale N *
            ((1 + 2 * |Cv|) * pScale N) :=
          mul_le_mul hnle hc1 (by positivity) (by positivity)
        have hY : 0 ≤ |Cn| * ((N : ℝ) * r ^ 3 + pScale N) := by positivity
        have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e1 hY)
          (show (0 : ℝ) ≤ 8 by norm_num)
        have e3 : 2 * ((2 : ℕ) : ℝ) * n * (2 * ((1 + 2 * |Cv| * pScale N) *
            (|Cn| * ((N : ℝ) * r ^ 3 + pScale N)))) =
            8 * ((n : ℝ) * (1 + 2 * |Cv| * pScale N) * (|Cn| * ((N : ℝ) * r ^ 3 + pScale N))) := by
          push_cast; ring
        have e4 : K * pScale N ^ 2 * ((N : ℝ) * r ^ 3 + pScale N) =
            8 * ((A + 2) * pScale N * ((1 + 2 * |Cv|) * pScale N) *
              (|Cn| * ((N : ℝ) * r ^ 3 + pScale N))) := by
          simp only [hK]; ring
        rw [e3, e4]; exact e2
      have hfin : K * pScale N ^ 2 * ((N : ℝ) * r ^ 3 + pScale N) ≤ u := by
        have ha : 2 * (K * pScale N ^ 2 * ((N : ℝ) * r ^ 3)) ≤ (N : ℝ) ^ 2 * r ^ 3 := by
          have h := mul_le_mul_of_nonneg_right hga hX
          have e : (N : ℝ) * ((N : ℝ) * r ^ 3) = (N : ℝ) ^ 2 * r ^ 3 := by ring
          have e' : 2 * K * pScale N ^ 2 * ((N : ℝ) * r ^ 3) =
              2 * (K * pScale N ^ 2 * ((N : ℝ) * r ^ 3)) := by ring
          linarith
        have hb' : 2 * (K * pScale N ^ 2 * pScale N) ≤ (N : ℝ) ^ 2 * r ^ 3 := by
          have : 2 * (K * pScale N ^ 2 * pScale N) = 2 * K * pScale N ^ 3 := by ring
          rw [this]; exact hgb
        have hY : 0 ≤ (N : ℝ) ^ 2 * r ^ 3 := by positivity
        have e : K * pScale N ^ 2 * ((N : ℝ) * r ^ 3 + pScale N) =
            K * pScale N ^ 2 * ((N : ℝ) * r ^ 3) + K * pScale N ^ 2 * pScale N := by ring
        have hu' : (N : ℝ) ^ 2 * r ^ 3 ≤ u := by
          simp only [hudef]; exact le_mul_of_one_le_left hY hCA1
        rw [e]; linarith
      calc _ ≤ 2 * ((2 : ℕ) : ℝ) * n * (2 * ((1 + 2 * |Cv| * pScale N) *
              (|Cn| * ((N : ℝ) * r ^ 3 + pScale N)))) := by
            refine mul_le_mul_of_nonneg_left (hinc.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left hrow (by norm_num)
        _ ≤ _ := hbig.trans hfin
  -- the measures
  unfold ParamExceptional
  have m1 : Measure.pi (fun _ : Fin N => μ) S1 ≤
      ENNReal.ofReal (Real.exp (-((A + 1) * pScale N))) := hv N hN1 f t hb
  have m2 : Measure.pi (fun _ : Fin N => μ) S2 ≤
      ENNReal.ofReal (Real.exp (-((A + 1) * pScale N))) := hn N hN2 f t hb r hr
  have m3 : Measure.pi (fun _ : Fin N => μ) S3 ≤
      ENNReal.ofReal (Real.exp (-((A + 1) * pScale N))) :=
    key.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith)))
  calc Measure.pi (fun _ : Fin N => μ) {Z | C_A * ((N : ℝ) ^ 2 * r ^ 3) < pairSum r Z}
      ≤ Measure.pi (fun _ : Fin N => μ) (S1 ∪ S2 ∪ S3) := measure_mono hsub
    _ ≤ Measure.pi (fun _ : Fin N => μ) S1 + Measure.pi (fun _ : Fin N => μ) S2 +
          Measure.pi (fun _ : Fin N => μ) S3 :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (3 * Real.exp (-((A + 1) * pScale N))) := by
        refine (add_le_add (add_le_add m1 m2) m3).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (Real.exp (-(A * pScale N))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hp2' : 2 ≤ pScale N := h2.trans hpge
        have h3 : 3 ≤ Real.exp (pScale N) := by
          linarith [Real.add_one_le_exp (pScale N)]
        have e : Real.exp (-((A + 1) * pScale N)) * Real.exp (pScale N) =
            Real.exp (-(A * pScale N)) := by rw [← Real.exp_add]; ring_nf
        have hpos := Real.exp_pos (-((A + 1) * pScale N))
        have h4 := mul_le_mul_of_nonneg_left h3 hpos.le
        rw [e] at h4
        linarith

/-- `0 ≤ H_ij`. -/
lemma pairH_nonneg {N : ℕ} (r : ℝ) (Z : Config N) (i j : Fin N) : 0 ≤ pairH r Z i j := by
  unfold pairH; split_ifs <;> positivity

/-- `0 ≤ ∑_{i<j} H_ij`. -/
lemma pairSum_nonneg {N : ℕ} (r : ℝ) (Z : Config N) : 0 ≤ pairSum r Z :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pairH_nonneg r Z i j

/-- Crude bound `∑_{i<j} H_ij ≤ N² (1 + 2 ∑_k |v_k|)`. -/
lemma pairSum_le_crude {N : ℕ} (r : ℝ) (Z : Config N) :
    pairSum r Z ≤ (N : ℝ) ^ 2 * (1 + 2 * ∑ k, ‖(Z k).2‖) := by
  have hs0 : 0 ≤ ∑ k, ‖(Z k).2‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hW : 0 ≤ 1 + 2 * ∑ k, ‖(Z k).2‖ := by linarith
  have hH : ∀ i j, pairH r Z i j ≤ 1 + 2 * ∑ k, ‖(Z k).2‖ := by
    intro i j
    have hi : ‖(Z i).2‖ ≤ ∑ k, ‖(Z k).2‖ :=
      Finset.single_le_sum (f := fun k => ‖(Z k).2‖) (fun k _ => norm_nonneg _) (Finset.mem_univ i)
    have hj : ‖(Z j).2‖ ≤ ∑ k, ‖(Z k).2‖ :=
      Finset.single_le_sum (f := fun k => ‖(Z k).2‖) (fun k _ => norm_nonneg _) (Finset.mem_univ j)
    unfold pairH
    split_ifs
    · rw [mul_one]; linarith
    · rw [mul_zero]; exact hW
  calc pairSum r Z ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 + 2 * ∑ k, ‖(Z k).2‖) := by
        unfold pairSum
        refine Finset.sum_le_sum fun i _ => ?_
        calc ∑ j ∈ Finset.Ioi i, pairH r Z i j ≤ ∑ _j ∈ Finset.Ioi i, (1 + 2 * ∑ k, ‖(Z k).2‖) :=
              Finset.sum_le_sum fun j _ => hH i j
          _ ≤ ∑ _j : Fin N, (1 + 2 * ∑ k, ‖(Z k).2‖) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hW)
    _ = (N : ℝ) ^ 2 * (1 + 2 * ∑ k, ‖(Z k).2‖) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `∑_{i<j} H_ij` is measurable. -/
lemma measurable_pairSum {N : ℕ} (r : ℝ) : Measurable (pairSum (N := N) r) := by
  have hv : ∀ k : Fin N, Measurable (fun Z : Config N => ‖(Z k).2‖) := fun k =>
    (measurable_snd.comp (measurable_pi_apply k)).norm
  have hx : ∀ k : Fin N, Measurable (fun Z : Config N => (Z k).1) := fun k =>
    measurable_fst.comp (measurable_pi_apply k)
  have hH : ∀ i j : Fin N, Measurable (fun Z : Config N => pairH r Z i j) := by
    intro i j
    unfold pairH
    refine ((measurable_const.add (hv i)).add (hv j)).mul ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le ((hx i).sub (hx j)).norm measurable_const
  unfold pairSum
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hH i j

/-- Velocities grow at most linearly: `|V_i(t)| ≤ |V_i(0)| + t ε⁻²`, `ε⁻² = N^{51/50}`
(rev4 L780; A.S5.6). -/
lemma norm_vel_flow_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {N : ℕ} (hN : 1 ≤ N)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ)
    (Z₀ : Config N) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    ‖(Φ t Z₀ i).2‖ ≤ ‖(Z₀ i).2‖ + t * (N : ℝ) ^ ((51 : ℝ) / 50) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hderiv : ∀ s, HasDerivAt (fun s => (Φ s Z₀ i).2)
      (particleForce (maxCutoffKernel ω (shortCutoff N)) (Φ s Z₀) i) s := by
    intro s
    have h1 := hΦ.deriv Z₀ s
    have h2 : HasDerivAt (fun s => Φ s Z₀ i) (particleField (maxCutoffKernel ω (shortCutoff N))
        (Φ s Z₀) i) s := (hasDerivAt_pi.1 h1) i
    exact (HasFDerivAt.comp_hasDerivAt s (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt h2 : _)
  have hlip : ‖(Φ t Z₀ i).2 - (Φ 0 Z₀ i).2‖ ≤ (shortCutoff N ^ 2)⁻¹ * ‖t - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => (Φ s Z₀ i).2)
      (f' := fun s => particleForce (maxCutoffKernel ω (shortCutoff N)) (Φ s Z₀) i)
      (C := (shortCutoff N ^ 2)⁻¹) (s := Set.Icc (0 : ℝ) t)
      (fun s _ => (hderiv s).hasDerivWithinAt)
      (fun s _ => norm_particleForce_le hω hN _ i) (convex_Icc _ _)
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  rw [hΦ.zero] at hlip
  have hε2 : (shortCutoff N ^ 2)⁻¹ = (N : ℝ) ^ ((51 : ℝ) / 50) := by
    unfold shortCutoff
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_neg (by positivity)]
    norm_num
  have h3 : ‖(Φ t Z₀ i).2‖ ≤ ‖(Z₀ i).2‖ + ‖(Φ t Z₀ i).2 - (Z₀ i).2‖ := by
    have := norm_le_insert' ((Φ t Z₀ i).2) ((Z₀ i).2)
    simpa [add_comm] using this
  rw [hε2, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht] at hlip
  linarith

/-- Second velocity moment of a short datum: `∫ |v|² f_in ≤ 2 M / c²` (from `e^x ≥ x²/2`). -/
lemma lintegral_initial_vel_sq_le {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin) :
    ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂initialMeasure fin ≤ ENNReal.ofReal (2 / c ^ 2 * M) := by
  have hmeas : Measurable fin := h.contDiff.continuous.measurable
  have hc := h.c_pos
  unfold initialMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hmeas.ennreal_ofReal
    (measurable_snd.norm.pow_const 2).ennreal_ofReal]
  have hnn : ∀ z, 0 ≤ Real.exp (c * ‖z.2‖) * fin z := fun z => by
    have := h.pos z; positivity
  calc ∫⁻ z, ((fun z : Phase => ENNReal.ofReal (fin z)) * fun z : Phase => ENNReal.ofReal (‖z.2‖ ^ 2)) z
      ≤ ∫⁻ z, ENNReal.ofReal (2 / c ^ 2) * ENNReal.ofReal (Real.exp (c * ‖z.2‖) * fin z) := by
        refine lintegral_mono fun z => ?_
        simp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (h.pos z).le, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hx : (c * ‖z.2‖) ^ 2 / 2 ≤ Real.exp (c * ‖z.2‖) := by
          have := Real.pow_div_factorial_le_exp (c * ‖z.2‖) (by positivity) 2
          simpa using this
        have hf := (h.pos z).le
        have hv : ‖z.2‖ ^ 2 ≤ 2 / c ^ 2 * Real.exp (c * ‖z.2‖) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith [hx]
        calc fin z * ‖z.2‖ ^ 2 ≤ fin z * (2 / c ^ 2 * Real.exp (c * ‖z.2‖)) :=
              mul_le_mul_of_nonneg_left hv hf
          _ = 2 / c ^ 2 * (Real.exp (c * ‖z.2‖) * fin z) := by ring
    _ = ENNReal.ofReal (2 / c ^ 2) * ENNReal.ofReal (∫ z, Real.exp (c * ‖z.2‖) * fin z) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ofReal_integral_eq_lintegral_ofReal h.exp_integrable (Filter.Eventually.of_forall hnn)]
    _ ≤ ENNReal.ofReal (2 / c ^ 2) * ENNReal.ofReal M :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h.exp_moment_le)
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]

/-- The one-particle initial measure of a short datum is a probability measure. -/
lemma isProbabilityMeasure_initialMeasure {c M B : ℝ} {fin : Phase → ℝ}
    (h : IsShortDatum c M B fin) : IsProbabilityMeasure (initialMeasure fin) := by
  refine ⟨?_⟩
  unfold initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable
      (Filter.Eventually.of_forall fun z => (h.pos z).le), h.integral_eq_one]
  simp

/-- Second moment of `∑_{i<j} H_ij(Z(t))`, `t ∈ [0,T]`, under the initial law: crude bound from
`∑_{i<j} H_ij ≤ N² (1 + 2 ∑_k |V_k(t)|)`, `|V_k(t)| ≤ |V_k(0)| + T ε⁻²` and `∫ |v|² f_in ≤ 2M/c²`. -/
lemma lintegral_pairSum_sq_le {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin)
    {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {N : ℕ} (hN : 1 ≤ N)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ)
    {T t : ℝ} (ht : t ∈ Set.Icc 0 T) (r : ℝ) :
    ∫⁻ Z₀, ENNReal.ofReal (pairSum r (Φ t Z₀) ^ 2) ∂initialLaw fin N ≤
      ENNReal.ofReal ((N : ℝ) ^ 4 * (2 * (1 + 2 * N * T * (N : ℝ) ^ ((51 : ℝ) / 50)) ^ 2 +
        8 * (N : ℝ) ^ 2 * (2 / c ^ 2 * M))) := by
  set a : ℝ := 1 + 2 * N * T * (N : ℝ) ^ ((51 : ℝ) / 50) with ha
  set m : ℝ := 2 / c ^ 2 * M with hm
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ha0 : 0 ≤ a := by positivity
  have hM : 0 ≤ M := by
    refine (integral_nonneg fun z => ?_).trans h.exp_moment_le
    have := h.pos z; positivity
  have hm0 : 0 ≤ m := by have := h.c_pos; positivity
  have hpt : ∀ Z₀ : Config N, ENNReal.ofReal (pairSum r (Φ t Z₀) ^ 2) ≤
      ENNReal.ofReal ((N : ℝ) ^ 4 * (2 * a ^ 2)) +
        ∑ k, ENNReal.ofReal (8 * (N : ℝ) ^ 5 * ‖(Z₀ k).2‖ ^ 2) := by
    intro Z₀
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
      ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun k _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set b : ℝ := ∑ k, ‖(Z₀ k).2‖ with hb
    have hb0 : 0 ≤ b := Finset.sum_nonneg fun k _ => norm_nonneg _
    have hsum : ∑ k, ‖(Φ t Z₀ k).2‖ ≤ b + N * (T * (N : ℝ) ^ ((51 : ℝ) / 50)) := by
      have h1 : ∑ k, ‖(Φ t Z₀ k).2‖ ≤ ∑ k, (‖(Z₀ k).2‖ + T * (N : ℝ) ^ ((51 : ℝ) / 50)) :=
        Finset.sum_le_sum fun k _ => (norm_vel_flow_le hω hN hΦ Z₀ ht.1 k).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2 (by positivity)))
      rw [Finset.sum_add_distrib] at h1
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
    have hW : 1 + 2 * ∑ k, ‖(Φ t Z₀ k).2‖ ≤ a + 2 * b := by rw [ha]; linarith
    have hY0 := pairSum_nonneg r (Φ t Z₀)
    have hY : pairSum r (Φ t Z₀) ≤ (N : ℝ) ^ 2 * (a + 2 * b) :=
      (pairSum_le_crude r (Φ t Z₀)).trans (mul_le_mul_of_nonneg_left hW (by positivity))
    have hb2 : b ^ 2 ≤ N * ∑ k, ‖(Z₀ k).2‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
        (f := fun k => ‖(Z₀ k).2‖)
      simpa only [Finset.card_univ, Fintype.card_fin] using this
    have h1 : pairSum r (Φ t Z₀) ^ 2 ≤ ((N : ℝ) ^ 2 * (a + 2 * b)) ^ 2 :=
      pow_le_pow_left₀ hY0 hY 2
    have h2 : ((N : ℝ) ^ 2 * (a + 2 * b)) ^ 2 ≤
        (N : ℝ) ^ 4 * (2 * a ^ 2) + 8 * (N : ℝ) ^ 4 * b ^ 2 := by
      have : 0 ≤ (N : ℝ) ^ 4 * (a - 2 * b) ^ 2 := by positivity
      nlinarith [this]
    have h3 : 8 * (N : ℝ) ^ 4 * b ^ 2 ≤ ∑ k, 8 * (N : ℝ) ^ 5 * ‖(Z₀ k).2‖ ^ 2 := by
      rw [← Finset.mul_sum]
      have : 8 * (N : ℝ) ^ 4 * b ^ 2 ≤ 8 * (N : ℝ) ^ 4 * (N * ∑ k, ‖(Z₀ k).2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hb2 (by positivity)
      calc _ ≤ _ := this
        _ = _ := by ring
    linarith
  have := isProbabilityMeasure_initialLaw h N
  have := isProbabilityMeasure_initialMeasure h
  have hk : ∀ k : Fin N, Measurable
      (fun Z₀ : Config N => ENNReal.ofReal (8 * (N : ℝ) ^ 5 * ‖(Z₀ k).2‖ ^ 2)) := fun k =>
    (((measurable_snd.comp (measurable_pi_apply k)).norm.pow_const 2).const_mul _).ennreal_ofReal
  calc ∫⁻ Z₀, ENNReal.ofReal (pairSum r (Φ t Z₀) ^ 2) ∂initialLaw fin N
      ≤ ∫⁻ Z₀, (ENNReal.ofReal ((N : ℝ) ^ 4 * (2 * a ^ 2)) +
          ∑ k, ENNReal.ofReal (8 * (N : ℝ) ^ 5 * ‖(Z₀ k).2‖ ^ 2)) ∂initialLaw fin N :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((N : ℝ) ^ 4 * (2 * a ^ 2)) +
          ∑ k, ∫⁻ Z₀, ENNReal.ofReal (8 * (N : ℝ) ^ 5 * ‖(Z₀ k).2‖ ^ 2) ∂initialLaw fin N := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum _ (fun k _ => hk k)]
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ 4 * (2 * a ^ 2)) +
          ∑ _k : Fin N, ENNReal.ofReal (8 * (N : ℝ) ^ 5 * m) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
        have hG : Measurable (fun z : Phase => ENNReal.ofReal (8 * (N : ℝ) ^ 5 * ‖z.2‖ ^ 2)) :=
          ((measurable_snd.norm.pow_const 2).const_mul _).ennreal_ofReal
        unfold initialLaw
        rw [lintegral_pi_eval (initialMeasure fin) k
          (fun z => ENNReal.ofReal (8 * (N : ℝ) ^ 5 * ‖z.2‖ ^ 2)) hG]
        calc ∫⁻ z, ENNReal.ofReal (8 * (N : ℝ) ^ 5 * ‖z.2‖ ^ 2) ∂initialMeasure fin
            = ENNReal.ofReal (8 * (N : ℝ) ^ 5) *
                ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂initialMeasure fin := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              congr 1; funext z; rw [← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (8 * (N : ℝ) ^ 5) * ENNReal.ofReal m :=
              mul_le_mul' le_rfl (lintegral_initial_vel_sq_le h)
          _ = ENNReal.ofReal (8 * (N : ℝ) ^ 5 * m) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
          ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun k _ => by positivity)]
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Split of a first moment: if `Y ≤ a₀` off `E`, then
`E Y ≤ a₀ + K μ(E) + K⁻¹ E Y²` (on `E`, `Y ≤ K` or `Y ≤ Y²/K`). -/
lemma lintegral_ofReal_le_split {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {Y : α → ℝ} (hYm : Measurable Y) (E : Set α)
    (a₀ K : ℝ) (hK : 0 < K) (hgood : ∀ x, x ∉ E → Y x ≤ a₀) :
    ∫⁻ x, ENNReal.ofReal (Y x) ∂μ ≤ ENNReal.ofReal a₀ + ENNReal.ofReal K * μ E +
      ENNReal.ofReal K⁻¹ * ∫⁻ x, ENNReal.ofReal (Y x ^ 2) ∂μ := by
  have hpt : ∀ x, ENNReal.ofReal (Y x) ≤ ENNReal.ofReal a₀ +
      (ENNReal.ofReal K⁻¹ * ENNReal.ofReal (Y x ^ 2) +
        E.indicator (fun _ => ENNReal.ofReal K) x) := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      by_cases hYK : Y x ≤ K
      · exact (ENNReal.ofReal_le_ofReal hYK).trans (le_add_left le_add_self)
      · push Not at hYK
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hK.le)]
        have : Y x ≤ K⁻¹ * Y x ^ 2 := by
          rw [inv_mul_eq_div, le_div_iff₀ hK]; nlinarith
        exact (ENNReal.ofReal_le_ofReal this).trans (le_add_left le_self_add)
    · exact (ENNReal.ofReal_le_ofReal (hgood x hx)).trans le_self_add
  have h2 : Measurable (fun x => ENNReal.ofReal (Y x ^ 2)) := (hYm.pow_const 2).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal (Y x) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal a₀ + (ENNReal.ofReal K⁻¹ * ENNReal.ofReal (Y x ^ 2) +
          E.indicator (fun _ => ENNReal.ofReal K) x)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal a₀ + (ENNReal.ofReal K⁻¹ * ∫⁻ x, ENNReal.ofReal (Y x ^ 2) ∂μ +
          ∫⁻ x, E.indicator (fun _ => ENNReal.ofReal K) x ∂μ) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_add_left (h2.const_mul _), lintegral_const_mul _ h2]
    _ ≤ ENNReal.ofReal a₀ + (ENNReal.ofReal K⁻¹ * ∫⁻ x, ENNReal.ofReal (Y x ^ 2) ∂μ +
          ENNReal.ofReal K * μ E) := by
        gcongr
        exact lintegral_indicator_const_le E _
    _ = _ := by ring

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
  intro ω hω T hT c hc M B
  obtain ⟨c', hc', Cb, hVP⟩ := vp_bounds_holds ω hω T hT c hc M B
  obtain ⟨Ctr, hCtr⟩ := transfer_fixed_time_estimates ω hω T hT c hc M B
  obtain ⟨C_D, hCD⟩ := hCtr 10 (by norm_num)
  obtain ⟨N₀, C_A, hpar⟩ := neighbour_sum_param_le c' Cb hc' ω (max Ctr 0 + 1)
    (by linarith [le_max_right Ctr 0])
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * (1 + 2 * T) ^ 2 + 8 * |2 / c ^ 2 * M| := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (Nat.factorial 72 : ℝ) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hCA0 : 0 ≤ max C_A 0 := le_max_right _ _
  refine ⟨max C_A 0 + F + |C_D| + Q + 1 + (N₀ : ℝ) ^ 10 * Q, ?_⟩
  intro fin hfin f hf h0 N hN Φ hΦ t ht r hr
  have := isProbabilityMeasure_initialLaw hfin N
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hT0 : 0 ≤ T := hT.le
  have hε : 0 < shortCutoff N := shortCutoff_pos hN1
  -- `N² r³ ≥ N² ε³ = N^{47/100} ≥ 1`
  have hx1 : 1 ≤ (N : ℝ) ^ 2 * r ^ 3 := by
    have h1 : (N : ℝ) ^ 2 * shortCutoff N ^ 3 = (N : ℝ) ^ (47 / 100 : ℝ) := by
      unfold shortCutoff
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hN0.le, ← Real.rpow_natCast (N : ℝ) 2,
        ← Real.rpow_add hN0]; norm_num
    have h2 : 1 ≤ (N : ℝ) ^ (47 / 100 : ℝ) := Real.one_le_rpow hNr (by norm_num)
    have h3 : shortCutoff N ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hε.le hr.1 3
    have h4 : (N : ℝ) ^ 2 * shortCutoff N ^ 3 ≤ (N : ℝ) ^ 2 * r ^ 3 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  -- second moment `≤ N^10 Q`
  have hQbound : (N : ℝ) ^ 4 * (2 * (1 + 2 * N * T * (N : ℝ) ^ ((51 : ℝ) / 50)) ^ 2 +
        8 * (N : ℝ) ^ 2 * (2 / c ^ 2 * M)) ≤ (N : ℝ) ^ 10 * Q := by
    have hx : (N : ℝ) ^ ((51 : ℝ) / 50) ≤ (N : ℝ) ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le hNr (show (51 : ℝ) / 50 ≤ (2 : ℕ) by norm_num)
      rwa [Real.rpow_natCast] at this
    have ha : 1 + 2 * N * T * (N : ℝ) ^ ((51 : ℝ) / 50) ≤ (1 + 2 * T) * (N : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hNr
      have h2 : (N : ℝ) * (N : ℝ) ^ ((51 : ℝ) / 50) ≤ (N : ℝ) ^ 3 := by
        calc (N : ℝ) * (N : ℝ) ^ ((51 : ℝ) / 50) ≤ N * N ^ 2 :=
              mul_le_mul_of_nonneg_left hx hN0.le
          _ = N ^ 3 := by ring
      have h3 : 2 * T * ((N : ℝ) * (N : ℝ) ^ ((51 : ℝ) / 50)) ≤ 2 * T * (N : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith
    have ha0 : 0 ≤ 1 + 2 * N * T * (N : ℝ) ^ ((51 : ℝ) / 50) := by positivity
    have hsq := pow_le_pow_left₀ ha0 ha 2
    have hm : 2 / c ^ 2 * M ≤ |2 / c ^ 2 * M| := le_abs_self _
    have hN6 : (N : ℝ) ^ 6 ≤ (N : ℝ) ^ 10 := pow_le_pow_right₀ hNr (by norm_num)
    have habs0 : 0 ≤ |2 / c ^ 2 * M| := abs_nonneg _
    have hN4 : (0 : ℝ) ≤ (N : ℝ) ^ 4 := by positivity
    calc (N : ℝ) ^ 4 * (2 * (1 + 2 * N * T * (N : ℝ) ^ ((51 : ℝ) / 50)) ^ 2 +
          8 * (N : ℝ) ^ 2 * (2 / c ^ 2 * M))
        ≤ (N : ℝ) ^ 4 * (2 * ((1 + 2 * T) * (N : ℝ) ^ 3) ^ 2 +
            8 * (N : ℝ) ^ 2 * |2 / c ^ 2 * M|) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (by linarith) ?_) hN4
          exact mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 2 * (1 + 2 * T) ^ 2 * (N : ℝ) ^ 10 + 8 * |2 / c ^ 2 * M| * (N : ℝ) ^ 6 := by ring
      _ ≤ 2 * (1 + 2 * T) ^ 2 * (N : ℝ) ^ 10 + 8 * |2 / c ^ 2 * M| * (N : ℝ) ^ 10 := by
          gcongr
      _ = (N : ℝ) ^ 10 * Q := by rw [hQ]; ring
  have hY2 : ∫⁻ Z₀, ENNReal.ofReal (pairSum r (Φ t Z₀) ^ 2) ∂initialLaw fin N ≤
      ENNReal.ofReal ((N : ℝ) ^ 10 * Q) :=
    (lintegral_pairSum_sq_le hfin hω hN1 hΦ ht r).trans (ENNReal.ofReal_le_ofReal hQbound)
  have hYm : Measurable (fun Z₀ => pairSum r (Φ t Z₀)) :=
    (measurable_pairSum r).comp (measurable_particleFlow hΦ t)
  have hN10 : (0 : ℝ) < (N : ℝ) ^ 10 := by positivity
  by_cases hNN : N₀ ≤ N
  · -- large `N`: the parameter estimate, transferred, plus the second moment
    obtain ⟨S, hSdef⟩ : ∃ S : Set (Config N),
        S = {Z | C_A * ((N : ℝ) ^ 2 * r ^ 3) < pairSum r Z} := ⟨_, rfl⟩
    have hS : ParamExceptional (max Ctr 0 + 1) N (vlasovMeasure f t) S := by
      rw [hSdef]
      exact hpar N hNN f t (hVP fin hfin f hf h0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩) r hr
    have hP := hCD fin hfin f hf h0 N hN Φ hΦ t ht (max Ctr 0 + 1) (by positivity) S hS
    have hsplit := lintegral_ofReal_le_split (initialLaw fin N) hYm {Z₀ | Φ t Z₀ ∈ S}
      (C_A * ((N : ℝ) ^ 2 * r ^ 3)) ((N : ℝ) ^ 10) hN10 (fun Z₀ hZ => by
        rw [Set.mem_ofPred_eq, hSdef, Set.mem_ofPred_eq] at hZ
        exact not_lt.1 hZ)
    have hp0 : 0 ≤ pScale N := by unfold pScale; positivity
    have hexp : Real.exp (-((max Ctr 0 + 1 - Ctr) * pScale N)) ≤ Real.exp (-(pScale N)) := by
      refine Real.exp_le_exp.2 ?_
      have : 1 ≤ max Ctr 0 + 1 - Ctr := by linarith [le_max_left Ctr 0]
      nlinarith
    have hpoly : (N : ℝ) ^ 10 * Real.exp (-(pScale N)) ≤ F := by
      have h1 := Real.pow_div_factorial_le_exp (pScale N) hp0 72
      have h2 : (N : ℝ) ^ 10 ≤ pScale N ^ 72 := by
        have e : pScale N ^ 72 = (N : ℝ) ^ ((504 : ℝ) / 50) := by
          unfold pScale; rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
        rw [e]
        have := Real.rpow_le_rpow_of_exponent_le hNr (show ((10 : ℕ) : ℝ) ≤ 504 / 50 by norm_num)
        rwa [Real.rpow_natCast] at this
      have hF' : pScale N ^ 72 ≤ F * Real.exp (pScale N) := by
        rw [div_le_iff₀ (by positivity)] at h1
        rw [hF]; linarith
      calc (N : ℝ) ^ 10 * Real.exp (-(pScale N))
          ≤ pScale N ^ 72 * Real.exp (-(pScale N)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ ≤ F * Real.exp (pScale N) * Real.exp (-(pScale N)) :=
            mul_le_mul_of_nonneg_right hF' (Real.exp_pos _).le
        _ = F := by rw [mul_assoc, ← Real.exp_add]; simp
    have hDpow : (N : ℝ) ^ 10 * (C_D * (N : ℝ) ^ (-(10 : ℝ))) = C_D := by
      rw [Real.rpow_neg hN0.le]
      have : (N : ℝ) ^ (10 : ℝ) = (N : ℝ) ^ (10 : ℕ) := by
        rw [← Real.rpow_natCast]; norm_num
      rw [this]; field_simp
    have hQ' : ((N : ℝ) ^ 10)⁻¹ * ((N : ℝ) ^ 10 * Q) = Q := by field_simp
    calc ∫⁻ Z₀, ENNReal.ofReal (pairSum r (Φ t Z₀)) ∂initialLaw fin N
        ≤ ENNReal.ofReal (C_A * ((N : ℝ) ^ 2 * r ^ 3)) + ENNReal.ofReal ((N : ℝ) ^ 10) *
            initialLaw fin N {Z₀ | Φ t Z₀ ∈ S} + ENNReal.ofReal ((N : ℝ) ^ 10)⁻¹ *
            ∫⁻ Z₀, ENNReal.ofReal (pairSum r (Φ t Z₀) ^ 2) ∂initialLaw fin N := hsplit
      _ ≤ ENNReal.ofReal (max C_A 0 * ((N : ℝ) ^ 2 * r ^ 3)) + ENNReal.ofReal ((N : ℝ) ^ 10) *
            (ENNReal.ofReal (Real.exp (-(pScale N))) +
              ENNReal.ofReal (C_D * (N : ℝ) ^ (-(10 : ℝ)))) +
            ENNReal.ofReal ((N : ℝ) ^ 10)⁻¹ * ENNReal.ofReal ((N : ℝ) ^ 10 * Q) := by
          refine add_le_add (add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_) ?_
          · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          · exact mul_le_mul' le_rfl (hP.trans (add_le_add (ENNReal.ofReal_le_ofReal hexp) le_rfl))
          · exact mul_le_mul' le_rfl hY2
      _ = ENNReal.ofReal (max C_A 0 * ((N : ℝ) ^ 2 * r ^ 3)) +
            (ENNReal.ofReal ((N : ℝ) ^ 10 * Real.exp (-(pScale N))) + ENNReal.ofReal C_D) +
            ENNReal.ofReal Q := by
          rw [mul_add, ← ENNReal.ofReal_mul hN10.le, ← ENNReal.ofReal_mul hN10.le,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hN10.le), hDpow, hQ']
      _ ≤ ENNReal.ofReal (max C_A 0 * ((N : ℝ) ^ 2 * r ^ 3)) +
            (ENNReal.ofReal F + ENNReal.ofReal |C_D|) + ENNReal.ofReal Q := by
          gcongr
          exact le_abs_self _
      _ = ENNReal.ofReal (max C_A 0 * ((N : ℝ) ^ 2 * r ^ 3) + (F + |C_D|) + Q) := by
          rw [ENNReal.ofReal_add (by positivity) hQ0, ENNReal.ofReal_add (by positivity)
            (by positivity), ENNReal.ofReal_add hF0 (abs_nonneg _)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hNQ : 0 ≤ (N₀ : ℝ) ^ 10 * Q := by positivity
          have hk : 0 ≤ F + |C_D| + Q + 1 + (N₀ : ℝ) ^ 10 * Q := by positivity
          have := mul_le_mul_of_nonneg_left hx1 hk
          nlinarith
  · -- small `N`: the second moment alone
    push Not at hNN
    have hsplit := lintegral_ofReal_le_split (initialLaw fin N) hYm Set.univ 0 1 one_pos
      (fun Z₀ hZ => absurd (Set.mem_univ Z₀) hZ)
    have hNle : (N : ℝ) ^ 10 ≤ (N₀ : ℝ) ^ 10 :=
      pow_le_pow_left₀ hN0.le (by exact_mod_cast hNN.le) 10
    calc ∫⁻ Z₀, ENNReal.ofReal (pairSum r (Φ t Z₀)) ∂initialLaw fin N
        ≤ ENNReal.ofReal 0 + ENNReal.ofReal 1 * initialLaw fin N Set.univ +
            ENNReal.ofReal 1⁻¹ * ∫⁻ Z₀, ENNReal.ofReal (pairSum r (Φ t Z₀) ^ 2)
              ∂initialLaw fin N := hsplit
      _ ≤ ENNReal.ofReal 0 + ENNReal.ofReal 1 * 1 +
            ENNReal.ofReal 1⁻¹ * ENNReal.ofReal ((N : ℝ) ^ 10 * Q) := by
          rw [measure_univ]; exact add_le_add le_rfl (mul_le_mul' le_rfl hY2)
      _ = ENNReal.ofReal (1 + (N : ℝ) ^ 10 * Q) := by
          rw [ENNReal.ofReal_zero, inv_one, ENNReal.ofReal_one, one_mul, one_mul, zero_add,
            ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hk : 0 ≤ max C_A 0 + F + |C_D| + Q + 1 + (N₀ : ℝ) ^ 10 * Q := by positivity
          have := mul_le_mul_of_nonneg_left hx1 hk
          have hNQ : (N : ℝ) ^ 10 * Q ≤ (N₀ : ℝ) ^ 10 * Q := mul_le_mul_of_nonneg_right hNle hQ0
          nlinarith [abs_nonneg C_D]


end CoulombCutoff
