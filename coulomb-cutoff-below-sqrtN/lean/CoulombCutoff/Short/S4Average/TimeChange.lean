module

public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S3Product.Parameter
public import CoulombCutoff.Short.S3Product.ForceRows
public import CoulombCutoff.Short.S4Average.Gamma
public import CoulombCutoff.Short.S4Average.Rows

/-!
# Cost of changing the time: row sums

Realises the unlabelled display at rev4 L626-630 (node A.S4.13; R4.4.13): by Bernstein applied to
the absolute rows of `eq:caps`-`eq:rows`, for `l = m, τ`,
`max_i ∑_{j≠i} (l⁻¹|P^l_{ij}| + |B^l_{ij}|) ≲ τ + p/(N l ε) = o(1)` and
`max_i ∑_{j≠i} (|g^m_{ij}| + |g^m_{ji}|) ≲ m (τ + pM)`.
Consequently (assembly, `Assembly.lean`) changing times on pairs incident to omitted labels costs
`o(p)` in `eq:pairs`, and the short derivative terms of `eq:translation` cost `o(p)` by `eq:force`
since `m (pM)² = o(1)`.
Lean form: with parameter `A`, constants `C_A, κ` after `∀ A` (`≲` with logs and `A`-dependence);
the two displays are conjuncts of one exceptional set.
Differs from the paper: the "consequences" are not separate statements here; they enter the
assembly (A.S4.23).

Main declaration: `time_change_rows`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Union bound over the rows for the conditional Bernstein bound for non-negative rows
(`row_bernstein_nonneg` with `t = a + log N`; the `N` rows cost `exp (log N)`). -/
theorem pi_row_union_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) (h : α → α → ℝ)
    (hh : Measurable (Function.uncurry h)) (b : ℝ) (hb : 0 < b)
    (h0 : ∀ z z', h z z' ∈ Set.Icc (0 : ℝ) b) (Cm : ℝ)
    (hCm : ∀ z, (N : ℝ) * ∫ z', h z z' ∂μ ≤ Cm) (a : ℝ) (ha : 0 ≤ a) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ i : Fin N, 2 * (Cm + (a + Real.log N) * b) ≤
        ∑ k ∈ Finset.univ.erase i, h (Z i) (Z k)} ≤ ENNReal.ofReal (Real.exp (-a)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hrow : ∀ i : Fin N, Measure.pi (fun _ : Fin N => μ)
      {Z | 2 * (Cm + (a + Real.log N) * b) ≤ ∑ k ∈ Finset.univ.erase i, h (Z i) (Z k)} ≤
      ENNReal.ofReal (Real.exp (-(a + Real.log N))) := by
    intro i
    refine row_bernstein_nonneg μ i (Finset.univ.erase i) (Finset.notMem_erase i _) h hh b hb h0
      Cm (fun z => ?_) _ (by positivity)
    have h2 : 0 ≤ ∫ z', h z z' ∂μ := integral_nonneg (fun _ => (h0 _ _).1)
    have h3 : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.sub_le _ _
    exact (mul_le_mul_of_nonneg_right h3 h2).trans (hCm z)
  have hset : {Z : Fin N → α | ∃ i : Fin N, 2 * (Cm + (a + Real.log N) * b) ≤
      ∑ k ∈ Finset.univ.erase i, h (Z i) (Z k)} =
      ⋃ i : Fin N, {Z | 2 * (Cm + (a + Real.log N) * b) ≤
        ∑ k ∈ Finset.univ.erase i, h (Z i) (Z k)} := by
    ext Z; simp
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => hrow i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : Real.exp (-(a + Real.log N)) = Real.exp (-a) / N := by
    have e : Real.exp (-Real.log N) = (N : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hN0]
    rw [neg_add, Real.exp_add, e, div_eq_mul_inv]
  rw [this, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN0.le]
  apply le_of_eq
  congr 1
  field_simp

/-- Sup bound of `g^l` for both times: `‖g^l_{zz'}‖ ≤ C l M` (the proof of `gP_sup_bound`
with `τ` replaced by `l ∈ {m, τ}`: `caps_g_lip_sharp`, `caps_centre_grad_lip`,
`shellScale_inv_sq_sum_le`, `shellScale_sum_le`). -/
theorem gP_sup_bound_l :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ Cs : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) → ∀ z z' : Phase,
      ‖c.gP N l t z z'‖ ≤ Cs * l * Mscale N := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₄, hC₄, N₁, hlip⟩ := caps_g_lip_sharp χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₂, hCG⟩ := caps_centre_grad_lip χ hχ ω hω T hT c' hc' C Ψ
  have hCG0 : 0 ≤ centreConst c' C Ψ := by
    unfold centreConst; have := (centreLip_spec (C := C) hc').1; positivity
  refine ⟨2 * C₄ + 8 * centreConst c' C Ψ, max (max N₁ N₂) 1, ?_⟩
  intro N hN c hc t ht l hl z z'
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2' : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  have hlτ : l ≤ tauScale N := by
    rcases hl with rfl | rfl
    · exact mScale_le_tauScale hN1
    · exact le_rfl
  have hl1 : l ≤ 1 := hlτ.trans (tauScale_le_one hN1)
  have hτ1 := tauScale_le_one hN1
  have hsum := AvgCtx.primPB_eq_sum hχ hω hc hN1 ht hl0 hl1
  set K := Finset.range (shellCount N + 1) with hK
  set L : ℝ := ∑ k ∈ K, (C₄ * l / (N * shellScale N k ^ 2) +
    centreConst c' C Ψ * l * shellScale N k / N) with hL
  have hL0 : 0 ≤ L := by
    refine Finset.sum_nonneg fun k hk => add_nonneg ?_ ?_
    · have := shellScale_pos hN1 k
      positivity
    · have := shellScale_pos hN1 k
      positivity
  have hLip : ∀ k ∈ K, ∀ᶠ v in nhds z.2,
      ‖c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N l t (z.1, z.2) z'‖ ≤
        C₄ * l / (N * shellScale N k ^ 2) * ‖v - z.2‖ := by
    intro k hk
    exact hlip N hN1' c hc t ht l hl k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) z z'
  have hev := (Filter.eventually_all_finset K).2 hLip
  have hmain : ‖c.gP N l t z z'‖ ≤ L := by
    unfold AvgCtx.gP gradV
    refine norm_gradient_le_of_lip hL0 ?_
    filter_upwards [hev] with v hv
    rw [Prod.mk.eta, (hsum (z.1, v) z').1, (hsum z z').1, ← Finset.sum_sub_distrib]
    rw [hL, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 := hv k hk
    have h2 := hCG N hN2' c hc t ht l hl k hk' z z' v
    have e : c.primPQ (c.shellKernel N k) N l t (z.1, v) z' -
          c.primPQ (c.shellKernel N k) N l t z z' =
        (c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N l t z z') +
        ((c.primPQ (c.shellKernel N k) N l t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z') -
        (c.primPQ (c.shellKernel N k) N l t z z' -
          c.primPUncQ (c.shellKernel N k) N l t z z')) := by ring
    rw [e]
    rw [Prod.mk.eta] at h1
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add h1 h2
  refine hmain.trans ?_
  have hε := shortCutoff_pos hN1
  have hM : Mscale N = (N : ℝ)⁻¹ * (shortCutoff N ^ 2)⁻¹ := by
    unfold Mscale; rw [mul_inv]
  have hε1 := shortCutoff_le_one hN1
  have hM1 : (N : ℝ)⁻¹ ≤ Mscale N := by
    rw [hM]
    have : 1 ≤ (shortCutoff N ^ 2)⁻¹ := by
      rw [one_le_inv₀ (by positivity)]; nlinarith
    calc (N : ℝ)⁻¹ = (N : ℝ)⁻¹ * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have hS1 := shellScale_inv_sq_sum_le hN1
  have hS2 := shellScale_sum_le hN1
  have hM0 : 0 ≤ Mscale N := by rw [hM]; positivity
  have e1 : ∑ k ∈ K, C₄ * l / (N * shellScale N k ^ 2) =
      C₄ * l * (N : ℝ)⁻¹ * ∑ k ∈ K, (shellScale N k ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_eq_mul_inv, mul_inv]; ring
  have e2 : ∑ k ∈ K, centreConst c' C Ψ * l * shellScale N k / N =
      centreConst c' C Ψ * l * (N : ℝ)⁻¹ * ∑ k ∈ K, shellScale N k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_eq_mul_inv]; ring
  have t1 : ∑ k ∈ K, C₄ * l / (N * shellScale N k ^ 2) ≤ 2 * C₄ * l * Mscale N := by
    rw [e1]
    calc C₄ * l * (N : ℝ)⁻¹ * ∑ k ∈ K, (shellScale N k ^ 2)⁻¹
        ≤ C₄ * l * (N : ℝ)⁻¹ * (2 * (shortCutoff N ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ = 2 * C₄ * l * Mscale N := by rw [hM]; ring
  have t2 : ∑ k ∈ K, centreConst c' C Ψ * l * shellScale N k / N ≤
      8 * centreConst c' C Ψ * l * Mscale N := by
    rw [e2]
    calc centreConst c' C Ψ * l * (N : ℝ)⁻¹ * ∑ k ∈ K, shellScale N k
        ≤ centreConst c' C Ψ * l * (N : ℝ)⁻¹ * (8 * tauScale N) :=
          mul_le_mul_of_nonneg_left hS2 (by positivity)
      _ = 8 * centreConst c' C Ψ * l * (tauScale N * (N : ℝ)⁻¹) := by ring
      _ ≤ 8 * centreConst c' C Ψ * l * Mscale N := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc tauScale N * (N : ℝ)⁻¹ ≤ 1 * (N : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right hτ1 (by positivity)
            _ ≤ Mscale N := by linarith
  rw [hL, Finset.sum_add_distrib]
  nlinarith

/-- `∑_k r_k⁻¹ ≤ 2 ε⁻¹` for the dyadic shells. -/
theorem shellScale_inv_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (shellCount N + 1), (shellScale N k)⁻¹ ≤ 2 * (shortCutoff N)⁻¹ := by
  have hε := shortCutoff_pos hN
  have e : ∑ k ∈ Finset.range (shellCount N + 1), (shellScale N k)⁻¹ =
      (shortCutoff N)⁻¹ * ∑ k ∈ Finset.range (shellCount N + 1), (1 / 2 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold shellScale
    rw [mul_inv, mul_comm]
    congr 1
    simp
  rw [e]
  calc (shortCutoff N)⁻¹ * ∑ k ∈ Finset.range (shellCount N + 1), (1 / 2 : ℝ) ^ k
      ≤ (shortCutoff N)⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = _ := by ring

/-- Sup bound of the primitives: `|P^l| + l |B^l| ≤ C (1/(N ε) + l τ / N)`
(`shell_decomp`, `caps_bound`, `∑ r_k⁻¹ ≤ 2/ε`, `∑ r_k ≤ 8τ`). -/
theorem PB_sup_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) → ∀ z z' : Phase,
      |c.primP N l t z z'| + l * |c.primB N l t z z'| ≤
        C₄ * ((N : ℝ)⁻¹ * (shortCutoff N)⁻¹ + l * tauScale N / N) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₄, N₁, h4⟩ := caps_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₂, h5⟩ := shell_decomp χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨8 * (|C₄| + 1), by positivity, max (max N₁ N₂) 1, ?_⟩
  intro N hN c hc t ht l hl z z'
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2' : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  have hε := shortCutoff_pos hN1
  refine ((h5 N hN2' c hc t ht l hl z z').1).trans ?_
  have hterm : ∀ k ∈ Finset.range (shellCount N + 1),
      rowA c N k l t z z' + rowB c N k l t z z' ≤
        |C₄| * (N : ℝ)⁻¹ * (shellScale N k)⁻¹ + |C₄| * l * shellScale N k / N := by
    intro k hk
    have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    obtain ⟨c1, -, -, c4, -⟩ := h4 N hN1' c hc t ht l hl k hk' z z'
    have hr := shellScale_pos hN1 k
    have hu := one_le_angleBr (z.2 - z'.2)
    have e1 : C₄ / (N * shellScale N k * angleBr (z.2 - z'.2)) ≤
        |C₄| * (N : ℝ)⁻¹ * (shellScale N k)⁻¹ := by
      calc C₄ / (N * shellScale N k * angleBr (z.2 - z'.2))
          ≤ |C₄| / (N * shellScale N k * angleBr (z.2 - z'.2)) :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₄| / (N * shellScale N k) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith [mul_pos hNpos hr])
        _ = _ := by rw [div_eq_mul_inv, mul_inv]; ring
    have e2 : C₄ * l * shellScale N k / N ≤ |C₄| * l * shellScale N k / N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hl0.le) hr.le) hNpos.le
    unfold rowA rowB
    exact add_le_add (c1.trans e1) (c4.trans e2)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  have s1 := shellScale_inv_sum_le hN1
  have s2 := shellScale_sum_le hN1
  have hτ := tauScale_pos hN1
  have t1 : ∑ k ∈ Finset.range (shellCount N + 1), |C₄| * (N : ℝ)⁻¹ * (shellScale N k)⁻¹ ≤
      |C₄| * (N : ℝ)⁻¹ * (2 * (shortCutoff N)⁻¹) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left s1 (by positivity)
  have t2 : ∑ k ∈ Finset.range (shellCount N + 1), |C₄| * l * shellScale N k / N ≤
      |C₄| * l * (8 * tauScale N) / N := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s2 (by positivity)) hNpos.le
  have a0 : 0 ≤ (N : ℝ)⁻¹ * (shortCutoff N)⁻¹ := by positivity
  have a1 : 0 ≤ l * tauScale N / N := by positivity
  have e3 : |C₄| * l * (8 * tauScale N) / N = 8 * |C₄| * (l * tauScale N / N) := by ring
  rw [e3] at t2
  nlinarith [abs_nonneg C₄, mul_nonneg (abs_nonneg C₄) a0, mul_nonneg (abs_nonneg C₄) a1]

/-- `p ≤ N`. -/
theorem pScale_le_nat {N : ℕ} (hN : 1 ≤ N) : pScale N ≤ N := by
  unfold pScale
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc (N : ℝ) ^ (7 / 50 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = N := Real.rpow_one _

/-- Four events of probability `≤ e^{-(A+2)p}` have union of probability `≤ e^{-A p}`
(`p ≥ 1`, `4 e^{-2} ≤ 1`). -/
theorem four_events_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {E₁ E₂ E₃ E₄ : Set α}
    {A p : ℝ} (hp : 1 ≤ p) (h₁ : ν E₁ ≤ ENNReal.ofReal (Real.exp (-((A + 2) * p))))
    (h₂ : ν E₂ ≤ ENNReal.ofReal (Real.exp (-((A + 2) * p))))
    (h₃ : ν E₃ ≤ ENNReal.ofReal (Real.exp (-((A + 2) * p))))
    (h₄ : ν E₄ ≤ ENNReal.ofReal (Real.exp (-((A + 2) * p)))) :
    ν (E₁ ∪ E₂ ∪ E₃ ∪ E₄) ≤ ENNReal.ofReal (Real.exp (-(A * p))) := by
  have h := (measure_union_le (μ := ν) _ _).trans
    (add_le_add ((measure_union_le (μ := ν) _ _).trans
      (add_le_add ((measure_union_le (μ := ν) _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)
  refine h.trans ?_
  have e4 : (4 : ℝ) * Real.exp (-((A + 2) * p)) ≤ Real.exp (-(A * p)) := by
    have h2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
      have : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.exp_one_gt_d9
        have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [e]; nlinarith
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) this
    have h3 : Real.exp (-((A + 2) * p)) = Real.exp (-(A * p)) * Real.exp (-(2 * p)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-(2 * p)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    rw [h3]
    have := Real.exp_pos (-(A * p))
    nlinarith [Real.exp_pos (-(2 * p))]
  have : ENNReal.ofReal (Real.exp (-((A + 2) * p))) + ENNReal.ofReal (Real.exp (-((A + 2) * p))) +
      ENNReal.ofReal (Real.exp (-((A + 2) * p))) + ENNReal.ofReal (Real.exp (-((A + 2) * p))) =
      ENNReal.ofReal (4 * Real.exp (-((A + 2) * p))) := by
    have h0 := (Real.exp_pos (-((A + 2) * p))).le
    have e : (4 : ℝ) * Real.exp (-((A + 2) * p)) = Real.exp (-((A + 2) * p)) +
        Real.exp (-((A + 2) * p)) + Real.exp (-((A + 2) * p)) + Real.exp (-((A + 2) * p)) := by
      ring
    rw [e, ENNReal.ofReal_add (by positivity) h0, ENNReal.ofReal_add (by positivity) h0,
      ENNReal.ofReal_add h0 h0]
  rw [this]
  exact ENNReal.ofReal_le_ofReal e4

/-- **Row sums for the cost of changing the time** (A.S4.13; R4.4.13). -/
theorem time_change_rows :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A : ℝ, 1 ≤ A → ∃ C_A κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | ¬ ((∀ l : ℝ, (l = mScale N ∨ l = tauScale N) → ∀ i,
            ∑ j ∈ Finset.univ.erase i,
              (|c.primP N l t (Z i) (Z j)| / l + |c.primB N l t (Z i) (Z j)|) ≤
            C_A * Real.log N ^ κ * (tauScale N + pScale N / (N * l * shortCutoff N))) ∧
          (∀ i, ∑ j ∈ Finset.univ.erase i,
              (‖c.gP N (mScale N) t (Z i) (Z j)‖ + ‖c.gP N (mScale N) t (Z j) (Z i)‖) ≤
            C_A * Real.log N ^ κ * mScale N * (tauScale N + pScale N * Mscale N)))} := by
  sorry

end CoulombCutoff
