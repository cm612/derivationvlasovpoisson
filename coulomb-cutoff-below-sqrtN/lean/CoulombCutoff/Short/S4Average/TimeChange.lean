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
theorem shellScale_inv_sum_le_two_inv {N : ℕ} (hN : 1 ≤ N) :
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
  have s1 := shellScale_inv_sum_le_two_inv hN1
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

/-- Transposing a measurable pair function. -/
theorem measurable_uncurry_swap {α : Type*} [MeasurableSpace α] (g : α × α → ℝ)
    (hg : Measurable g) : Measurable (Function.uncurry fun z z' : α => g (z', z)) :=
  hg.comp measurable_swap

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
  intro χ hχ ω hω T hT c' hc' C Ψ A hA
  obtain ⟨C₅, κ₅, N₅, h5⟩ := rows_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₄, hC₄, N₄, h4⟩ := PB_sup_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cs, N₆, h6⟩ := gP_sup_bound_l χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨κc, Nc, hcr⟩ := gP_crude_bound χ hχ ω hω T hT c' hc' C Ψ
  set κ : ℝ := max κ₅ 0 with hκ
  set Kc : ℝ := 2 * |C₅| + 2 * (A + 10) * (C₄ + |Cs| + 1) with hKc
  refine ⟨2 * Kc, κ, max 3 (max N₅ (max N₄ (max N₆ Nc))), ?_⟩
  intro N hN c hc t ht
  simp only [max_le_iff] at hN
  obtain ⟨hN3, hN5, hN4, hN6, hNc⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure c.f t) :=
    vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  set μ := vlasovMeasure c.f t with hμ
  have hp1 := one_le_pScale hN1
  have hlogp := log_le_eight_mul_pScale hN1
  have hpN := pScale_le_nat hN1
  have hL1 : 1 ≤ Real.log N := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  have hLκ : ∀ a : ℝ, a ≤ κ → Real.log N ^ a ≤ Real.log N ^ κ := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hL1 ha
  have hLκ1 : 1 ≤ Real.log N ^ κ := Real.one_le_rpow hL1 (le_max_right _ _)
  have hε := shortCutoff_pos hN1
  have hτ0 := tauScale_pos hN1
  have hm0 := mScale_pos hN1
  have hM1 := one_le_Mscale hN1
  set a : ℝ := (A + 2) * pScale N with ha
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hsb : a + Real.log N ≤ (A + 10) * pScale N := by rw [ha]; nlinarith
  have hsb0 : 0 ≤ a + Real.log N := by linarith
  -- the common integrand and its integrability
  have hmeasF : ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
      Continuous (fun p : Phase × Phase => c.primP N l t p.1 p.2) ∧
      Continuous (fun p : Phase × Phase => c.primB N l t p.1 p.2) ∧
      Measurable (fun p : Phase × Phase => c.gP N l t p.1 p.2) := by
    intro l hl
    have hl0 : 0 < l := by
      rcases hl with rfl | rfl
      · exact hm0
      · exact hτ0
    have hl1 : l ≤ 1 := by
      rcases hl with rfl | rfl
      · exact (mScale_le_tauScale hN1).trans (tauScale_le_one hN1)
      · exact tauScale_le_one hN1
    obtain ⟨hP, hB⟩ := primPB_continuous hχ hω hc hN1 ht hl0 hl1
    exact ⟨hP, hB, gP_measurable_aux hχ hω hc hN1 ht hl0 hl1⟩
  have hFint : ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
      (∀ z, Integrable (fun z' => |c.primP N l t z z'| + l * |c.primB N l t z z'| +
        ‖c.gP N l t z z'‖) μ) ∧
      (∀ z', Integrable (fun z => |c.primP N l t z z'| + l * |c.primB N l t z z'| +
        ‖c.gP N l t z z'‖) μ) := by
    intro l hl
    have hl0 : 0 < l := by
      rcases hl with rfl | rfl
      · exact hm0
      · exact hτ0
    obtain ⟨hP, hB, hG⟩ := hmeasF l hl
    have hFm : Measurable (fun p : Phase × Phase => |c.primP N l t p.1 p.2| +
        l * |c.primB N l t p.1 p.2| + ‖c.gP N l t p.1 p.2‖) :=
      ((hP.abs.add (hB.abs.const_mul l)).measurable).add hG.norm
    have hbd : ∀ z z' : Phase, ‖|c.primP N l t z z'| + l * |c.primB N l t z z'| +
        ‖c.gP N l t z z'‖‖ ≤
        C₄ * ((N : ℝ)⁻¹ * (shortCutoff N)⁻¹ + l * tauScale N / N) + (N : ℝ) ^ κc := by
      intro z z'
      have h1 := h4 N hN4 c hc t ht l hl z z'
      have h2 := hcr N hNc c hc t ht l hl z z'
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
    exact ⟨fun z => Integrable.of_bound (hFm.comp measurable_prodMk_left).aestronglyMeasurable _
        (Filter.Eventually.of_forall (hbd z)),
      fun z' => Integrable.of_bound (hFm.comp measurable_prodMk_right).aestronglyMeasurable _
        (Filter.Eventually.of_forall (fun z => hbd z z'))⟩
  have hFle : ∀ (l : ℝ), (l = mScale N ∨ l = tauScale N) → ∀ (f : Phase → ℝ) (F : Phase → ℝ),
      Integrable F μ → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ F x) → ∫ x, f x ∂μ ≤ ∫ x, F x ∂μ := by
    intro l hl f F hF hf0 hfF
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall hf0) hF
      (Filter.Eventually.of_forall hfF)
  have hrows := fun l hl => h5 N hN5 c hc t ht l hl
  -- event bound for the `P`, `B` part, for each `l`
  have PBevent : ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
      Measure.pi (fun _ : Fin N => μ)
        {Z | ∃ i : Fin N, 2 * (C₅ * Real.log N ^ κ₅ * tauScale N +
            (a + Real.log N) * (C₄ * ((N : ℝ)⁻¹ * (shortCutoff N)⁻¹ / l + tauScale N / N))) ≤
          ∑ j ∈ Finset.univ.erase i,
            (|c.primP N l t (Z i) (Z j)| / l + |c.primB N l t (Z i) (Z j)|)} ≤
        ENNReal.ofReal (Real.exp (-a)) := by
    intro l hl
    have hl0 : 0 < l := by
      rcases hl with rfl | rfl
      · exact hm0
      · exact hτ0
    obtain ⟨hP, hB, hG⟩ := hmeasF l hl
    have hrow := (hrows l hl).1
    refine pi_row_union_nonneg μ hN1 (fun z z' => |c.primP N l t z z'| / l + |c.primB N l t z z'|)
      ((hP.abs.div_const l).add hB.abs).measurable _ (by positivity) (fun z z' => ⟨by positivity, ?_⟩)
      (C₅ * Real.log N ^ κ₅ * tauScale N) (fun z => ?_) a ha0
    · have := h4 N hN4 c hc t ht l hl z z'
      calc |c.primP N l t z z'| / l + |c.primB N l t z z'| =
          (|c.primP N l t z z'| + l * |c.primB N l t z z'|) / l := by field_simp
        _ ≤ C₄ * ((N : ℝ)⁻¹ * (shortCutoff N)⁻¹ + l * tauScale N / N) / l :=
          div_le_div_of_nonneg_right this hl0.le
        _ = _ := by field_simp
    · have hFi := (hFint l hl).1 z
      have hle : ∫ z', (|c.primP N l t z z'| / l + |c.primB N l t z z'|) ∂μ ≤
          (∫ z', (|c.primP N l t z z'| + l * |c.primB N l t z z'| +
            ‖c.gP N l t z z'‖) ∂μ) / l := by
        rw [← integral_div]
        refine hFle l hl _ _ (hFi.div_const l) (fun z' => by positivity) (fun z' => ?_)
        have : |c.primP N l t z z'| / l + |c.primB N l t z z'| =
            (|c.primP N l t z z'| + l * |c.primB N l t z z'|) / l := by field_simp
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith [norm_nonneg (c.gP N l t z z')]) hl0.le
      have := (hrow z)
      calc (N : ℝ) * ∫ z', (|c.primP N l t z z'| / l + |c.primB N l t z z'|) ∂μ
          ≤ N * ((∫ z', (|c.primP N l t z z'| + l * |c.primB N l t z z'| +
            ‖c.gP N l t z z'‖) ∂μ) / l) := mul_le_mul_of_nonneg_left hle hNpos.le
        _ = ((N : ℝ) * ∫ z', (|c.primP N l t z z'| + l * |c.primB N l t z z'| +
            ‖c.gP N l t z z'‖) ∂μ) / l := by ring
        _ ≤ (C₅ * Real.log N ^ κ₅ * (l * tauScale N)) / l :=
            div_le_div_of_nonneg_right this hl0.le
        _ = _ := by field_simp
  -- events for `g^m`
  have hlm : mScale N = mScale N ∨ mScale N = tauScale N := Or.inl rfl
  obtain ⟨hPm, hBm, hGm⟩ := hmeasF _ hlm
  have hbG : 0 < (|Cs| + 1) * mScale N * Mscale N := by positivity
  have hGbd : ∀ z z', ‖c.gP N (mScale N) t z z'‖ ≤ (|Cs| + 1) * mScale N * Mscale N := by
    intro z z'
    have := h6 N hN6 c hc t ht _ hlm z z'
    have h2 : Cs * mScale N * Mscale N ≤ (|Cs| + 1) * mScale N * Mscale N := by
      have : Cs ≤ |Cs| + 1 := by linarith [le_abs_self Cs]
      have h3 : 0 ≤ mScale N * Mscale N := by positivity
      nlinarith
    linarith
  have hgF : ∀ z z' : Phase, ‖c.gP N (mScale N) t z z'‖ ≤
      |c.primP N (mScale N) t z z'| + mScale N * |c.primB N (mScale N) t z z'| +
        ‖c.gP N (mScale N) t z z'‖ := fun z z' => by
    have := abs_nonneg (c.primP N (mScale N) t z z')
    have := mul_nonneg hm0.le (abs_nonneg (c.primB N (mScale N) t z z'))
    linarith
  have hGrow : ∀ z, (N : ℝ) * ∫ z', ‖c.gP N (mScale N) t z z'‖ ∂μ ≤
      C₅ * Real.log N ^ κ₅ * (mScale N * tauScale N) := fun z =>
    calc (N : ℝ) * ∫ z', ‖c.gP N (mScale N) t z z'‖ ∂μ
        ≤ N * ∫ z', (|c.primP N (mScale N) t z z'| + mScale N * |c.primB N (mScale N) t z z'| +
            ‖c.gP N (mScale N) t z z'‖) ∂μ :=
          mul_le_mul_of_nonneg_left (hFle _ hlm _ _ ((hFint _ hlm).1 z) (fun _ => norm_nonneg _)
            (hgF z)) hNpos.le
      _ ≤ _ := (hrows _ hlm).1 z
  have hGcol : ∀ z', (N : ℝ) * ∫ z, ‖c.gP N (mScale N) t z z'‖ ∂μ ≤
      C₅ * Real.log N ^ κ₅ * (mScale N * tauScale N) := fun z' =>
    calc (N : ℝ) * ∫ z, ‖c.gP N (mScale N) t z z'‖ ∂μ
        ≤ N * ∫ z, (|c.primP N (mScale N) t z z'| + mScale N * |c.primB N (mScale N) t z z'| +
            ‖c.gP N (mScale N) t z z'‖) ∂μ :=
          mul_le_mul_of_nonneg_left (hFle _ hlm _ _ ((hFint _ hlm).2 z') (fun _ => norm_nonneg _)
            (fun z => hgF z z')) hNpos.le
      _ ≤ _ := (hrows _ hlm).2.1 z'
  have Grow : Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ i : Fin N, 2 * (C₅ * Real.log N ^ κ₅ * (mScale N * tauScale N) +
          (a + Real.log N) * ((|Cs| + 1) * mScale N * Mscale N)) ≤
        ∑ j ∈ Finset.univ.erase i, ‖c.gP N (mScale N) t (Z i) (Z j)‖} ≤
      ENNReal.ofReal (Real.exp (-a)) :=
    pi_row_union_nonneg μ hN1 (fun z z' => ‖c.gP N (mScale N) t z z'‖) hGm.norm
      _ hbG (fun z z' => ⟨norm_nonneg _, hGbd z z'⟩) _ hGrow a ha0
  have Gcol : Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ i : Fin N, 2 * (C₅ * Real.log N ^ κ₅ * (mScale N * tauScale N) +
          (a + Real.log N) * ((|Cs| + 1) * mScale N * Mscale N)) ≤
        ∑ j ∈ Finset.univ.erase i, ‖c.gP N (mScale N) t (Z j) (Z i)‖} ≤
      ENNReal.ofReal (Real.exp (-a)) :=
    pi_row_union_nonneg μ hN1 (fun z z' => ‖c.gP N (mScale N) t z' z‖)
      (measurable_uncurry_swap (fun p : Phase × Phase => ‖c.gP N (mScale N) t p.1 p.2‖)
        hGm.norm) _ hbG (fun z z' => ⟨norm_nonneg _, hGbd z' z⟩) _
      (fun z => hGcol z) a ha0
  -- assemble
  have hU := four_events_le (A := A) hp1 (PBevent _ hlm) (PBevent _ (Or.inr rfl)) Grow Gcol
  refine (measure_mono ?_).trans hU
  intro Z hZ
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hcon
  obtain ⟨⟨⟨hE1, hE2⟩, hE3⟩, hE4⟩ := hcon
  apply hZ
  have hAp : (A + 10) * pScale N ≥ 0 := by positivity
  have hC5 : C₅ * Real.log N ^ κ₅ ≤ |C₅| * Real.log N ^ κ :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (hLκ _ (le_max_left _ _)) (abs_nonneg _))
  have hC5' : |C₅| * Real.log N ^ κ ≥ 0 := by positivity
  -- the `P`, `B` arithmetic
  have arith1 : ∀ l : ℝ, 0 < l → ∀ S : ℝ,
      S < 2 * (C₅ * Real.log N ^ κ₅ * tauScale N +
        (a + Real.log N) * (C₄ * ((N : ℝ)⁻¹ * (shortCutoff N)⁻¹ / l + tauScale N / N))) →
      S ≤ 2 * Kc * Real.log N ^ κ * (tauScale N + pScale N / (N * l * shortCutoff N)) := by
    intro l hl0 S hS
    set X := pScale N / (N * l * shortCutoff N) with hX
    have hX0 : 0 ≤ X := by positivity
    have e1 : (N : ℝ)⁻¹ * (shortCutoff N)⁻¹ / l * pScale N = X := by
      rw [hX]; field_simp
    have h1 : (a + Real.log N) * (C₄ * ((N : ℝ)⁻¹ * (shortCutoff N)⁻¹ / l)) ≤
        (A + 10) * C₄ * X := by
      calc (a + Real.log N) * (C₄ * ((N : ℝ)⁻¹ * (shortCutoff N)⁻¹ / l)) ≤
          ((A + 10) * pScale N) * (C₄ * ((N : ℝ)⁻¹ * (shortCutoff N)⁻¹ / l)) :=
            mul_le_mul_of_nonneg_right hsb (by positivity)
        _ = (A + 10) * C₄ * ((N : ℝ)⁻¹ * (shortCutoff N)⁻¹ / l * pScale N) := by ring
        _ = _ := by rw [e1]
    have h2 : (a + Real.log N) * (C₄ * (tauScale N / N)) ≤ (A + 10) * C₄ * tauScale N := by
      have hpn : pScale N / N ≤ 1 := (div_le_one hNpos).2 hpN
      calc (a + Real.log N) * (C₄ * (tauScale N / N)) ≤
          ((A + 10) * pScale N) * (C₄ * (tauScale N / N)) :=
            mul_le_mul_of_nonneg_right hsb (by positivity)
        _ = (A + 10) * C₄ * tauScale N * (pScale N / N) := by ring
        _ ≤ (A + 10) * C₄ * tauScale N * 1 :=
            mul_le_mul_of_nonneg_left hpn (by positivity)
        _ = _ := by ring
    have h3 : (a + Real.log N) * (C₄ * ((N : ℝ)⁻¹ * (shortCutoff N)⁻¹ / l + tauScale N / N)) ≤
        (A + 10) * C₄ * X + (A + 10) * C₄ * tauScale N := by
      rw [mul_add, mul_add]; linarith
    have h4 : (A + 10) * C₄ * X ≤ (A + 10) * C₄ * Real.log N ^ κ * X := by
      have : 0 ≤ (A + 10) * C₄ * X := by positivity
      nlinarith
    have h5 : (A + 10) * C₄ * tauScale N ≤ (A + 10) * C₄ * Real.log N ^ κ * tauScale N := by
      have : 0 ≤ (A + 10) * C₄ * tauScale N := by positivity
      nlinarith
    have h6 : C₅ * Real.log N ^ κ₅ * tauScale N ≤ |C₅| * Real.log N ^ κ * tauScale N :=
      mul_le_mul_of_nonneg_right hC5 hτ0.le
    have h7 : 0 ≤ Real.log N ^ κ * (|Cs| + 1) * (A + 10) := by positivity
    have h8 : 0 ≤ Real.log N ^ κ * tauScale N := by positivity
    have h9 : 0 ≤ Real.log N ^ κ * X := by positivity
    rw [hKc]
    have q1 := mul_nonneg h8 (abs_nonneg C₅)
    have q2 := mul_nonneg h9 (abs_nonneg C₅)
    have q3 := mul_nonneg h8 (show (0:ℝ) ≤ (A + 10) * (|Cs| + 1) by positivity)
    have q4 := mul_nonneg h9 (show (0:ℝ) ≤ (A + 10) * (|Cs| + 1) by positivity)
    have q5 : 0 ≤ (A + 10) * C₄ * Real.log N ^ κ * X := by positivity
    have q6 : 0 ≤ (A + 10) * C₄ * Real.log N ^ κ * tauScale N := by positivity
    nlinarith
  have hmP := arith1 _ hm0
  have htP := arith1 _ hτ0
  refine ⟨?_, ?_⟩
  · intro l hl i
    rcases hl with rfl | rfl
    · exact (arith1 _ hm0 _ (hE1 i)).trans (by rfl)
    · exact (arith1 _ hτ0 _ (hE2 i)).trans (by rfl)
  · intro i
    rw [Finset.sum_add_distrib]
    have e3 := hE3 i
    have e4 := hE4 i
    set R := C₅ * Real.log N ^ κ₅ * (mScale N * tauScale N) +
      (a + Real.log N) * ((|Cs| + 1) * mScale N * Mscale N) with hR
    have hmM : 0 ≤ mScale N * Mscale N := by positivity
    have h1 : (a + Real.log N) * ((|Cs| + 1) * mScale N * Mscale N) ≤
        (A + 10) * (|Cs| + 1) * (mScale N * (pScale N * Mscale N)) := by
      calc (a + Real.log N) * ((|Cs| + 1) * mScale N * Mscale N) ≤
          ((A + 10) * pScale N) * ((|Cs| + 1) * mScale N * Mscale N) :=
            mul_le_mul_of_nonneg_right hsb (by positivity)
        _ = _ := by ring
    have h2 : C₅ * Real.log N ^ κ₅ * (mScale N * tauScale N) ≤
        |C₅| * Real.log N ^ κ * (mScale N * tauScale N) :=
      mul_le_mul_of_nonneg_right hC5 (by positivity)
    set u := Real.log N ^ κ * (mScale N * tauScale N) with hu
    set v := Real.log N ^ κ * (mScale N * (pScale N * Mscale N)) with hv
    have hu0 : 0 ≤ u := by positivity
    have hv0 : 0 ≤ v := by positivity
    have h3 : (A + 10) * (|Cs| + 1) * (mScale N * (pScale N * Mscale N)) ≤
        (A + 10) * (|Cs| + 1) * (Real.log N ^ κ * (mScale N * (pScale N * Mscale N))) := by
      have : 0 ≤ (A + 10) * (|Cs| + 1) * (mScale N * (pScale N * Mscale N)) := by positivity
      nlinarith
    have q1 := mul_nonneg hu0 (abs_nonneg C₅)
    have q2 := mul_nonneg hv0 (show (0:ℝ) ≤ (A + 10) * (|Cs| + 1) by positivity)
    have q3 := mul_nonneg hu0 (show (0:ℝ) ≤ (A + 10) * C₄ by positivity)
    have q4 := mul_nonneg hv0 (show (0:ℝ) ≤ (A + 10) * C₄ by positivity)
    have q5 := mul_nonneg hu0 (show (0:ℝ) ≤ (A + 10) * (|Cs| + 1) by positivity)
    have q6 := mul_nonneg hv0 (abs_nonneg C₅)
    have e : 2 * Kc * Real.log N ^ κ * mScale N * (tauScale N + pScale N * Mscale N) =
        2 * Kc * (u + v) := by rw [hu, hv]; ring
    rw [e, hKc]
    linarith

end CoulombCutoff
