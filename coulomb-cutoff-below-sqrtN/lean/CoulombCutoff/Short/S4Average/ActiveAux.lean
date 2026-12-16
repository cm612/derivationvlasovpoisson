module

public import CoulombCutoff.Short.S4Average.Weights
public import CoulombCutoff.Short.S4Average.VisitH
public import CoulombCutoff.Short.S4Average.CapsLip
public import CoulombCutoff.Short.S4Average.Rows
public import CoulombCutoff.Short.S4Average.TimeChange
public import CoulombCutoff.Short.S3Product.ForceRows
public import CoulombCutoff.Short.S3Product.Parameter

/-!
# Support for `eq:active`: pointwise bounds through `H`

Support file of `Active.lean` (`eq:active`, rev4 (4.8), L595-601; node A.S4.10).
(i) `gP_tau_le_Hvisit`: the second bound of `eq:active` pair by pair,
`|g^τ(z,z')| ≲ (log N) τ M H(z,z') + τ²/N` ("use `eq:caps` and `eq:visit` with `r₀ ≥ ε` and sum
over shells"): on each shell the uncentred primitive is locally constant in `v` without a visit
(`caps_g_lip_explicit` with visit time `0`), and otherwise `|g^τ_unc| ≲ τ/(N r² ⟨u⟩)`
(`caps_g_lip`, `caps_g_tau_arith`) while the visit gives `H ≳ min(1, r₀²/r²)/⟨u⟩`
(`visit_implies_H`), so the shell costs `≲ τ H/(N min(r², r₀²)) ≤ τ M H`; the centring costs
`τ r_k/N` (`caps_centre_grad_lip`).
(ii) `kernel_le_far_add_Hvisit`: `N⁻¹|K_ε(x - x')| ≤ h_far(z,z') + 4 M H(z,z')`, where `h_far` is
the part beyond `m` ("use `H` within `m`": `H ≥ 1/4` within distance `m`).
(iii) `farRow_bernstein`: Bernstein for the rows of `h_far` ("beyond `m`, where the absolute row has
bounded mean and `p/(N m²) = o(1)`"), with the union bound over the rows.
Differs from the paper: none beyond the explicit constants (a factor `log N` from the number of
shells in (i)).

Main declarations: `gP_tau_le_Hvisit`, `farKernel`, `kernel_le_far_add_Hvisit`,
`farRow_bernstein`, `AvgCtx.rowH_lt_of_weight_pos`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `ε ≤ r₀` (`N^{-51/100} ≤ N^{-13/30}`). -/
theorem shortCutoff_le_r0Scale {N : ℕ} (hN : 1 ≤ N) : shortCutoff N ≤ r0Scale N :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)

/-- `ε ≤ τ` (`N^{-51/100} ≤ N^{-2/15}`). -/
theorem shortCutoff_le_tauScale {N : ℕ} (hN : 1 ≤ N) : shortCutoff N ≤ tauScale N :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)

/-- `ε ≤ r_k`. -/
theorem shortCutoff_le_shellScale {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    shortCutoff N ≤ shellScale N k := by
  unfold shellScale
  have := shortCutoff_pos hN
  have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  nlinarith

/-- `H ≥ 0`. -/
theorem AvgCtx.Hvisit_nonneg (c : AvgCtx) (N : ℕ) (t : ℝ) (z z' : Phase) :
    0 ≤ c.Hvisit N t z z' := by
  have h1 := frac_mem (c.Iint_nonneg N t z z')
  have h2 := Hvisit_second_mem N z z'
  unfold AvgCtx.Hvisit
  linarith [h1.1, h2.1]

/-- Arithmetic of the visit step of `gP_tau_le_Hvisit`: if `c₈ min(1, r₀²/ρ²)/U ≤ H` with
`ε ≤ ρ ≤ r`, `ε ≤ r₀`, then `C τ/(N r² U) ≤ (C/c₈) τ (N ε²)⁻¹ H`. -/
theorem visit_shell_arith {C c₈ τ N ε r₀ ρ r U H : ℝ} (hC : 0 ≤ C) (hc₈ : 0 < c₈) (hτ : 0 ≤ τ)
    (hN : 0 < N) (hε : 0 < ε) (hεr₀ : ε ≤ r₀) (hερ : ε ≤ ρ) (hρr : ρ ≤ r) (hU : 1 ≤ U)
    (hH : c₈ * min 1 (r₀ ^ 2 / ρ ^ 2) / U ≤ H) :
    C * τ / (N * r ^ 2 * U) ≤ C / c₈ * τ * (N * ε ^ 2)⁻¹ * H := by
  have hρ : 0 < ρ := lt_of_lt_of_le hε hερ
  have hr : 0 < r := lt_of_lt_of_le hρ hρr
  have hU0 : 0 < U := by linarith
  set m := min 1 (r₀ ^ 2 / ρ ^ 2) with hm
  have hmr : ε ^ 2 ≤ m * r ^ 2 := by
    rcases min_choice 1 (r₀ ^ 2 / ρ ^ 2) with h | h
    · rw [hm, h, one_mul]
      exact pow_le_pow_left₀ hε.le (hερ.trans hρr) 2
    · rw [hm, h]
      have h1 : r₀ ^ 2 ≤ r₀ ^ 2 / ρ ^ 2 * r ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρr 2) (sq_nonneg _)
      exact (pow_le_pow_left₀ hε.le hεr₀ 2).trans h1
  have hHU : c₈ * m ≤ H * U := by
    rw [div_le_iff₀ hU0] at hH; exact hH
  have key : 1 / (r ^ 2 * U) ≤ H / (c₈ * ε ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : c₈ * ε ^ 2 ≤ c₈ * (m * r ^ 2) := mul_le_mul_of_nonneg_left hmr hc₈.le
    nlinarith
  calc C * τ / (N * r ^ 2 * U) = C * τ / N * (1 / (r ^ 2 * U)) := by
        field_simp
    _ ≤ C * τ / N * (H / (c₈ * ε ^ 2)) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = C / c₈ * τ * (N * ε ^ 2)⁻¹ * H := by field_simp

/-- **Second bound of `eq:active`, pair by pair** (A.S4.10): `|g^τ(z,z')| ≤ C_a (log N) τ M H(z,z')
+ C_b τ²/N`. -/
theorem gP_tau_le_Hvisit :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ Ca Cb : ℝ, 0 ≤ Ca ∧ 0 ≤ Cb ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx,
    c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
      ‖c.gP N (tauScale N) t z z'‖ ≤
        Ca * Real.log N * tauScale N * Mscale N * c.Hvisit N t z z' +
          Cb * tauScale N ^ 2 / N := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨A, LQ, hA0, hLQ0, N₁, hlip⟩ := caps_g_lip χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₂, hlipE⟩ := caps_g_lip_explicit χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₃, hCG⟩ := caps_centre_grad_lip χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨c₈, hc₈, N₄, hvis⟩ := visit_implies_H χ hχ ω hω T hT c' hc' C Ψ 6 (by norm_num)
  set Cg : ℝ := 8 * |Ψ| * (8 * A + 5) + 20 * LQ * |Ψ| * (A + 2) ^ 2 with hCg
  have hCg0 : 0 ≤ Cg :=
    add_nonneg (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLQ0) (abs_nonneg _)) (sq_nonneg _))
  have hCC0 : 0 ≤ centreConst c' C Ψ := by
    unfold centreConst; have := (centreLip_spec (C := C) hc').1; positivity
  refine ⟨5 * (Cg / c₈), 8 * centreConst c' C Ψ, by positivity, by positivity,
    max (max (max N₁ N₂) (max N₃ N₄)) 3, ?_⟩
  intro N hN c hc t ht z z'
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN1', hN2'⟩, ⟨hN3', hN4'⟩⟩, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hl : tauScale N = mScale N ∨ tauScale N = tauScale N := Or.inr rfl
  have hl0 := tauScale_pos hN1
  have hl1 := tauScale_le_one hN1
  have hε := shortCutoff_pos hN1
  have hsum := AvgCtx.primPB_eq_sum hχ hω hc hN1 ht hl0 hl1
  set τ := tauScale N with hτ
  set K := Finset.range (shellCount N + 1) with hK
  set U := angleBr (z.2 - z'.2) with hU
  have hU1 : 1 ≤ U := one_le_angleBr _
  set H := c.Hvisit N t z z' with hH
  have hH0 : 0 ≤ H := c.Hvisit_nonneg N t z z'
  set Lk : ℕ → ℝ := fun k => if visitTime c N k τ t z z' = 0 then 0 else
    Cg * τ / (N * shellScale N k ^ 2 * U) with hLk
  have hLk0 : ∀ k, 0 ≤ Lk k := by
    intro k
    simp only [hLk]
    split_ifs
    · exact le_rfl
    · have := shellScale_pos hN1 k
      exact div_nonneg (mul_nonneg hCg0 hl0.le) (by positivity)
  set L : ℝ := ∑ k ∈ K, (Lk k + centreConst c' C Ψ * τ * shellScale N k / N) with hL
  have hL0 : 0 ≤ L := by
    refine Finset.sum_nonneg fun k hk => add_nonneg (hLk0 k) ?_
    have := shellScale_pos hN1 k
    positivity
  have hLip : ∀ k ∈ K, ∀ᶠ v in nhds z.2,
      ‖c.primPUncQ (c.shellKernel N k) N τ t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N τ t (z.1, z.2) z'‖ ≤ Lk k * ‖v - z.2‖ := by
    intro k hk
    have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    by_cases hV : visitTime c N k τ t z z' = 0
    · have := hlipE N hN2' c hc t ht τ hl k hk' z z'
      filter_upwards [this] with v hv
      simp only [hLk, hV, ite_true, zero_mul]
      simpa [hV] using hv
    · obtain ⟨V, W, hV0, hV1, hV2, hW0, hW1, hW2, hev⟩ := hlip N hN1' c hc t ht τ hl k hk' z z'
      have harith := caps_g_tau_arith (abs_nonneg Ψ) hA0 hLQ0 (shellScale_pos hN1 k)
        (shellScale_le_four hN1 hk') (shellScale_le_four_tau hN1 hk') (norm_nonneg (z.2 - z'.2))
        (tauScale_le_one hN1) hNpos hV0 hV1 hV2 hW0 hW1 hW2 (one_le_angleBr _) angleBr_le
        (fun h => angleBr_le_two_mul h) (fun h => angleBr_le_two h)
      filter_upwards [hev] with v hv
      simp only [hLk, hV, ite_false]
      exact hv.trans (mul_le_mul_of_nonneg_right harith (norm_nonneg _))
  have hev := (Filter.eventually_all_finset K).2 hLip
  have hmain : ‖c.gP N τ t z z'‖ ≤ L := by
    unfold AvgCtx.gP gradV
    refine norm_gradient_le_of_lip hL0 ?_
    filter_upwards [hev] with v hv
    rw [Prod.mk.eta, (hsum (z.1, v) z').1, (hsum z z').1, ← Finset.sum_sub_distrib]
    rw [hL, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 := hv k hk
    have h2 := hCG N hN3' c hc t ht τ hl k hk' z z' v
    have e : c.primPQ (c.shellKernel N k) N τ t (z.1, v) z' -
          c.primPQ (c.shellKernel N k) N τ t z z' =
        (c.primPUncQ (c.shellKernel N k) N τ t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N τ t z z') +
        ((c.primPQ (c.shellKernel N k) N τ t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N τ t (z.1, v) z') -
        (c.primPQ (c.shellKernel N k) N τ t z z' -
          c.primPUncQ (c.shellKernel N k) N τ t z z')) := by ring
    rw [e]
    rw [Prod.mk.eta] at h1
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add h1 h2
  refine hmain.trans ?_
  -- each shell costs at most `(C_g / c₈) τ M H`
  have hLkle : ∀ k ∈ K, Lk k ≤ Cg / c₈ * τ * Mscale N * H := by
    intro k hk
    have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    by_cases hV : visitTime c N k τ t z z' = 0
    · simp only [hLk, hV, ite_true]
      have := one_le_Mscale hN1
      positivity
    · simp only [hLk, hV, ite_false]
      have hne : volume ({s : ℝ | ‖c.relPos t s z z'‖ ≤ 3 * shellScale N k} ∩
          Set.Ioc 0 τ) ≠ 0 := by
        intro h0
        apply hV
        simp only [visitTime, h0, ENNReal.toReal_zero]
      obtain ⟨s, hsS, hsI⟩ := MeasureTheory.nonempty_of_measure_ne_zero hne
      set ρ := min (shellScale N k) (2 * τ) with hρ
      have hερ : shortCutoff N ≤ ρ :=
        le_min (shortCutoff_le_shellScale hN1 k) (by linarith [shortCutoff_le_tauScale hN1])
      have hρ2 : ρ ≤ 2 * τ := min_le_right _ _
      have hvisit : ‖c.relPos t s z z'‖ ≤ 6 * ρ := by
        have h4 := shellScale_le_four_tau hN1 hk'
        have hs : ‖c.relPos t s z z'‖ ≤ 3 * shellScale N k := hsS
        rcases min_choice (shellScale N k) (2 * τ) with h | h
        · rw [hρ, h]; have := shellScale_pos hN1 k; linarith
        · rw [hρ, h]; linarith
      have hHv := hvis N hN4' c hc t ht ρ hερ hρ2 z z' ⟨s, ⟨hsI.1.le, hsI.2⟩, hvisit⟩
      have hM : Mscale N = ((N : ℝ) * shortCutoff N ^ 2)⁻¹ := rfl
      rw [hM]
      exact visit_shell_arith hCg0 hc₈ hl0.le hNpos hε (shortCutoff_le_r0Scale hN1) hερ
        (min_le_left _ _) hU1 hHv
  have hlog := shellCount_add_one_le hN3
  have hS2 := shellScale_sum_le hN1
  have t1 : ∑ k ∈ K, Lk k ≤ 5 * (Cg / c₈) * Real.log N * τ * Mscale N * H := by
    refine (Finset.sum_le_sum hLkle).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h0 : 0 ≤ Cg / c₈ * τ * Mscale N * H := by
      have := one_le_Mscale hN1
      positivity
    have : ((shellCount N + 1 : ℕ) : ℝ) ≤ 5 * Real.log N := by push_cast; exact hlog
    calc ((shellCount N + 1 : ℕ) : ℝ) * (Cg / c₈ * τ * Mscale N * H)
        ≤ 5 * Real.log N * (Cg / c₈ * τ * Mscale N * H) := mul_le_mul_of_nonneg_right this h0
      _ = _ := by ring
  have t2 : ∑ k ∈ K, centreConst c' C Ψ * τ * shellScale N k / N ≤
      8 * centreConst c' C Ψ * τ ^ 2 / N := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    calc centreConst c' C Ψ * τ * ∑ k ∈ K, shellScale N k ≤ centreConst c' C Ψ * τ * (8 * τ) :=
          mul_le_mul_of_nonneg_left hS2 (by positivity)
      _ = 8 * centreConst c' C Ψ * τ ^ 2 := by ring
  rw [hL, Finset.sum_add_distrib]
  linarith

/-- If `w_i > 0` then `∑_{k≠i} H_{ik} < 2 D₀` (`χ = 0` on `[2, ∞)`; A.S4.10). -/
theorem AvgCtx.rowH_lt_of_weight_pos {c : AvgCtx} (hχ : IsCutoffProfile c.χ) {N : ℕ} (hN : 1 ≤ N)
    (t : ℝ) (Z : Config N) (i : Fin N) (h : 0 < c.weight N t Z i) :
    c.rowH N t Z i < 2 * D0Scale N := by
  by_contra hcon
  push Not at hcon
  have hD : 0 < D0Scale N := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have h2 : 2 ≤ (D0Scale N)⁻¹ * c.rowH N t Z i := by
    rw [le_inv_mul_iff₀ hD]; linarith
  have h0 := hχ.eq_zero _ h2
  unfold AvgCtx.weight at h
  linarith

/-- `eq:bounds` and the classical solution give the `SlicedBounds` of §3 (as
`slicedBounds_of_vpBounds` of `S5Consequences`, which is downstream of this file). -/
theorem AvgCtx.slicedBounds_of_fits {c : AvgCtx} {χ : ℝ → ℝ} {ω T c' C Ψ : ℝ}
    (hc : c.Fits χ ω T c' C Ψ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1)) :
    SlicedBounds c.ω c.f t c' C := by
  have hb := hc.2.2.bounds t ht
  have hf := hc.2.2.sol
  refine ⟨hb.pos, hf.contDiff.continuous.comp (continuous_const.prodMk continuous_id), hb.decay,
    hb.field_le, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable t)
    (Filter.Eventually.of_forall fun z => hf.nonneg t z), hb.integral_eq_one, ENNReal.ofReal_one]

/-- The part of `N⁻¹ |K_ε(x - x')|` beyond distance `m` ("Bernstein beyond `m`"; A.S4.10). -/
noncomputable def farKernel (ω : ℝ) (N : ℕ) (z z' : Phase) : ℝ :=
  if mScale N < ‖z.1 - z'.1‖ then
    (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) (z.1 - z'.1)‖ else 0

/-- `farKernel` is jointly measurable. -/
theorem measurable_farKernel (ω : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (Function.uncurry (farKernel ω N)) := by
  have hd : Continuous (fun p : Phase × Phase => p.1.1 - p.2.1) :=
    (continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)
  have hK : Continuous (fun p : Phase × Phase =>
      (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) (p.1.1 - p.2.1)‖) :=
    continuous_const.mul ((continuous_maxCutoffKernel ω (shortCutoff_pos hN)).comp hd).norm
  exact Measurable.ite (measurableSet_lt measurable_const hd.norm.measurable) hK.measurable
    measurable_const

/-- `0 ≤ farKernel ≤ (N m²)⁻¹` (`|K_ε(x)| ≤ |x|⁻²`). -/
theorem farKernel_mem {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {N : ℕ} (hN : 1 ≤ N) (z z' : Phase) :
    farKernel ω N z z' ∈ Set.Icc (0 : ℝ) (((N : ℝ) * mScale N ^ 2)⁻¹) := by
  have hm := mScale_pos hN
  unfold farKernel
  split_ifs with h
  · refine ⟨by positivity, ?_⟩
    have h1 := norm_maxCutoffKernel_le_inv_sq hω (shortCutoff_pos hN) (z.1 - z'.1)
    have h2 : (‖z.1 - z'.1‖ ^ 2)⁻¹ ≤ (mScale N ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le h.le 2)
    rw [mul_inv]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  · exact ⟨le_rfl, by positivity⟩

/-- The rows of `farKernel` have bounded mean: `N ∫ h_far(z, ·) dμ_t ≤ K₁` ("the absolute row has
bounded mean"). -/
theorem farKernel_row_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ} {t c' C : ℝ}
    (hc' : 0 < c') (hb : SlicedBounds ω f t c' C) {N : ℕ} (hN : 1 ≤ N) (z : Phase) :
    (N : ℝ) * ∫ z', farKernel ω N z z' ∂(vlasovMeasure f t) ≤ kernelMassConst c' C := by
  have := hb.isProbabilityMeasure
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hε := shortCutoff_pos hN
  have hcont : Continuous (fun z' : Phase => ‖maxCutoffKernel ω (shortCutoff N) (z.1 - z'.1)‖) :=
    ((continuous_maxCutoffKernel ω hε).comp (continuous_const.sub continuous_fst)).norm
  have hgi : Integrable (fun z' : Phase =>
      (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) (z.1 - z'.1)‖) (sliceMeasure f t) :=
    Integrable.of_bound (continuous_const.mul hcont).aestronglyMeasurable
      ((N : ℝ)⁻¹ * (shortCutoff N ^ 2)⁻¹) (Filter.Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_maxCutoffKernel_le_eps hω hε _) (by positivity))
  have hle : ∫ z', farKernel ω N z z' ∂(vlasovMeasure f t) ≤
      ∫ z', (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) (z.1 - z'.1)‖ ∂(sliceMeasure f t) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z' =>
      (farKernel_mem hω hN z z').1) hgi (Filter.Eventually.of_forall fun z' => ?_)
    unfold farKernel
    split_ifs
    · exact le_rfl
    · positivity
  rw [integral_const_mul] at hle
  have h2 := integral_kernel_norm_le hω hc' hb hε z.1
  calc (N : ℝ) * ∫ z', farKernel ω N z z' ∂(vlasovMeasure f t)
      ≤ N * ((N : ℝ)⁻¹ * ∫ z', ‖maxCutoffKernel ω (shortCutoff N) (z.1 - z'.1)‖
          ∂(sliceMeasure f t)) := mul_le_mul_of_nonneg_left hle hNpos.le
    _ = ∫ z', ‖maxCutoffKernel ω (shortCutoff N) (z.1 - z'.1)‖ ∂(sliceMeasure f t) := by
        field_simp
    _ ≤ kernelMassConst c' C := h2

/-- `H ≥ 1/4` within distance `m`, so `N⁻¹ |K_ε(x - x')| ≤ h_far(z,z') + 4 M H(z,z')`
("use `H` within `m`"; `|K_ε| ≤ ε⁻²`). -/
theorem kernel_le_far_add_Hvisit {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (c : AvgCtx) {N : ℕ}
    (hN : 1 ≤ N) (t : ℝ) (z z' : Phase) :
    (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) (z.1 - z'.1)‖ ≤
      farKernel ω N z z' + 4 * Mscale N * c.Hvisit N t z z' := by
  have hH0 := c.Hvisit_nonneg N t z z'
  have hM1 := one_le_Mscale hN
  unfold farKernel
  split_ifs with h
  · have : 0 ≤ 4 * Mscale N * c.Hvisit N t z z' := by positivity
    linarith
  · push Not at h
    have hm := mScale_pos hN
    have hε := shortCutoff_pos hN
    have hK : (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) (z.1 - z'.1)‖ ≤ Mscale N := by
      have := norm_maxCutoffKernel_le_eps hω hε (z.1 - z'.1)
      calc (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) (z.1 - z'.1)‖
          ≤ (N : ℝ)⁻¹ * (shortCutoff N ^ 2)⁻¹ := mul_le_mul_of_nonneg_left this (by positivity)
        _ = Mscale N := by rw [Mscale, mul_inv]
    -- the second term of `H` is at least `1/4`
    set b : ℝ := 1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2 with hb
    have hb1 : 1 ≤ b := by
      have : 0 ≤ ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2 := by positivity
      linarith
    have hb2 : b ≤ 2 := by
      have : ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      linarith
    have hq : (1 : ℝ) / 4 ≤ b ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
      nlinarith
    have hfr := frac_mem (c.Iint_nonneg N t z z')
    have hH : (1 : ℝ) / 4 ≤ c.Hvisit N t z z' := by
      unfold AvgCtx.Hvisit
      rw [← hb]
      linarith [hfr.1]
    nlinarith

/-- `p ≤ N m²` (`N^{7/50} ≤ N^{1/3}`). -/
theorem pScale_le_nat_mul_mScale_sq {N : ℕ} (hN : 1 ≤ N) :
    pScale N ≤ (N : ℝ) * mScale N ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have e : (N : ℝ) * mScale N ^ 2 = (N : ℝ) ^ (1 / 3 : ℝ) := by
    unfold mScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_one_add' hN0.le (by norm_num)]
    norm_num
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

/-- **Bernstein beyond `m`** (A.S4.10): with parameter `A`, every row of `h_far` is
`< 2 (K₁ + A + 8)`, using `p/(N m²) ≤ 1` and the union bound over the rows. -/
theorem farRow_bernstein {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ} {t c' C : ℝ}
    (hc' : 0 < c') (hb : SlicedBounds ω f t c' C) {N : ℕ} (hN : 1 ≤ N) {A : ℝ} (hA : 0 ≤ A) :
    ParamExceptional A N (vlasovMeasure f t)
      {Z | ∃ i : Fin N, 2 * (kernelMassConst c' C + (A + 8)) ≤
        ∑ k ∈ Finset.univ.erase i, farKernel ω N (Z i) (Z k)} := by
  have : IsProbabilityMeasure (vlasovMeasure f t) := hb.isProbabilityMeasure
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hm := mScale_pos hN
  set b : ℝ := ((N : ℝ) * mScale N ^ 2)⁻¹ with hbdef
  have hb0 : 0 < b := by positivity
  have hp1 := one_le_pScale hN
  have hB := pi_row_union_nonneg (vlasovMeasure f t) hN (farKernel ω N) (measurable_farKernel ω hN)
    b hb0 (farKernel_mem hω hN) (kernelMassConst c' C) (farKernel_row_le hω hc' hb hN)
    (A * pScale N) (by positivity)
  unfold ParamExceptional
  refine le_trans (measure_mono ?_) hB
  intro Z hZ
  obtain ⟨i, hi⟩ := hZ
  refine ⟨i, le_trans ?_ hi⟩
  have hlog := log_le_eight_mul_pScale hN
  have hpb : pScale N * b ≤ 1 := by
    rw [hbdef, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact pScale_le_nat_mul_mScale_sq hN
  have : (A * pScale N + Real.log N) * b ≤ A + 8 := by
    have h1 : (A * pScale N + Real.log N) * b ≤ (A + 8) * (pScale N * b) := by
      have : A * pScale N + Real.log N ≤ (A + 8) * pScale N := by linarith
      calc (A * pScale N + Real.log N) * b ≤ ((A + 8) * pScale N) * b :=
            mul_le_mul_of_nonneg_right this hb0.le
        _ = _ := by ring
    have h2 : (A + 8) * (pScale N * b) ≤ (A + 8) * 1 :=
      mul_le_mul_of_nonneg_left hpb (by linarith)
    linarith
  linarith

end CoulombCutoff
