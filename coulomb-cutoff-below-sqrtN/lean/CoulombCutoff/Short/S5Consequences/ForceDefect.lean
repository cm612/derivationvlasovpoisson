module

public import CoulombCutoff.Short.S5Consequences.Transfer
public import CoulombCutoff.Short.S2Log.Defs
public import CoulombCutoff.Short.S3Product.ForceAssembly

/-!
# The force defect in mean square (rev4 Remark 5, first claim)

Realises the first claim of Remark 5 (rev4 L755-761, R4.5.1; node A.S5.3): taking all labels in
`eq:force` and using the deterministic bound on the force on the exceptional set,
`E ∑_i |ΔF_i(t)|² ≲ 1/ε` for the interacting particles, `t ∈ [0, T]`.

Proof route (paper, made explicit): (i) `forceDefect_norm_le`: `|ΔF_i| ≤ ε⁻² + ‖E_t‖_∞` always
(`|K_ε| ≤ ε⁻²`); (ii) `eq:force` (A.S3.6, `force_sq_sum_le` with `I = Fin N`, the product-law
estimate for the sum of `|C_ik|²` with the exact normalisation `N/(N-1)` difference
absorbed in `C`) with parameter `A` large, transferred to `Z(t)` by A.S5.1
(`transfer_fixed_time_estimates`): off a set of probability `≤ e^{-(A-C)p} + C_D N^{-D}`
the sum is `≲ ε⁻¹`; (iii) on that set the sum is at most `N (ε⁻² + C)²`, a power of `N`,
killed by taking `A`, `D` large.  In Lean: `A = max 1 (C + 1)`, `D = 5`, the deterministic bound
`N (ε⁻² + |C|)² ≤ (1 + |C|)² N⁵` and `N⁵ e^{-p} ≤ 36!`; for `N` below the threshold of
`eq:force` the deterministic bound alone.
Differs from the paper: the expectation is a `lintegral` of `ENNReal.ofReal` (no integrability
claimed); the bound is for every `N ≥ 2` with enlarged constant (D6); the time `t` is any
`t ∈ [0, T]`, no integration in time.

Main declarations: `forceDefect_norm_le`, `E_forceDefect_sq_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Deterministic bound (R4.5.1, used on the exceptional set; A.S5.3): if `‖E_t‖ ≤ C` then
`|ΔF_i| ≤ ε⁻² + C`, `ε = N^{-51/100}`, since `|K_ε(x)| ≤ ε⁻²`. -/
theorem forceDefect_norm_le {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ} {t C : ℝ}
    (hE : ∀ x, ‖selfField ω f t x‖ ≤ C) {N : ℕ} (hN : 2 ≤ N) (Z : Config N) (i : Fin N) :
    ‖forceDefect ω f t Z i‖ ≤ ((shortCutoff N) ^ 2)⁻¹ + C := by
  have hε : 0 < shortCutoff N := shortCutoff_pos (by omega)
  have hω1 : |ω| = 1 := by rcases hω with rfl | rfl <;> simp
  have hK : ∀ x, ‖maxCutoffKernel ω (shortCutoff N) x‖ ≤ ((shortCutoff N) ^ 2)⁻¹ := fun x => by
    have hm : 0 < max ‖x‖ (shortCutoff N) := lt_of_lt_of_le hε (le_max_right _ _)
    unfold maxCutoffKernel
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hω1, one_mul, abs_of_pos (by positivity)]
    calc (max ‖x‖ (shortCutoff N) ^ 3)⁻¹ * ‖x‖
        ≤ (max ‖x‖ (shortCutoff N) ^ 3)⁻¹ * max ‖x‖ (shortCutoff N) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ = ((max ‖x‖ (shortCutoff N)) ^ 2)⁻¹ := by field_simp
      _ ≤ ((shortCutoff N) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le (le_max_right _ _) 2)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold forceDefect particleForce
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hE _))
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i,
        maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z j).1)‖
      ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ((shortCutoff N) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => hK _)) (by positivity)
    _ = ((N : ℝ)⁻¹ * ((N - 1 : ℕ) : ℝ)) * ((shortCutoff N) ^ 2)⁻¹ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ ((shortCutoff N) ^ 2)⁻¹ := by
        refine mul_le_of_le_one_left (by positivity) ?_
        rw [inv_mul_le_iff₀ hN0, mul_one]
        exact_mod_cast Nat.sub_le N 1
/-- `eq:bounds` with the classical solution gives the `SlicedBounds` of §3. -/
theorem slicedBounds_of_vpBounds {ω : ℝ} {f : ℝ → Phase → ℝ} {t c' C : ℝ}
    (hf : IsClassicalVPSolution ω f) (hb : VPBounds ω f t c' C) : SlicedBounds ω f t c' C := by
  refine ⟨hb.pos, hf.contDiff.continuous.comp (continuous_const.prodMk continuous_id), hb.decay,
    hb.field_le, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable t)
    (Filter.Eventually.of_forall fun z => hf.nonneg t z), hb.integral_eq_one, ENNReal.ofReal_one]

/-- `N⁻¹ ≤ ε` and `1 ≤ ε⁻¹`, `ε = N^{-51/100}`, for `N ≥ 1`. -/
theorem shortCutoff_bounds {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ (shortCutoff N)⁻¹ ∧ ((shortCutoff N) ^ 2)⁻¹ ≤ (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hε := shortCutoff_pos hN
  have hle : shortCutoff N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  refine ⟨one_le_inv₀ hε |>.2 hle, ?_⟩
  have hge : (N : ℝ)⁻¹ ≤ shortCutoff N := by
    unfold shortCutoff
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hNpos : (0 : ℝ) < N := by linarith
  rw [← inv_pow]
  exact pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hNpos hε).1 hge) 2

/-- `N^5 e^{-p} ≤ 36!` (`p = N^{7/50}`). -/
theorem pow_five_mul_exp_neg_pScale_le {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ 5 * Real.exp (-pScale N) ≤ (Nat.factorial 36 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp0 : 0 ≤ pScale N := by unfold pScale; positivity
  have h1 : (N : ℝ) ^ 5 ≤ pScale N ^ 36 := by
    unfold pScale
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h2 := Real.pow_div_factorial_le_exp (pScale N) hp0 36
  have hf : (0 : ℝ) < Nat.factorial 36 := by positivity
  rw [div_le_iff₀ hf] at h2
  calc (N : ℝ) ^ 5 * Real.exp (-pScale N) ≤ pScale N ^ 36 * Real.exp (-pScale N) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ (Real.exp (pScale N) * Nat.factorial 36) * Real.exp (-pScale N) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Nat.factorial 36 := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          mul_one]

/-- **Remark 5, first claim** (rev4 L755-761; R4.5.1; A.S5.3): `E ∑_i |ΔF_i(t)|² ≲ 1/ε`.
The constant `C` depends only on `ω, T, c, M, B`; for all `N ≥ 2`, `t ∈ [0, T]`. -/
theorem E_forceDefect_sq_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            ∫⁻ Z₀, ENNReal.ofReal (∑ i, ‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2) ∂(initialLaw fin N) ≤
              ENNReal.ofReal (C * (shortCutoff N)⁻¹) := by
  intro ω hω T hT c hc M B
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨c', hc', Cb, hVP⟩ := vp_bounds_holds ω hω T hT c hc M B
  obtain ⟨C₁, hC₁⟩ := transfer_fixed_time_estimates ω hω T hT c hc M B
  set A := max 1 (C₁ + 1) with hA
  obtain ⟨N₀, C_A, hF⟩ := force_sq_sum_le c' Cb hc' ω hω A (le_max_left _ _)
  obtain ⟨C_D, hCD⟩ := hC₁ 5 (by norm_num)
  set K := (1 + |Cb|) ^ 2 with hK
  set N₁ := max N₀ 2 with hN₁
  refine ⟨|C_A| + K * ((Nat.factorial 36 : ℝ) + |C_D| + (N₁ : ℝ) ^ 5), ?_⟩
  intro fin hfin f hf h0 N hN Φ hΦ t ht
  have := isProbabilityMeasure_initialLaw hfin N
  have hN1 : 1 ≤ N := by omega
  have hb := hVP fin hfin f hf h0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hε := shortCutoff_pos hN1
  obtain ⟨hεinv, hε2⟩ := shortCutoff_bounds hN1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hK0 : 0 ≤ K := by positivity
  -- deterministic bound
  set Bd : ℝ := K * (N : ℝ) ^ 5 with hBd
  have hdet : ∀ Z : Config N, ∑ i, ‖forceDefect ω f t Z i‖ ^ 2 ≤ Bd := by
    intro Z
    have hi : ∀ i, ‖forceDefect ω f t Z i‖ ^ 2 ≤ (1 + |Cb|) ^ 2 * (N : ℝ) ^ 4 := by
      intro i
      have h1 := forceDefect_norm_le hω' hb.field_le hN Z i
      have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hNr
      have h2 : ((shortCutoff N) ^ 2)⁻¹ + Cb ≤ (1 + |Cb|) * (N : ℝ) ^ 2 := by
        nlinarith [le_abs_self Cb, abs_nonneg Cb]
      calc ‖forceDefect ω f t Z i‖ ^ 2 ≤ ((1 + |Cb|) * (N : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
        _ = _ := by ring
    calc ∑ i, ‖forceDefect ω f t Z i‖ ^ 2 ≤ ∑ _i : Fin N, (1 + |Cb|) ^ 2 * (N : ℝ) ^ 4 :=
          Finset.sum_le_sum fun i _ => hi i
      _ = Bd := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hBd0 : 0 ≤ Bd := by positivity
  have hCpos : 0 ≤ |C_A| + K * ((Nat.factorial 36 : ℝ) + |C_D| + (N₁ : ℝ) ^ 5) := by positivity
  by_cases hNN : N₁ ≤ N
  · -- large `N`: transfer of `eq:force`
    have hN0 : N₀ ≤ N := (le_max_left _ _).trans hNN
    set S : Set (Config N) := {Z | C_A * (shortCutoff N)⁻¹ <
      ∑ i : Fin N, ‖∑ k ∈ Finset.univ, Cik ω f t Z i k‖ ^ 2} with hS
    have hSex : ParamExceptional A N (vlasovMeasure f t) S :=
      hF N hN0 f t (slicedBounds_of_vpBounds hf hb) Finset.univ
    have hA0 : 0 ≤ A := le_trans zero_le_one (le_max_left _ _)
    have htr := hCD fin hfin f hf h0 N hN Φ hΦ t ht A hA0 S hSex
    set E : Set (Config N) := {Z₀ | Φ t Z₀ ∈ S}
    have hsum : ∀ Z : Config N, ∀ i, forceDefect ω f t Z i = ∑ k ∈ Finset.univ, Cik ω f t Z i k := by
      intro Z i
      rw [forceDefect_eq_sum_Cik _ _ hN, Finset.sum_erase]
      simp [Cik]
    have hpt : ∀ Z₀, ENNReal.ofReal (∑ i, ‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2) ≤
        ENNReal.ofReal (C_A * (shortCutoff N)⁻¹) + E.indicator (fun _ => ENNReal.ofReal Bd) Z₀ := by
      intro Z₀
      by_cases hZ : Z₀ ∈ E
      · rw [Set.indicator_of_mem hZ]
        exact le_add_left (ENNReal.ofReal_le_ofReal (hdet _))
      · rw [Set.indicator_of_notMem hZ, add_zero]
        refine ENNReal.ofReal_le_ofReal ?_
        have : ¬ (C_A * (shortCutoff N)⁻¹ <
            ∑ i : Fin N, ‖∑ k ∈ Finset.univ, Cik ω f t (Φ t Z₀) i k‖ ^ 2) := hZ
        push Not at this
        simpa only [hsum] using this
    have hexp : Real.exp (-((A - C₁) * pScale N)) ≤ Real.exp (-pScale N) := by
      have hp0 : 0 ≤ pScale N := by unfold pScale; positivity
      have : 1 ≤ A - C₁ := by have := le_max_right 1 (C₁ + 1); linarith
      exact Real.exp_le_exp.2 (by nlinarith)
    have hNpow : (0 : ℝ) < (N : ℝ) := by linarith
    have hDterm : Bd * (|C_D| * (N : ℝ) ^ (-(5 : ℝ))) = K * |C_D| := by
      have h5 : (N : ℝ) ^ (5 : ℝ) = (N : ℝ) ^ (5 : ℕ) := by norm_cast
      rw [hBd, Real.rpow_neg hNpow.le, h5]
      field_simp
    calc ∫⁻ Z₀, ENNReal.ofReal (∑ i, ‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2) ∂(initialLaw fin N)
        ≤ ∫⁻ Z₀, (ENNReal.ofReal (C_A * (shortCutoff N)⁻¹) +
            E.indicator (fun _ => ENNReal.ofReal Bd) Z₀) ∂(initialLaw fin N) := lintegral_mono hpt
      _ = ENNReal.ofReal (C_A * (shortCutoff N)⁻¹) +
            ∫⁻ Z₀, E.indicator (fun _ => ENNReal.ofReal Bd) Z₀ ∂(initialLaw fin N) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (|C_A| * (shortCutoff N)⁻¹) + ENNReal.ofReal Bd *
            (ENNReal.ofReal (Real.exp (-pScale N)) +
              ENNReal.ofReal (|C_D| * (N : ℝ) ^ (-(5 : ℝ)))) := by
          refine add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _)
            (by positivity))) ((lintegral_indicator_const_le _ _).trans
            (mul_le_mul_right (htr.trans (add_le_add (ENNReal.ofReal_le_ofReal hexp)
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _)
                (by positivity))))) _))
      _ = ENNReal.ofReal (|C_A| * (shortCutoff N)⁻¹ + (K * ((N : ℝ) ^ 5 * Real.exp (-pScale N))
            + K * |C_D|)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hBd0,
            ← ENNReal.ofReal_add (by positivity) (by positivity), mul_add, hDterm, hBd, mul_assoc]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h36 := pow_five_mul_exp_neg_pScale_le hN1
          have hf36 : (0 : ℝ) ≤ Nat.factorial 36 := by positivity
          have hN₁5 : (0 : ℝ) ≤ (N₁ : ℝ) ^ 5 := by positivity
          have e1 : K * ((N : ℝ) ^ 5 * Real.exp (-pScale N)) ≤
              K * (Nat.factorial 36 : ℝ) * (shortCutoff N)⁻¹ := by
            calc K * ((N : ℝ) ^ 5 * Real.exp (-pScale N)) ≤ K * (Nat.factorial 36 : ℝ) * 1 := by
                  rw [mul_one]; exact mul_le_mul_of_nonneg_left h36 hK0
              _ ≤ _ := mul_le_mul_of_nonneg_left hεinv (by positivity)
          have e2 : K * |C_D| ≤ K * |C_D| * (shortCutoff N)⁻¹ :=
            le_mul_of_one_le_right (by positivity) hεinv
          have e3 : 0 ≤ K * (N₁ : ℝ) ^ 5 * (shortCutoff N)⁻¹ := by positivity
          nlinarith
  · -- small `N`: the deterministic bound
    push Not at hNN
    have hNle : (N : ℝ) ^ 5 ≤ (N₁ : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hNN.le) 5
    calc ∫⁻ Z₀, ENNReal.ofReal (∑ i, ‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2) ∂(initialLaw fin N)
        ≤ ∫⁻ _Z₀, ENNReal.ofReal Bd ∂(initialLaw fin N) :=
          lintegral_mono fun Z₀ => ENNReal.ofReal_le_ofReal (hdet _)
      _ = ENNReal.ofReal Bd := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : Bd ≤ K * (N₁ : ℝ) ^ 5 * (shortCutoff N)⁻¹ := by
            calc Bd ≤ K * (N₁ : ℝ) ^ 5 * 1 := by
                  rw [mul_one]; exact mul_le_mul_of_nonneg_left hNle hK0
              _ ≤ _ := mul_le_mul_of_nonneg_left hεinv (by positivity)
          have e2 : 0 ≤ (|C_A| + K * ((Nat.factorial 36 : ℝ) + |C_D|)) * (shortCutoff N)⁻¹ := by
            positivity
          nlinarith
end CoulombCutoff
