module

public import CoulombCutoff.Long.S4Pair.RowgAux
public import CoulombCutoff.Long.S4Pair.MeasPre
public import CoulombCutoff.Long.S3Shift.Domination
public import CoulombCutoff.Long.S3Shift.ShiftImageAux
public import CoulombCutoff.Long.S4Pair.PrimIntegralAux

/-!
# rev3 §4.2-§4.5: pointwise majorants of `g^τ`, `h^τ` along the characteristics (node B.4.12)

Auxiliary to the expectation leaves of `CommonLabelRepAux` (rev3 L1334-1360); realises no
numbered statement.  With `k_j(s) = (ε + |R_s|)^{-j}` (`PairEnv.kPow`, rev3 L916, the kernels of
`eq:two`) the primitives' gradients satisfy, up to the `≼` loss `L^σ`,
* `prim_h_majorant`: `|h^τ(z, z')| ≼ N⁻¹ ∫_0^τ k_3(s) ds + τ²/N` (`PairEnv.hMaj`);
* `prim_g_majorant`: `|g^τ(z, z')| ≼ N⁻¹ ∫_0^τ (k_2(s) + s k_3(s)) ds + τ²/N` (`PairEnv.gMaj`)
  (rev3 L1148-1149: "integrate `k_2(s) + s k_3(s)` and `k_2(s) + k_3(s)`"; the Short analogue is
  `gP_fine_bound`).
The `τ²/N` terms are the centring (one-body) costs `∑_k Λ τ r_k/N ≤ 8 Λ τ²/N`.

Proofs: `h^τ` from the shell decomposition and the local `x`-Lipschitz constants of
`rowg_shell_facts` (`Λ V_k/(N r_k³) + Λ τ r_k/N`), the visit time converted by
`primMaj_visit_le` (`V_k r_k^{-3} ≤ 64 ∫_0^τ k_3`, since `ε + |R_s| ≤ 4 r_k` on a visit) and
`≤ 5 log N` shells; `g^τ` in the same way from the fine per-shell bound `primMaj_g_shell`, which
keeps the time weight `|∂_v x_s| ≤ 2s` inside the integral.

Then the three expectation leaves are reduced to pointwise bounds (`primMaj_pos_pointwise`,
`primMaj_vel_pointwise`, `primMaj_res_pointwise`, from the majorants, `shift_domination` and
`cap_cutoffKernel_norm_le`) and to integral bounds on the majorants (`primMaj_pos_integral`,
`primMaj_vel_integral`, `primMaj_res_integral`: Tonelli and `eq:two`, from the setting
`PrimIntSetting` of `PrimIntegralAux`) through the combinator `primExp_of_pointwise`.

Differs from the paper: `h^τ` is majorised by `k_3` alone (`k_2 ≤ k_3` is not used; `k_3` comes
from the shell scales `r_k^{-3}`); the number of shells `≲ log N` and the score bound are absorbed
in `L^σ`; the one-body terms are the explicit centring costs `τ²/N`; for `C_{ik}` the bound
`|Y| ≤ N⁻¹ 8(|C₀| + 1) k_2(0) + 2 N⁻¹ sup|E_t|`, `|A| ≤ B/m` is used; in the integral bounds
the time integrals are bounded through `(ε + s + s')^{-2} ≤ (ε + s)^{-1}(ε + s')^{-1}` (a `log² N`
instead of `log N`, absorbed in `L^σ`).

Main declarations: `PairEnv.kPow`, `PairEnv.gMaj`, `PairEnv.hMaj`, `prim_h_majorant`,
`prim_g_majorant`, `PrimExpBound`, `PrimPointwise`, `primExp_of_pointwise`,
`primMaj_pos_integral`, `primMaj_vel_integral`, `primMaj_res_integral`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-! ### The kernels `k_j` and the majorants -/

/-- `k_j(s) = (ε + |R_s|)^{-j}` along the characteristics (rev3 L916; the kernels of `eq:two`,
`two_time_integral_long`). -/
noncomputable def PairEnv.kPow (e : PairEnv) (N j : ℕ) (t s : ℝ) (z z' : Phase) : ℝ :=
  (cutoffScale e.β N + ‖e.ctx.relPos t s z z'‖) ^ (-(j : ℝ))

/-- The majorant of `g^τ`: `∫_0^τ (k_2(s) + s k_3(s)) ds`. -/
noncomputable def PairEnv.gMaj (e : PairEnv) (N : ℕ) (t : ℝ) (z z' : Phase) : ℝ :=
  ∫ s in (0 : ℝ)..tauLong e.β e.κ N, (e.kPow N 2 t s z z' + s * e.kPow N 3 t s z z')

/-- The majorant of `h^τ`: `∫_0^τ k_3(s) ds`. -/
noncomputable def PairEnv.hMaj (e : PairEnv) (N : ℕ) (t : ℝ) (z z' : Phase) : ℝ :=
  ∫ s in (0 : ℝ)..tauLong e.β e.κ N, e.kPow N 3 t s z z'

/-- `k_j ≥ 0`. -/
theorem PairEnv.kPow_nonneg (e : PairEnv) (N j : ℕ) (t s : ℝ) (z z' : Phase) :
    0 ≤ e.kPow N j t s z z' :=
  Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (norm_nonneg _)) _

/-- `k_j(s) = ((ε + |R_s|)^j)⁻¹` (`N ≥ 1`). -/
theorem PairEnv.kPow_eq (e : PairEnv) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) (t s : ℝ) (z z' : Phase) :
    e.kPow N j t s z z' = ((cutoffScale e.β N + ‖e.ctx.relPos t s z z'‖) ^ j)⁻¹ := by
  have := capAux_cutoffScale_pos e.β hN
  unfold PairEnv.kPow
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- `s ↦ k_j(s)` is continuous (continuity of the characteristics in time). -/
theorem PairEnv.continuous_kPow (e : PairEnv) (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    {N : ℕ} (hN : 1 ≤ N) (j : ℕ) (t : ℝ) (z z' : Phase) :
    Continuous fun s => e.kPow N j t s z z' := by
  have hε := capAux_cutoffScale_pos e.β hN
  have hR : Continuous fun s => ‖e.ctx.relPos t s z z'‖ :=
    (capAux_continuous_relPos (c := e.vctx) hchar t z z').norm
  simp_rw [e.kPow_eq hN]
  exact Continuous.inv₀ ((continuous_const.add hR).pow j) fun s => by positivity

/-- On a visit `|R| ≤ 3 r`, `ε ≤ r`: `r^{-b} ≤ 4^b (ε + |R|)^{-b}`. -/
theorem primMaj_inv_pow_le {ε r ρ : ℝ} (hε : 0 < ε) (hr : ε ≤ r) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 3 * r)
    (b : ℕ) : (r ^ b)⁻¹ ≤ 4 ^ b * ((ε + ρ) ^ b)⁻¹ := by
  have hr0 : 0 < r := hε.trans_le hr
  have e : (r ^ b)⁻¹ = 4 ^ b * ((4 * r) ^ b)⁻¹ := by
    rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [e]
  gcongr
  linarith

/-- **Visit time against an integral**: `|S ∩ (0, l]| a ≤ ∫_0^l F` if `F ≥ 0` on `(0, l]` and
`F ≥ a` on `S ∩ (0, l]`. -/
theorem primMaj_visit_le {S : Set ℝ} (hS : MeasurableSet S) {l a : ℝ} (hl : 0 ≤ l)
    {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 l) (hF0 : ∀ s ∈ Set.Ioc 0 l, 0 ≤ F s)
    (hFa : ∀ s ∈ S ∩ Set.Ioc 0 l, a ≤ F s) :
    (volume (S ∩ Set.Ioc 0 l)).toReal * a ≤ ∫ s in (0 : ℝ)..l, F s := by
  have hFi : IntegrableOn F (Set.Ioc 0 l) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).1 hF
  have hA : MeasurableSet (S ∩ Set.Ioc 0 l) := hS.inter measurableSet_Ioc
  have hfin : volume (S ∩ Set.Ioc 0 l) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  calc (volume (S ∩ Set.Ioc 0 l)).toReal * a = ∫ _ in S ∩ Set.Ioc 0 l, a := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def]
    _ ≤ ∫ s in S ∩ Set.Ioc 0 l, F s :=
        setIntegral_mono_on (integrableOn_const hfin) (hFi.mono_set Set.inter_subset_right) hA hFa
    _ ≤ ∫ s in Set.Ioc 0 l, F s :=
        setIntegral_mono_set hFi ((ae_restrict_iff' measurableSet_Ioc).2
          (Filter.Eventually.of_forall hF0)) (ae_of_all _ fun x hx => hx.2)
    _ = ∫ s in (0 : ℝ)..l, F s := (intervalIntegral.integral_of_le hl).symm

/-- `‖∇F(x₀)‖ ≤ ∑_k c_k` for `F = ∑_k F_k`, each `F_k` locally `c_k`-Lipschitz at `x₀` on a common
ball. -/
theorem primMaj_grad_le {F : Pos → ℝ} {x₀ : Pos} (K : ℕ) (Fk : ℕ → Pos → ℝ) (c : ℕ → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hF : ∀ x, F x = ∑ k ∈ Finset.range K, Fk k x) (hc : ∀ k, 0 ≤ c k)
    (hlip : ∀ k ∈ Finset.range K, ∀ x, ‖x - x₀‖ < ρ → |Fk k x - Fk k x₀| ≤ c k * ‖x - x₀‖) :
    ‖gradient F x₀‖ ≤ ∑ k ∈ Finset.range K, c k := by
  refine norm_gradient_le_of_lip (Finset.sum_nonneg fun k _ => hc k) ?_
  filter_upwards [Metric.ball_mem_nhds x₀ hρ] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  rw [Real.norm_eq_abs, hF x, hF x₀, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => hlip k hk x hx)

/-- `∑_k (a_k + B r_k) ≤ K A + 8 B τ` for `a_k ≤ A`, `B ≥ 0`, `∑ r_k ≤ 8 τ`. -/
theorem primMaj_sum_le (K : ℕ) (a r : ℕ → ℝ) {A B τ : ℝ} (hA : ∀ k ∈ Finset.range K, a k ≤ A)
    (hB : 0 ≤ B) (hrs : ∑ k ∈ Finset.range K, r k ≤ 8 * τ) :
    ∑ k ∈ Finset.range K, (a k + B * r k) ≤ K * A + B * (8 * τ) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hrs hB)
  have := Finset.sum_le_card_nsmul (Finset.range K) a A hA
  rwa [Finset.card_range, nsmul_eq_mul] at this

/-- `1 ≤ log N` for `N ≥ 3`. -/
theorem primMaj_one_le_log {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact h3.le.trans (Real.log_le_log (by norm_num) hN3)

/-- Constant bookkeeping of the majorants: with `K + 1 ≤ 5 log N`, `log² N ≤ C_log L^{σ/2}`,
`(K + 1) · 64 C₁ L^{σ/2} X + C₁ L^{σ/2} τ/N · 8τ ≤ C₁ (320 C_log + 8) L^σ (X + τ²/N)`. -/
theorem primMaj_const {C₁ Clog Lh Lf lg K X τ N : ℝ} (hC₁ : 0 ≤ C₁) (hClog : 0 ≤ Clog)
    (hLh1 : 1 ≤ Lh) (hLf : Lf = Lh * Lh) (hlg : 1 ≤ lg) (hK : K + 1 ≤ 5 * lg)
    (hlg2 : lg ^ 2 ≤ Clog * Lh) (hX : 0 ≤ X) (hN : 0 < N) :
    (K + 1) * (64 * C₁ * Lh * X) + C₁ * Lh * τ / N * (8 * τ) ≤
      C₁ * (320 * Clog + 8) * Lf * (X + τ ^ 2 / N) := by
  subst hLf
  have hlg' : lg ≤ lg ^ 2 := by nlinarith
  have hK' : K + 1 ≤ 5 * Clog * Lh := by nlinarith
  have hY : 0 ≤ τ ^ 2 / N := by positivity
  have e1 : C₁ * Lh * τ / N * (8 * τ) = 8 * C₁ * Lh * (τ ^ 2 / N) := by ring
  rw [e1]
  have h1 : (K + 1) * (64 * C₁ * Lh * X) ≤ 5 * Clog * Lh * (64 * C₁ * Lh * X) := by
    have : 0 ≤ 64 * C₁ * Lh * X := by positivity
    exact mul_le_mul_of_nonneg_right hK' this
  have h2 : 8 * C₁ * Lh * (τ ^ 2 / N) ≤ 8 * C₁ * (Lh * Lh) * (τ ^ 2 / N) := by
    have : Lh ≤ Lh * Lh := le_mul_of_one_le_right (by linarith) hLh1
    have h0 : 0 ≤ 8 * C₁ := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) hY
  have h3 : 0 ≤ C₁ * (Lh * Lh) * X := by positivity
  have h4 : 0 ≤ C₁ * (Lh * Lh) * (τ ^ 2 / N) := by positivity
  have h5 : 0 ≤ Clog * (C₁ * (Lh * Lh) * (τ ^ 2 / N)) := by positivity
  nlinarith

/-! ### The majorant of `h^τ` -/

/-- **Pointwise majorant of `h^τ = ∇_x P^τ`** (rev3 L1148-1149, `eq:cap`):
`|h^τ(z, z')| ≼ N⁻¹ ∫_0^τ k_3(s) ds + τ²/N`.  Proof: `P^τ = ∑_k P^τ_k` over the `≤ 5 log N`
shells, each locally Lipschitz in `x` with constant `Λ V_k/(N r_k³) + Λ τ r_k/N`
(`rowg_shell_facts`), `V_k r_k^{-3} ≤ 64 ∫_0^τ k_3` (`primMaj_visit_le`, `primMaj_inv_pow_le`),
`∑_k r_k ≤ 8τ`, and `log² N ≼ L^{σ/2}`. -/
theorem prim_h_majorant : PairDet fun N σ C e t => ∀ z z' : Phase,
    ‖e.hP N (tauLong e.β e.κ N) t z z'‖ ≤
      C * lScale N ^ σ * ((N : ℝ)⁻¹ * e.hMaj N t z z' + tauLong e.β e.κ N ^ 2 / N) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₁, N₁, h₁⟩ := rowg_shell_facts ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 2) (by positivity)
  obtain ⟨Clog, hClog0, hClog⟩ := log_sq_le_lScale (σ := σ / 2) (by positivity)
  refine ⟨C₁ * (320 * Clog + 8), max N₁ 3, fun f φ N Kε ob hS hN t ht z z' => ?_⟩
  have hN₁ : N₁ ≤ N := le_of_max_le_left hN
  have hN3 : 3 ≤ N := le_of_max_le_right hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  obtain ⟨hC₁, H⟩ := h₁ f φ N Kε ob hS hN₁ t ht
  set τ := tauLong β κ N with hτ
  obtain ⟨hPs, -, hk⟩ := H τ (Or.inr rfl) z z'
  have hτ0 : 0 < τ := capAux_tauLong_pos β κ hN1
  have hε := capAux_cutoffScale_pos β hN1
  set K := shellCountLong β κ N with hK
  set Lh := lScale N ^ (σ / 2) with hLh
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1
  have hLh1 : 1 ≤ Lh := Real.one_le_rpow hL1 (by positivity)
  have hX0 : 0 ≤ e.hMaj N t z z' :=
    intervalIntegral.integral_nonneg hτ0.le fun s _ => e.kPow_nonneg N 3 t s z z'
  -- the visit term of shell `k`
  have hvis : ∀ k : ℕ, C₁ * Lh * e.shellVisit N k τ t z z' / (N * shellScaleLong β N k ^ 3) ≤
      64 * C₁ * Lh * ((N : ℝ)⁻¹ * e.hMaj N t z z') := by
    intro k
    set r := shellScaleLong β N k with hr
    have hr0 : 0 < r := shellScaleLong_pos β hN1 k
    have hεr : cutoffScale β N ≤ r := by
      rw [hr]; unfold shellScaleLong
      exact le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
    have hSm : MeasurableSet {s : ℝ | ‖e.ctx.relPos t s z z'‖ ≤ 3 * r} :=
      (isClosed_le (capAux_continuous_relPos (c := e.vctx) hS.char t z z').norm
        continuous_const).measurableSet
    have hV : e.shellVisit N k τ t z z' * (r ^ 3)⁻¹ ≤ 64 * e.hMaj N t z z' := by
      have := primMaj_visit_le hSm hτ0.le (a := (r ^ 3)⁻¹)
        (F := fun s => 64 * e.kPow N 3 t s z z')
        ((continuous_const.mul (e.continuous_kPow hS.char hN1 3 t z z')).intervalIntegrable 0 τ)
        (fun s _ => by have := e.kPow_nonneg N 3 t s z z'; positivity)
        (fun s hs => by
          rw [e.kPow_eq hN1]
          exact primMaj_inv_pow_le hε hεr (norm_nonneg _) hs.1 3 |>.trans (le_of_eq (by norm_num; rfl)))
      unfold PairEnv.shellVisit visitTimeR
      refine this.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const_mul]
      rfl
    have e1 : C₁ * Lh * e.shellVisit N k τ t z z' / (N * r ^ 3) =
        C₁ * Lh * (N : ℝ)⁻¹ * (e.shellVisit N k τ t z z' * (r ^ 3)⁻¹) := by
      field_simp
    rw [e1]
    have h0 : 0 ≤ C₁ * Lh * (N : ℝ)⁻¹ := by positivity
    calc C₁ * Lh * (N : ℝ)⁻¹ * (e.shellVisit N k τ t z z' * (r ^ 3)⁻¹) ≤
        C₁ * Lh * (N : ℝ)⁻¹ * (64 * e.hMaj N t z z') := mul_le_mul_of_nonneg_left hV h0
      _ = _ := by ring
  -- the gradient
  have hgrad := primMaj_grad_le (F := fun x : Pos => e.primP N τ t (x, z.2) z') (x₀ := z.1)
    (K + 1) (fun k x => e.ctx.primPQ (e.shellKernelLong N k) N τ t (x, z.2) z')
    (fun k => C₁ * Lh * e.shellVisit N k τ t z z' / (N * shellScaleLong β N k ^ 3) +
      C₁ * Lh * τ / N * shellScaleLong β N k)
    (half_pos (shellScaleLong_pos β hN1 0)) (fun x => (H τ (Or.inr rfl) (x, z.2) z').1)
    (fun k => by
      have := (e.shellVisit_bounds N k hτ0.le t z z').1
      have := shellScaleLong_pos β hN1 k
      positivity)
    (fun k hk' x hx => by
      have hk'' : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk')
      have hr0k : shellScaleLong β N 0 ≤ shellScaleLong β N k := by
        unfold shellScaleLong
        exact mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num) |>.trans' (by simp))
          hε.le
      have h := (hk k hk'').2.2 x (by linarith)
      simp only [Prod.mk.eta]
      refine h.trans (le_of_eq ?_)
      ring)
  have hsum := primMaj_sum_le (K + 1)
    (fun k => C₁ * Lh * e.shellVisit N k τ t z z' / (N * shellScaleLong β N k ^ 3))
    (fun k => shellScaleLong β N k) (A := 64 * C₁ * Lh * ((N : ℝ)⁻¹ * e.hMaj N t z z'))
    (B := C₁ * Lh * τ / N) (fun k _ => hvis k) (by positivity)
    (shellScaleLong_sum_le hD.β_mem hD.κ_mem hN1)
  push_cast at hsum
  have hLf : lScale N ^ σ = Lh * Lh := by
    rw [hLh, ← Real.rpow_add (by linarith)]; ring_nf
  have hfin := primMaj_const (τ := τ) hC₁ hClog0.le hLh1 hLf (primMaj_one_le_log hN3)
    (shellCountLong_add_one_le hD.β_mem hD.κ_mem.1 hN3) (hClog N hN1)
    (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹ * e.hMaj N t z z') hNpos
  calc ‖e.hP N τ t z z'‖ ≤ _ := hgrad
    _ ≤ _ := hsum
    _ ≤ _ := hfin

/-! ### The majorant of `g^τ` -/

/-- **The fine local Lipschitz bound of a shell primitive in `v`** (rev3 L1148-1149; rev4
`caps_g_lip_fine`): for `|v - z.2| < r_k/2`,
`|P^l_k((z.1, v), z') - P^l_k(z, z')| ≤ (C L^σ N⁻¹ ∫_0^l (k_2(s) + s k_3(s)) ds + C L^σ l r_k/N)
|v - z.2|`.  Proof: the setting of `rowgS_lip` (uncentred part by `hQ_sub_first`, centring part by
`capCentreDiff_gen` and `capAux_projSecond_lip`), with the time weight kept inside the integral:
`|x_s(z.1, v) - x_s(z)| ≤ 2 s |v - z.2|` (`pathAt_sub_le_gen` on `[0, s]`), so at time `s` the
uncentred integrand moves by `≤ (2Λ A_Q r_k^{-2} + 4 Λ L_Q s r_k^{-3}) |v - z.2|` on a visit
`|R_s| ≤ 3 r_k` and by `0` off the visits; on a visit `r_k^{-b} ≤ 4^b k_b(s)`
(`primMaj_inv_pow_le`). -/
theorem primMaj_g_shell : CapShell fun N σ C e t l k z z' =>
    ∀ v : Pos, ‖v - z.2‖ < shellScaleLong e.β N k / 2 →
      |e.ctx.primPQ (e.shellKernelLong N k) N l t (z.1, v) z' -
          e.ctx.primPQ (e.shellKernelLong N k) N l t z z'| ≤
        (C * lScale N ^ σ * ((N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l,
            (e.kPow N 2 t s z z' + s * e.kPow N 3 t s z z')) +
          C * lScale N ^ σ * l * shellScaleLong e.β N k / N) * ‖v - z.2‖ := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, hL0, hK0, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨Cp, hCp0, hCp⟩ := capAux_projSecond_lip hD.datum.n_gt (K := K)
  obtain ⟨LQ, hLQ0, hLQ⟩ := shellKernelLong_lipschitz hD.profile C₀
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1
    (δ := 1 / (96 * (L + 1))) (by positivity)
  refine ⟨|Cs (σ / 42)| * (32 * (4 * (|C₀| + 1)) + 256 * LQ + 2 * Cp * (4 * (|C₀| + 1))),
    max N₄ 2, ?_⟩
  intro f φ N Kε ob hS hN t ht l hl k hk z z'
  obtain ⟨hsh, hgK, hgfd, hgC2, hgpos, hprob, hsc, hdiff, hgc⟩ := henv f φ N Kε ob hS
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN1 : 1 ≤ N := by have := (le_max_right _ _).trans hN; omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hτδ := hN₄ N ((le_max_left _ _).trans hN)
  have hk' : (L + 1) * 3 * l ≤ 1 / 32 := by
    have h1 : l ≤ 1 / (96 * (L + 1)) := hlτ.trans hτδ
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith
  have hl1 : l < 1 := by nlinarith
  have hLl : L * l ≤ 1 / 2 := by nlinarith
  have hLl2 : L * l ^ 2 ≤ 1 / 4 := by
    have : L * l ^ 2 = (L * l) * l := by ring
    rw [this]
    have : 0 ≤ L * l := by positivity
    nlinarith
  have hsmem : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hsmem' : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Ioo (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  set Λ := |Cs (σ / 42)| * lScale N ^ σ with hΛ
  have hΛ0 : 0 ≤ Λ := mul_nonneg (abs_nonneg _) (capAux_lScale_rpow_nonneg N σ)
  have hψb : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, ‖e.ctx.ψ τ z‖ ≤ Λ := fun τ hτ z =>
    (capAux_score_bounds (hsc (σ / 42) (by positivity) τ hτ) z).1
  have hψl : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ a b, ‖e.vctx.ψ (t + s) a - e.vctx.ψ (t + s) b‖ ≤
      Λ * ‖a - b‖ := fun s hs a b =>
    capAux_score_lip (fun w => hdiff _ (hsmem' s hs) w)
      (fun w => (capAux_score_bounds (hsc (σ / 42) (by positivity) (t + s) (hsmem s hs)) w).2) a b
  set r := shellScaleLong β N k with hr
  have hr0 : 0 < r := shellScaleLong_pos β hN1 k
  have hr4τ := shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1 hk
  have hr1 : r ≤ 1 := by
    have h1 : 4 * tauLong β κ N ≤ 4 * (1 / (96 * (L + 1))) := by linarith
    have h2 : 4 * (1 / (96 * (L + 1))) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; nlinarith
    linarith
  set AQ := 4 * (|C₀| + 1) with hAQ
  have hAQ0 : 0 ≤ AQ := by positivity
  have hQk := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k
  have hQb : ∀ x, ‖e.shellKernelLong N k x‖ ≤ AQ / r ^ 2 := by
    intro x
    by_cases hx : ‖x‖ ≤ 2 * r
    · exact (hQk x).1 hx
    · rw [(hQk x).2 (not_le.1 hx), norm_zero]; positivity
  have hQ0 : ∀ x, 2 * r < ‖x‖ → e.shellKernelLong N k x = 0 := fun x hx => (hQk x).2 hx
  have hQl := hLQ e rfl hD.ω_mem N hN1 hS.kernel k hr4τ
  have hQc := cap_continuous_of_lip (by positivity) hQl
  have hpc : ∀ w, Continuous fun s => e.ctx.pathAt t s w := fun w =>
    capAux_continuous_path (c := e.vctx) hsh.vctx.char t w
  have hψc : ∀ w, ContinuousOn (fun s => e.ctx.ψ (t + s) (e.ctx.pathAt t s w)) (Set.Icc 0 l) :=
    fun w => cap_continuousOn_psi_path (c := e.vctx) hsh.vctx.char
      (fun τ hτ z => (hdiff τ hτ z).continuousAt) ht hl1 w
  have iU : ∀ w, IntervalIntegrable (fun s => e.ctx.Ukernel (e.shellKernelLong N k) (t + s)
      (e.ctx.pathAt t s w) (e.ctx.pathAt t s z')) MeasureTheory.volume 0 l := fun w =>
    capAux_intervalIntegrable_Ukernel (c := e.ctx) hpc hgc
      (fun τ hτ z => (hgpos τ hτ z).le) hprob (fun τ hτ z => (hdiff τ hτ z).continuousAt) hψb ht
      hl0.le hl1 hQc hQb w z'
  have iG : ∀ w, IntervalIntegrable (fun s => hQ (e.ctx.ψ (t + s)) (e.shellKernelLong N k)
      (e.ctx.pathAt t s w) (e.ctx.pathAt t s z')) MeasureTheory.volume 0 l := by
    intro w
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hl0.le]
    have hR : Continuous fun s => (e.ctx.pathAt t s w).1 - (e.ctx.pathAt t s z').1 :=
      (continuous_fst.comp (hpc w)).sub (continuous_fst.comp (hpc z'))
    exact ((hψc w).sub (hψc z')).inner (hQc.comp hR).continuousOn
  -- the centring part moves by `≤ C_p Λ A_Q r ρ l/N` when the paths stay `ρ`-close
  have hLipD : ∀ (w : Phase) (ρ : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) l, ‖e.ctx.pathAt t s w - e.ctx.pathAt t s z‖ ≤ ρ) →
      |(e.ctx.primPQ (e.shellKernelLong N k) N l t w z' -
          e.ctx.primPUncQ (e.shellKernelLong N k) N l t w z') -
        (e.ctx.primPQ (e.shellKernelLong N k) N l t z z' -
          e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z')| ≤
        Cp * Λ * AQ * r * ρ * l / N := by
    intro w ρ hp
    refine capCentreDiff_gen hN1 hl0 (iU w) (iG w) (iU z) (iG z) (fun s hs => ?_)
    rw [Set.uIoc_of_le hl0.le] at hs
    have hs' : s ∈ Set.Icc (0 : ℝ) l := ⟨hs.1.le, hs.2⟩
    have hmem := hsmem s hs'
    have hd' : Differentiable ℝ (e.ctx.ψ (t + s)) := fun w =>
      (hdiff _ (hsmem' s hs') w).comp w ((differentiableAt_const _).prodMk differentiableAt_id)
    have := hCp e.g (t + s) (hgK _ hmem) (hgfd _ hmem)
      ((hgC2 _ hmem).differentiable (by norm_num)) (fun w => (hgpos _ hmem w).le) (hprob _ hmem)
      (e.ctx.ψ (t + s)) Λ hd'.continuous (hψb _ hmem) (hψl s hs') (e.shellKernelLong N k) AQ r
      hr0 hAQ0 hQc hQb hQ0 (e.ctx.pathAt t s w) (e.ctx.pathAt t s z)
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left (hp s hs') (by positivity)
  intro v hv
  set d := ‖v - z.2‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hε := capAux_cutoffScale_pos β hN1
  have hεr : cutoffScale β N ≤ r := by
    rw [hr]; unfold shellScaleLong
    exact le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
  set D : ℝ := 32 * AQ + 256 * LQ + 2 * Cp * AQ with hDdef
  -- the path bounds: `|x_s(z.1, v) - x_s(z)| ≤ 2 s d`, `|z_s(z.1, v) - z_s(z)| ≤ 2 d`
  have hpath : ∀ s ∈ Set.Icc (0 : ℝ) l,
      ‖(e.ctx.pathAt t s (z.1, v)).1 - (e.ctx.pathAt t s z).1‖ ≤ 2 * (s * d) ∧
        ‖e.ctx.pathAt t s (z.1, v) - e.ctx.pathAt t s z‖ ≤ 2 * d := by
    intro s hs
    have hLs : L * s ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left hs.2 hL0) hLl
    have hLs2 : L * s ^ 2 ≤ 1 / 4 :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2) hL0) hLl2
    obtain ⟨h1, -⟩ := pathAt_sub_le_gen (c := e.vctx) hsh.vctx.char hL0 hs.1 hLs hLs2
      (fun s' hs' x y => hsh.vctx.lip _ (hsmem s' ⟨hs'.1, hs'.2.trans hs.2⟩) x y) (z.1, v) z
      (⟨hs.1, le_rfl⟩ : s ∈ Set.Icc (0 : ℝ) s)
    obtain ⟨-, h2⟩ := pathAt_sub_le_gen (c := e.vctx) hsh.vctx.char hL0 hl0.le hLl hLl2
      (fun s hs x y => hsh.vctx.lip _ (hsmem s hs) x y) (z.1, v) z hs
    obtain ⟨h1l, -⟩ := pathAt_sub_le_gen (c := e.vctx) hsh.vctx.char hL0 hl0.le hLl hLl2
      (fun s hs x y => hsh.vctx.lip _ (hsmem s hs) x y) (z.1, v) z hs
    simp only [sub_self, norm_zero, zero_add] at h1 h2 h1l
    have hld : l * d ≤ d := mul_le_of_le_one_left hd0 hl1.le
    have h1' : ‖(e.ctx.pathAt t s (z.1, v)).1 - (e.ctx.pathAt t s z).1‖ ≤ 2 * (s * d) := h1
    have h1l' : ‖(e.ctx.pathAt t s (z.1, v)).1 - (e.ctx.pathAt t s z).1‖ ≤ 2 * (l * d) := h1l
    have h2' : ‖(e.ctx.pathAt t s (z.1, v)).2 - (e.ctx.pathAt t s z).2‖ ≤ d + l * d := h2
    refine ⟨h1', ?_⟩
    rw [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub]
    exact ⟨by linarith, by linarith⟩
  -- the uncentred integrand
  set G : ℝ → Phase → ℝ := fun s w => hQ (e.ctx.ψ (t + s)) (e.shellKernelLong N k)
    (e.ctx.pathAt t s w) (e.ctx.pathAt t s z') with hG
  set Fk : ℝ → ℝ := fun s => Λ * (32 * AQ) * e.kPow N 2 t s z z' +
    Λ * (256 * LQ) * (s * e.kPow N 3 t s z z') with hFk
  have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) l,
      ‖(1 - s / l) * G s (z.1, v) - (1 - s / l) * G s z‖ ≤ Fk s * d := by
    intro s hs'
    have hs : s ∈ Set.Icc (0 : ℝ) l := ⟨hs'.1.le, hs'.2⟩
    obtain ⟨hp1, hp2⟩ := hpath s hs
    have hcoef : |1 - s / l| ≤ 1 := by
      rw [abs_le]
      have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
      have : 0 ≤ s / l := div_nonneg hs.1 hl0.le
      constructor <;> linarith
    have hk2' := e.kPow_nonneg N 2 t s z z'
    have hk3' := e.kPow_nonneg N 3 t s z z'
    have hF0 : 0 ≤ Fk s := by have := hs.1; positivity
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h2sd : 2 * (s * d) ≤ r := by
      have : s ≤ 1 := hs.2.trans hl1.le
      have : s * d ≤ d := mul_le_of_le_one_left hd0 this
      linarith
    by_cases hsS : ‖e.ctx.relPos t s z z'‖ ≤ 3 * r
    · have hmem := hsmem s hs
      have e1 := hQ_sub_first (e.ctx.ψ (t + s)) (e.shellKernelLong N k)
        (e.ctx.pathAt t s (z.1, v)) (e.ctx.pathAt t s z) (e.ctx.pathAt t s z')
      have i1 : |inner ℝ (e.ctx.ψ (t + s) (e.ctx.pathAt t s (z.1, v)) -
            e.ctx.ψ (t + s) (e.ctx.pathAt t s z))
          (e.shellKernelLong N k ((e.ctx.pathAt t s (z.1, v)).1 - (e.ctx.pathAt t s z').1))| ≤
          Λ * (2 * d) * (AQ / r ^ 2) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hψl s hs _ _).trans
          (mul_le_mul_of_nonneg_left hp2 hΛ0)) (hQb _) (norm_nonneg _) (by positivity))
      have hW : ‖e.ctx.ψ (t + s) (e.ctx.pathAt t s z) - e.ctx.ψ (t + s) (e.ctx.pathAt t s z')‖ ≤
          2 * Λ := by
        have := norm_sub_le (e.ctx.ψ (t + s) (e.ctx.pathAt t s z))
          (e.ctx.ψ (t + s) (e.ctx.pathAt t s z'))
        linarith [hψb _ hmem (e.ctx.pathAt t s z), hψb _ hmem (e.ctx.pathAt t s z')]
      have i2 : |inner ℝ (e.ctx.ψ (t + s) (e.ctx.pathAt t s z) -
            e.ctx.ψ (t + s) (e.ctx.pathAt t s z'))
          (e.shellKernelLong N k ((e.ctx.pathAt t s (z.1, v)).1 - (e.ctx.pathAt t s z').1) -
            e.shellKernelLong N k ((e.ctx.pathAt t s z).1 - (e.ctx.pathAt t s z').1))| ≤
          2 * Λ * (LQ / r ^ 3 * (2 * (s * d))) := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul hW ?_ (norm_nonneg _) (by positivity))
        refine (hQl _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [sub_sub_sub_cancel_right]
        exact hp1
      have hk2 := primMaj_inv_pow_le hε hεr (norm_nonneg _) hsS 2
      have hk3 := primMaj_inv_pow_le hε hεr (norm_nonneg _) hsS 3
      rw [← e.kPow_eq hN1] at hk2 hk3
      have hb : |G s (z.1, v) - G s z| ≤ Fk s * d := by
        show |hQ _ _ _ _ - hQ _ _ _ _| ≤ _
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        have a1 : Λ * (2 * d) * (AQ / r ^ 2) = 2 * Λ * AQ * d * (r ^ 2)⁻¹ := by ring
        have a2 : 2 * Λ * (LQ / r ^ 3 * (2 * (s * d))) = 4 * Λ * LQ * s * d * (r ^ 3)⁻¹ := by
          ring
        have b1 : 2 * Λ * AQ * d * (r ^ 2)⁻¹ ≤ 2 * Λ * AQ * d * (4 ^ 2 * e.kPow N 2 t s z z') :=
          mul_le_mul_of_nonneg_left hk2 (by positivity)
        have b2 : 4 * Λ * LQ * s * d * (r ^ 3)⁻¹ ≤
            4 * Λ * LQ * s * d * (4 ^ 3 * e.kPow N 3 t s z z') :=
          mul_le_mul_of_nonneg_left hk3 (by have := hs.1; positivity)
        have b3 : 2 * Λ * AQ * d * (4 ^ 2 * e.kPow N 2 t s z z') +
            4 * Λ * LQ * s * d * (4 ^ 3 * e.kPow N 3 t s z z') = Fk s * d := by
          rw [hFk]; ring
        linarith
      calc |1 - s / l| * |G s (z.1, v) - G s z| ≤ 1 * (Fk s * d) :=
            mul_le_mul hcoef hb (abs_nonneg _) zero_le_one
        _ = Fk s * d := one_mul _
    · have hfar : 3 * r < ‖e.ctx.relPos t s z z'‖ := not_le.1 hsS
      have hz0 : e.shellKernelLong N k ((e.ctx.pathAt t s z).1 - (e.ctx.pathAt t s z').1) = 0 :=
        hQ0 _ (by show 2 * r < ‖e.ctx.relPos t s z z'‖; linarith)
      have hw0 : e.shellKernelLong N k
          ((e.ctx.pathAt t s (z.1, v)).1 - (e.ctx.pathAt t s z').1) = 0 := hQ0 _ (by
        have h1 := norm_sub_norm_le ((e.ctx.pathAt t s z).1 - (e.ctx.pathAt t s z').1)
          ((e.ctx.pathAt t s (z.1, v)).1 - (e.ctx.pathAt t s z').1)
        have e2 : ‖(e.ctx.pathAt t s z).1 - (e.ctx.pathAt t s z').1 -
            ((e.ctx.pathAt t s (z.1, v)).1 - (e.ctx.pathAt t s z').1)‖ =
            ‖(e.ctx.pathAt t s (z.1, v)).1 - (e.ctx.pathAt t s z).1‖ := by
          rw [← norm_neg]; congr 1; abel
        have e3 : ‖e.ctx.relPos t s z z'‖ =
            ‖(e.ctx.pathAt t s z).1 - (e.ctx.pathAt t s z').1‖ := rfl
        linarith)
      have h0 : G s (z.1, v) - G s z = 0 := by
        simp only [hG, hQ, hz0, hw0, inner_zero_right, sub_self]
      rw [h0, abs_zero, mul_zero]
      exact mul_nonneg hF0 hd0
  have hFc : Continuous Fk :=
    (continuous_const.mul (e.continuous_kPow hS.char hN1 2 t z z')).add
      (continuous_const.mul (continuous_id.mul (e.continuous_kPow hS.char hN1 3 t z z')))
  have hFi : IntervalIntegrable (fun s => Fk s * d) volume 0 l :=
    (hFc.mul continuous_const).intervalIntegrable _ _
  have hmain := intervalIntegral.norm_integral_le_of_norm_le hl0.le
    (ae_of_all _ fun s hs => hpt s hs) hFi
  have i1 : IntervalIntegrable (fun s => (1 - s / l) * G s (z.1, v)) volume 0 l :=
    capAux_intervalIntegrable_hQ hsh.vctx.char hl0.le hQc (hψc (z.1, v)) (hψc z')
  have i2 : IntervalIntegrable (fun s => (1 - s / l) * G s z) volume 0 l :=
    capAux_intervalIntegrable_hQ hsh.vctx.char hl0.le hQc (hψc z) (hψc z')
  have hU : |e.ctx.primPUncQ (e.shellKernelLong N k) N l t (z.1, v) z' -
      e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z'| ≤
      (N : ℝ)⁻¹ * ((∫ s in (0 : ℝ)..l, Fk s) * d) := by
    have e1 : e.ctx.primPUncQ (e.shellKernelLong N k) N l t (z.1, v) z' -
        e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z' =
        (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, ((1 - s / l) * G s (z.1, v) - (1 - s / l) * G s z) := by
      rw [intervalIntegral.integral_sub i1 i2]
      simp only [AvgCtx.primPUncQ, hG]
      ring
    rw [e1, abs_mul, abs_of_pos (inv_pos.2 hNpos), ← Real.norm_eq_abs,
      ← intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_left hmain (by positivity)
  -- `∫ F ≤ Λ D ∫ (k_2 + s k_3)`
  set I : ℝ := ∫ s in (0 : ℝ)..l, (e.kPow N 2 t s z z' + s * e.kPow N 3 t s z z') with hI
  have hIc : Continuous fun s => e.kPow N 2 t s z z' + s * e.kPow N 3 t s z z' :=
    (e.continuous_kPow hS.char hN1 2 t z z').add
      (continuous_id.mul (e.continuous_kPow hS.char hN1 3 t z z'))
  have hFI : ∫ s in (0 : ℝ)..l, Fk s ≤ Λ * D * I := by
    rw [hI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hl0.le (hFc.intervalIntegrable _ _)
      ((continuous_const.mul hIc).intervalIntegrable _ _) fun s hs => ?_
    have hk2' := e.kPow_nonneg N 2 t s z z'
    have hk3' := e.kPow_nonneg N 3 t s z z'
    have hsk : 0 ≤ s * e.kPow N 3 t s z z' := mul_nonneg hs.1 hk3'
    have hD1 : 32 * AQ ≤ D := by rw [hDdef]; nlinarith [mul_nonneg hCp0 hAQ0]
    have hD2 : 256 * LQ ≤ D := by rw [hDdef]; nlinarith [mul_nonneg hCp0 hAQ0]
    rw [hFk]
    have c1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD1 hΛ0) hk2'
    have c2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD2 hΛ0) hsk
    nlinarith
  -- the centring part
  have hC := hLipD (z.1, v) (2 * d) (fun s hs => (hpath s hs).2)
  have hsplit : e.ctx.primPQ (e.shellKernelLong N k) N l t (z.1, v) z' -
        e.ctx.primPQ (e.shellKernelLong N k) N l t z z' =
      (e.ctx.primPUncQ (e.shellKernelLong N k) N l t (z.1, v) z' -
        e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z') +
      ((e.ctx.primPQ (e.shellKernelLong N k) N l t (z.1, v) z' -
          e.ctx.primPUncQ (e.shellKernelLong N k) N l t (z.1, v) z') -
        (e.ctx.primPQ (e.shellKernelLong N k) N l t z z' -
          e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z')) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add hU hC).trans ?_)
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hl0.le fun s hs => by
    have := e.kPow_nonneg N 2 t s z z'
    have := e.kPow_nonneg N 3 t s z z'
    have := hs.1
    positivity
  have hD3 : 2 * Cp * AQ ≤ D := by rw [hDdef]; have := hAQ0; have := hLQ0; linarith
  have f1 : (N : ℝ)⁻¹ * ((∫ s in (0 : ℝ)..l, Fk s) * d) ≤ (N : ℝ)⁻¹ * ((Λ * D * I) * d) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFI hd0) (by positivity)
  have f2 : Cp * Λ * AQ * r * (2 * d) * l / N =
      (2 * Cp * AQ) * (|Cs (σ / 42)| * lScale N ^ σ * l * r * d / N) := by rw [hΛ]; ring
  have f3 : (2 * Cp * AQ) * (|Cs (σ / 42)| * lScale N ^ σ * l * r * d / N) ≤
      D * (|Cs (σ / 42)| * lScale N ^ σ * l * r * d / N) :=
    mul_le_mul_of_nonneg_right hD3 (by have := capAux_lScale_rpow_nonneg N σ; positivity)
  have f4 : (N : ℝ)⁻¹ * ((Λ * D * I) * d) + D * (|Cs (σ / 42)| * lScale N ^ σ * l * r * d / N) =
      (|Cs (σ / 42)| * D * lScale N ^ σ * ((N : ℝ)⁻¹ * I) +
        |Cs (σ / 42)| * D * lScale N ^ σ * l * r / N) * d := by rw [hΛ]; ring
  rw [hDdef] at f4
  linarith


/-- **Pointwise majorant of `g^τ = ∇_v P^τ`** (rev3 L1148-1149; Short `gP_fine_bound`):
`|g^τ(z, z')| ≼ N⁻¹ ∫_0^τ (k_2(s) + s k_3(s)) ds + τ²/N`.  Proof: as `prim_h_majorant`, with the
fine per-shell bound `primMaj_g_shell`. -/
theorem prim_g_majorant : PairDet fun N σ C e t => ∀ z z' : Phase,
    ‖e.gP N (tauLong e.β e.κ N) t z z'‖ ≤
      C * lScale N ^ σ * ((N : ℝ)⁻¹ * e.gMaj N t z z' + tauLong e.β e.κ N ^ 2 / N) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨_, N₁, h₁⟩ := rowg_shell_facts ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 2) (by positivity)
  obtain ⟨C₂, N₂, h₂⟩ := primMaj_g_shell ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 2) (by positivity)
  obtain ⟨Clog, hClog0, hClog⟩ := log_sq_le_lScale (σ := σ / 2) (by positivity)
  refine ⟨|C₂| * (320 * Clog + 8), max (max N₁ N₂) 3, fun f φ N Kε ob hS hN t ht z z' => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁, hN₂⟩, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  obtain ⟨-, H⟩ := h₁ f φ N Kε ob hS hN₁ t ht
  set τ := tauLong β κ N with hτ
  have hτ0 : 0 < τ := capAux_tauLong_pos β κ hN1
  have hε := capAux_cutoffScale_pos β hN1
  set K := shellCountLong β κ N with hK
  set Lh := lScale N ^ (σ / 2) with hLh
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1
  have hLh1 : 1 ≤ Lh := Real.one_le_rpow hL1 (by positivity)
  have hX0 : 0 ≤ e.gMaj N t z z' :=
    intervalIntegral.integral_nonneg hτ0.le fun s hs => by
      have := e.kPow_nonneg N 2 t s z z'
      have := e.kPow_nonneg N 3 t s z z'
      have := hs.1
      positivity
  have hX : 0 ≤ (N : ℝ)⁻¹ * e.gMaj N t z z' := by positivity
  have hgrad := primMaj_grad_le (F := fun v : Pos => e.primP N τ t (z.1, v) z') (x₀ := z.2)
    (K + 1) (fun k v => e.ctx.primPQ (e.shellKernelLong N k) N τ t (z.1, v) z')
    (fun k => |C₂| * Lh * ((N : ℝ)⁻¹ * e.gMaj N t z z') +
      |C₂| * Lh * τ / N * shellScaleLong β N k)
    (half_pos (shellScaleLong_pos β hN1 0)) (fun v => (H τ (Or.inr rfl) (z.1, v) z').1)
    (fun k => by have := shellScaleLong_pos β hN1 k; positivity)
    (fun k hk' v hv => by
      have hk'' : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk')
      have hr0k : shellScaleLong β N 0 ≤ shellScaleLong β N k := by
        unfold shellScaleLong
        exact mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num) |>.trans' (by simp))
          hε.le
      have h := h₂ f φ N Kε ob hS hN₂ t ht τ (Or.inr rfl) k hk'' z z' v (by linarith)
      simp only [Prod.mk.eta]
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hr := shellScaleLong_pos β hN1 k
      have e1 : |C₂| * Lh * τ / N * shellScaleLong β N k =
          |C₂| * Lh * τ * shellScaleLong β N k / N := by ring
      rw [e1]
      have hC := le_abs_self C₂
      have hA : C₂ * Lh * ((N : ℝ)⁻¹ * e.gMaj N t z z') ≤
          |C₂| * Lh * ((N : ℝ)⁻¹ * e.gMaj N t z z') :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hX
      have hB : C₂ * Lh * τ * shellScaleLong β N k / N ≤
          |C₂| * Lh * τ * shellScaleLong β N k / N := by
        gcongr
      exact add_le_add hA hB)
  have hsum := primMaj_sum_le (K + 1)
    (fun _ => |C₂| * Lh * ((N : ℝ)⁻¹ * e.gMaj N t z z'))
    (fun k => shellScaleLong β N k) (A := 64 * |C₂| * Lh * ((N : ℝ)⁻¹ * e.gMaj N t z z'))
    (B := |C₂| * Lh * τ / N)
    (fun k _ => by
      have : 0 ≤ |C₂| * Lh * ((N : ℝ)⁻¹ * e.gMaj N t z z') := by positivity
      linarith)
    (by positivity) (shellScaleLong_sum_le hD.β_mem hD.κ_mem hN1)
  push_cast at hsum
  have hLf : lScale N ^ σ = Lh * Lh := by
    rw [hLh, ← Real.rpow_add (by linarith)]; ring_nf
  have hfin := primMaj_const (τ := τ) (abs_nonneg C₂) hClog0.le hLh1 hLf (primMaj_one_le_log hN3)
    (shellCountLong_add_one_le hD.β_mem hD.κ_mem.1 hN3) (hClog N hN1) hX hNpos
  calc ‖e.gP N τ t z z'‖ ≤ _ := hgrad
    _ ≤ _ := hsum
    _ ≤ _ := hfin


/-! ### From pointwise majorants to expectations -/

/-- `N² E_{μ_t ⊗ μ_t} M ≤ C_σ L^σ F(β, κ, N)` for every `σ > 0`, uniformly in `t ∈ [0, T]`, for a
family of pair kernels `M = M C_b e N t` (the form of `CLPairExpStatement` with a scale `F`). -/
def PrimExpBound (F : ℝ → ℝ → ℕ → ℝ) (M : ℝ → PairEnv → ℕ → ℝ → Phase → Phase → ℝ) : Prop :=
  ∀ (ω T β c C₀ κ : ℝ) (χ : ℝ → ℝ) (W : Phase → ℝ) (n : ℝ) (fin ϕ : Phase → ℝ) (Cg : ℝ),
    PairDatum ω T β c C₀ κ χ W n fin ϕ Cg → ∀ Cb : ℝ, 0 < Cb →
      ∀ σ : ℝ, 0 < σ → ∃ (Cσ : ℝ) (N₀ : ℕ),
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos) (ob : PairObs),
        PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
          (N : ℝ≥0∞) ^ 2 * ∫⁻ z, ∫⁻ z', ENNReal.ofReal
              (M Cb ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t z z')
              ∂vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t
              ∂vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t ≤
            ENNReal.ofReal (Cσ * lScale N ^ σ * F β κ N)

/-- A pointwise majorant `0 ≤ M`, `K ≤ C L^σ M` for every `σ > 0`, uniformly in `z, z'` and
`t ∈ [0, T]`. -/
def PrimPointwise (Kf M : ℝ → PairEnv → ℕ → ℝ → Phase → Phase → ℝ) : Prop :=
  ∀ (ω T β c C₀ κ : ℝ) (χ : ℝ → ℝ) (W : Phase → ℝ) (n : ℝ) (fin ϕ : Phase → ℝ) (Cg : ℝ),
    PairDatum ω T β c C₀ κ χ W n fin ϕ Cg → ∀ Cb : ℝ, 0 < Cb →
      ∀ σ : ℝ, 0 < σ → ∃ (C : ℝ) (N₀ : ℕ),
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos) (ob : PairObs),
        PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
          0 ≤ M Cb ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t z z' ∧
          Kf Cb ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t z z' ≤
            C * lScale N ^ σ * M Cb ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t z z'

/-- **Expectation from a pointwise majorant**: `K ≤ C L^{σ/2} M` and `N² E M ≤ C_σ L^{σ/2} F`
give `N² E K ≤ |C| C_σ L^σ F` (monotonicity of the lower integral; `lintegral_const_mul'`). -/
theorem primExp_of_pointwise {F : ℝ → ℝ → ℕ → ℝ}
    {Kf M : ℝ → PairEnv → ℕ → ℝ → Phase → Phase → ℝ} (hpt : PrimPointwise Kf M)
    (hint : PrimExpBound F M) : PrimExpBound F Kf := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  obtain ⟨C, N₁, H₁⟩ := hpt ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb (σ / 2) (by positivity)
  obtain ⟨Cσ, N₂, H₂⟩ := hint ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb (σ / 2) (by positivity)
  refine ⟨|C| * Cσ, max N₁ N₂, fun f φ N Kε ob hS hN t ht => ?_⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t with hμ
  have hLh : 0 ≤ lScale N ^ (σ / 2) :=
    Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) _
  set a : ℝ := |C| * lScale N ^ (σ / 2) with ha
  have ha0 : 0 ≤ a := by positivity
  have hpt' : ∀ z z', ENNReal.ofReal (Kf Cb e N t z z') ≤
      ENNReal.ofReal a * ENNReal.ofReal (M Cb e N t z z') := by
    intro z z'
    obtain ⟨hM0, hK⟩ := H₁ f φ N Kε ob hS (le_of_max_le_left hN) t ht z z'
    rw [← ENNReal.ofReal_mul ha0]
    refine ENNReal.ofReal_le_ofReal (hK.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hLh) hM0
  have hE := H₂ f φ N Kε ob hS (le_of_max_le_right hN) t ht
  calc (N : ℝ≥0∞) ^ 2 * ∫⁻ z, ∫⁻ z', ENNReal.ofReal (Kf Cb e N t z z') ∂μ ∂μ
      ≤ (N : ℝ≥0∞) ^ 2 * ∫⁻ z, ∫⁻ z', ENNReal.ofReal a * ENNReal.ofReal (M Cb e N t z z') ∂μ ∂μ := by
        gcongr with z z'
        exact hpt' z z'
    _ = ENNReal.ofReal a * ((N : ℝ≥0∞) ^ 2 * ∫⁻ z, ∫⁻ z', ENNReal.ofReal (M Cb e N t z z') ∂μ ∂μ) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal (Cσ * lScale N ^ (σ / 2) * F β κ N) := by gcongr
    _ = ENNReal.ofReal (a * (Cσ * lScale N ^ (σ / 2) * F β κ N)) := (ENNReal.ofReal_mul ha0).symm
    _ = ENNReal.ofReal (|C| * Cσ * lScale N ^ σ * F β κ N) := by
        congr 1
        have : lScale N ^ σ = lScale N ^ (σ / 2) * lScale N ^ (σ / 2) := by
          rw [← Real.rpow_add (lt_of_lt_of_le one_pos (lScale_one_le (show 1 ≤ N by
            have := hS.two_le; omega)))]
          ring_nf
        rw [this, ha]; ring

/-! ### The pointwise bounds of the three kernels -/

/-- **Position kernel, pointwise**: `|h^τ| |d| ≼ (N⁻¹ ∫_0^τ k_3 + τ²/N) B^{(1)}`, `B^{(1)}` the
`B_{ik}` of `eq:d` with constant `1` (`prim_h_majorant`; `|d| ≤ B` by `shift_domination`, `B` linear
in its constant). -/
theorem primMaj_pos_pointwise : PrimPointwise
    (fun _ e N t z z' => ‖e.hP N (tauLong e.β e.κ N) t z z'‖ * ‖e.dik N t z z'‖)
    (fun _ e N t z z' => ((N : ℝ)⁻¹ * e.hMaj N t z z' + tauLong e.β e.κ N ^ 2 / N) *
      e.Bik 1 N t z z') := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨Ch, Nh, Hh⟩ := prim_h_majorant ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Cb₀, Nd, Hd⟩ := shift_domination ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀
  refine ⟨Ch * Cb₀, max (max Nh Nd) 1, fun f φ N Kε ob hS hN t ht z z' => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNh, hNd⟩, hN1⟩ := hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε := capAux_cutoffScale_pos β hN1
  have hm := capAux_mLong_pos β κ hN1
  have hτ0 := capAux_tauLong_pos β κ hN1
  have hX0 : 0 ≤ e.hMaj N t z z' :=
    intervalIntegral.integral_nonneg hτ0.le fun s _ => e.kPow_nonneg N 3 t s z z'
  have hX : 0 ≤ (N : ℝ)⁻¹ * e.hMaj N t z z' + tauLong β κ N ^ 2 / N := by positivity
  have hB0 : 0 ≤ e.Bik 1 N t z z' :=
    AvgCtx.bPair_nonneg _ zero_le_one hε.le N hm.le t z z'
  refine ⟨mul_nonneg hX hB0, ?_⟩
  have hh := Hh f φ N Kε ob hS hNh t ht z z'
  have hd : ‖e.dik N t z z'‖ ≤ Cb₀ * e.Bik 1 N t z z' := by
    have h1 := (Hd f φ hLS N hNd Kε hS.kernel t ht z z').1
    have h2 : (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPair Cb₀ (cutoffScale β N) N
        (mLong β κ N) t z z' = Cb₀ * (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPair 1
          (cutoffScale β N) N (mLong β κ N) t z z' := by
      unfold AvgCtx.bPair; ring
    have h3 := norm_nonneg ((shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).aPair Kε N
      (mLong β κ N) t z z')
    show ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dPair Kε N
      (mLong β κ N) t z z'‖ ≤ Cb₀ * (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPair 1
          (cutoffScale β N) N (mLong β κ N) t z z'
    rw [← h2]
    nlinarith
  calc ‖e.hP N (tauLong β κ N) t z z'‖ * ‖e.dik N t z z'‖ ≤
      (Ch * lScale N ^ σ * ((N : ℝ)⁻¹ * e.hMaj N t z z' + tauLong β κ N ^ 2 / N)) *
        (Cb₀ * e.Bik 1 N t z z') :=
        mul_le_mul hh hd (norm_nonneg _) ((norm_nonneg _).trans hh)
    _ = Ch * Cb₀ * lScale N ^ σ *
        (((N : ℝ)⁻¹ * e.hMaj N t z z' + tauLong β κ N ^ 2 / N) * e.Bik 1 N t z z') := by ring

/-- **Residual kernel, pointwise**: `|g^τ| J ≼ (N⁻¹ ∫_0^τ (k_2 + s k_3) + τ²/N) J`
(`prim_g_majorant`, `J ≥ 0`). -/
theorem primMaj_res_pointwise : PrimPointwise
    (fun Cb e N t z z' => ‖e.gP N (tauLong e.β e.κ N) t z z'‖ * e.Jik Cb N t z z')
    (fun Cb e N t z z' => ((N : ℝ)⁻¹ * e.gMaj N t z z' + tauLong e.β e.κ N ^ 2 / N) *
      e.Jik Cb N t z z') := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  obtain ⟨Cg', Ng, Hg⟩ := prim_g_majorant ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  refine ⟨Cg', max Ng 1, fun f φ N Kε ob hS hN t ht z z' => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hε := capAux_cutoffScale_pos β hN1
  have hm := capAux_mLong_pos β κ hN1
  have hτ0 := capAux_tauLong_pos β κ hN1
  have hX0 : 0 ≤ e.gMaj N t z z' :=
    intervalIntegral.integral_nonneg hτ0.le fun s hs => by
      have := e.kPow_nonneg N 2 t s z z'
      have := e.kPow_nonneg N 3 t s z z'
      have := hs.1
      positivity
  have hX : 0 ≤ (N : ℝ)⁻¹ * e.gMaj N t z z' + tauLong β κ N ^ 2 / N := by positivity
  have hJ0 : 0 ≤ e.Jik Cb N t z z' := AvgCtx.jPair_nonneg _ hCb.le hε.le N hm.le t z z'
  refine ⟨mul_nonneg hX hJ0, ?_⟩
  have hg := Hg f φ N Kε ob hS (le_of_max_le_left hN) t ht z z'
  calc ‖e.gP N (tauLong β κ N) t z z'‖ * e.Jik Cb N t z z' ≤
      (Cg' * lScale N ^ σ * ((N : ℝ)⁻¹ * e.gMaj N t z z' + tauLong β κ N ^ 2 / N)) *
        e.Jik Cb N t z z' := mul_le_mul_of_nonneg_right hg hJ0
    _ = _ := by ring

/-- **Velocity kernel, pointwise**: `|g^τ| |C| ≼ (N⁻¹ ∫_0^τ (k_2 + s k_3) + τ²/N)
(N⁻¹ k_2(0) + N⁻¹ + B^{(1)}/m)`, `C = Y + A` written out as in `PairEnv.cPairLong`
(`|K_ε(x)| ≤ 4(|C₀| + 1)(ε + |x|)^{-2}` by `cap_cutoffKernel_norm_le`, `|K^m| ≤ |K_ε|`,
`(N - 1)⁻¹ |E_t| ≤ 2 N⁻¹ sup|E|` by `vp_bounds_long`, `m |A| ≤ B` by `shift_domination`). -/
theorem primMaj_vel_pointwise : PrimPointwise
    (fun _ e N t z z' => ‖e.gP N (tauLong e.β e.κ N) t z z'‖ *
      ‖(N : ℝ)⁻¹ • (e.Kε (z.1 - z'.1) - e.Kmid N (z.1 - z'.1)) -
        ((N : ℝ) - 1)⁻¹ • selfField e.ω e.f t z.1 + e.Aik N t z z'‖)
    (fun _ e N t z z' => ((N : ℝ)⁻¹ * e.gMaj N t z z' + tauLong e.β e.κ N ^ 2 / N) *
      ((N : ℝ)⁻¹ * e.kPow N 2 t 0 z z' + (N : ℝ)⁻¹ + e.Bik 1 N t z z' / mLong e.β e.κ N)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨Cg', Ng, Hg⟩ := prim_g_majorant ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Cb₀, Nd, Hd⟩ := shift_domination ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀
  obtain ⟨CE, α, hV⟩ := vp_bounds_long ω hD.ω_mem T hD.T_pos W n fin hD.datum
  set D : ℝ := 8 * (|C₀| + 1) + 2 * |CE| + |Cb₀| with hDdef
  refine ⟨Cg' * D, max (max Ng Nd) 2, fun f φ N Kε ob hS hN t ht z z' => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNg, hNd⟩, hN2⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hε := capAux_cutoffScale_pos β hN1
  have hm := capAux_mLong_pos β κ hN1
  have hτ0 := capAux_tauLong_pos β κ hN1
  have hX0 : 0 ≤ e.gMaj N t z z' :=
    intervalIntegral.integral_nonneg hτ0.le fun s hs => by
      have := e.kPow_nonneg N 2 t s z z'
      have := e.kPow_nonneg N 3 t s z z'
      have := hs.1
      positivity
  have hX : 0 ≤ (N : ℝ)⁻¹ * e.gMaj N t z z' + tauLong β κ N ^ 2 / N := by positivity
  have hB0 : 0 ≤ e.Bik 1 N t z z' := AvgCtx.bPair_nonneg _ zero_le_one hε.le N hm.le t z z'
  have hk0 := e.kPow_nonneg N 2 t 0 z z'
  have hY0 : 0 ≤ (N : ℝ)⁻¹ * e.kPow N 2 t 0 z z' + (N : ℝ)⁻¹ + e.Bik 1 N t z z' / mLong β κ N :=
    by positivity
  refine ⟨mul_nonneg hX hY0, ?_⟩
  set x : Pos := z.1 - z'.1 with hx
  -- `K_ε`
  have hR0 : e.ctx.relPos t 0 z z' = x := by
    show (e.vctx.pathAt t 0 z).1 - (e.vctx.pathAt t 0 z').1 = x
    rw [AvgCtx.pathAt_zero (c := e.vctx) hS.char, AvgCtx.pathAt_zero (c := e.vctx) hS.char]
  have hKe : ‖Kε x‖ ≤ 4 * (|C₀| + 1) * e.kPow N 2 t 0 z z' := by
    rw [e.kPow_eq hN1, hR0]
    refine (cap_cutoffKernel_norm_le hD.ω_mem hε hS.kernel x).trans ?_
    have hmx1 := le_max_left ‖x‖ (cutoffScale β N)
    have hmx2 := le_max_right ‖x‖ (cutoffScale β N)
    have hp : 0 < cutoffScale β N + ‖x‖ := by positivity
    have hle : (cutoffScale β N + ‖x‖) ^ 2 / 4 ≤ max ‖x‖ (cutoffScale β N) ^ 2 := by nlinarith
    calc (|C₀| + 1) / max ‖x‖ (cutoffScale β N) ^ 2 ≤
        (|C₀| + 1) / ((cutoffScale β N + ‖x‖) ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hle
      _ = 4 * (|C₀| + 1) * ((cutoffScale β N + ‖x‖) ^ 2)⁻¹ := by field_simp
  have hKm : ‖e.Kmid N x‖ ≤ ‖Kε x‖ := by
    show ‖χ (‖x‖ / mLong β κ N) • Kε x‖ ≤ ‖Kε x‖
    have h := hD.profile.mem_Icc_fixedCore (‖x‖ / mLong β κ N)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  -- the field
  have hE : ‖selfField ω f t z.1‖ ≤ |CE| :=
    ((hV f hS.sol hS.init φ hS.char).field_le t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      z.1).trans (le_abs_self _)
  have hN1inv : ((N : ℝ) - 1)⁻¹ ≤ 2 * (N : ℝ)⁻¹ := by
    calc ((N : ℝ) - 1)⁻¹ ≤ ((N : ℝ) / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 2 * (N : ℝ)⁻¹ := by field_simp
  -- `A`
  have hA : ‖e.Aik N t z z'‖ ≤ |Cb₀| * (e.Bik 1 N t z z' / mLong β κ N) := by
    have h1 := (Hd f φ hLS N hNd Kε hS.kernel t ht z z').1
    have h2 : (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPair Cb₀ (cutoffScale β N) N
        (mLong β κ N) t z z' = Cb₀ * (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPair 1
          (cutoffScale β N) N (mLong β κ N) t z z' := by
      unfold AvgCtx.bPair; ring
    have h3 := norm_nonneg ((shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dPair Kε N
      (mLong β κ N) t z z')
    show ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).aPair Kε N (mLong β κ N) t z z'‖ ≤
      |Cb₀| * ((shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPair 1
          (cutoffScale β N) N (mLong β κ N) t z z' / mLong β κ N)
    rw [h2] at h1
    have h4 : Cb₀ * (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPair 1
        (cutoffScale β N) N (mLong β κ N) t z z' ≤ |Cb₀| *
          (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPair 1
        (cutoffScale β N) N (mLong β κ N) t z z' :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hB0
    rw [mul_div_assoc', le_div_iff₀ hm]
    nlinarith
  -- `|C| ≤ D (N⁻¹ k_2(0) + N⁻¹ + B/m)`
  have hC : ‖(N : ℝ)⁻¹ • (Kε x - e.Kmid N x) - ((N : ℝ) - 1)⁻¹ • selfField ω f t z.1 +
      e.Aik N t z z'‖ ≤
      D * ((N : ℝ)⁻¹ * e.kPow N 2 t 0 z z' + (N : ℝ)⁻¹ + e.Bik 1 N t z z' / mLong β κ N) := by
    have t1 : ‖(N : ℝ)⁻¹ • (Kε x - e.Kmid N x)‖ ≤ (N : ℝ)⁻¹ * (8 * (|C₀| + 1) *
        e.kPow N 2 t 0 z z') := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hNpos)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
      linarith
    have t2 : ‖((N : ℝ) - 1)⁻¹ • selfField ω f t z.1‖ ≤ 2 * (N : ℝ)⁻¹ * |CE| := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
      exact mul_le_mul hN1inv hE (norm_nonneg _) (by positivity)
    have t3 := norm_add_le ((N : ℝ)⁻¹ • (Kε x - e.Kmid N x) -
      ((N : ℝ) - 1)⁻¹ • selfField ω f t z.1) (e.Aik N t z z')
    have t4 := norm_sub_le ((N : ℝ)⁻¹ • (Kε x - e.Kmid N x))
      (((N : ℝ) - 1)⁻¹ • selfField ω f t z.1)
    have hNi : 0 ≤ (N : ℝ)⁻¹ := by positivity
    have hBm : 0 ≤ e.Bik 1 N t z z' / mLong β κ N := by positivity
    have u1 : (N : ℝ)⁻¹ * (8 * (|C₀| + 1) * e.kPow N 2 t 0 z z') ≤
        D * ((N : ℝ)⁻¹ * e.kPow N 2 t 0 z z') := by
      have : 8 * (|C₀| + 1) ≤ D := by rw [hDdef]; have := abs_nonneg CE; have := abs_nonneg Cb₀; linarith
      nlinarith [mul_nonneg hNi hk0]
    have u2 : 2 * (N : ℝ)⁻¹ * |CE| ≤ D * (N : ℝ)⁻¹ := by
      have : 2 * |CE| ≤ D := by rw [hDdef]; have := abs_nonneg C₀; have := abs_nonneg Cb₀; linarith
      nlinarith
    have u3 : |Cb₀| * (e.Bik 1 N t z z' / mLong β κ N) ≤ D * (e.Bik 1 N t z z' / mLong β κ N) := by
      have : |Cb₀| ≤ D := by rw [hDdef]; have := abs_nonneg C₀; have := abs_nonneg CE; linarith
      exact mul_le_mul_of_nonneg_right this hBm
    nlinarith
  have hg := Hg f φ N Kε ob hS hNg t ht z z'
  calc ‖e.gP N (tauLong β κ N) t z z'‖ * ‖(N : ℝ)⁻¹ • (Kε x - e.Kmid N x) -
        ((N : ℝ) - 1)⁻¹ • selfField ω f t z.1 + e.Aik N t z z'‖ ≤
      (Cg' * lScale N ^ σ * ((N : ℝ)⁻¹ * e.gMaj N t z z' + tauLong β κ N ^ 2 / N)) *
        (D * ((N : ℝ)⁻¹ * e.kPow N 2 t 0 z z' + (N : ℝ)⁻¹ + e.Bik 1 N t z z' / mLong β κ N)) :=
        mul_le_mul hg hC (norm_nonneg _) ((norm_nonneg _).trans hg)
    _ = _ := by ring

/-! ### The integral bounds (Tonelli and `eq:two`) -/

/-- **The position majorant in expectation** (rev3 L1355-1358, `eq:two`):
`N² E_{μ_t ⊗ μ_t} (N⁻¹ ∫_0^τ k_3 + τ²/N) B^{(1)} ≾ 1`.  Informal proof:
`B^{(1)} ≤ N⁻¹ ∫_0^m k_2(-s') ds'`; the two-body part is
`∫_0^τ ∫_0^m E k_3(s) k_2(-s') ds' ds` (Tonelli in `(z', s, s')`, the relative paths being jointly
continuous) `≾ ∫_0^τ ∫_0^m (ε + s + s')^{-2} ≤ ∫_0^m (ε + s')^{-1} ≲ log N`
(`two_time_integral_long`, `j = 3`, `l = 2`, `|s|, |s'| ≤ τ ≤ 2τ log² N`): rev3 "the same integral
without `t` in the numerator of the second term, integrated also over `[0, m]`".  The one-body
part `N τ² E B^{(1)} ≤ τ² ∫_0^m E k_2(-s') ≲ τ² m log N` (single-time bound `E k_j(s) ≲ log N`
from the ball mass of `bjR_setting` by dyadic layers, or `eq:bj`).
Lean proof: `primInt_setting` at `σ/3` (`A = C L^{σ/3}`), the pointwise bound in `ℝ≥0∞` by
`ofReal_mul_intervalIntegral_le`/`eNorm_bPairR_le`, then `PrimIntSetting.int_k3_k2` (with
`(ε + s + s')^{-2} ≤ (ε + s)^{-1}(ε + s')^{-1}`) and `.int_bwd`: `N² E M ≤ A³ + τ² m A ≤ 2A³`. -/
theorem primMaj_pos_integral : PrimExpBound (fun _ _ _ => 1)
    (fun _ e N t z z' => ((N : ℝ)⁻¹ * e.hMaj N t z z' + tauLong e.β e.κ N ^ 2 / N) *
      e.Bik 1 N t z z') := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨C, N₁, H⟩ := primInt_setting ω T β c κ W n fin ϕ Cg hLD χ hD.profile (σ / 3)
    (by positivity)
  refine ⟨2 * C ^ 3, max N₁ 1, fun f φ N Kε ob hS hN t ht => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hP := H f φ hLS N (le_of_max_le_left hN) t ht
  dsimp only
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set c' := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hc'
  set μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t with hμ
  set ε := cutoffScale β N with hεd
  set τ := tauLong β κ N with hτd
  set m := mLong β κ N with hmd
  set A := C * lScale N ^ (σ / 3) with hAd
  have hε := hP.eps_pos
  have hm0 := hP.m_pos
  have hτ0 : 0 < τ := hm0.trans_le hP.m_le
  have hA1 := hP.one_le
  have hA0 : 0 ≤ A := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNi : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hτN : (0 : ℝ) ≤ τ ^ 2 / N := by positivity
  have hk : ∀ j s z z', e.kPow N j t s z z' = c'.kInv ε j t s z z' :=
    fun j s z z' => e.kPow_eq hN1 j t s z z'
  -- the pointwise bound in `ℝ≥0∞`
  have hpt : ∀ z z', ENNReal.ofReal (((N : ℝ)⁻¹ * e.hMaj N t z z' + τ ^ 2 / N) *
      e.Bik 1 N t z z') ≤
      ENNReal.ofReal ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) *
        ((∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (c'.kInv ε 3 t s z z')) *
          (∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c'.kInv ε 2 t (-s') z z'))) +
      ENNReal.ofReal (τ ^ 2 / N * (N : ℝ)⁻¹) *
        (∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c'.kInv ε 2 t (-s') z z')) := by
    intro z z'
    have hH0 : 0 ≤ e.hMaj N t z z' :=
      intervalIntegral.integral_nonneg hτ0.le fun s _ => e.kPow_nonneg N 3 t s z z'
    have hB0 : 0 ≤ e.Bik 1 N t z z' :=
      AvgCtx.bPair_nonneg _ zero_le_one hε.le N hm0.le t z z'
    have hH : ENNReal.ofReal ((N : ℝ)⁻¹ * e.hMaj N t z z') ≤ ENNReal.ofReal (N : ℝ)⁻¹ *
        ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (c'.kInv ε 3 t s z z') := by
      have h : ‖(N : ℝ)⁻¹ * e.hMaj N t z z'‖ₑ ≤ ENNReal.ofReal (N : ℝ)⁻¹ *
          ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (e.kPow N 3 t s z z') :=
        eNorm_mul_intervalIntegral_le (q := fun s => e.kPow N 3 t s z z') hNi hτ0.le
          (fun s => e.kPow_nonneg N 3 t s z z')
      rw [Real.eNorm_eq_ofReal (mul_nonneg hNi hH0)] at h
      simpa only [hk] using h
    have hB : ENNReal.ofReal (e.Bik 1 N t z z') ≤ ENNReal.ofReal (N : ℝ)⁻¹ *
        ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c'.kInv ε 2 t (-s') z z') := by
      have h : ‖e.Bik 1 N t z z'‖ₑ ≤ ENNReal.ofReal (1 / N) * ∫⁻ s in Set.Ioc 0 m,
          ENNReal.ofReal (if ‖c'.relPos t (-s) z z'‖ ≤ 4 * m then
            ((ε + ‖c'.relPos t (-s) z z'‖) ^ 2)⁻¹ else 0) :=
        c'.eNorm_bPairR_le (a := 4) zero_le_one hε.le N hm0.le t z z'
      rw [Real.eNorm_eq_ofReal hB0, one_div] at h
      refine h.trans (mul_le_mul_right (lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_) _)
      split_ifs
      · exact le_rfl
      · exact c'.kInv_nonneg hε.le 2 t (-s) z z'
    have hX0 : 0 ≤ (N : ℝ)⁻¹ * e.hMaj N t z z' + τ ^ 2 / N := by positivity
    rw [ENNReal.ofReal_mul hX0, ENNReal.ofReal_add (mul_nonneg hNi hH0) hτN]
    calc (ENNReal.ofReal ((N : ℝ)⁻¹ * e.hMaj N t z z') + ENNReal.ofReal (τ ^ 2 / N)) *
          ENNReal.ofReal (e.Bik 1 N t z z') ≤
        (ENNReal.ofReal (N : ℝ)⁻¹ * (∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (c'.kInv ε 3 t s z z')) +
          ENNReal.ofReal (τ ^ 2 / N)) * (ENNReal.ofReal (N : ℝ)⁻¹ *
            ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c'.kInv ε 2 t (-s') z z')) :=
          mul_le_mul' (add_le_add hH le_rfl) hB
      _ = _ := by
          rw [ENNReal.ofReal_mul hNi, ENNReal.ofReal_mul hτN]
          ring
  -- integrate in `z'`, then in `z`
  have hz : ∀ z, ∫⁻ z', ENNReal.ofReal (((N : ℝ)⁻¹ * e.hMaj N t z z' + τ ^ 2 / N) *
      e.Bik 1 N t z z') ∂μ ≤ ENNReal.ofReal ((N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (A * (A * A)) +
        τ ^ 2 / N * (N : ℝ)⁻¹ * (m * A)) := by
    intro z
    refine (lintegral_mono (hpt z)).trans ?_
    exact lintegral_add_le_ofReal ((hP.measurable_Q 2 z).const_mul _) (by positivity)
      (by positivity) (lintegral_const_mul_le_ofReal (by positivity) (hP.int_k3_k2 z))
      (lintegral_const_mul_le_ofReal (by positivity) (hP.int_bwd 2 (Or.inl rfl) z))
  refine (mul_le_mul_right (hP.lintegral_outer_le hz) _).trans ?_
  rw [primInt_natCast_sq_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (A * (A * A)) +
      τ ^ 2 / N * (N : ℝ)⁻¹ * (m * A)) = A * (A * A) + τ ^ 2 * m * A := by
    field_simp
  have hτ1 := hP.tau_le
  have hm1 : m ≤ 1 := hP.m_le.trans hτ1
  have h1 : τ ^ 2 * m ≤ 1 := by
    have : τ ^ 2 ≤ 1 := pow_le_one₀ hτ0.le hτ1
    nlinarith
  have h2 : τ ^ 2 * m * A ≤ A * (A * A) := by nlinarith
  have h3 : A * (A * A) = C ^ 3 * lScale N ^ σ := by rw [← primInt_cube]; ring
  rw [e1]
  nlinarith

/-- **The velocity majorant in expectation** (rev3 L1351-1354, `eq:two`):
`N² E (N⁻¹ ∫_0^τ (k_2 + s k_3) + τ²/N)(N⁻¹ k_2(0) + N⁻¹ + B^{(1)}/m) ≾ 1`.  Informal proof: rev3
"for a force at time `-s'` use `∫_0^τ ((ε+s'+s)^{-1} + s (ε+s'+s)^{-2}) ds ≼ 1`, at `s' = 0` for `Y`
and averaged over `[0, m]` for `A`": by Tonelli and `two_time_integral_long`
(`E k_2(s) k_2(-s') ≾ (ε+s+s')^{-1}`, `E k_3(s) k_2(-s') ≾ (ε+s+s')^{-2}`) the products with
`N⁻¹ k_2(0)` and `B^{(1)}/m ≤ (N m)⁻¹ ∫_0^m k_2(-s')` give `≾ ∫_0^τ (ε+s)^{-1} ≲ log N`; the
products with `N⁻¹` (the one-body force `E_t/(N-1)`) and the centring terms `τ²/N` need only the
single-time bound `E k_j(s) ≲ log N` (or `eq:rowg`, `eq:bj`).
Lean proof: as `primMaj_pos_integral`, six terms (`PrimIntSetting.int_G_zero`, `.int_G`,
`.int_G_k2`, `.int_zero`, the mass `1`, `.int_bwd`): `N² E M ≤ 4A² + 2A + 2τ²A + τ² ≤ 9A³`. -/
theorem primMaj_vel_integral : PrimExpBound (fun _ _ _ => 1)
    (fun _ e N t z z' => ((N : ℝ)⁻¹ * e.gMaj N t z z' + tauLong e.β e.κ N ^ 2 / N) *
      ((N : ℝ)⁻¹ * e.kPow N 2 t 0 z z' + (N : ℝ)⁻¹ + e.Bik 1 N t z z' / mLong e.β e.κ N)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨C, N₁, H⟩ := primInt_setting ω T β c κ W n fin ϕ Cg hLD χ hD.profile (σ / 3)
    (by positivity)
  refine ⟨9 * C ^ 3, max N₁ 1, fun f φ N Kε ob hS hN t ht => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hP := H f φ hLS N (le_of_max_le_left hN) t ht
  dsimp only
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set c' := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hc'
  set μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t with hμ
  set ε := cutoffScale β N with hεd
  set τ := tauLong β κ N with hτd
  set m := mLong β κ N with hmd
  set A := C * lScale N ^ (σ / 3) with hAd
  have hε := hP.eps_pos
  have hm0 := hP.m_pos
  have hτ0 : 0 < τ := hm0.trans_le hP.m_le
  have hA1 := hP.one_le
  have hA0 : 0 ≤ A := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNi : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hτN : (0 : ℝ) ≤ τ ^ 2 / N := by positivity
  have hk : ∀ j s z z', e.kPow N j t s z z' = c'.kInv ε j t s z z' :=
    fun j s z z' => e.kPow_eq hN1 j t s z z'
  -- `g`-majorant: `N⁻¹ ∫_0^τ (k_2 + s k_3) ≤ N⁻¹ G`
  have hGm : ∀ z z', ENNReal.ofReal ((N : ℝ)⁻¹ * e.gMaj N t z z') ≤ ENNReal.ofReal (N : ℝ)⁻¹ *
      ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (c'.kInv ε 2 t s z z' + s * c'.kInv ε 3 t s z z') := by
    intro z z'
    have h : ENNReal.ofReal ((N : ℝ)⁻¹ * e.gMaj N t z z') ≤ ENNReal.ofReal (N : ℝ)⁻¹ *
        ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (e.kPow N 2 t s z z' + s * e.kPow N 3 t s z z') :=
      ofReal_mul_intervalIntegral_le (C := (N : ℝ)⁻¹) (m := τ)
      (q := fun s => e.kPow N 2 t s z z' + s * e.kPow N 3 t s z z') hNi hτ0.le
      (fun s hs => add_nonneg (e.kPow_nonneg N 2 t s z z')
        (mul_nonneg hs.1.le (e.kPow_nonneg N 3 t s z z')))
      (intervalIntegral.integral_nonneg hτ0.le fun s hs => add_nonneg
        (e.kPow_nonneg N 2 t s z z') (mul_nonneg hs.1 (e.kPow_nonneg N 3 t s z z')))
    simpa only [hk] using h
  have hG0 : ∀ z z', 0 ≤ e.gMaj N t z z' := fun z z' =>
    intervalIntegral.integral_nonneg hτ0.le fun s hs => add_nonneg
      (e.kPow_nonneg N 2 t s z z') (mul_nonneg hs.1 (e.kPow_nonneg N 3 t s z z'))
  have hmi : (0 : ℝ) ≤ m⁻¹ := by positivity
  -- the pointwise bound in `ℝ≥0∞`
  have hpt : ∀ z z', ENNReal.ofReal (((N : ℝ)⁻¹ * e.gMaj N t z z' + τ ^ 2 / N) *
      ((N : ℝ)⁻¹ * e.kPow N 2 t 0 z z' + (N : ℝ)⁻¹ + e.Bik 1 N t z z' / m)) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) *
          ((∫⁻ s in Set.Ioc 0 τ,
            ENNReal.ofReal (c'.kInv ε 2 t s z z' + s * c'.kInv ε 3 t s z z')) *
            ENNReal.ofReal (c'.kInv ε 2 t 0 z z')) +
        ENNReal.ofReal ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) *
          (∫⁻ s in Set.Ioc 0 τ,
            ENNReal.ofReal (c'.kInv ε 2 t s z z' + s * c'.kInv ε 3 t s z z')) +
        ENNReal.ofReal ((N : ℝ)⁻¹ * (N : ℝ)⁻¹ * m⁻¹) *
          ((∫⁻ s in Set.Ioc 0 τ,
            ENNReal.ofReal (c'.kInv ε 2 t s z z' + s * c'.kInv ε 3 t s z z')) *
            (∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c'.kInv ε 2 t (-s') z z'))) +
        ENNReal.ofReal (τ ^ 2 / N * (N : ℝ)⁻¹) * ENNReal.ofReal (c'.kInv ε 2 t 0 z z') +
        ENNReal.ofReal (τ ^ 2 / N * (N : ℝ)⁻¹) * 1 +
        ENNReal.ofReal (τ ^ 2 / N * (N : ℝ)⁻¹ * m⁻¹) *
          (∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c'.kInv ε 2 t (-s') z z')) := by
    intro z z'
    have hB0 : 0 ≤ e.Bik 1 N t z z' :=
      AvgCtx.bPair_nonneg _ zero_le_one hε.le N hm0.le t z z'
    have hk0 : 0 ≤ e.kPow N 2 t 0 z z' := e.kPow_nonneg N 2 t 0 z z'
    have hB : ENNReal.ofReal (e.Bik 1 N t z z') ≤ ENNReal.ofReal (N : ℝ)⁻¹ *
        ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c'.kInv ε 2 t (-s') z z') := by
      have h : ‖e.Bik 1 N t z z'‖ₑ ≤ ENNReal.ofReal (1 / N) * ∫⁻ s in Set.Ioc 0 m,
          ENNReal.ofReal (if ‖c'.relPos t (-s) z z'‖ ≤ 4 * m then
            ((ε + ‖c'.relPos t (-s) z z'‖) ^ 2)⁻¹ else 0) :=
        c'.eNorm_bPairR_le (a := 4) zero_le_one hε.le N hm0.le t z z'
      rw [Real.eNorm_eq_ofReal hB0, one_div] at h
      refine h.trans (mul_le_mul_right (lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_) _)
      split_ifs
      · exact le_rfl
      · exact c'.kInv_nonneg hε.le 2 t (-s) z z'
    have hY : ENNReal.ofReal ((N : ℝ)⁻¹ * e.kPow N 2 t 0 z z' + (N : ℝ)⁻¹ +
        e.Bik 1 N t z z' / m) ≤ ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (c'.kInv ε 2 t 0 z z') +
          ENNReal.ofReal (N : ℝ)⁻¹ + (ENNReal.ofReal (N : ℝ)⁻¹ *
            ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c'.kInv ε 2 t (-s') z z')) *
              ENNReal.ofReal m⁻¹ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) hNi, ENNReal.ofReal_mul hNi, div_eq_mul_inv,
        ENNReal.ofReal_mul hB0, hk]
      exact add_le_add le_rfl (mul_le_mul_left hB _)
    have hX0 : 0 ≤ (N : ℝ)⁻¹ * e.gMaj N t z z' + τ ^ 2 / N := by
      have := hG0 z z'; positivity
    rw [ENNReal.ofReal_mul hX0, ENNReal.ofReal_add (mul_nonneg hNi (hG0 z z')) hτN]
    calc (ENNReal.ofReal ((N : ℝ)⁻¹ * e.gMaj N t z z') + ENNReal.ofReal (τ ^ 2 / N)) *
          ENNReal.ofReal ((N : ℝ)⁻¹ * e.kPow N 2 t 0 z z' + (N : ℝ)⁻¹ + e.Bik 1 N t z z' / m) ≤
        (ENNReal.ofReal (N : ℝ)⁻¹ * (∫⁻ s in Set.Ioc 0 τ,
            ENNReal.ofReal (c'.kInv ε 2 t s z z' + s * c'.kInv ε 3 t s z z')) +
          ENNReal.ofReal (τ ^ 2 / N)) *
          (ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (c'.kInv ε 2 t 0 z z') +
            ENNReal.ofReal (N : ℝ)⁻¹ + (ENNReal.ofReal (N : ℝ)⁻¹ *
              ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c'.kInv ε 2 t (-s') z z')) *
                ENNReal.ofReal m⁻¹) :=
          mul_le_mul' (add_le_add (hGm z z') le_rfl) hY
      _ = _ := by
          simp (disch := positivity) only [ENNReal.ofReal_mul]
          ring
  -- integrate in `z'`, then in `z`
  have h1μ : ∫⁻ _x, (1 : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal 1 := by
    have := hP.prob
    rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_one]
  have hz : ∀ z, ∫⁻ z', ENNReal.ofReal (((N : ℝ)⁻¹ * e.gMaj N t z z' + τ ^ 2 / N) *
      ((N : ℝ)⁻¹ * e.kPow N 2 t 0 z z' + (N : ℝ)⁻¹ + e.Bik 1 N t z z' / m)) ∂μ ≤
      ENNReal.ofReal ((N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (2 * A * A) + (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (2 * A) +
        (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * m⁻¹ * (2 * A * (A * m)) + τ ^ 2 / N * (N : ℝ)⁻¹ * A +
        τ ^ 2 / N * (N : ℝ)⁻¹ * 1 + τ ^ 2 / N * (N : ℝ)⁻¹ * m⁻¹ * (m * A)) := by
    intro z
    refine (lintegral_mono (hpt z)).trans ?_
    exact lintegral_add_le_ofReal ((hP.measurable_Q 2 z).const_mul _) (by positivity)
      (by positivity)
      (lintegral_add_le_ofReal measurable_const (by positivity) (by positivity)
        (lintegral_add_le_ofReal ((hP.measurable_at 2 0 z).const_mul _) (by positivity)
          (by positivity)
          (lintegral_add_le_ofReal (((hP.measurable_G z).mul (hP.measurable_Q 2 z)).const_mul _)
            (by positivity) (by positivity)
            (lintegral_add_le_ofReal ((hP.measurable_G z).const_mul _) (by positivity)
              (by positivity)
              (lintegral_const_mul_le_ofReal (by positivity) (hP.int_G_zero z))
              (lintegral_const_mul_le_ofReal (by positivity) (hP.int_G z)))
            (lintegral_const_mul_le_ofReal (by positivity) (hP.int_G_k2 z)))
          (lintegral_const_mul_le_ofReal (by positivity) (hP.int_zero z)))
        (lintegral_const_mul_le_ofReal (by positivity) h1μ))
      (lintegral_const_mul_le_ofReal (by positivity) (hP.int_bwd 2 (Or.inl rfl) z))
  refine (mul_le_mul_right (hP.lintegral_outer_le hz) _).trans ?_
  rw [primInt_natCast_sq_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (2 * A * A) + (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (2 * A) +
        (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * m⁻¹ * (2 * A * (A * m)) + τ ^ 2 / N * (N : ℝ)⁻¹ * A +
        τ ^ 2 / N * (N : ℝ)⁻¹ * 1 + τ ^ 2 / N * (N : ℝ)⁻¹ * m⁻¹ * (m * A)) =
      4 * (A * A) + 2 * A + 2 * (τ ^ 2 * A) + τ ^ 2 := by
    field_simp
    ring
  have hτ1 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ0.le hP.tau_le
  have h3 : A * (A * A) = C ^ 3 * lScale N ^ σ := by rw [← primInt_cube]; ring
  have hAA : A ≤ A * A := le_mul_of_one_le_right hA0 hA1
  have hAAA : A * A ≤ A * (A * A) := by nlinarith
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_right hτ1 hA0]

/-- **The residual majorant in expectation** (rev3 L1346-1350, `eq:two`):
`N² E (N⁻¹ ∫_0^τ (k_2 + s k_3) + τ²/N) J ≾ m`.  Informal proof: `J ≤ (C_b m/N) ∫_0^m k_3(-s')`;
Tonelli and `two_time_integral_long` give the rev3 display
`m ∫_0^m ∫_0^τ ((ε+s+s')^{-2} + s (ε+s+s')^{-3}) ds ds' ≲ m ∫_0^m (ε + s')^{-1} ds' ≲ m log N`;
the centring term `N τ² E J ≲ τ² m² log N` by the single-time bound (or `eq:bj`).
Lean proof: as `primMaj_pos_integral` with `eNorm_jPairR_le`, `PrimIntSetting.int_G_k3` and
`.int_bwd`: `N² E M ≤ C_b m (2A³ + τ² m A) ≤ 3 C_b m A³`. -/
theorem primMaj_res_integral : PrimExpBound (fun β κ N => mLong β κ N)
    (fun Cb e N t z z' => ((N : ℝ)⁻¹ * e.gMaj N t z z' + tauLong e.β e.κ N ^ 2 / N) *
      e.Jik Cb N t z z') := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨C, N₁, H⟩ := primInt_setting ω T β c κ W n fin ϕ Cg hLD χ hD.profile (σ / 3)
    (by positivity)
  refine ⟨3 * Cb * C ^ 3, max N₁ 1, fun f φ N Kε ob hS hN t ht => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hP := H f φ hLS N (le_of_max_le_left hN) t ht
  dsimp only
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set c' := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hc'
  set μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t with hμ
  set ε := cutoffScale β N with hεd
  set τ := tauLong β κ N with hτd
  set m := mLong β κ N with hmd
  set A := C * lScale N ^ (σ / 3) with hAd
  have hε := hP.eps_pos
  have hm0 := hP.m_pos
  have hτ0 : 0 < τ := hm0.trans_le hP.m_le
  have hA1 := hP.one_le
  have hA0 : 0 ≤ A := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNi : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hτN : (0 : ℝ) ≤ τ ^ 2 / N := by positivity
  have hk : ∀ j s z z', e.kPow N j t s z z' = c'.kInv ε j t s z z' :=
    fun j s z z' => e.kPow_eq hN1 j t s z z'
  -- `g`-majorant: `N⁻¹ ∫_0^τ (k_2 + s k_3) ≤ N⁻¹ G`
  have hGm : ∀ z z', ENNReal.ofReal ((N : ℝ)⁻¹ * e.gMaj N t z z') ≤ ENNReal.ofReal (N : ℝ)⁻¹ *
      ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (c'.kInv ε 2 t s z z' + s * c'.kInv ε 3 t s z z') := by
    intro z z'
    have h : ENNReal.ofReal ((N : ℝ)⁻¹ * e.gMaj N t z z') ≤ ENNReal.ofReal (N : ℝ)⁻¹ *
        ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (e.kPow N 2 t s z z' + s * e.kPow N 3 t s z z') :=
      ofReal_mul_intervalIntegral_le (C := (N : ℝ)⁻¹) (m := τ)
      (q := fun s => e.kPow N 2 t s z z' + s * e.kPow N 3 t s z z') hNi hτ0.le
      (fun s hs => add_nonneg (e.kPow_nonneg N 2 t s z z')
        (mul_nonneg hs.1.le (e.kPow_nonneg N 3 t s z z')))
      (intervalIntegral.integral_nonneg hτ0.le fun s hs => add_nonneg
        (e.kPow_nonneg N 2 t s z z') (mul_nonneg hs.1 (e.kPow_nonneg N 3 t s z z')))
    simpa only [hk] using h
  have hG0 : ∀ z z', 0 ≤ e.gMaj N t z z' := fun z z' =>
    intervalIntegral.integral_nonneg hτ0.le fun s hs => add_nonneg
      (e.kPow_nonneg N 2 t s z z') (mul_nonneg hs.1 (e.kPow_nonneg N 3 t s z z'))
  have hCmN : (0 : ℝ) ≤ Cb * m / N := by positivity
  -- the pointwise bound in `ℝ≥0∞`
  have hpt : ∀ z z', ENNReal.ofReal (((N : ℝ)⁻¹ * e.gMaj N t z z' + τ ^ 2 / N) *
      e.Jik Cb N t z z') ≤
      ENNReal.ofReal ((N : ℝ)⁻¹ * (Cb * m / N)) *
        ((∫⁻ s in Set.Ioc 0 τ,
            ENNReal.ofReal (c'.kInv ε 2 t s z z' + s * c'.kInv ε 3 t s z z')) *
          (∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c'.kInv ε 3 t (-s') z z'))) +
      ENNReal.ofReal (τ ^ 2 / N * (Cb * m / N)) *
        (∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c'.kInv ε 3 t (-s') z z')) := by
    intro z z'
    have hJ0 : 0 ≤ e.Jik Cb N t z z' :=
      AvgCtx.jPair_nonneg _ hCb.le hε.le N hm0.le t z z'
    have hJ : ENNReal.ofReal (e.Jik Cb N t z z') ≤ ENNReal.ofReal (Cb * m / N) *
        ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c'.kInv ε 3 t (-s') z z') := by
      have h : ‖e.Jik Cb N t z z'‖ₑ ≤ ENNReal.ofReal (Cb * m / N) * ∫⁻ s in Set.Ioc 0 m,
          ENNReal.ofReal (if ‖c'.relPos t (-s) z z'‖ ≤ 4 * m then
            ((ε + ‖c'.relPos t (-s) z z'‖) ^ 3)⁻¹ else 0) :=
        c'.eNorm_jPairR_le (a := 4) hCb.le hε.le N hm0.le t z z'
      rw [Real.eNorm_eq_ofReal hJ0] at h
      refine h.trans (mul_le_mul_right (lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_) _)
      split_ifs
      · exact le_rfl
      · exact c'.kInv_nonneg hε.le 3 t (-s) z z'
    have hX0 : 0 ≤ (N : ℝ)⁻¹ * e.gMaj N t z z' + τ ^ 2 / N := by
      have := hG0 z z'; positivity
    rw [ENNReal.ofReal_mul hX0, ENNReal.ofReal_add (mul_nonneg hNi (hG0 z z')) hτN]
    calc (ENNReal.ofReal ((N : ℝ)⁻¹ * e.gMaj N t z z') + ENNReal.ofReal (τ ^ 2 / N)) *
          ENNReal.ofReal (e.Jik Cb N t z z') ≤
        (ENNReal.ofReal (N : ℝ)⁻¹ * (∫⁻ s in Set.Ioc 0 τ,
            ENNReal.ofReal (c'.kInv ε 2 t s z z' + s * c'.kInv ε 3 t s z z')) +
          ENNReal.ofReal (τ ^ 2 / N)) * (ENNReal.ofReal (Cb * m / N) *
            ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c'.kInv ε 3 t (-s') z z')) :=
          mul_le_mul' (add_le_add (hGm z z') le_rfl) hJ
      _ = _ := by
          rw [ENNReal.ofReal_mul hNi, ENNReal.ofReal_mul hτN]
          ring
  -- integrate in `z'`, then in `z`
  have hz : ∀ z, ∫⁻ z', ENNReal.ofReal (((N : ℝ)⁻¹ * e.gMaj N t z z' + τ ^ 2 / N) *
      e.Jik Cb N t z z') ∂μ ≤ ENNReal.ofReal ((N : ℝ)⁻¹ * (Cb * m / N) * (2 * A * (A * A)) +
        τ ^ 2 / N * (Cb * m / N) * (m * A)) := by
    intro z
    refine (lintegral_mono (hpt z)).trans ?_
    exact lintegral_add_le_ofReal ((hP.measurable_Q 3 z).const_mul _) (by positivity)
      (by positivity) (lintegral_const_mul_le_ofReal (by positivity) (hP.int_G_k3 z))
      (lintegral_const_mul_le_ofReal (by positivity) (hP.int_bwd 3 (Or.inr rfl) z))
  refine (mul_le_mul_right (hP.lintegral_outer_le hz) _).trans ?_
  rw [primInt_natCast_sq_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * (Cb * m / N) * (2 * A * (A * A)) +
      τ ^ 2 / N * (Cb * m / N) * (m * A)) = Cb * m * (2 * (A * (A * A)) + τ ^ 2 * m * A) := by
    field_simp
  have hτ1 := hP.tau_le
  have hm1 : m ≤ 1 := hP.m_le.trans hτ1
  have h1 : τ ^ 2 * m ≤ 1 := by
    have : τ ^ 2 ≤ 1 := pow_le_one₀ hτ0.le hτ1
    nlinarith
  have h2 : τ ^ 2 * m * A ≤ A * (A * A) := by nlinarith
  have h3 : A * (A * A) = C ^ 3 * lScale N ^ σ := by rw [← primInt_cube]; ring
  rw [e1]
  have hCbm : 0 ≤ Cb * m := by positivity
  calc Cb * m * (2 * (A * (A * A)) + τ ^ 2 * m * A) ≤ Cb * m * (3 * (A * (A * A))) :=
        mul_le_mul_of_nonneg_left (by linarith) hCbm
    _ = 3 * Cb * C ^ 3 * lScale N ^ σ * m := by rw [h3]; ring

end CoulombCutoff
