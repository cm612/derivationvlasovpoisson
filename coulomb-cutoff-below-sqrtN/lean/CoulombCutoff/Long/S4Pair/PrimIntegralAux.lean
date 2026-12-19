module

public import CoulombCutoff.Long.S3Shift.BjGeneric

/-!
# rev3 §4.5: the integral bounds behind the common-label expectations (node B.4.12)

Auxiliary to `PrimMajorantAux` (the integral leaves `primMaj_pos_integral`,
`primMaj_vel_integral`, `primMaj_res_integral`); realises no numbered statement.  With
`k_j(u) = (ε + |R_u|)^{-j}` (`AvgCtx.kInv`) and `μ = μ_t`:
* `PrimIntSetting`: the standing facts with one constant `A = C L^σ ≥ 1`: `μ` is a probability
  measure, the relative paths are jointly continuous, `eq:two` for a forward time `s ∈ [0, τ]`
  against a backward time `-s'`, `s' ∈ [0, τ]`: `E k_j(s) k_l(-s') ≤ A (ε + s + s')^{3-j-l}`, the
  single-time bounds `E k_j(u) ≤ A` (`j = 2, 3`, `|u| ≤ τ`) and `∫_0^τ (ε + s)^{-1} ds ≤ A`;
  `primInt_setting` provides it (`two_time_integral_long`, `bjR_setting` with the dyadic layers of
  `BjGeneric`, `dyadic_count_long`, `log_sq_le_lScale`).
* Tonelli for products of path integrals over two different time sets
  (`lintegral_mul_paths_le₂`, `lintegral_mul_path_le`).
* The kernel bounds (`PrimIntSetting.int_k3_k2`, `.int_G_back`, `.int_G_zero`, `.int_back`,
  `.int_G`, `.int_zero`): with `G(z') = ∫_0^τ (k_2(s) + s k_3(s)) ds`,
  `E (∫_0^τ k_3)(∫_0^m k_2(-·)) ≤ A³`, `E G (∫_0^m k_3(-·)) ≤ 2A³`, `E G (∫_0^m k_2(-·)) ≤ 2A² m`,
  `E G k_2(0) ≤ 2A²`, `E ∫_0^m k_l(-·) ≤ m A`, `E G ≤ 2A`, `E k_2(0) ≤ A`.

Differs from the paper: `(ε + s + s')^{-2} ≤ (ε + s)^{-1}(ε + s')^{-1}` and
`s (ε + s + s')^{-l} ≤ (ε + s + s')^{1-l}` replace the exact time integrals (the logarithms are
absorbed in `L^σ`); the single-time bound for `k_3` is `≲ log N` (dyadic layers), not `≲ 1`.

Main declarations: `AvgCtx.kInv`, `PrimIntSetting`, `primInt_setting`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-! ### The kernels -/

/-- `k_j(u) = (ε + |R_u|)^{-j}` along the characteristics (rev3 L916). -/
noncomputable def AvgCtx.kInv (c : AvgCtx) (ε : ℝ) (j : ℕ) (t u : ℝ) (z z' : Phase) : ℝ :=
  ((ε + ‖c.relPos t u z z'‖) ^ j)⁻¹

/-- `k_j ≥ 0`. -/
theorem AvgCtx.kInv_nonneg (c : AvgCtx) {ε : ℝ} (hε : 0 ≤ ε) (j : ℕ) (t u : ℝ) (z z' : Phase) :
    0 ≤ c.kInv ε j t u z z' := by
  unfold AvgCtx.kInv
  have := norm_nonneg (c.relPos t u z z')
  positivity

/-- `s (x^{k+1})⁻¹ ≤ (x^k)⁻¹` for `s ≤ x`, `x > 0`. -/
theorem primInt_mul_inv_pow_succ_le {s x : ℝ} (hx : s ≤ x) (hx0 : 0 < x) (k : ℕ) :
    s * (x ^ (k + 1))⁻¹ ≤ (x ^ k)⁻¹ := by
  calc s * (x ^ (k + 1))⁻¹ ≤ x * (x ^ (k + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (by positivity)
    _ = (x ^ k)⁻¹ := by
        rw [pow_succ]
        field_simp

/-- `(ε + s + s')^{-2} ≤ (ε + s)^{-1} (ε + s')^{-1}` for `s, s' ≥ 0`. -/
theorem primInt_inv_sq_le {ε s s' : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    ((ε + (s + s')) ^ 2)⁻¹ ≤ ((ε + s) ^ 1)⁻¹ * ((ε + s') ^ 1)⁻¹ := by
  rw [pow_one, pow_one, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  nlinarith [mul_nonneg hs hs', mul_nonneg hε.le hs, mul_nonneg hε.le hs']

/-- `∫_0^a (ε + s)^{-1} ds ≤ 4 (J + 1)` for `a ≤ 2^J ε` (dyadic layers, `setLIntegral_Ioc_inv_le`
at the endpoint `0`). -/
theorem setLIntegral_Ioc_inv_zero_le {ε a : ℝ} (hε : 0 < ε) (J : ℕ) (hJ : a ≤ 2 ^ J * ε) :
    ∫⁻ s in Set.Ioc 0 a, ENNReal.ofReal (((ε + s) ^ 1)⁻¹) ≤ ENNReal.ofReal (4 * ((J : ℝ) + 1)) := by
  have e : ∫⁻ s in Set.Ioc 0 a, ENNReal.ofReal (((ε + s) ^ 1)⁻¹) =
      ∫⁻ s in Set.Ioc 0 a,
        ENNReal.ofReal (if |0 - s| ≤ a then ((ε + |0 - s|) ^ 1)⁻¹ else 0) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have h1 : |0 - s| = s := by rw [zero_sub, abs_neg, abs_of_pos hs.1]
    rw [h1]
    simp only [hs.2, ↓reduceIte]
  rw [e]
  refine (lintegral_dyadicR_mass_le (volume.restrict (Set.Ioc 0 a))
    (A := fun s => |0 - s|) (continuous_const.sub continuous_id).abs.measurable
    (fun _ => abs_nonneg _) hε 1 J hJ 1 (by norm_num : (0 : ℝ) ≤ 2)
    (fun ρ _ => volume_restrict_abs_sub_le _ 0 ρ)).trans (le_of_eq ?_)
  rw [dyadic_sum_one_one hε J]; ring_nf

/-- The untruncated integrand: `(ε + A)^{-j} ≤ 1_{A ≤ 1} (ε + A)^{-j} + 1`. -/
theorem primInt_inv_pow_le_ite {ε A : ℝ} (hε : 0 ≤ ε) (j : ℕ) :
    ((ε + A) ^ j)⁻¹ ≤ (if A ≤ 1 then ((ε + A) ^ j)⁻¹ else 0) + 1 := by
  split_ifs with h
  · linarith
  · rw [zero_add]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [not_le.1 h]))

/-! ### Tonelli for products of path integrals -/

/-- **Two-time Tonelli, two time sets**: if `∫ u(x, s) v(x, s') dμ(x) ≤ h(s, s')` for `s ∈ S`,
`s' ∈ S'`, then `∫ (∫_S u(x, ·)) (∫_{S'} v(x, ·)) dμ ≤ ∫_S ∫_{S'} h` (as
`lintegral_mul_paths_le`). -/
theorem lintegral_mul_paths_le₂ {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (S S' : Set ℝ) (hS : MeasurableSet S) (hS' : MeasurableSet S') {u v : α → ℝ → ℝ≥0∞}
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    (h : ℝ → ℝ → ℝ≥0∞) (huv : ∀ s ∈ S, ∀ s' ∈ S', ∫⁻ x, u x s * v x s' ∂μ ≤ h s s') :
    ∫⁻ x, (∫⁻ s in S, u x s) * (∫⁻ s' in S', v x s') ∂μ ≤ ∫⁻ s in S, ∫⁻ s' in S', h s s' := by
  have hu1 : ∀ x, Measurable (u x) := fun x =>
    hu.comp (measurable_const.prodMk measurable_id)
  have hv1 : ∀ x, Measurable (v x) := fun x =>
    hv.comp (measurable_const.prodMk measurable_id)
  have e1 : ∀ x, (∫⁻ s in S, u x s) * (∫⁻ s' in S', v x s') =
      ∫⁻ s in S, ∫⁻ s' in S', u x s * v x s' := by
    intro x
    rw [← lintegral_mul_const _ (hu1 x)]
    refine lintegral_congr fun s => ?_
    rw [lintegral_const_mul _ (hv1 x)]
  have hF : Measurable (fun q : (α × ℝ) × ℝ => u q.1.1 q.1.2 * v q.1.1 q.2) :=
    (hu.comp (measurable_fst.comp measurable_fst |>.prodMk
      (measurable_snd.comp measurable_fst))).mul
      (hv.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hmeas : AEMeasurable (Function.uncurry fun (x : α) (s : ℝ) =>
      ∫⁻ (s' : ℝ), u x s * v x s' ∂(volume.restrict S')) (μ.prod (volume.restrict S)) :=
    (Measurable.lintegral_prod_right (ν := volume.restrict S')
      (f := fun (p : α × ℝ) (s' : ℝ) => u p.1 p.2 * v p.1 s') hF).aemeasurable
  rw [lintegral_congr e1, lintegral_lintegral_swap hmeas]
  calc ∫⁻ s in S, (∫⁻ x, (∫⁻ s' in S', u x s * v x s') ∂μ) =
      ∫⁻ s in S, ∫⁻ s' in S', (∫⁻ x, u x s * v x s' ∂μ) := by
        refine lintegral_congr fun s => ?_
        refine lintegral_lintegral_swap (μ := μ) (ν := volume.restrict S') ?_
        have hus : Measurable (fun p : α × ℝ => u p.1 s) :=
          hu.comp (measurable_fst.prodMk measurable_const)
        exact (hus.mul hv).aemeasurable
    _ ≤ ∫⁻ s in S, ∫⁻ s' in S', h s s' :=
        lintegral_mono_ae (ae_restrict_of_forall_mem hS fun s hs =>
          lintegral_mono_ae (ae_restrict_of_forall_mem hS' fun s' hs' => huv s hs s' hs'))

/-- **One-time Tonelli with a weight**: if `∫ u(x, s) w(x) dμ(x) ≤ h(s)` for `s ∈ S`, then
`∫ (∫_S u(x, ·)) w dμ ≤ ∫_S h`. -/
theorem lintegral_mul_path_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (S : Set ℝ) (hS : MeasurableSet S) {u : α → ℝ → ℝ≥0∞} {w : α → ℝ≥0∞}
    (hu : Measurable (Function.uncurry u)) (hw : Measurable w) (h : ℝ → ℝ≥0∞)
    (huw : ∀ s ∈ S, ∫⁻ x, u x s * w x ∂μ ≤ h s) :
    ∫⁻ x, (∫⁻ s in S, u x s) * w x ∂μ ≤ ∫⁻ s in S, h s := by
  have hu1 : ∀ x, Measurable (u x) := fun x =>
    hu.comp (measurable_const.prodMk measurable_id)
  have e1 : ∀ x, (∫⁻ s in S, u x s) * w x = ∫⁻ s in S, u x s * w x := fun x =>
    (lintegral_mul_const _ (hu1 x)).symm
  have hF : Measurable (fun q : α × ℝ => u q.1 q.2 * w q.1) :=
    hu.mul (hw.comp measurable_fst)
  rw [lintegral_congr e1, lintegral_lintegral_swap hF.aemeasurable]
  exact lintegral_mono_ae (ae_restrict_of_forall_mem hS huw)

/-- **One-time Tonelli**: if `∫ u(x, s) dμ(x) ≤ h(s)` for `s ∈ S`, then
`∫ ∫_S u(x, ·) dμ ≤ ∫_S h`. -/
theorem lintegral_path_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (S : Set ℝ) (hS : MeasurableSet S) {u : α → ℝ → ℝ≥0∞}
    (hu : Measurable (Function.uncurry u)) (h : ℝ → ℝ≥0∞)
    (hu' : ∀ s ∈ S, ∫⁻ x, u x s ∂μ ≤ h s) :
    ∫⁻ x, (∫⁻ s in S, u x s) ∂μ ≤ ∫⁻ s in S, h s := by
  rw [lintegral_lintegral_swap hu.aemeasurable]
  exact lintegral_mono_ae (ae_restrict_of_forall_mem hS hu')

/-! ### The setting -/

/-- **The standing facts of the integral bounds**, with one constant `A`: `μ` is a probability
measure, `(z', u) ↦ R_u(z, z')` is continuous, `0 < ε`, `0 < m ≤ τ ≤ 1`, `1 ≤ A`, `eq:two` for
`s, s' ∈ [0, τ]` (`E k_j(s) k_l(-s') ≤ A (ε + s + s')^{3-j-l}`), the single-time bounds
`E k_j(u) ≤ A` for `|u| ≤ τ` and `∫_0^τ (ε + s)^{-1} ds ≤ A`. -/
structure PrimIntSetting (c : AvgCtx) (μ : Measure Phase) (ε τ m t A : ℝ) : Prop where
  /-- `μ` is a probability measure. -/
  prob : IsProbabilityMeasure μ
  /-- Joint continuity of the relative paths. -/
  cont : ∀ z, Continuous fun p : Phase × ℝ => c.relPos t p.2 z p.1
  /-- `ε > 0`. -/
  eps_pos : 0 < ε
  /-- `m > 0`. -/
  m_pos : 0 < m
  /-- `m ≤ τ`. -/
  m_le : m ≤ τ
  /-- `τ ≤ 1`. -/
  tau_le : τ ≤ 1
  /-- `A ≥ 1`. -/
  one_le : 1 ≤ A
  /-- `eq:two`, forward against backward. -/
  two : ∀ s s' : ℝ, 0 ≤ s → s ≤ τ → 0 ≤ s' → s' ≤ τ → ∀ j l : ℕ, (j = 2 ∨ j = 3) →
    (l = 2 ∨ l = 3) → ∀ z, ∫⁻ z', ENNReal.ofReal (c.kInv ε j t s z z') *
      ENNReal.ofReal (c.kInv ε l t (-s') z z') ∂μ ≤
        ENNReal.ofReal (A * ((ε + (s + s')) ^ (j + l - 3))⁻¹)
  /-- The single-time bounds. -/
  single : ∀ u : ℝ, |u| ≤ τ → ∀ j : ℕ, (j = 2 ∨ j = 3) → ∀ z,
    ∫⁻ z', ENNReal.ofReal (c.kInv ε j t u z z') ∂μ ≤ ENNReal.ofReal A
  /-- The time integral `∫_0^τ (ε + s)^{-1} ds`. -/
  time : ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (((ε + s) ^ 1)⁻¹) ≤ ENNReal.ofReal A

/-- **The setting holds** for the long-paper data with `A = C L^σ`, `N ≥ N₀`, `t ∈ [0, T]`:
`eq:two` (`two_time_integral_long`, window `|s|, |s'| ≤ τ ≤ 2τ log² N`), the mass of the path
balls (`bjR_setting`) with the dyadic layers (`lintegral_ite_inv_sq_le`,
`lintegral_ite_inv_cube_le`, `≲ log N` layers by `dyadic_count_long`) and
`∫_0^τ (ε + s)^{-1} ≤ 4(J + 1) ≲ log N`. -/
theorem primInt_setting :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ →
    ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      PrimIntSetting (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ)
        (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) (cutoffScale β N) (tauLong β κ N)
        (mLong β κ N) t (C * lScale N ^ σ) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ σ hσ
  obtain ⟨K, hK0, hset⟩ := bjR_setting ω T β c κ W n fin ϕ Cg hD χ
  obtain ⟨C₂, N₂, h2⟩ := two_time_integral_long ω T β c κ W n fin ϕ Cg hD χ hχ σ hσ
  obtain ⟨Cl, hCl0, hCl⟩ := log_sq_le_lScale hσ
  have hβ1 : β ≤ 1 := by linarith [hD.beta_mem.2]
  have hβ0 : 0 ≤ β := by linarith [hD.beta_mem.1]
  refine ⟨1 + |C₂| + (24 * K + 1) + (32 * K * Cl + 1) + 16 * Cl, max N₂ 3, ?_⟩
  intro f φ hsol N hN t ht
  have hN3 : 3 ≤ N := le_of_max_le_right hN
  obtain ⟨hprob, hφc, hmass⟩ := hset f φ hsol N (by omega) t ht
  obtain ⟨hε, -, hm0, -⟩ := bjR_scales hD.beta_mem hD.kappa_mem (N := N) (by omega)
  obtain ⟨J₀, hJ₀, hJ₀log⟩ := dyadic_count_long hβ1 hβ0 hN3
  have hlog1 := one_le_log_of_three_le hN3
  have hL1 : 1 ≤ lScale N ^ σ := Real.one_le_rpow (lScale_one_le (by omega)) hσ.le
  have hlogL : Real.log N ≤ Cl * lScale N ^ σ := by
    have := hCl N (by omega); nlinarith
  have hmτ : mLong β κ N ≤ tauLong β κ N :=
    mLong_le_tauLong hD.beta_mem hD.kappa_mem.1 (by omega)
  have hτ1 : tauLong β κ N ≤ 1 := by
    unfold tauLong
    exact Real.rpow_le_one_of_one_le_of_nonpos (lScale_one_le (by omega))
      (by linarith [gammaExp_pos hD.beta_mem.1 hD.kappa_mem.1])
  have hτ0 : 0 ≤ tauLong β κ N := hm0.le.trans hmτ
  set g := referenceDensity ϕ Cg W fin φ N with hgdef
  set c' := shiftCtx ω χ g f φ with hc'
  set μ := vlasovMeasure g t with hμ
  set ε := cutoffScale β N with hεdef
  set L := lScale N ^ σ with hLdef
  set C := 1 + |C₂| + (24 * K + 1) + (32 * K * Cl + 1) + 16 * Cl with hCdef
  have hK24 : 0 ≤ 24 * K + 1 := by positivity
  have hK32 : 0 ≤ 32 * K * Cl + 1 := by positivity
  have hCl16 : 0 ≤ 16 * Cl := by positivity
  have hC₂0 := abs_nonneg C₂
  have hC1 : 1 ≤ C := by rw [hCdef]; linarith
  have hC2 : |C₂| * L ≤ C * L := mul_le_mul_of_nonneg_right
    (by rw [hCdef]; linarith) (by linarith)
  have hφc' : Continuous fun p : ℝ × ℝ × Phase => c'.φ p.1 p.2.1 p.2.2 := hφc
  have hcont : ∀ z, Continuous fun p : Phase × ℝ => c'.relPos t p.2 z p.1 := by
    intro z
    unfold AvgCtx.relPos AvgCtx.pathAt
    have h1 : Continuous fun p : Phase × ℝ => c'.φ (t + p.2) t z :=
      hφc'.comp (by fun_prop : Continuous fun p : Phase × ℝ => (t + p.2, t, z))
    have h2 : Continuous fun p : Phase × ℝ => c'.φ (t + p.2) t p.1 :=
      hφc'.comp (by fun_prop : Continuous fun p : Phase × ℝ => (t + p.2, t, p.1))
    exact (continuous_fst.comp h1).sub (continuous_fst.comp h2)
  have hwin : ∀ u : ℝ, |u| ≤ tauLong β κ N → |u| ≤ 2 * tauLong β κ N * Real.log N ^ 2 := by
    intro u hu
    have : (1 : ℝ) ≤ Real.log N ^ 2 := by nlinarith
    nlinarith
  refine ⟨hprob, hcont, hε, hm0, hmτ, hτ1, ?_, ?_, ?_, ?_⟩
  · -- `1 ≤ A`
    calc (1 : ℝ) ≤ C * 1 := by rw [mul_one]; exact hC1
      _ ≤ C * L := mul_le_mul_of_nonneg_left hL1 (by linarith)
  · -- `eq:two`
    intro s s' hs0 hsτ hs0' hsτ' j l hj hl z
    have hb : ∫ z', (ε + ‖c'.relPos t s z z'‖) ^ (-(j : ℝ)) *
        (ε + ‖c'.relPos t (-s') z z'‖) ^ (-(l : ℝ)) ∂μ ≤
          C₂ * L * (ε + |s - -s'|) ^ (3 - (j : ℝ) - l) :=
      h2 f φ hsol N (le_of_max_le_left hN) t ht s (-s')
      (hwin s (by rw [abs_of_nonneg hs0]; exact hsτ))
      (hwin (-s') (by rw [abs_neg, abs_of_nonneg hs0']; exact hsτ')) j l hj hl z
    have hconv : ∀ (u : ℝ) (a : ℕ) (z' : Phase),
        (ε + ‖c'.relPos t u z z'‖) ^ (-(a : ℝ)) = c'.kInv ε a t u z z' :=
      fun u a z' => rpow_neg_natCast_eq (by positivity) a
    have hexp : (ε + |s - -s'|) ^ (3 - (j : ℝ) - l) = ((ε + (s + s')) ^ (j + l - 3))⁻¹ := by
      have h3 : (3 - (j : ℝ) - l) = -((j + l - 3 : ℕ) : ℝ) := by
        rcases hj with rfl | rfl <;> rcases hl with rfl | rfl <;> norm_num
      rw [h3, rpow_neg_natCast_eq (by positivity), sub_neg_eq_add,
        abs_of_nonneg (add_nonneg hs0 hs0')]
    simp only [hconv] at hb
    rw [hexp] at hb
    have hc1 : Continuous fun z' => c'.relPos t s z z' :=
      (hcont z).comp (continuous_id.prodMk continuous_const)
    have hc2 : Continuous fun z' => c'.relPos t (-s') z z' :=
      (hcont z).comp (continuous_id.prodMk continuous_const)
    have hmeas : Measurable fun z' => c'.kInv ε j t s z z' * c'.kInv ε l t (-s') z z' :=
      (((measurable_const.add hc1.measurable.norm).pow_const j).inv).mul
        (((measurable_const.add hc2.measurable.norm).pow_const l).inv)
    have hbd : ∀ z', ‖c'.kInv ε j t s z z' * c'.kInv ε l t (-s') z z'‖ ≤
        (ε ^ j)⁻¹ * (ε ^ l)⁻¹ := by
      intro z'
      have n1 := norm_nonneg (c'.relPos t s z z')
      have n2 := norm_nonneg (c'.relPos t (-s') z z')
      unfold AvgCtx.kInv
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : ((ε + ‖c'.relPos t s z z'‖) ^ j)⁻¹ ≤ (ε ^ j)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le (by linarith) j)
      have h2 : ((ε + ‖c'.relPos t (-s') z z'‖) ^ l)⁻¹ ≤ (ε ^ l)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le (by linarith) l)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hint : Integrable (fun z' => c'.kInv ε j t s z z' * c'.kInv ε l t (-s') z z') μ :=
      Integrable.of_bound hmeas.aestronglyMeasurable _ (ae_of_all _ hbd)
    have hk0 : ∀ u a z', 0 ≤ c'.kInv ε a t u z z' := fun u a z' => c'.kInv_nonneg hε.le a t u z z'
    calc ∫⁻ z', ENNReal.ofReal (c'.kInv ε j t s z z') *
          ENNReal.ofReal (c'.kInv ε l t (-s') z z') ∂μ =
        ∫⁻ z', ENNReal.ofReal (c'.kInv ε j t s z z' * c'.kInv ε l t (-s') z z') ∂μ :=
          lintegral_congr fun z' => (ENNReal.ofReal_mul (hk0 _ _ _)).symm
      _ = ENNReal.ofReal (∫ z', c'.kInv ε j t s z z' * c'.kInv ε l t (-s') z z' ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun z' => mul_nonneg (hk0 _ _ _) (hk0 _ _ _))).symm
      _ ≤ ENNReal.ofReal (C₂ * L * ((ε + (s + s')) ^ (j + l - 3))⁻¹) :=
          ENNReal.ofReal_le_ofReal hb
      _ ≤ ENNReal.ofReal (C * L * ((ε + (s + s')) ^ (j + l - 3))⁻¹) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
          exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans hC2
  · -- single-time bounds
    intro u hu j hj z
    have hu1 : |u| ≤ 1 := hu.trans hτ1
    have hcu : Continuous fun z' => c'.relPos t u z z' :=
      (hcont z).comp (continuous_id.prodMk continuous_const)
    have hA : Measurable fun z' => ‖c'.relPos t u z z'‖ := hcu.measurable.norm
    have hite : ∀ a : ℕ, Measurable fun z' => ENNReal.ofReal
        (if ‖c'.relPos t u z z'‖ ≤ 1 then ((ε + ‖c'.relPos t u z z'‖) ^ a)⁻¹ else 0) :=
      fun a => (Measurable.ite (measurableSet_le hA measurable_const)
        (((measurable_const.add hA).pow_const a).inv) measurable_const).ennreal_ofReal
    have hsplit : ∀ a : ℕ, ∫⁻ z', ENNReal.ofReal (c'.kInv ε a t u z z') ∂μ ≤
        ∫⁻ z', ENNReal.ofReal
          (if ‖c'.relPos t u z z'‖ ≤ 1 then ((ε + ‖c'.relPos t u z z'‖) ^ a)⁻¹ else 0) ∂μ +
            1 := by
      intro a
      calc ∫⁻ z', ENNReal.ofReal (c'.kInv ε a t u z z') ∂μ ≤
          ∫⁻ z', (ENNReal.ofReal
            (if ‖c'.relPos t u z z'‖ ≤ 1 then ((ε + ‖c'.relPos t u z z'‖) ^ a)⁻¹ else 0) +
              1) ∂μ := by
            refine lintegral_mono fun z' => ?_
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add
              (ite_nonneg (by have := norm_nonneg (c'.relPos t u z z'); positivity) le_rfl)
              zero_le_one]
            exact ENNReal.ofReal_le_ofReal
              (primInt_inv_pow_le_ite hε.le a)
        _ = _ := by
            rw [lintegral_add_left (hite a), lintegral_const, measure_univ, mul_one]
    have hmassu : ∀ ρ : ℝ, 0 ≤ ρ → μ {z' | ‖c'.relPos t u z z'‖ ≤ ρ} ≤
        ENNReal.ofReal (K * ρ ^ 3) := fun ρ hρ => hmass u hu1 z ρ hρ
    rcases hj with rfl | rfl
    · refine (hsplit 2).trans ?_
      have h1 := lintegral_ite_inv_sq_le μ (A := fun z' => ‖c'.relPos t u z z'‖) hA
        (fun _ => norm_nonneg _) hε zero_le_one hK0 hmassu
      have hε1 : ε ≤ 1 := by
        unfold ε cutoffScale
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N))
          (by linarith)
      calc _ ≤ ENNReal.ofReal (8 * K * (ε + 2 * 1)) + 1 := add_le_add h1 le_rfl
        _ = ENNReal.ofReal (8 * K * (ε + 2 * 1) + 1) := by
            rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (C * L) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hK3 : 8 * K * (ε + 2 * 1) ≤ 24 * K := by nlinarith
            have hCL : C ≤ C * L := le_mul_of_one_le_right (by linarith) hL1
            have : 24 * K + 1 ≤ C := by rw [hCdef]; linarith
            linarith
    · refine (hsplit 3).trans ?_
      have h1 := lintegral_ite_inv_cube_le μ (A := fun z' => ‖c'.relPos t u z z'‖) hA
        (fun _ => norm_nonneg _) hε (R := 1) hK0 J₀ (by linarith) hmassu
      calc _ ≤ ENNReal.ofReal (8 * K * ((J₀ : ℝ) + 1)) + 1 := add_le_add h1 le_rfl
        _ = ENNReal.ofReal (8 * K * ((J₀ : ℝ) + 1) + 1) := by
            rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (C * L) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hJ : 8 * K * ((J₀ : ℝ) + 1) ≤ 32 * K * Cl * L := by
              have h4 : (J₀ : ℝ) + 1 ≤ 4 * (Cl * L) := hJ₀log.trans (by linarith)
              nlinarith
            have hCL : (32 * K * Cl + 1) * 1 ≤ (32 * K * Cl + 1) * L :=
              mul_le_mul_of_nonneg_left hL1 (by positivity)
            have : 32 * K * Cl * L + 1 ≤ C * L := by
              have hrest : 0 ≤ (1 + |C₂| + (24 * K + 1) + 16 * Cl) * L :=
                mul_nonneg (by linarith) (by linarith)
              calc 32 * K * Cl * L + 1 ≤ (32 * K * Cl + 1) * L := by nlinarith
                _ ≤ (32 * K * Cl + 1) * L + (1 + |C₂| + (24 * K + 1) + 16 * Cl) * L := by
                    linarith
                _ = C * L := by rw [hCdef]; ring
            linarith
  · -- the time integral
    refine (setLIntegral_Ioc_inv_zero_le hε J₀ (by linarith)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h4 : 4 * ((J₀ : ℝ) + 1) ≤ 16 * Cl * L := by nlinarith
    have : 16 * Cl * L ≤ C * L := mul_le_mul_of_nonneg_right
      (by rw [hCdef]; linarith) (by linarith)
    linarith

/-! ### Bookkeeping in `ℝ≥0∞` -/

/-- `∫ (F + G) ≤ x + y` from `∫ F ≤ x`, `∫ G ≤ y` (`G` measurable). -/
theorem lintegral_add_le_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ≥0∞} (hG : Measurable G) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hF : ∫⁻ a, F a ∂μ ≤ ENNReal.ofReal x) (hG' : ∫⁻ a, G a ∂μ ≤ ENNReal.ofReal y) :
    ∫⁻ a, (F a + G a) ∂μ ≤ ENNReal.ofReal (x + y) := by
  rw [lintegral_add_right _ hG, ENNReal.ofReal_add hx hy]
  exact add_le_add hF hG'

/-- `∫ r F ≤ r x` from `∫ F ≤ x`, `r ≥ 0`. -/
theorem lintegral_const_mul_le_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ≥0∞} {r x : ℝ} (hr : 0 ≤ r) (hF : ∫⁻ a, F a ∂μ ≤ ENNReal.ofReal x) :
    ∫⁻ a, ENNReal.ofReal r * F a ∂μ ≤ ENNReal.ofReal (r * x) := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hr]
  exact mul_le_mul_right hF _

/-- `C ∫_0^m q ≤ C ∫_{(0,m]} q` in `ℝ≥0∞` for `q ≥ 0` on `(0, m]` (as
`eNorm_mul_intervalIntegral_le`, with the sign condition only on the interval). -/
theorem ofReal_mul_intervalIntegral_le {C m : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m) {q : ℝ → ℝ}
    (hq : ∀ s ∈ Set.Ioc 0 m, 0 ≤ q s) (hI : 0 ≤ ∫ s in (0 : ℝ)..m, q s) :
    ENNReal.ofReal (C * ∫ s in (0 : ℝ)..m, q s) ≤
      ENNReal.ofReal C * ∫⁻ s in Set.Ioc 0 m, ENNReal.ofReal (q s) := by
  rw [← Real.eNorm_eq_ofReal (mul_nonneg hC hI), eNorm_mul, Real.eNorm_eq_ofReal hC,
    intervalIntegral.integral_of_le hm]
  refine mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)) _
  exact setLIntegral_congr_fun measurableSet_Ioc fun s hs => Real.eNorm_eq_ofReal (hq s hs)

/-- `N² x = (N² x)` in `ℝ≥0∞`. -/
theorem primInt_natCast_sq_mul (N : ℕ) (x : ℝ) :
    (N : ℝ≥0∞) ^ 2 * ENNReal.ofReal x = ENNReal.ofReal ((N : ℝ) ^ 2 * x) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- `(C L^{σ/3})³ = C³ L^σ`. -/
theorem primInt_cube (C : ℝ) (N : ℕ) (σ : ℝ) :
    (C * lScale N ^ (σ / 3)) ^ 3 = C ^ 3 * lScale N ^ σ := by
  have hL : 0 ≤ lScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [mul_pow, ← Real.rpow_mul_natCast hL]
  norm_num

/-! ### The kernel bounds -/

namespace PrimIntSetting

variable {c : AvgCtx} {μ : Measure Phase} {ε τ m t A : ℝ}

/-- `(z', u) ↦ k_j(u)(z, z')` is continuous. -/
theorem continuous_kInv (hS : PrimIntSetting c μ ε τ m t A) (j : ℕ) (z : Phase) :
    Continuous fun p : Phase × ℝ => c.kInv ε j t p.2 z p.1 := by
  unfold AvgCtx.kInv
  have hε := hS.eps_pos
  refine ((continuous_const.add (hS.cont z).norm).pow j).inv₀ fun p => ?_
  have := norm_nonneg (c.relPos t p.2 z p.1)
  exact pow_ne_zero _ (ne_of_gt (show 0 < ε + ‖c.relPos t p.2 z p.1‖ by positivity))

/-- Joint measurability of the forward kernel. -/
theorem measurable_fwd (hS : PrimIntSetting c μ ε τ m t A) (j : ℕ) (z : Phase) :
    Measurable fun p : Phase × ℝ => ENNReal.ofReal (c.kInv ε j t p.2 z p.1) :=
  (hS.continuous_kInv j z).measurable.ennreal_ofReal

/-- Joint measurability of the backward kernel. -/
theorem measurable_bwd (hS : PrimIntSetting c μ ε τ m t A) (j : ℕ) (z : Phase) :
    Measurable fun p : Phase × ℝ => ENNReal.ofReal (c.kInv ε j t (-p.2) z p.1) :=
  ((hS.continuous_kInv j z).comp (continuous_fst.prodMk continuous_snd.neg)).measurable.ennreal_ofReal

/-- Joint measurability of the integrand `k_2(s) + s k_3(s)` of `G`. -/
theorem measurable_Gint (hS : PrimIntSetting c μ ε τ m t A) (z : Phase) :
    Measurable fun p : Phase × ℝ =>
      ENNReal.ofReal (c.kInv ε 2 t p.2 z p.1 + p.2 * c.kInv ε 3 t p.2 z p.1) :=
  ((hS.continuous_kInv 2 z).add (continuous_snd.mul (hS.continuous_kInv 3 z))).measurable.ennreal_ofReal

/-- `z' ↦ k_j(u)(z, z')` is measurable. -/
theorem measurable_at (hS : PrimIntSetting c μ ε τ m t A) (j : ℕ) (u : ℝ) (z : Phase) :
    Measurable fun x : Phase => ENNReal.ofReal (c.kInv ε j t u z x) :=
  ((hS.continuous_kInv j z).comp (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal

/-- `z' ↦ ∫_0^m k_l(-s') ds'` is measurable. -/
theorem measurable_Q (hS : PrimIntSetting c μ ε τ m t A) (l : ℕ) (z : Phase) :
    Measurable fun x : Phase =>
      ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c.kInv ε l t (-s') z x) :=
  (hS.measurable_bwd l z).lintegral_prod_right'

/-- `z' ↦ ∫_0^τ k_j(s) ds` is measurable. -/
theorem measurable_P (hS : PrimIntSetting c μ ε τ m t A) (j : ℕ) (z : Phase) :
    Measurable fun x : Phase => ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (c.kInv ε j t s z x) :=
  (hS.measurable_fwd j z).lintegral_prod_right'

/-- `z' ↦ G(z') = ∫_0^τ (k_2(s) + s k_3(s)) ds` is measurable. -/
theorem measurable_G (hS : PrimIntSetting c μ ε τ m t A) (z : Phase) :
    Measurable fun x : Phase => ∫⁻ s in Set.Ioc 0 τ,
      ENNReal.ofReal (c.kInv ε 2 t s z x + s * c.kInv ε 3 t s z x) :=
  (hS.measurable_Gint z).lintegral_prod_right'

/-- `E (k_2(s) + s k_3(s)) k_l(-s') ≤ 2A (ε + s + s')^{1-l}` (`eq:two` twice and
`s ≤ ε + s + s'`). -/
theorem int_G_pt (hS : PrimIntSetting c μ ε τ m t A) {s s' : ℝ} (hs0 : 0 ≤ s) (hsτ : s ≤ τ)
    (hs0' : 0 ≤ s') (hsτ' : s' ≤ τ) (l : ℕ) (hl : l = 2 ∨ l = 3) (z : Phase) :
    ∫⁻ x, ENNReal.ofReal (c.kInv ε 2 t s z x + s * c.kInv ε 3 t s z x) *
        ENNReal.ofReal (c.kInv ε l t (-s') z x) ∂μ ≤
      ENNReal.ofReal (2 * A * ((ε + (s + s')) ^ (l - 1))⁻¹) := by
  have hε := hS.eps_pos
  have hA0 : 0 ≤ A := by linarith [hS.one_le]
  have hk : ∀ a u x, 0 ≤ c.kInv ε a t u z x := fun a u x => c.kInv_nonneg hε.le a t u z x
  have e : ∀ x, ENNReal.ofReal (c.kInv ε 2 t s z x + s * c.kInv ε 3 t s z x) *
      ENNReal.ofReal (c.kInv ε l t (-s') z x) =
      ENNReal.ofReal (c.kInv ε 2 t s z x) * ENNReal.ofReal (c.kInv ε l t (-s') z x) +
        ENNReal.ofReal s * (ENNReal.ofReal (c.kInv ε 3 t s z x) *
          ENNReal.ofReal (c.kInv ε l t (-s') z x)) := by
    intro x
    rw [ENNReal.ofReal_add (hk 2 s x) (mul_nonneg hs0 (hk 3 s x)), ENNReal.ofReal_mul hs0,
      add_mul, mul_assoc]
  have hm : Measurable fun x => ENNReal.ofReal (c.kInv ε 2 t s z x) *
      ENNReal.ofReal (c.kInv ε l t (-s') z x) :=
    (hS.measurable_at 2 s z).mul (hS.measurable_at l (-s') z)
  rw [lintegral_congr e, lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 := hS.two s s' hs0 hsτ hs0' hsτ' 2 l (Or.inl rfl) hl z
  have h2 := hS.two s s' hs0 hsτ hs0' hsτ' 3 l (Or.inr rfl) hl z
  refine (add_le_add h1 (mul_le_mul_right h2 _)).trans ?_
  have hx : 0 < ε + (s + s') := by linarith
  have hsx : s ≤ ε + (s + s') := by linarith
  rw [← ENNReal.ofReal_mul hs0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases hl with rfl | rfl
  · show A * ((ε + (s + s')) ^ 1)⁻¹ + s * (A * ((ε + (s + s')) ^ 2)⁻¹) ≤
      2 * A * ((ε + (s + s')) ^ 1)⁻¹
    have h : s * ((ε + (s + s')) ^ 2)⁻¹ ≤ ((ε + (s + s')) ^ 1)⁻¹ :=
      primInt_mul_inv_pow_succ_le hsx hx 1
    calc A * ((ε + (s + s')) ^ 1)⁻¹ + s * (A * ((ε + (s + s')) ^ 2)⁻¹) =
        A * ((ε + (s + s')) ^ 1)⁻¹ + A * (s * ((ε + (s + s')) ^ 2)⁻¹) := by ring
      _ ≤ A * ((ε + (s + s')) ^ 1)⁻¹ + A * ((ε + (s + s')) ^ 1)⁻¹ := by gcongr
      _ = 2 * A * ((ε + (s + s')) ^ 1)⁻¹ := by ring
  · show A * ((ε + (s + s')) ^ 2)⁻¹ + s * (A * ((ε + (s + s')) ^ 3)⁻¹) ≤
      2 * A * ((ε + (s + s')) ^ 2)⁻¹
    have h : s * ((ε + (s + s')) ^ 3)⁻¹ ≤ ((ε + (s + s')) ^ 2)⁻¹ :=
      primInt_mul_inv_pow_succ_le hsx hx 2
    calc A * ((ε + (s + s')) ^ 2)⁻¹ + s * (A * ((ε + (s + s')) ^ 3)⁻¹) =
        A * ((ε + (s + s')) ^ 2)⁻¹ + A * (s * ((ε + (s + s')) ^ 3)⁻¹) := by ring
      _ ≤ A * ((ε + (s + s')) ^ 2)⁻¹ + A * ((ε + (s + s')) ^ 2)⁻¹ := by gcongr
      _ = 2 * A * ((ε + (s + s')) ^ 2)⁻¹ := by ring

/-- `∫_0^m (ε + s')^{-1} ds' ≤ A`. -/
theorem time_m (hS : PrimIntSetting c μ ε τ m t A) :
    ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (((ε + s') ^ 1)⁻¹) ≤ ENNReal.ofReal A :=
  (lintegral_mono_set (Set.Ioc_subset_Ioc_right hS.m_le)).trans hS.time

/-- `∫_0^τ ∫_0^m B (ε + s)^{-1} (ε + s')^{-1} ds' ds ≤ B A²`. -/
theorem double_time_le (hS : PrimIntSetting c μ ε τ m t A) {B : ℝ} (hB : 0 ≤ B) :
    ∫⁻ s in Set.Ioc 0 τ, ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal B *
      (ENNReal.ofReal (((ε + s) ^ 1)⁻¹) * ENNReal.ofReal (((ε + s') ^ 1)⁻¹)) ≤
        ENNReal.ofReal (B * (A * A)) := by
  have hA0 : 0 ≤ A := by linarith [hS.one_le]
  have hfin : ∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (((ε + s') ^ 1)⁻¹) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS.time_m
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_mul_const' _ _ hfin, ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hA0]
  exact mul_le_mul_right (mul_le_mul' hS.time hS.time_m) _

/-- **`E (∫_0^τ k_3)(∫_0^m k_2(-·)) ≤ A³`** (`eq:two` with `j = 3`, `l = 2`). -/
theorem int_k3_k2 (hS : PrimIntSetting c μ ε τ m t A) (z : Phase) :
    ∫⁻ x, (∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (c.kInv ε 3 t s z x)) *
      (∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c.kInv ε 2 t (-s') z x)) ∂μ ≤
        ENNReal.ofReal (A * (A * A)) := by
  have := hS.prob
  have hA0 : 0 ≤ A := by linarith [hS.one_le]
  refine (lintegral_mul_paths_le₂ μ (Set.Ioc 0 τ) (Set.Ioc 0 m) measurableSet_Ioc
    measurableSet_Ioc (u := fun x s => ENNReal.ofReal (c.kInv ε 3 t s z x))
    (v := fun x s' => ENNReal.ofReal (c.kInv ε 2 t (-s') z x))
    (hS.measurable_fwd 3 z) (hS.measurable_bwd 2 z)
    (fun s s' => ENNReal.ofReal A *
      (ENNReal.ofReal (((ε + s) ^ 1)⁻¹) * ENNReal.ofReal (((ε + s') ^ 1)⁻¹))) ?_).trans
    (hS.double_time_le hA0)
  intro s hs s' hs'
  have := hs.1
  have := hs'.1
  have hε := hS.eps_pos
  refine (hS.two s s' hs.1.le hs.2 hs'.1.le (hs'.2.trans hS.m_le) 3 2 (Or.inr rfl)
    (Or.inl rfl) z).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA0]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (primInt_inv_sq_le hS.eps_pos hs.1.le hs'.1.le) hA0)

/-- **`E G (∫_0^m k_3(-·)) ≤ 2A³`**. -/
theorem int_G_k3 (hS : PrimIntSetting c μ ε τ m t A) (z : Phase) :
    ∫⁻ x, (∫⁻ s in Set.Ioc 0 τ,
        ENNReal.ofReal (c.kInv ε 2 t s z x + s * c.kInv ε 3 t s z x)) *
      (∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c.kInv ε 3 t (-s') z x)) ∂μ ≤
        ENNReal.ofReal (2 * A * (A * A)) := by
  have := hS.prob
  have hA0 : 0 ≤ A := by linarith [hS.one_le]
  refine (lintegral_mul_paths_le₂ μ (Set.Ioc 0 τ) (Set.Ioc 0 m) measurableSet_Ioc
    measurableSet_Ioc
    (u := fun x s => ENNReal.ofReal (c.kInv ε 2 t s z x + s * c.kInv ε 3 t s z x))
    (v := fun x s' => ENNReal.ofReal (c.kInv ε 3 t (-s') z x))
    (hS.measurable_Gint z) (hS.measurable_bwd 3 z)
    (fun s s' => ENNReal.ofReal (2 * A) *
      (ENNReal.ofReal (((ε + s) ^ 1)⁻¹) * ENNReal.ofReal (((ε + s') ^ 1)⁻¹))) ?_).trans
    (hS.double_time_le (by positivity))
  intro s hs s' hs'
  have := hs.1
  have := hs'.1
  have hε := hS.eps_pos
  refine (hS.int_G_pt hs.1.le hs.2 hs'.1.le (hs'.2.trans hS.m_le) 3 (Or.inr rfl) z).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (primInt_inv_sq_le hS.eps_pos hs.1.le hs'.1.le) (by positivity))

/-- **`E G (∫_0^m k_2(-·)) ≤ 2A² m`**. -/
theorem int_G_k2 (hS : PrimIntSetting c μ ε τ m t A) (z : Phase) :
    ∫⁻ x, (∫⁻ s in Set.Ioc 0 τ,
        ENNReal.ofReal (c.kInv ε 2 t s z x + s * c.kInv ε 3 t s z x)) *
      (∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c.kInv ε 2 t (-s') z x)) ∂μ ≤
        ENNReal.ofReal (2 * A * (A * m)) := by
  have := hS.prob
  have hA0 : 0 ≤ A := by linarith [hS.one_le]
  have hε := hS.eps_pos
  refine (lintegral_mul_paths_le₂ μ (Set.Ioc 0 τ) (Set.Ioc 0 m) measurableSet_Ioc
    measurableSet_Ioc
    (u := fun x s => ENNReal.ofReal (c.kInv ε 2 t s z x + s * c.kInv ε 3 t s z x))
    (v := fun x s' => ENNReal.ofReal (c.kInv ε 2 t (-s') z x))
    (hS.measurable_Gint z) (hS.measurable_bwd 2 z)
    (fun s _ => ENNReal.ofReal (2 * A) * ENNReal.ofReal (((ε + s) ^ 1)⁻¹)) ?_).trans ?_
  · intro s hs s' hs'
    refine (hS.int_G_pt hs.1.le hs.2 hs'.1.le (hs'.2.trans hS.m_le) 2 (Or.inl rfl) z).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    show ((ε + (s + s')) ^ 1)⁻¹ ≤ ((ε + s) ^ 1)⁻¹
    exact inv_anti₀ (by have := hs.1; positivity)
      (pow_le_pow_left₀ (by have := hs.1; positivity) (by linarith [hs'.1]) 1)
  · simp_rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h2A : (0 : ℝ) ≤ 2 * A := by positivity
    have h2AA : (0 : ℝ) ≤ 2 * A * A := by positivity
    calc _ ≤ (ENNReal.ofReal (2 * A) * ENNReal.ofReal A) * ENNReal.ofReal m :=
          mul_le_mul_left (mul_le_mul_right hS.time _) _
      _ = ENNReal.ofReal (2 * A * A * m) := by
          rw [← ENNReal.ofReal_mul h2A, ← ENNReal.ofReal_mul h2AA]
      _ = ENNReal.ofReal (2 * A * (A * m)) := by rw [mul_assoc (2 * A) A m]

/-- **`E G k_2(0) ≤ 2A²`**. -/
theorem int_G_zero (hS : PrimIntSetting c μ ε τ m t A) (z : Phase) :
    ∫⁻ x, (∫⁻ s in Set.Ioc 0 τ,
        ENNReal.ofReal (c.kInv ε 2 t s z x + s * c.kInv ε 3 t s z x)) *
      ENNReal.ofReal (c.kInv ε 2 t 0 z x) ∂μ ≤ ENNReal.ofReal (2 * A * A) := by
  have := hS.prob
  have hA0 : 0 ≤ A := by linarith [hS.one_le]
  have hε := hS.eps_pos
  have hτ0 : 0 ≤ τ := hS.m_pos.le.trans hS.m_le
  refine (lintegral_mul_path_le μ (Set.Ioc 0 τ) measurableSet_Ioc
    (u := fun x s => ENNReal.ofReal (c.kInv ε 2 t s z x + s * c.kInv ε 3 t s z x))
    (hS.measurable_Gint z) (hS.measurable_at 2 0 z)
    (fun s => ENNReal.ofReal (2 * A) * ENNReal.ofReal (((ε + s) ^ 1)⁻¹)) ?_).trans ?_
  · intro s hs
    have h := hS.int_G_pt hs.1.le hs.2 le_rfl hτ0 2 (Or.inl rfl) z
    rw [neg_zero, add_zero] at h
    refine h.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h2A : (0 : ℝ) ≤ 2 * A := by positivity
    calc _ ≤ ENNReal.ofReal (2 * A) * ENNReal.ofReal A := mul_le_mul_right hS.time _
      _ = ENNReal.ofReal (2 * A * A) := (ENNReal.ofReal_mul h2A).symm

/-- **`E ∫_0^m k_l(-·) ≤ m A`** (single-time bound). -/
theorem int_bwd (hS : PrimIntSetting c μ ε τ m t A) (l : ℕ) (hl : l = 2 ∨ l = 3) (z : Phase) :
    ∫⁻ x, (∫⁻ s' in Set.Ioc 0 m, ENNReal.ofReal (c.kInv ε l t (-s') z x)) ∂μ ≤
      ENNReal.ofReal (m * A) := by
  have := hS.prob
  rw [lintegral_lintegral_swap (hS.measurable_bwd l z).aemeasurable]
  refine setLIntegral_Ioc_le_of_forall hS.m_pos.le fun s' hs' => ?_
  exact hS.single (-s') (by rw [abs_neg, abs_of_pos hs'.1]; exact hs'.2.trans hS.m_le) l hl z

/-- **`E G ≤ 2A`** (single-time bounds, `s ≤ τ ≤ 1`). -/
theorem int_G (hS : PrimIntSetting c μ ε τ m t A) (z : Phase) :
    ∫⁻ x, (∫⁻ s in Set.Ioc 0 τ,
        ENNReal.ofReal (c.kInv ε 2 t s z x + s * c.kInv ε 3 t s z x)) ∂μ ≤
      ENNReal.ofReal (2 * A) := by
  have := hS.prob
  have hA0 : 0 ≤ A := by linarith [hS.one_le]
  have hε := hS.eps_pos
  have hτ0 : 0 ≤ τ := hS.m_pos.le.trans hS.m_le
  rw [lintegral_lintegral_swap (hS.measurable_Gint z).aemeasurable]
  refine (setLIntegral_Ioc_le_of_forall hτ0 (C := 2 * A) fun s hs => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · have hk : ∀ a u x, 0 ≤ c.kInv ε a t u z x := fun a u x => c.kInv_nonneg hε.le a t u z x
    have e : ∀ x, ENNReal.ofReal (c.kInv ε 2 t s z x + s * c.kInv ε 3 t s z x) =
        ENNReal.ofReal (c.kInv ε 2 t s z x) + ENNReal.ofReal s *
          ENNReal.ofReal (c.kInv ε 3 t s z x) := by
      intro x
      rw [ENNReal.ofReal_add (hk 2 s x) (mul_nonneg hs.1.le (hk 3 s x)),
        ENNReal.ofReal_mul hs.1.le]
    have hsτ : |s| ≤ τ := by rw [abs_of_pos hs.1]; exact hs.2
    rw [lintegral_congr e, lintegral_add_left (hS.measurable_at 2 s z),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add (hS.single s hsτ 2 (Or.inl rfl) z)
      (mul_le_mul_right (hS.single s hsτ 3 (Or.inr rfl) z) _)).trans ?_
    rw [← ENNReal.ofReal_mul hs.1.le, ← ENNReal.ofReal_add hA0 (mul_nonneg hs.1.le hA0)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : s * A ≤ 1 * A := mul_le_mul_of_nonneg_right (hs.2.trans hS.tau_le) hA0
    linarith
  · have := mul_le_mul_of_nonneg_right hS.tau_le (by positivity : (0 : ℝ) ≤ 2 * A)
    linarith

/-- **`E k_2(0) ≤ A`**. -/
theorem int_zero (hS : PrimIntSetting c μ ε τ m t A) (z : Phase) :
    ∫⁻ x, ENNReal.ofReal (c.kInv ε 2 t 0 z x) ∂μ ≤ ENNReal.ofReal A :=
  hS.single 0 (by rw [abs_zero]; exact hS.m_pos.le.trans hS.m_le) 2 (Or.inl rfl) z

/-- A bound uniform in the first point bounds the double integral (`μ` a probability). -/
theorem lintegral_outer_le (hS : PrimIntSetting c μ ε τ m t A) {F : Phase → Phase → ℝ≥0∞}
    {B : ℝ≥0∞} (h : ∀ z, ∫⁻ z', F z z' ∂μ ≤ B) : ∫⁻ z, ∫⁻ z', F z z' ∂μ ∂μ ≤ B := by
  have := hS.prob
  calc ∫⁻ z, ∫⁻ z', F z z' ∂μ ∂μ ≤ ∫⁻ _z, B ∂μ := lintegral_mono h
    _ = B := by rw [lintegral_const, measure_univ, mul_one]

end PrimIntSetting

end CoulombCutoff
