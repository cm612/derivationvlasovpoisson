module

public import CoulombCutoff.Long.S7Fluct.CorrectionRows

/-! # GLZ data of the fluctuation P/B primitives
Measurability, exact two-sided centring with respect to the reference
probability, and the four GLZ norms. No score substitution in the law.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem fluct_prim_centred (e : PairEnv) (adj : ℝ → Phase → ℝ) {T L : ℝ} (h : ShiftHyp e.sctx T L)
    (g0 : Phase → ℝ) (hg : ∀ τ z, e.g τ z = g0 (e.φ 0 τ z)) (N : ℕ) {t l : ℝ} (hl : 0 < l)
    (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1))
    (htl : ∀ s ∈ Set.Icc 0 l, t + s ∈ Set.Icc (-1 : ℝ) (T + 1))
    (hprob : ∀ s ∈ Set.Icc 0 l, IsProbabilityMeasure (vlasovMeasure e.g (t + s)))
    {Λ B : ℝ} (hψ : ∀ s ∈ Set.Icc 0 l,
      Measurable (vGrad adj (t + s)) ∧ ∀ z, ‖vGrad adj (t + s) z‖ ≤ Λ)
    (hQm : Measurable (e.Ktau N)) (hQb : ∀ x, ‖e.Ktau N x‖ ≤ B)
    (U : ℝ → Phase → Phase → ℝ) (hUc : Continuous fun p : ℝ × Phase × Phase => U p.1 p.2.1 p.2.2)
    (hU : ∀ s ∈ Set.Icc 0 l, ∀ a b, (fluctCtx e adj).Ukernel (e.Ktau N) (t + s) a b = U (t + s) a b)
    (z : Phase) :
    ∫ z', fluctPrimP e adj N l t z z' ∂(e.mu t) = 0 ∧ ∫ z', fluctPrimB e adj N l t z z' ∂(e.mu t) = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 l := ⟨le_refl _, hl.le⟩
  have : IsProbabilityMeasure (vlasovMeasure e.g t) := by
    have := hprob 0 h0
    rw [add_zero] at this
    exact this
  have hUb : ∀ s ∈ Set.Icc 0 l, ∀ a b, |U (t + s) a b| ≤ 8 * Λ * B := by
    intro s hs a b
    have := hprob s hs
    rw [← hU s hs a b]
    exact UQ_abs_le (vlasovMeasure e.g (t + s)) (hψ s hs).2 hQb a b
  have hU0 : ∀ s ∈ Set.Icc 0 l, ∀ a, ∫ b, U (t + s) a b ∂(vlasovMeasure e.g (t + s)) = 0 := by
    intro s hs a
    have := hprob s hs
    simp_rw [← hU s hs a]
    exact UQ_integral_second _ _ _ (hψ s hs).1 (hψ s hs).2 hQm hQb a
  have hc1 := pairtotal_weighted_centred h e.g g0 hg hl ht htl U hUc hUb hU0
    (w := fun s => 1 - s / l) (by fun_prop) z
  have hc2 := pairtotal_weighted_centred h e.g g0 hg hl ht htl U hUc hUb hU0
    (w := fun _ => 1) continuous_const z
  beta_reduce at hc1 hc2
  have hrwP : ∀ z', ∫ s in (0 : ℝ)..l, (1 - s / l) * (fluctCtx e adj).Ukernel (e.Ktau N) (t + s)
      ((fluctCtx e adj).pathAt t s z) ((fluctCtx e adj).pathAt t s z') = ∫ s in (0 : ℝ)..l, (1 - s / l) *
      U (t + s) (e.sctx.pathAt t s z) (e.sctx.pathAt t s z') := by
    intro z'
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hl.le] at hs
    rw [hU s hs]
    rfl
  have hrwB : ∀ z', ∫ s in (0 : ℝ)..l, (fluctCtx e adj).Ukernel (e.Ktau N) (t + s)
      ((fluctCtx e adj).pathAt t s z) ((fluctCtx e adj).pathAt t s z') = ∫ s in (0 : ℝ)..l, 1 *
      U (t + s) (e.sctx.pathAt t s z) (e.sctx.pathAt t s z') := by
    intro z'
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hl.le] at hs
    rw [hU s hs, one_mul]
    rfl
  constructor
  · show ∫ z', (N : ℝ)⁻¹ * (∫ s in (0 : ℝ)..l, (1 - s / l) * (fluctCtx e adj).Ukernel (e.Ktau N) (t + s)
      ((fluctCtx e adj).pathAt t s z) ((fluctCtx e adj).pathAt t s z')) ∂(vlasovMeasure e.g t) = 0
    rw [integral_const_mul]
    simp_rw [hrwP]
    rw [hc1, mul_zero]
  · show ∫ z', ((N : ℝ) * l)⁻¹ * (∫ s in (0 : ℝ)..l, (fluctCtx e adj).Ukernel (e.Ktau N) (t + s)
      ((fluctCtx e adj).pathAt t s z) ((fluctCtx e adj).pathAt t s z')) ∂(vlasovMeasure e.g t) = 0
    rw [integral_const_mul]
    simp_rw [hrwB]
    rw [hc2, mul_zero]


theorem fluct_PB_centred : FluctPairDet fun N _ _ e b t =>
    (∀ z, ∫ z', fluctPrimP e b N (tauLong e.β e.κ N) t z z' ∂(e.mu t) = 0) ∧
    (∀ z, ∫ z', fluctPrimB e b N (tauLong e.β e.κ N) t z z' ∂(e.mu t) = 0) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨L, K, -, -, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1 (δ := 1 / 2) (by norm_num)
  refine ⟨0, N₄, fun f φ N Kε hS hN b hb hbC t ht => ?_⟩
  obtain ⟨hsh, -, -, -, -, hprob, hsc, hdiff, -⟩ := henv f φ N Kε .score hS.toObs
  have hN1 : 1 ≤ N := le_trans (by norm_num) hS.two_le
  have hτ := capAux_tauLong_pos β κ hN1
  have hτ1 : tauLong β κ N < 1 := lt_of_le_of_lt (hN₄ N hN) (by norm_num)
  have hε := capAux_cutoffScale_pos β hN1
  obtain ⟨U, hUc, hU⟩ := fluct_Ukernel_rep hD hS hb hbC _ rfl hτ.le hτ1
  have hts : ∀ s ∈ Set.Icc 0 (tauLong β κ N), t + s ∈ Set.Icc (0 : ℝ) (T + tauLong β κ N) :=
    fun s hs => ⟨add_nonneg ht.1 hs.1, add_le_add ht.2 hs.2⟩
  have htl : ∀ s ∈ Set.Icc 0 (tauLong β κ N), t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    fun s hs => ⟨le_trans (by norm_num) (hts s hs).1,
      (hts s hs).2.trans (add_le_add (le_refl T) hτ1.le)⟩
  have htO : ∀ s ∈ Set.Icc 0 (tauLong β κ N), t + s ∈ Set.Ioo (-1 : ℝ) (T + 1) :=
    fun s hs => ⟨lt_of_lt_of_le (by norm_num) (hts s hs).1,
      lt_of_le_of_lt (hts s hs).2 (add_lt_add_of_le_of_lt (le_refl T) hτ1)⟩
  have htI : t ∈ Set.Icc (-1 : ℝ) (T + 1) := by
    have := htl 0 ⟨le_refl _, hτ.le⟩
    rwa [add_zero] at this
  obtain ⟨hQc, hQb⟩ := pairtotal_kernelCut_facts (r := tauLong β κ N) hD.profile hD.ω_mem hε
    hS.kernel
  have H := fun z => fluct_prim_centred
    (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩ : PairEnv) b hsh
    (initialReference ϕ Cg W fin N) (fun _ _ => rfl) N hτ htI htl
    (fun s hs => hprob _ (htl s hs)) (Λ := Λ₀)
    (fun s hs => ⟨(continuous_vGrad_of_contDiff_two (hbC.contDiff _ (htl s hs))).measurable,
      hbC.norm_vGrad_le_of_mem (htl s hs)⟩)
    hQc.measurable hQb U hUc (fun s hs a b => hU (t + s) (hts s hs) a b) z
  exact ⟨fun z => (H z).1, fun z => (H z).2⟩


theorem fluct_PB_struct : FluctPairDet fun N _ _ e b t =>
    (Measurable (Function.uncurry (fluctPrimP e b N (tauLong e.β e.κ N) t)) ∧
      (∀ z z', fluctPrimP e b N (tauLong e.β e.κ N) t z z' = fluctPrimP e b N (tauLong e.β e.κ N) t z' z) ∧
      (∀ z, ∫ z', fluctPrimP e b N (tauLong e.β e.κ N) t z z' ∂(e.mu t) = 0)) ∧
    (Measurable (Function.uncurry (fluctPrimB e b N (tauLong e.β e.κ N) t)) ∧
      (∀ z z', fluctPrimB e b N (tauLong e.β e.κ N) t z z' = fluctPrimB e b N (tauLong e.β e.κ N) t z' z) ∧
      (∀ z, ∫ z', fluctPrimB e b N (tauLong e.β e.κ N) t z z' ∂(e.mu t) = 0)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨_, N₁, h₁⟩ := fluct_PB_centred ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1 (δ := 1 / 2) (by norm_num)
  refine ⟨0, max N₁ N₄, ?_⟩
  intro f φ N Kε hS hN b hb hbC t ht
  obtain ⟨hcP, hcB⟩ := h₁ f φ N Kε hS ((le_max_left _ _).trans hN) b hb hbC t ht
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩ with he
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hτ0 : 0 ≤ tauLong β κ N := (capAux_tauLong_pos β κ hN1).le
  have hτ1 : tauLong β κ N < 1 := by linarith [hN₄ N ((le_max_right _ _).trans hN)]
  obtain ⟨hPm,hBm,_,_⟩ := fluct_rowg_continuous hD hS hb hbC hτ0 hτ1 ht
  have hodd : ∀ x, e.Ktau N (-x) = -e.Ktau N x := e.pairtotal_Ktau_neg hS.kernel N
  refine ⟨⟨hPm.measurable, fun z z' => ?_, hcP⟩, ⟨hBm.measurable, fun z z' => ?_, hcB⟩⟩
  · unfold fluctPrimP AvgCtx.primPQ
    congr 1
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [AvgCtx.Ukernel]
    rw [UQ_symm _ _ _ hodd]
  · unfold fluctPrimB AvgCtx.primBQ
    congr 1
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [AvgCtx.Ukernel]
    rw [UQ_symm _ _ _ hodd]


theorem fluct_PB_sup_aux : FluctPairDet fun N σ C e b t => 0 ≤ C ∧
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) → ∀ z z' : Phase,
      |fluctPrimP e b N l t z z'| + l * |fluctPrimB e b N l t z z'| ≤
        C * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale e.β N)⁻¹ + l * tauLong e.β e.κ N / N) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨C₁, N₁, h₁⟩ := fluct_rowg_shell_facts ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  refine ⟨8 * |C₁|, max N₁ 1, ?_⟩
  intro f φ N Kε hS hN b hb hbC t ht
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hC₁, hsh⟩ := h₁ f φ N Kε hS hN₁ b hb hbC t ht
  refine ⟨by positivity, fun l hl z z' => ?_⟩
  obtain ⟨hl0, hlτ, hτ1⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  obtain ⟨hP, hB, hks⟩ := hsh l hl z z'
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩ with he
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε := capAux_cutoffScale_pos β hN1
  have hLσ := capAux_lScale_rpow_nonneg N σ
  set Λ : ℝ := C₁ * lScale N ^ σ with hΛ
  have hΛ0 : 0 ≤ Λ := mul_nonneg hC₁ hLσ
  have hterm : ∀ k ∈ Finset.range (shellCountLong β κ N + 1),
      |(fluctCtx e b).primPQ (e.shellKernelLong N k) N l t z z'| +
          l * |(fluctCtx e b).primBQ (e.shellKernelLong N k) N l t z z'| ≤
        Λ * (N : ℝ)⁻¹ * (shellScaleLong β N k)⁻¹ + Λ * l * shellScaleLong β N k / N := by
    intro k hk
    have hk' : k ≤ shellCountLong β κ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h := (hks k hk').1
    have hr := shellScaleLong_pos β hN1 k
    refine h.trans (add_le_add ((min_le_right _ _).trans (le_of_eq ?_)) le_rfl)
    rw [hΛ]
    show C₁ * lScale N ^ σ / ((N : ℝ) * shellScaleLong β N k) =
      C₁ * lScale N ^ σ * (N : ℝ)⁻¹ * (shellScaleLong β N k)⁻¹
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hsum1 := pairtotal_shell_inv_sum_le β hN1 (shellCountLong β κ N)
  have hsum2 := shellScaleLong_sum_le hD.β_mem hD.κ_mem hN1
  calc |fluctPrimP e b N l t z z'| + l * |fluctPrimB e b N l t z z'|
      ≤ ∑ k ∈ Finset.range (shellCountLong β κ N + 1),
          (|(fluctCtx e b).primPQ (e.shellKernelLong N k) N l t z z'| +
            l * |(fluctCtx e b).primBQ (e.shellKernelLong N k) N l t z z'|) := by
        rw [hP, hB, Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (Finset.abs_sum_le_sum_abs _ _)
          (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hl0.le)
    _ ≤ ∑ k ∈ Finset.range (shellCountLong β κ N + 1),
          (Λ * (N : ℝ)⁻¹ * (shellScaleLong β N k)⁻¹ + Λ * l * shellScaleLong β N k / N) :=
        Finset.sum_le_sum hterm
    _ = Λ * (N : ℝ)⁻¹ * ∑ k ∈ Finset.range (shellCountLong β κ N + 1), (shellScaleLong β N k)⁻¹ +
          Λ * l * (∑ k ∈ Finset.range (shellCountLong β κ N + 1), shellScaleLong β N k) / N := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ Λ * (N : ℝ)⁻¹ * (2 * (cutoffScale β N)⁻¹) + Λ * l * (8 * tauLong β κ N) / N := by
        gcongr
    _ ≤ 8 * |C₁| * lScale N ^ σ *
          ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ + l * tauLong β κ N / N) := by
        rw [abs_of_nonneg hC₁, hΛ]
        have h1 : 0 ≤ C₁ * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹) :=
          mul_nonneg (mul_nonneg hC₁ hLσ) (by positivity)
        have h2 : 0 ≤ C₁ * lScale N ^ σ * (l * tauLong β κ N / N) :=
          mul_nonneg (mul_nonneg hC₁ hLσ) (by have := capAux_tauLong_pos β κ hN1; positivity)
        have e1 : C₁ * lScale N ^ σ * (N : ℝ)⁻¹ * (2 * (cutoffScale β N)⁻¹) =
            2 * (C₁ * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹)) := by ring
        have e2 : C₁ * lScale N ^ σ * l * (8 * tauLong β κ N) / N =
            8 * (C₁ * lScale N ^ σ * (l * tauLong β κ N / N)) := by ring
        have e3 : 8 * C₁ * lScale N ^ σ *
            ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ + l * tauLong β κ N / N) =
            8 * (C₁ * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹)) +
              8 * (C₁ * lScale N ^ σ * (l * tauLong β κ N / N)) := by ring
        rw [e1, e2, e3]
        linarith




theorem fluct_PB_sup : FluctPairDet fun N σ C e b t => 0 ≤ C ∧ ∀ z z' : Phase,
    (N : ℝ) * (|fluctPrimP e b N (tauLong e.β e.κ N) t z z'| +
      tauLong e.β e.κ N * |fluctPrimB e b N (tauLong e.β e.κ N) t z z'|) ≤
      C * lScale N ^ σ / cutoffScale e.β N := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨C₁, N₁, h₁⟩ := fluct_PB_sup_aux ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  refine ⟨2 * C₁, max N₁ 1, ?_⟩
  intro f φ N Kε hS hN b hb hbC t ht
  obtain ⟨hC₁, h⟩ := h₁ f φ N Kε hS ((le_max_left _ _).trans hN) b hb hbC t ht
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  refine ⟨by positivity, fun z z' => ?_⟩
  have hb := h (tauLong β κ N) (Or.inr rfl) z z'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε := capAux_cutoffScale_pos β hN1
  have hε1 : cutoffScale β N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by linarith [hD.β_mem.1])
  have hτ := capAux_tauLong_pos β κ hN1
  have hτ1 := capAux_tauLong_le_one hD.β_mem.1 hD.κ_mem.1 hN1
  have hL := capAux_lScale_rpow_nonneg N σ
  have key : tauLong β κ N * tauLong β κ N ≤ (cutoffScale β N)⁻¹ := by
    have : tauLong β κ N * tauLong β κ N ≤ 1 := by nlinarith
    exact this.trans ((one_le_inv₀ hε).2 hε1)
  have hX : 0 ≤ C₁ * lScale N ^ σ := mul_nonneg hC₁ hL
  calc (N : ℝ) * (|_| + tauLong β κ N * |_|) ≤
      N * (C₁ * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ +
        tauLong β κ N * tauLong β κ N / N)) := mul_le_mul_of_nonneg_left hb hNpos.le
    _ = C₁ * lScale N ^ σ * ((cutoffScale β N)⁻¹ + tauLong β κ N * tauLong β κ N) := by
        field_simp
    _ ≤ C₁ * lScale N ^ σ * ((cutoffScale β N)⁻¹ + (cutoffScale β N)⁻¹) := by gcongr
    _ = 2 * C₁ * lScale N ^ σ / cutoffScale β N := by rw [div_eq_mul_inv]; ring

/-- **Row norms of `P^τ`, `B^τ` as integrals** (rev3 `eq:rowg` at `l = τ`, `fluct_rowg_bound`):
`N ∫ |P^τ| ≼ τ²`, `N ∫ τ |B^τ| ≼ τ²` in both orientations and `N² ∫ (P^τ)² ≼ τ`,
`N² ∫ (τ B^τ)² ≼ τ` (rows are integrable: bounded by `fluct_PB_sup`, measurable by
`fluct_PB_struct`). -/
theorem fluct_PB_rows : FluctPairDet fun N σ C e b t => 0 ≤ C ∧
    (∀ z, (N : ℝ) * ∫ z', |fluctPrimP e b N (tauLong e.β e.κ N) t z z'| ∂(e.mu t) ≤
      C * lScale N ^ σ * (tauLong e.β e.κ N * tauLong e.β e.κ N)) ∧
    (∀ z', (N : ℝ) * ∫ z, |fluctPrimP e b N (tauLong e.β e.κ N) t z z'| ∂(e.mu t) ≤
      C * lScale N ^ σ * (tauLong e.β e.κ N * tauLong e.β e.κ N)) ∧
    (∀ z, (N : ℝ) * ∫ z', tauLong e.β e.κ N * |fluctPrimB e b N (tauLong e.β e.κ N) t z z'| ∂(e.mu t) ≤
      C * lScale N ^ σ * (tauLong e.β e.κ N * tauLong e.β e.κ N)) ∧
    (∀ z', (N : ℝ) * ∫ z, tauLong e.β e.κ N * |fluctPrimB e b N (tauLong e.β e.κ N) t z z'| ∂(e.mu t) ≤
      C * lScale N ^ σ * (tauLong e.β e.κ N * tauLong e.β e.κ N)) ∧
    (∀ z, (N : ℝ) ^ 2 * ∫ z', fluctPrimP e b N (tauLong e.β e.κ N) t z z' ^ 2 ∂(e.mu t) ≤
      C * lScale N ^ σ * tauLong e.β e.κ N) ∧
    (∀ z, (N : ℝ) ^ 2 * ∫ z', (tauLong e.β e.κ N * fluctPrimB e b N (tauLong e.β e.κ N) t z z') ^ 2
      ∂(e.mu t) ≤ C * lScale N ^ σ * tauLong e.β e.κ N) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨C₁, N₁, h₁⟩ := fluct_rowg_bound ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨_, N₂, h₂⟩ := fluct_PB_struct ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨C₃, N₃, h₃⟩ := fluct_PB_sup ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨L, K, -, -, Cs, henv⟩ := capEnv_facts hD
  refine ⟨|C₁|, max (max N₁ N₂) (max N₃ 1), ?_⟩
  intro f φ N Kε hS hN b hb hbC t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁, hN₂⟩, hN₃, hN1⟩ := hN
  obtain ⟨-, -, -, -, -, hprobE, -⟩ := henv f φ N Kε .score hS.toObs
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩ with he
  set τ := tauLong β κ N with hτdef
  set μ := e.mu t with hμ
  have : IsProbabilityMeasure μ := hprobE t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hτ : 0 < τ := capAux_tauLong_pos β κ hN1
  have hL := capAux_lScale_rpow_nonneg N σ
  obtain ⟨hR1, -, hR3⟩ := h₁ f φ N Kε hS hN₁ b hb hbC t ht τ (Or.inr rfl)
  obtain ⟨⟨hmP, -, -⟩, ⟨hmB, -, -⟩⟩ := h₂ f φ N Kε hS hN₂ b hb hbC t ht
  obtain ⟨-, hsup⟩ := h₃ f φ N Kε hS hN₃ b hb hbC t ht
  set P := fluctPrimP e b N τ t with hP
  set B := fluctPrimB e b N τ t with hB
  set M : ℝ := C₃ * lScale N ^ σ / cutoffScale β N / N with hM
  have hbd : ∀ z z', |P z z'| + τ * |B z z'| ≤ M := fun z z' => by
    rw [hM, le_div_iff₀ hNpos, mul_comm]; exact hsup z z'
  have hbP : ∀ z z', |P z z'| ≤ M := fun z z' => by
    have := hbd z z'; have := mul_nonneg hτ.le (abs_nonneg (B z z')); linarith
  have hbB : ∀ z z', |τ * B z z'| ≤ M := fun z z' => by
    rw [abs_mul, abs_of_pos hτ]
    have := hbd z z'; have := abs_nonneg (P z z'); linarith
  have hint : ∀ (u : Phase → ℝ) (D : ℝ), Measurable u → (∀ x, |u x| ≤ D) → Integrable u μ :=
    fun u D hu hub => Integrable.of_bound hu.aestronglyMeasurable D
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hub x)
  have hB1 : 0 ≤ |C₁| * lScale N ^ σ * (τ * τ) := by positivity
  have hB3 : 0 ≤ |C₁| * lScale N ^ σ * τ := by positivity
  have hc1 : ENNReal.ofReal (C₁ * lScale N ^ σ * (τ * τ)) ≤
      ENNReal.ofReal (|C₁| * lScale N ^ σ * (τ * τ)) :=
    ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _)
  have hc3 : ENNReal.ofReal (C₁ * lScale N ^ σ * τ) ≤ ENNReal.ofReal (|C₁| * lScale N ^ σ * τ) :=
    ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _)
  set F1 : Phase → Phase → ℝ := fun z z' => |P z z'| + τ * |B z z'| + ‖fluctGP e b N τ t z z'‖ with hF1
  set F2 : Phase → Phase → ℝ := fun z z' => |P z z'| + τ * |B z z'| with hF2
  have hF1P : ∀ z z', |P z z'| ≤ F1 z z' := fun z z' => by
    have := mul_nonneg hτ.le (abs_nonneg (B z z')); have := norm_nonneg (fluctGP e b N τ t z z')
    simp only [hF1]; linarith
  have hF1B : ∀ z z', |τ * B z z'| ≤ F1 z z' := fun z z' => by
    have := abs_nonneg (P z z'); have := norm_nonneg (fluctGP e b N τ t z z')
    rw [abs_mul, abs_of_pos hτ]; simp only [hF1]; linarith
  have hF2P : ∀ z z', |P z z'| ≤ F2 z z' := fun z z' => by
    have := mul_nonneg hτ.le (abs_nonneg (B z z')); simp only [hF2]; linarith
  have hF2B : ∀ z z', |τ * B z z'| ≤ F2 z z' := fun z z' => by
    have := abs_nonneg (P z z'); rw [abs_mul, abs_of_pos hτ]; simp only [hF2]; linarith
  have L1 : ∀ (G : Phase → ℝ), Measurable G → (∀ x, |G x| ≤ M) → ∀ H : Phase → ℝ,
      (∀ x, |G x| ≤ H x) →
      ENNReal.ofReal N * eLpNorm H 1 μ ≤ ENNReal.ofReal (C₁ * lScale N ^ σ * (τ * τ)) →
      (N : ℝ) * ∫ x, |G x| ∂μ ≤ |C₁| * lScale N ^ σ * (τ * τ) := by
    intro G hG hGb H hH h
    refine pairtotal_mul_integral_le (hint _ M hG.abs fun x => by rw [abs_abs]; exact hGb x)
      (fun x => abs_nonneg _) hG.aestronglyMeasurable (fun x => le_rfl) hNpos.le hB1 ?_
    refine (pairtotal_ennreal_mul_le_mul_left (eLpNorm_mono_real hG.aestronglyMeasurable fun x => ?_)).trans (h.trans hc1)
    rw [Real.norm_eq_abs]; exact hH x
  have L2 : ∀ (G : Phase → ℝ), Measurable G → (∀ x, |G x| ≤ M) → ∀ H : Phase → ℝ,
      (∀ x, |G x| ≤ H x) →
      ENNReal.ofReal N ^ 2 * eLpNorm H 2 μ ^ 2 ≤ ENNReal.ofReal (C₁ * lScale N ^ σ * τ) →
      (N : ℝ) ^ 2 * ∫ x, G x ^ 2 ∂μ ≤ |C₁| * lScale N ^ σ * τ := by
    intro G hG hGb H hH h
    have hi : Integrable (fun x => G x ^ 2) μ :=
      hint _ (M * M) (hG.pow_const 2) fun x => by
        rw [abs_pow, sq]
        exact mul_le_mul (hGb x) (hGb x) (abs_nonneg _) ((abs_nonneg _).trans (hGb x))
    refine pairtotal_mul_integral_sq_le hi hG.aestronglyMeasurable (fun x => le_rfl) hNpos.le hB3 ?_
    refine (pairtotal_ennreal_mul_le_mul_left
      (pow_le_pow_left₀ (by positivity) (eLpNorm_mono_real hG.aestronglyMeasurable fun x => ?_) 2)).trans (h.trans hc3)
    rw [Real.norm_eq_abs]; exact hH x
  have hrow1 : ∀ z, ENNReal.ofReal N * eLpNorm (fun z' => F1 z z') 1 μ ≤
      ENNReal.ofReal (C₁ * lScale N ^ σ * (τ * τ)) := fun z =>
    (pairtotal_ennreal_mul_le_mul_left (pairtotal_eLpNorm_row_le 1 μ F1 z)).trans hR1
  have hcol1 : ∀ z', ENNReal.ofReal N * eLpNorm (fun z => F1 z z') 1 μ ≤
      ENNReal.ofReal (C₁ * lScale N ^ σ * (τ * τ)) := fun z' =>
    (pairtotal_ennreal_mul_le_mul_left (pairtotal_eLpNorm_col_le 1 μ F1 z')).trans hR1
  have hrow2 : ∀ z, ENNReal.ofReal N ^ 2 * eLpNorm (fun z' => F2 z z') 2 μ ^ 2 ≤
      ENNReal.ofReal (C₁ * lScale N ^ σ * τ) := fun z =>
    (pairtotal_ennreal_mul_le_mul_left
      (pow_le_pow_left₀ (by positivity) (pairtotal_eLpNorm_row_le 2 μ F2 z) 2)).trans hR3
  refine ⟨abs_nonneg _, fun z => ?_, fun z' => ?_, fun z => ?_, fun z' => ?_, fun z => ?_,
    fun z => ?_⟩
  · exact L1 (fun z' => P z z') (meas_row P hmP z) (hbP z) (fun z' => F1 z z') (hF1P z) (hrow1 z)
  · exact L1 (fun z => P z z') (meas_col P hmP z') (fun z => hbP z z') (fun z => F1 z z')
      (fun z => hF1P z z') (hcol1 z')
  · have h := L1 (fun z' => τ * B z z') ((meas_row B hmB z).const_mul τ) (hbB z)
      (fun z' => F1 z z') (hF1B z) (hrow1 z)
    simp only [abs_mul, abs_of_pos hτ] at h
    exact h
  · have h := L1 (fun z => τ * B z z') ((meas_col B hmB z').const_mul τ) (fun z => hbB z z')
      (fun z => F1 z z') (fun z => hF1B z z') (hcol1 z')
    simp only [abs_mul, abs_of_pos hτ] at h
    exact h
  · exact L2 (fun z' => P z z') (meas_row P hmP z) (hbP z) (fun z' => F2 z z') (hF2P z) (hrow2 z)
  · exact L2 (fun z' => τ * B z z') ((meas_row B hmB z).const_mul τ) (hbB z) (fun z' => F2 z z')
      (hF2B z) (hrow2 z)

/-! ### The kernel data (sub-leaves) -/


/-- The four GLZ data bounds for both normalized adjoint primitives. -/
def FluctPairTotalDataPBStatement : Prop :=
  FluctPairDet fun N σ C e b t =>
    GLZBounds (e.mu t)
        (fun z z' => (N : ℝ) / tauLong e.β e.κ N * fluctPrimP e b N (tauLong e.β e.κ N) t z z')
        (Real.sqrt (C * lScale N ^ σ / tauLong e.β e.κ N))
        (C * lScale N ^ σ * tauLong e.β e.κ N)
        (Real.sqrt (C * lScale N ^ σ / tauLong e.β e.κ N))
        (C * lScale N ^ σ / (tauLong e.β e.κ N * cutoffScale e.β N)) ∧
      GLZBounds (e.mu t)
        (fun z z' => (N : ℝ) * fluctPrimB e b N (tauLong e.β e.κ N) t z z')
        (Real.sqrt (C * lScale N ^ σ / tauLong e.β e.κ N))
        (C * lScale N ^ σ * tauLong e.β e.κ N)
        (Real.sqrt (C * lScale N ^ σ / tauLong e.β e.κ N))
        (C * lScale N ^ σ / (tauLong e.β e.κ N * cutoffScale e.β N))

/-- Kernel data of `P^τ`, `B^τ` (proved: `fluct_PB_struct`, `fluct_PB_sup`,
`fluct_PB_rows`, `glz_scaled`). Proof (rev3 L1153-1158, = rev4
`pairs_data_PB`): measurability from continuity of `(z, z') ↦ P^τ, B^τ` (parametric interval
integrals of the continuous `U_{t+s}(z_s, z'_s)`, `φ` continuous); symmetry since `K^τ` is odd
(`hQ_symm`, `UQ_symm`); centring by transport (`g_{t+s} ∘ φ_{t+s,t} = g_t`, `φ` volume
preserving, `UQ_integral_second`).  `N ‖|P^τ| + τ|B^τ|‖²_{row,2} ≼ τ` (`eq:rowg`, `fluct_rowg_bound`)
gives the squared row norms `≼ 1/τ` of `N P^τ/τ` and `N B^τ`; `N ‖|P^τ| + τ|B^τ|‖_{row,1} ≼ τ²`
(`eq:rowg`, both orientations) gives by Schur (`glz_norms_of_bounds`) operator norms `≼ τ`;
summing `eq:cap` (`fluct_cap_bound`) over the `O(log N)` shells gives `N(|P^τ| + τ|B^τ|) ≼ 1/ε`
(as `fluct_PB_sup`), so suprema `≼ 1/(τ ε)`. -/
theorem fluct_pairtotal_data_PB : FluctPairTotalDataPBStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨_, N₁, h₁⟩ := fluct_PB_struct ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨C₂, N₂, h₂⟩ := fluct_PB_sup ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨C₃, N₃, h₃⟩ := fluct_PB_rows ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨L, K, -, -, Cs, henv⟩ := capEnv_facts hD
  refine ⟨max C₂ C₃, max (max N₁ N₂) (max N₃ 1), ?_⟩
  intro f φ N Kε hS hN b hb hbC t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁, hN₂⟩, hN₃, hN1⟩ := hN
  obtain ⟨-, -, -, -, -, hprobE, -⟩ := henv f φ N Kε .score hS.toObs
  have : IsProbabilityMeasure (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) :=
    hprobE t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨⟨hmP, hsP, hcP⟩, ⟨hmB, hsB, hcB⟩⟩ := h₁ f φ N Kε hS hN₁ b hb hbC t ht
  obtain ⟨hC₂, hsup⟩ := h₂ f φ N Kε hS hN₂ b hb hbC t ht
  obtain ⟨hC₃, r1, r2, r3, r4, r5, r6⟩ := h₃ f φ N Kε hS hN₃ b hb hbC t ht
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩ with he
  set τ := tauLong β κ N with hτdef
  set ε := cutoffScale β N with hεdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hτ : 0 < τ := capAux_tauLong_pos β κ hN1
  have hε : 0 < ε := capAux_cutoffScale_pos β hN1
  have hL := capAux_lScale_rpow_nonneg N σ
  have hX0 : 0 ≤ max C₂ C₃ * lScale N ^ σ := mul_nonneg (le_max_of_le_left hC₂) hL
  have hX3 : C₃ * lScale N ^ σ ≤ max C₂ C₃ * lScale N ^ σ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hL
  have hX2 : C₂ * lScale N ^ σ ≤ max C₂ C₃ * lScale N ^ σ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hL
  set X := max C₂ C₃ * lScale N ^ σ with hX
  have : IsProbabilityMeasure (e.mu t) := this
  set P := fluctPrimP e b N τ t with hP
  set B := fluctPrimB e b N τ t with hB
  have hA0 : 0 ≤ X * τ := by positivity
  have hR0 : 0 ≤ X / τ := by positivity
  have hS0 : 0 ≤ X / (τ * ε) := by positivity
  have k1 : ∀ Y : ℝ, (N : ℝ) * Y ≤ C₃ * lScale N ^ σ * (τ * τ) → (N : ℝ) * Y / τ ≤ X * τ :=
    fun Y h => by
      rw [div_le_iff₀ hτ]
      calc (N : ℝ) * Y ≤ C₃ * lScale N ^ σ * (τ * τ) := h
        _ ≤ X * (τ * τ) := mul_le_mul_of_nonneg_right hX3 (by positivity)
        _ = X * τ * τ := by ring
  have k2 : ∀ Y : ℝ, (N : ℝ) ^ 2 * Y ≤ C₃ * lScale N ^ σ * τ → (N : ℝ) ^ 2 * Y / τ ^ 2 ≤ X / τ :=
    fun Y h => by
      rw [div_le_div_iff₀ (by positivity) hτ]
      calc (N : ℝ) ^ 2 * Y * τ ≤ C₃ * lScale N ^ σ * τ * τ := mul_le_mul_of_nonneg_right h hτ.le
        _ ≤ X * τ * τ := by gcongr
        _ = X * τ ^ 2 := by ring
  have k3 : ∀ Y : ℝ, (N : ℝ) * Y ≤ C₂ * lScale N ^ σ / ε → (N : ℝ) * Y / τ ≤ X / (τ * ε) :=
    fun Y h => by
      rw [div_le_div_iff₀ hτ (by positivity)]
      have h' : (N : ℝ) * Y * ε ≤ C₂ * lScale N ^ σ := by rwa [le_div_iff₀ hε] at h
      calc (N : ℝ) * Y * (τ * ε) = (N * Y * ε) * τ := by ring
        _ ≤ C₂ * lScale N ^ σ * τ := mul_le_mul_of_nonneg_right h' hτ.le
        _ ≤ X * τ := mul_le_mul_of_nonneg_right hX2 hτ.le
  refine ⟨glz_scaled _ _ hmP hsP hcP ((N : ℝ) / τ) (by positivity) hA0 hR0 hS0 ?_ ?_ ?_ ?_,
    glz_scaled _ _ hmB hsB hcB (N : ℝ) hNpos.le hA0 hR0 hS0 ?_ ?_ ?_ ?_⟩
  · intro z
    have := k1 _ (r1 z)
    calc (N : ℝ) / τ * ∫ z', |P z z'| ∂(e.mu t) = (N : ℝ) * (∫ z', |P z z'| ∂(e.mu t)) / τ := by
          ring
      _ ≤ X * τ := this
  · intro z'
    have := k1 _ (r2 z')
    calc (N : ℝ) / τ * ∫ z, |P z z'| ∂(e.mu t) = (N : ℝ) * (∫ z, |P z z'| ∂(e.mu t)) / τ := by
          ring
      _ ≤ X * τ := this
  · intro z
    have := k2 _ (r5 z)
    calc ((N : ℝ) / τ) ^ 2 * ∫ z', P z z' ^ 2 ∂(e.mu t) =
        (N : ℝ) ^ 2 * (∫ z', P z z' ^ 2 ∂(e.mu t)) / τ ^ 2 := by ring
      _ ≤ X / τ := this
  · intro z z'
    have h := k3 |P z z'| ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg hτ.le (abs_nonneg (B z z')))) hNpos.le).trans (hsup z z'))
    calc (N : ℝ) / τ * |P z z'| = (N : ℝ) * |P z z'| / τ := by ring
      _ ≤ X / (τ * ε) := h
  · intro z
    have h := k1 _ (r3 z)
    rw [integral_const_mul] at h
    calc (N : ℝ) * ∫ z', |B z z'| ∂(e.mu t) = (N : ℝ) * (τ * ∫ z', |B z z'| ∂(e.mu t)) / τ := by
          field_simp
      _ ≤ X * τ := h
  · intro z'
    have h := k1 _ (r4 z')
    rw [integral_const_mul] at h
    calc (N : ℝ) * ∫ z, |B z z'| ∂(e.mu t) = (N : ℝ) * (τ * ∫ z, |B z z'| ∂(e.mu t)) / τ := by
          field_simp
      _ ≤ X * τ := h
  · intro z
    have h := k2 _ (r6 z)
    simp_rw [mul_pow] at h
    rw [integral_const_mul] at h
    calc (N : ℝ) ^ 2 * ∫ z', B z z' ^ 2 ∂(e.mu t) =
        (N : ℝ) ^ 2 * (τ ^ 2 * ∫ z', B z z' ^ 2 ∂(e.mu t)) / τ ^ 2 := by field_simp
      _ ≤ X / τ := h
  · intro z z'
    have h := k3 (τ * |B z z'|) ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (abs_nonneg (P z z'))) hNpos.le).trans (hsup z z'))
    calc (N : ℝ) * |B z z'| = (N : ℝ) * (τ * |B z z'|) / τ := by field_simp
      _ ≤ X / (τ * ε) := h


end CoulombCutoff
