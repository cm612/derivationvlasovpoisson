module

public import CoulombCutoff.Long.S7Fluct.CorrectionRowMeas

/-! # Observable-parametric row estimates for rev3
The generic shell-summation argument is reused with the original visit
times, the original reference law and the adjoint primitive.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The common visit majorants, including the local Lipschitz estimates. -/
theorem fluct_rowg_shell_facts : FluctPairDet fun N σ C e b t => 0 ≤ C ∧
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) → ∀ z z' : Phase,
      (fluctPrimP e b N l t z z' = ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
        (fluctCtx e b).primPQ (e.shellKernelLong N k) N l t z z') ∧
      (fluctPrimB e b N l t z z' = ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
        (fluctCtx e b).primBQ (e.shellKernelLong N k) N l t z z') ∧
      ∀ k ≤ shellCountLong e.β e.κ N,
        (|(fluctCtx e b).primPQ (e.shellKernelLong N k) N l t z z'| +
            l * |(fluctCtx e b).primBQ (e.shellKernelLong N k) N l t z z'| ≤
          min (C * lScale N ^ σ * e.shellVisit N k l t z z' / (N * shellScaleLong e.β N k ^ 2))
              (C * lScale N ^ σ / (N * shellScaleLong e.β N k)) +
            C * lScale N ^ σ * l * shellScaleLong e.β N k / N) ∧
        (∀ v : Pos, ‖v - z.2‖ < shellScaleLong e.β N k / 2 →
          |(fluctCtx e b).primPQ (e.shellKernelLong N k) N l t (z.1, v) z' -
              (fluctCtx e b).primPQ (e.shellKernelLong N k) N l t z z'| ≤
            (C * lScale N ^ σ * (shellScaleLong e.β N k + l) * e.shellVisit N k l t z z' /
                (N * shellScaleLong e.β N k ^ 3) +
              C * lScale N ^ σ * l * shellScaleLong e.β N k / N) * ‖v - z.2‖) ∧
        (∀ x : Pos, ‖x - z.1‖ < shellScaleLong e.β N k / 2 →
          |(fluctCtx e b).primPQ (e.shellKernelLong N k) N l t (x, z.2) z' -
              (fluctCtx e b).primPQ (e.shellKernelLong N k) N l t z z'| ≤
            (C * lScale N ^ σ * e.shellVisit N k l t z z' / (N * shellScaleLong e.β N k ^ 3) +
              C * lScale N ^ σ * l * shellScaleLong e.β N k / N) * ‖x - z.1‖) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨_, N₁, h₁⟩ := fluct_rowgS_linear ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨C₂, N₂, hC₂0, h₂⟩ := fluct_cap_bound ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀
  obtain ⟨C₄, N₄, h₄⟩ := fluct_rowgS_visit ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨C₅, N₅, h₅⟩ := fluct_rowgS_lip ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  set C := |C₂| + |C₂| + |C₄| + |C₅| with hC
  have hC2 : C₂ ≤ C := by
    have := le_abs_self C₂; have := abs_nonneg C₂; have := abs_nonneg C₄
    have := abs_nonneg C₅; linarith
  have hC2' : |C₂| ≤ C := by
    have := abs_nonneg C₂; have := abs_nonneg C₄; have := abs_nonneg C₅; linarith
  have hC4 : C₄ ≤ C := by
    have := le_abs_self C₄; have := abs_nonneg C₂; have := abs_nonneg C₂
    have := abs_nonneg C₅; linarith
  have hC5 : C₅ ≤ C := by
    have := le_abs_self C₅; have := abs_nonneg C₂; have := abs_nonneg C₂
    have := abs_nonneg C₄; linarith
  refine ⟨C, max (max (max N₁ N₂) N₄) (max N₅ 2), ?_⟩
  intro f φ N Kε hS hN b hb hbC t ht
  have hN₁ : N₁ ≤ N := by omega
  have hN₂ : N₂ ≤ N := by omega
  have hN₄ : N₄ ≤ N := by omega
  have hN₅ : N₅ ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  refine ⟨by positivity, fun l hl z z' => ?_⟩
  obtain ⟨hP, hB⟩ := h₁ f φ N Kε hS hN₁ b hb hbC t ht l hl z z'
  refine ⟨hP, hB, fun k hk => ?_⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩ with he
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hl0, -, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hr0 := shellScaleLong_pos β hN1 k
  have hLσ := capAux_lScale_rpow_nonneg N σ
  have hV0 : 0 ≤ e.shellVisit N k l t z z' := (e.shellVisit_bounds N k hl0.le t z z').1
  have hVeq : visitTimeR (fluctCtx e b) (3 * shellScaleLong β N k) l t z z' = e.shellVisit N k l t z z' :=
    rfl
  have a5 := h₅ f φ N Kε hS hN₅ b hb hbC t ht l hl k hk z z'
  refine ⟨?_, fun v hv => ?_, fun x hx => ?_⟩
  · have hcap := h₂ f φ N Kε hS hN₂ b hb hbC t ht l hl k hk z z'
    have a2 := hcap.2.1
    have a3 := hcap.2.2.2.2.1
    have a4 := h₄ f φ N Kε hS hN₄ b hb hbC t ht l hl k hk z z'
    set Pk := (fluctCtx e b).primPQ (e.shellKernelLong N k) N l t z z' with hPk
    set Bk := (fluctCtx e b).primBQ (e.shellKernelLong N k) N l t z z' with hBk
    set Pu := (fluctCtx e b).primPUncQ (e.shellKernelLong N k) N l t z z' with hPu
    set Bu := (fluctCtx e b).primBUncQ (e.shellKernelLong N k) N l t z z' with hBu
    set r := shellScaleLong β N k with hr
    set V := e.shellVisit N k l t z z' with hV
    have tri : |Pk| + l * |Bk| ≤ (|Pu| + l * |Bu|) + (|Pk - Pu| + l * |Bk - Bu|) := by
      have h1 : |Pk| ≤ |Pu| + |Pk - Pu| := by
        have := abs_sub_abs_le_abs_sub Pk Pu; linarith
      have h2 : |Bk| ≤ |Bu| + |Bk - Bu| := by
        have := abs_sub_abs_le_abs_sub Bk Bu; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hl0.le
      linarith
    have hU1 : |Pu| + l * |Bu| ≤ C * lScale N ^ σ * V / (N * r ^ 2) := by
      refine a4.trans ?_
      gcongr
      exact le_of_eq hVeq
    have hU2 : |Pu| + l * |Bu| ≤ C * lScale N ^ σ / (N * r) := by
      refine a2.trans ?_
      have hscale := capAux_one_le_lScale_rpow hN1 hσ.le
      have hC₂scale : C₂ ≤ |C₂| * lScale N ^ σ :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hscale)
      have hA := one_le_angleBr (z.2 - z'.2)
      calc C₂ / (N * r * angleBr (z.2 - z'.2))
          ≤ |C₂| * lScale N ^ σ / (N * r * angleBr (z.2 - z'.2)) := by
            exact div_le_div_of_nonneg_right hC₂scale (by positivity)
        _ ≤ |C₂| * lScale N ^ σ / (N * r) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (le_mul_of_one_le_right (by positivity) hA)
        _ ≤ C * lScale N ^ σ / (N * r) := by gcongr
    have hcen : |Pk - Pu| + l * |Bk - Bu| ≤ C * lScale N ^ σ * l * r / N := by
      refine a3.trans ?_
      have hscale := capAux_one_le_lScale_rpow hN1 hσ.le
      have hCscale : C₂ ≤ C * lScale N ^ σ :=
        hC2.trans (le_mul_of_one_le_right (by dsimp [C]; positivity) hscale)
      gcongr
    exact tri.trans (add_le_add (le_min hU1 hU2) hcen)
  · refine (a5.1 v hv).trans ?_
    gcongr
    exact le_of_eq hVeq
  · refine (a5.2 x hx).trans ?_
    gcongr
    exact le_of_eq hVeq


/-- The three clauses of RowgStatement with the adjoint primitive and gradients. -/
def FluctRowgStatement : Prop := FluctPairDet fun N σ C e b t =>
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      ENNReal.ofReal N * rowNormQ 1 (e.mu t) (fun z z' =>
        |fluctPrimP e b N l t z z'| + l * |fluctPrimB e b N l t z z'| + ‖fluctGP e b N l t z z'‖) ≤
          ENNReal.ofReal (C * lScale N ^ σ * (l * tauLong e.β e.κ N)) ∧
      ENNReal.ofReal N * rowNormQ 1 (e.mu t) (fun z z' => ‖fluctHP e b N l t z z'‖) ≤
          ENNReal.ofReal (C * lScale N ^ σ * l) ∧
      ENNReal.ofReal (N : ℝ) ^ 2 * rowNormQ 2 (e.mu t) (fun z z' =>
        |fluctPrimP e b N l t z z'| + l * |fluctPrimB e b N l t z z'|) ^ 2 ≤
          ENNReal.ofReal (C * lScale N ^ σ * l)

/-- All three observable-parametric row estimates. -/
theorem fluct_rowg_bound : FluctRowgStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨C₁, N₁, h₁⟩ := fluct_rowg_shell_facts ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ (σ / 4) (by positivity)
  obtain ⟨C₂, N₂, h₂⟩ := rowg_visit_L1 ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 4) (by positivity)
  obtain ⟨Clog, hClog0, hClog⟩ := log_sq_le_lScale (σ := σ / 2) (by positivity)
  obtain ⟨_, _, _, _, Cs, hfacts⟩ := capEnv_facts hD
  have hβ := hD.β_mem
  have hκ := hD.κ_mem
  refine ⟨66 * (|C₁| + 1) ^ 2 * (|C₂| + 16) * Clog, max (max N₁ N₂) 3, ?_⟩
  intro f φ N Kε hS hN b hb hbC t ht l hl
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁, hN₂⟩, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  obtain ⟨-, -, -, -, -, hprob, -, -, -⟩ := hfacts f φ N Kε .score hS.toObs
  obtain ⟨hl0, hlτ, hτ1⟩ := capAux_l_facts hβ hκ.1 hN1 hl
  have hτlt : tauLong β κ N < 1 := by
    have hN1' : (1 : ℝ) < N := by linarith
    have hL : 1 < lScale N := Real.one_lt_rpow hN1' (by norm_num)
    exact Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith [gammaExp_pos hβ.1 hκ.1])
  obtain ⟨hPc, hBc, hgm, hhm⟩ := fluct_rowg_continuous hD hS hb hbC hl0.le (hlτ.trans_lt hτlt) ht
  obtain ⟨hC₁, hsh⟩ := h₁ f φ N Kε hS hN₁ b hb hbC t ht
  have hv := h₂ f φ N Kε .score hS.toObs hN₂ t ht l hl
  have hlog1 : 1 ≤ Real.log N := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) hN3')
  have hK := shellCountLong_add_one_le hβ hκ.1 hN3
  have hrs := shellScaleLong_sum_le hβ hκ hN1
  have hε := capAux_cutoffScale_pos β hN1
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩ with he
  have hμ : IsProbabilityMeasure (e.mu t) := hprob t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmem : ∀ k ∈ Finset.range (shellCountLong β κ N + 1), k ≤ shellCountLong β κ N :=
    fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have key := rowg_generic (e.mu t) (shellCountLong β κ N + 1) (N := (N : ℝ)) (l := l)
    (τ := tauLong β κ N) (Λ := C₁ * lScale N ^ (σ / 4)) (CV := |C₂|) (Lg := Real.log N)
    (shellScaleLong β N) (fun k => e.shellVisit N k l t) (fluctPrimP e b N l t) (fluctPrimB e b N l t)
    (fun k => (fluctCtx e b).primPQ (e.shellKernelLong N k) N l t)
    (fun k => (fluctCtx e b).primBQ (e.shellKernelLong N k) N l t)
    hNpos hl0 hlτ hτ1 (by push_cast; linarith) hlog1
    (mul_nonneg hC₁ (capAux_lScale_rpow_nonneg N _)) (abs_nonneg _)
    (shellScaleLong_pos β hN1)
    (fun k => by
      unfold shellScaleLong
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.zero_le k)) hε.le)
    (fun k hk => shellScaleLong_le_four_tau hβ hκ hN1 (hmem k hk)) hrs
    (fun k z z' => (e.shellVisit_bounds N k hl0.le t z z').1)
    (fun k z z' => (e.shellVisit_bounds N k hl0.le t z z').2)
    (fun k z z' => e.shellVisit_symm N k l t z z')
    (fun k hk z => (hv k (hmem k hk) z).1)
    (fun k hk z => (hv k (hmem k hk) z).2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hl0.le)
        (pow_nonneg (shellScaleLong_pos β hN1 k).le 3))))
    hPc hBc hgm hhm (fun z z' => (hsh l hl z z').1) (fun z z' => (hsh l hl z z').2.1)
    (fun k hk z z' => ((hsh l hl z z').2.2 k (hmem k hk)).1)
    (fun k hk z z' => ((hsh l hl z z').2.2 k (hmem k hk)).2.1)
    (fun k hk z z' => ((hsh l hl z z').2.2 k (hmem k hk)).2.2)
  obtain ⟨g1, g2, g3⟩ := key
  have hLpos : 0 < lScale N := lt_of_lt_of_le one_pos (lScale_one_le hN1)
  have hqq : lScale N ^ (σ / 4) * lScale N ^ (σ / 4) = lScale N ^ (σ / 2) := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  have hqh : lScale N ^ (σ / 4) * lScale N ^ (σ / 2) ≤ lScale N ^ σ := by
    rw [← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le (lScale_one_le hN1) (by linarith)
  have hhh : lScale N ^ (σ / 2) * lScale N ^ (σ / 2) = lScale N ^ σ := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  obtain ⟨a1, a2, a3⟩ := rowg_const_arith (C₁ := C₁) (CV := |C₂|) (Clog := Clog)
    (Lq := lScale N ^ (σ / 4)) (Lh := lScale N ^ (σ / 2)) (Lf := lScale N ^ σ)
    (lg := Real.log N) (τ := tauLong β κ N) hC₁ (abs_nonneg _) hClog0
    (capAux_one_le_lScale_rpow hN1 (by positivity)) hqq hqh hhh hlog1 (hClog N hN1) hl0 hlτ
  rw [abs_of_nonneg hC₁]
  exact ⟨g1.trans (ENNReal.ofReal_le_ofReal a1), g2.trans (ENNReal.ofReal_le_ofReal a2),
    g3.trans (ENNReal.ofReal_le_ofReal a3)⟩

end CoulombCutoff
