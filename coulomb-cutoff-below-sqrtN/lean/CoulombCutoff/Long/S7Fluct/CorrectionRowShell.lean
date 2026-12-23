module

public import CoulombCutoff.Long.S7Fluct.CorrectionCentre

/-! # Fluctuation row shell estimates
The observable is the adjoint velocity gradient. All shell geometry and
the transported reference law are retained from the pair environment.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Deterministic estimates with constants uniform over admissible adjoint tests. -/
def FluctPairDet (est : (N : ℕ) → ℝ → ℝ → PairEnv → (ℝ → Phase → ℝ) → ℝ → Prop) : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Λ σ : ℝ, 0 < σ → ∃ C : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
    ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b → ∀ t ∈ Set.Icc (0 : ℝ) T,
      est N σ C ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩ b t

/-- Shell version of the uniform deterministic estimates. -/
def FluctCapShell (est : (N : ℕ) → ℝ → ℝ → PairEnv → (ℝ → Phase → ℝ) → ℝ → ℝ → ℕ → Phase → Phase → Prop) : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Λ σ : ℝ, 0 < σ → ∃ C : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
    ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mLong β κ N ∨ l = tauLong β κ N) →
    ∀ k : ℕ, k ≤ shellCountLong β κ N → ∀ z z' : Phase,
      est N σ C ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩ b t l k z z'
noncomputable def fluctPrimP (e : PairEnv) (b : ℝ → Phase → ℝ) (N : ℕ) (l t : ℝ) :=
  (fluctCtx e b).primPQ (e.Ktau N) N l t

noncomputable def fluctPrimB (e : PairEnv) (b : ℝ → Phase → ℝ) (N : ℕ) (l t : ℝ) :=
  (fluctCtx e b).primBQ (e.Ktau N) N l t

noncomputable def fluctGP (e : PairEnv) (b : ℝ → Phase → ℝ) (N : ℕ) (l t : ℝ) :=
  gradV (fluctPrimP e b N l t)

noncomputable def fluctHP (e : PairEnv) (b : ℝ → Phase → ℝ) (N : ℕ) (l t : ℝ) :=
  gradX (fluctPrimP e b N l t)

/-- Linearity in the shell kernels. -/
theorem fluct_rowgS_linear : FluctPairDet fun N _ _ e b t =>
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) → ∀ z z' : Phase,
      fluctPrimP e b N l t z z' = ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
          (fluctCtx e b).primPQ (e.shellKernelLong N k) N l t z z' ∧
      fluctPrimB e b N l t z z' = ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
          (fluctCtx e b).primBQ (e.shellKernelLong N k) N l t z z' := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨L, K, hL0, hK0, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨LQ, hLQ0, hLQ⟩ := shellKernelLong_lipschitz hD.profile C₀
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1 (δ := 1 / 2) (by norm_num)
  refine ⟨0, max N₄ 2, ?_⟩
  intro f φ N Kε hS hN b hb hbC t ht l hl z z'
  obtain ⟨hsh, -, -, -, hgpos, hprob, hsc, hdiff, hgc⟩ := henv f φ N Kε .score hS.toObs
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩ with he
  have hN1 : 1 ≤ N := by have := (le_max_right _ _).trans hN; omega
  obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hl1 : l < 1 := by linarith [hN₄ N ((le_max_left _ _).trans hN)]
  let Λ := Λ₀
  have hjoint : ∀ τ ∈ Ioo (-1 : ℝ) (T+1), ∀ w : Phase,
      ContinuousAt (fun p : ℝ × Phase => vGrad b p.1 p.2) (τ,w) :=
    fun τ hτ w => (vGrad_differentiableAt_window hD.ω_mem hD.T_pos hD.datum hS.sol hS.init hb hbC hτ w).continuousAt
  have hψb : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, ‖(fluctCtx e b).ψ τ z‖ ≤ Λ := fun τ hτ z =>
    hbC.norm_vGrad_le_of_mem hτ z
  set K' := shellCountLong β κ N with hK'
  have hQc : ∀ k ∈ Finset.range (K' + 1), Continuous (e.shellKernelLong N k) := fun k hk =>
    cap_continuous_of_lip (div_nonneg hLQ0 (pow_nonneg (shellScaleLong_pos β hN1 k).le 3))
      (hLQ e rfl hD.ω_mem N hN1 hS.kernel k
      (shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))))
  have hQb : ∀ k, ∀ x, ‖e.shellKernelLong N k x‖ ≤ 4 * (|C₀| + 1) / shellScaleLong β N k ^ 2 := by
    intro k x
    have hQk := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k x
    by_cases hx : ‖x‖ ≤ 2 * shellScaleLong β N k
    · exact hQk.1 hx
    · rw [hQk.2 (not_le.1 hx), norm_zero]
      have := shellScaleLong_pos β hN1 k
      positivity
  have hpc : ∀ w, Continuous fun s => (fluctCtx e b).pathAt t s w := fun w =>
    capAux_continuous_path (c := e.sctx) hsh.char t w
  have hU : ∀ s ∈ Set.Icc (0 : ℝ) l, (fluctCtx e b).Ukernel (e.Ktau N) (t + s) ((fluctCtx e b).pathAt t s z)
      ((fluctCtx e b).pathAt t s z') = ∑ k ∈ Finset.range (K' + 1),
        (fluctCtx e b).Ukernel (e.shellKernelLong N k) (t + s) ((fluctCtx e b).pathAt t s z)
          ((fluctCtx e b).pathAt t s z') := by
    intro s hs
    have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have hmem' : t + s ∈ Set.Ioo (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have : IsProbabilityMeasure (vlasovMeasure (fluctCtx e b).f (t + s)) := hprob _ hmem
    have hK : e.Ktau N = fun x => ∑ k ∈ Finset.range (K' + 1), e.shellKernelLong N k x :=
      funext fun x => (shellKernelLong_sum e hD.profile hN1 x).symm
    have hd : Differentiable ℝ ((fluctCtx e b).ψ (t + s)) := fun w =>
      (vGrad_differentiableAt_window hD.ω_mem hD.T_pos hD.datum hS.sol hS.init hb hbC hmem' w).comp w ((differentiableAt_const _).prodMk differentiableAt_id)
    unfold AvgCtx.Ukernel
    rw [hK]
    exact UQ_finset_sum _ _ _ _ hd.continuous.measurable ⟨Λ, hψb _ hmem⟩
      (fun k hk => (hQc k hk).measurable) (fun k _ => ⟨_, hQb k⟩) _ _
  have hw : ContinuousOn (fun s : ℝ => 1 - s / l) (Set.uIcc 0 l) := by fun_prop
  have iU : ∀ k ∈ Finset.range (K' + 1), IntervalIntegrable
      (fun s => (fluctCtx e b).Ukernel (e.shellKernelLong N k) (t + s) ((fluctCtx e b).pathAt t s z)
        ((fluctCtx e b).pathAt t s z')) volume 0 l := fun k hk =>
    capAux_intervalIntegrable_Ukernel (c := (fluctCtx e b)) hpc hgc (fun τ hτ z => (hgpos τ hτ z).le)
      hprob hjoint hψb ht hl0.le hl1 (hQc k hk) (hQb k) z z'
  have eU : ∫ s in (0 : ℝ)..l, (fluctCtx e b).Ukernel (e.Ktau N) (t + s) ((fluctCtx e b).pathAt t s z)
        ((fluctCtx e b).pathAt t s z') =
      ∑ k ∈ Finset.range (K' + 1), ∫ s in (0 : ℝ)..l,
        (fluctCtx e b).Ukernel (e.shellKernelLong N k) (t + s) ((fluctCtx e b).pathAt t s z)
          ((fluctCtx e b).pathAt t s z') := by
    rw [← intervalIntegral.integral_finsetSum iU]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hl0.le] at hs
    exact hU s hs
  have eP : ∫ s in (0 : ℝ)..l, (1 - s / l) *
        (fluctCtx e b).Ukernel (e.Ktau N) (t + s) ((fluctCtx e b).pathAt t s z) ((fluctCtx e b).pathAt t s z') =
      ∑ k ∈ Finset.range (K' + 1), ∫ s in (0 : ℝ)..l, (1 - s / l) *
        (fluctCtx e b).Ukernel (e.shellKernelLong N k) (t + s) ((fluctCtx e b).pathAt t s z)
          ((fluctCtx e b).pathAt t s z') := by
    rw [← intervalIntegral.integral_finsetSum (fun k hk => (iU k hk).continuousOn_mul hw)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hl0.le] at hs
    simp only [hU s hs, Finset.mul_sum]
  constructor
  · simp only [fluctPrimP, AvgCtx.primPQ, eP, Finset.mul_sum]
  · simp only [fluctPrimB, AvgCtx.primBQ, eU, Finset.mul_sum]


/-- Uncentred visit-time majorant. -/
theorem fluct_rowgS_visit : FluctCapShell fun N σ C e b t l k z z' =>
    |(fluctCtx e b).primPUncQ (e.shellKernelLong N k) N l t z z'| +
        l * |(fluctCtx e b).primBUncQ (e.shellKernelLong N k) N l t z z'| ≤
      C * lScale N ^ σ * visitTimeR (fluctCtx e b) (3 * shellScaleLong e.β N k) l t z z' /
        (N * shellScaleLong e.β N k ^ 2) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨L, K, hL0, hK0, Cs, henv⟩ := capEnv_facts hD
  refine ⟨4 * |Λ₀| * (4 * (|C₀| + 1)), 2, ?_⟩
  intro f φ N Kε hS hN b hb hbC t ht l hl k hk z z'
  obtain ⟨hsh, -, -, -, -, -, hsc, -, -⟩ := henv f φ N Kε .score hS.toObs
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩ with he
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hl0, hlτ, hτ1⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hsmem : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  set Λ := |Λ₀| * lScale N ^ σ with hΛ
  have hΛ0 : 0 ≤ Λ := mul_nonneg (abs_nonneg _) (capAux_lScale_rpow_nonneg N σ)
  have hψb : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ w, ‖(fluctCtx e b).ψ (t + s) w‖ ≤ Λ := fun s hs w =>
    (hbC.norm_vGrad_le_of_mem (hsmem s hs) w).trans (by
      dsimp [Λ]
      calc Λ₀ ≤ |Λ₀| := le_abs_self _
        _ ≤ |Λ₀| * lScale N ^ σ := le_mul_of_one_le_right (abs_nonneg _) (capAux_one_le_lScale_rpow hN1 hσ.le))
  set r := shellScaleLong β N k with hr
  have hr0 : 0 < r := shellScaleLong_pos β hN1 k
  set AQ := 4 * (|C₀| + 1) with hAQ
  have hAQ0 : 0 ≤ AQ := by positivity
  have hQk := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k
  set S : Set ℝ := {s : ℝ | ‖(fluctCtx e b).relPos t s z z'‖ ≤ 3 * r} with hSdef
  have hSm : MeasurableSet S :=
    (isClosed_le (capAux_continuous_relPos (c := e.sctx) hsh.char t z z').norm
      continuous_const).measurableSet
  set M := 2 * Λ * AQ / r ^ 2 with hM
  set h : ℝ → ℝ := fun s => hQ ((fluctCtx e b).ψ (t + s)) (e.shellKernelLong N k) ((fluctCtx e b).pathAt t s z)
    ((fluctCtx e b).pathAt t s z') with hh
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖h s‖ ≤ S.indicator (fun _ => M) s := by
    intro s hs
    by_cases hsS : s ∈ S
    · rw [Set.indicator_of_mem hsS, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have a1 : ‖(fluctCtx e b).ψ (t + s) ((fluctCtx e b).pathAt t s z) - (fluctCtx e b).ψ (t + s) ((fluctCtx e b).pathAt t s z')‖ ≤
          2 * Λ := by
        have := norm_sub_le ((fluctCtx e b).ψ (t + s) ((fluctCtx e b).pathAt t s z))
          ((fluctCtx e b).ψ (t + s) ((fluctCtx e b).pathAt t s z'))
        linarith [hψb s hs ((fluctCtx e b).pathAt t s z), hψb s hs ((fluctCtx e b).pathAt t s z')]
      have a2 : ‖e.shellKernelLong N k (((fluctCtx e b).pathAt t s z).1 - ((fluctCtx e b).pathAt t s z').1)‖ ≤
          AQ / r ^ 2 := by
        by_cases hx : ‖((fluctCtx e b).pathAt t s z).1 - ((fluctCtx e b).pathAt t s z').1‖ ≤ 2 * r
        · exact (hQk _).1 hx
        · rw [(hQk _).2 (not_le.1 hx), norm_zero]; positivity
      calc _ ≤ 2 * Λ * (AQ / r ^ 2) := mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
        _ = M := by rw [hM]; ring
    · rw [Set.indicator_of_notMem hsS]
      have hfar : 3 * r < ‖(fluctCtx e b).relPos t s z z'‖ := not_le.1 hsS
      have h0 : e.shellKernelLong N k (((fluctCtx e b).pathAt t s z).1 - ((fluctCtx e b).pathAt t s z').1) = 0 :=
        (hQk _).2 (by show 2 * r < ‖(fluctCtx e b).relPos t s z z'‖; linarith)
      simp only [hh, hQ, h0, inner_zero_right, norm_zero, le_refl]
  have hcoef : ∀ s ∈ Set.Icc (0 : ℝ) l, |1 - s / l| ≤ 1 := by
    intro s hs
    rw [abs_le]
    have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
    have : 0 ≤ s / l := div_nonneg hs.1 hl0.le
    constructor <;> linarith
  have hP := norm_intervalIntegral_le_indicator hl0 S hSm (fun s => (1 - s / l) * h s)
    (fun s hs => by
      rw [norm_mul, Real.norm_eq_abs]
      calc |1 - s / l| * ‖h s‖ ≤ 1 * S.indicator (fun _ => M) s :=
            mul_le_mul (hcoef s hs) (hpt s hs) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _)
  have hB := norm_intervalIntegral_le_indicator hl0 S hSm h hpt
  have hV : (volume (S ∩ Set.Ioc 0 l)).toReal = visitTimeR (fluctCtx e b) (3 * r) l t z z' := rfl
  rw [hV] at hP hB
  set V := visitTimeR (fluctCtx e b) (3 * r) l t z z' with hVdef
  have eP : |(fluctCtx e b).primPUncQ (e.shellKernelLong N k) N l t z z'| =
      (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..l, (1 - s / l) * h s‖ := by
    unfold AvgCtx.primPUncQ
    rw [abs_mul, abs_of_pos (inv_pos.2 hNpos), Real.norm_eq_abs]
  have eB : l * |(fluctCtx e b).primBUncQ (e.shellKernelLong N k) N l t z z'| =
      (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..l, h s‖ := by
    unfold AvgCtx.primBUncQ
    rw [abs_mul, abs_of_pos (inv_pos.2 (mul_pos hNpos hl0)), Real.norm_eq_abs]
    field_simp
    rfl
  rw [eP, eB]
  calc (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..l, (1 - s / l) * h s‖ + (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..l, h s‖
      ≤ (N : ℝ)⁻¹ * (M * V) + (N : ℝ)⁻¹ * (M * V) := by gcongr
    _ = _ := by rw [hM, hΛ]; field_simp; ring


/-- Local Lipschitz bounds with the adjoint observable. -/
theorem fluct_rowgS_lip : FluctCapShell fun N σ C e b t l k z z' =>
    (∀ v : Pos, ‖v - z.2‖ < shellScaleLong e.β N k / 2 →
      |(fluctCtx e b).primPQ (e.shellKernelLong N k) N l t (z.1, v) z' -
          (fluctCtx e b).primPQ (e.shellKernelLong N k) N l t z z'| ≤
        (C * lScale N ^ σ * (shellScaleLong e.β N k + l) *
            visitTimeR (fluctCtx e b) (3 * shellScaleLong e.β N k) l t z z' /
            (N * shellScaleLong e.β N k ^ 3) +
          C * lScale N ^ σ * l * shellScaleLong e.β N k / N) * ‖v - z.2‖) ∧
    (∀ x : Pos, ‖x - z.1‖ < shellScaleLong e.β N k / 2 →
      |(fluctCtx e b).primPQ (e.shellKernelLong N k) N l t (x, z.2) z' -
          (fluctCtx e b).primPQ (e.shellKernelLong N k) N l t z z'| ≤
        (C * lScale N ^ σ * visitTimeR (fluctCtx e b) (3 * shellScaleLong e.β N k) l t z z' /
            (N * shellScaleLong e.β N k ^ 3) +
          C * lScale N ^ σ * l * shellScaleLong e.β N k / N) * ‖x - z.1‖) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Λ₀ σ hσ
  obtain ⟨L, K, hL0, hK0, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨Cp, hCp0, hCp⟩ := capAux_projSecond_lip hD.datum.n_gt (K := K)
  obtain ⟨LQ, hLQ0, hLQ⟩ := shellKernelLong_lipschitz hD.profile C₀
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1
    (δ := 1 / (96 * (L + 1))) (by positivity)
  refine ⟨|Λ₀| * (2 * (4 * (|C₀| + 1)) + 4 * LQ + 2 * Cp * (4 * (|C₀| + 1))),
    max N₄ 2, ?_⟩
  intro f φ N Kε hS hN b hb hbC t ht l hl k hk z z'
  obtain ⟨hsh, hgK, hgfd, hgC2, hgpos, hprob, hsc, hdiff, hgc⟩ := henv f φ N Kε .score hS.toObs
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩ with he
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
  set Λ := |Λ₀| * lScale N ^ σ with hΛ
  have hjoint : ∀ τ ∈ Ioo (-1 : ℝ) (T+1), ∀ w : Phase,
      ContinuousAt (fun p : ℝ × Phase => vGrad b p.1 p.2) (τ,w) :=
    fun τ hτ w => (vGrad_differentiableAt_window hD.ω_mem hD.T_pos hD.datum hS.sol hS.init hb hbC hτ w).continuousAt
  let phys : AvgCtx := { e.sctx with ψ := vGrad b }
  have hΛ0 : 0 ≤ Λ := mul_nonneg (abs_nonneg _) (capAux_lScale_rpow_nonneg N σ)
  have hψb : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, ‖(fluctCtx e b).ψ τ z‖ ≤ Λ := fun τ hτ z =>
    (hbC.norm_vGrad_le_of_mem hτ z).trans (by
      dsimp [Λ]
      calc Λ₀ ≤ |Λ₀| := le_abs_self _
        _ ≤ |Λ₀| * lScale N ^ σ := le_mul_of_one_le_right (abs_nonneg _) (capAux_one_le_lScale_rpow hN1 hσ.le))
  have hΛle : Λ₀ ≤ Λ := by
    dsimp [Λ]
    calc Λ₀ ≤ |Λ₀| := le_abs_self _
      _ ≤ |Λ₀| * lScale N ^ σ := le_mul_of_one_le_right (abs_nonneg _) (capAux_one_le_lScale_rpow hN1 hσ.le)
  have hψl : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ a b, ‖phys.ψ (t + s) a - phys.ψ (t + s) b‖ ≤
      Λ * ‖a - b‖ := fun s hs a b =>
    (hbC.norm_vGrad_sub_le_of_mem (hsmem s hs) a b).trans
      (mul_le_mul_of_nonneg_right hΛle (norm_nonneg _))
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
  have hpc : ∀ w, Continuous fun s => (fluctCtx e b).pathAt t s w := fun w =>
    capAux_continuous_path (c := e.sctx) hsh.char t w
  have hψc : ∀ w, ContinuousOn (fun s => (fluctCtx e b).ψ (t + s) ((fluctCtx e b).pathAt t s w)) (Set.Icc 0 l) :=
    fun w => cap_continuousOn_psi_path (c := phys) hsh.char
      hjoint ht hl1 w
  have iU : ∀ w, IntervalIntegrable (fun s => (fluctCtx e b).Ukernel (e.shellKernelLong N k) (t + s)
      ((fluctCtx e b).pathAt t s w) ((fluctCtx e b).pathAt t s z')) MeasureTheory.volume 0 l := fun w =>
    capAux_intervalIntegrable_Ukernel (c := (fluctCtx e b)) hpc hgc
      (fun τ hτ z => (hgpos τ hτ z).le) hprob hjoint hψb ht
      hl0.le hl1 hQc hQb w z'
  have iG : ∀ w, IntervalIntegrable (fun s => hQ ((fluctCtx e b).ψ (t + s)) (e.shellKernelLong N k)
      ((fluctCtx e b).pathAt t s w) ((fluctCtx e b).pathAt t s z')) MeasureTheory.volume 0 l := by
    intro w
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hl0.le]
    have hR : Continuous fun s => ((fluctCtx e b).pathAt t s w).1 - ((fluctCtx e b).pathAt t s z').1 :=
      (continuous_fst.comp (hpc w)).sub (continuous_fst.comp (hpc z'))
    exact ((hψc w).sub (hψc z')).inner (hQc.comp hR).continuousOn
  -- the centring part moves by `≤ C_p Λ A_Q r ρ l/N` when the paths stay `ρ`-close
  have hLipD : ∀ (w : Phase) (ρ : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) l, ‖(fluctCtx e b).pathAt t s w - (fluctCtx e b).pathAt t s z‖ ≤ ρ) →
      |((fluctCtx e b).primPQ (e.shellKernelLong N k) N l t w z' -
          (fluctCtx e b).primPUncQ (e.shellKernelLong N k) N l t w z') -
        ((fluctCtx e b).primPQ (e.shellKernelLong N k) N l t z z' -
          (fluctCtx e b).primPUncQ (e.shellKernelLong N k) N l t z z')| ≤
        Cp * Λ * AQ * r * ρ * l / N := by
    intro w ρ hp
    refine capCentreDiff_gen hN1 hl0 (iU w) (iG w) (iU z) (iG z) (fun s hs => ?_)
    rw [Set.uIoc_of_le hl0.le] at hs
    have hs' : s ∈ Set.Icc (0 : ℝ) l := ⟨hs.1.le, hs.2⟩
    have hmem := hsmem s hs'
    have hd' : Differentiable ℝ ((fluctCtx e b).ψ (t + s)) := fun w =>
      (vGrad_differentiableAt_window hD.ω_mem hD.T_pos hD.datum hS.sol hS.init hb hbC (hsmem' s hs') w).comp w ((differentiableAt_const _).prodMk differentiableAt_id)
    have := hCp e.g (t + s) (hgK _ hmem) (hgfd _ hmem)
      ((hgC2 _ hmem).differentiable (by norm_num)) (fun w => (hgpos _ hmem w).le) (hprob _ hmem)
      ((fluctCtx e b).ψ (t + s)) Λ hd'.continuous (hψb _ hmem) (hψl s hs') (e.shellKernelLong N k) AQ r
      hr0 hAQ0 hQc hQb hQ0 ((fluctCtx e b).pathAt t s w) ((fluctCtx e b).pathAt t s z)
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left (hp s hs') (by positivity)
  -- the uncentred part (`capsDiff_gen` with `W = 2Λ`) plus the centring part
  have hcore : ∀ (w : Phase) (ρ ρx : ℝ), ρx ≤ r →
      (∀ s ∈ Set.Icc (0 : ℝ) l, ‖((fluctCtx e b).pathAt t s w).1 - ((fluctCtx e b).pathAt t s z).1‖ ≤ ρx) →
      (∀ s ∈ Set.Icc (0 : ℝ) l, ‖(fluctCtx e b).pathAt t s w - (fluctCtx e b).pathAt t s z‖ ≤ ρ) →
      |(fluctCtx e b).primPQ (e.shellKernelLong N k) N l t w z' -
          (fluctCtx e b).primPQ (e.shellKernelLong N k) N l t z z'| ≤
        (N : ℝ)⁻¹ * ((Λ * ρ * AQ / r ^ 2 + 2 * Λ * LQ * ρx / r ^ 3) *
            visitTimeR (fluctCtx e b) (3 * r) l t z z') + Cp * Λ * AQ * r * ρ * l / N := by
    intro w ρ ρx hρx hpx hp
    have hW : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖e.sctx.relPos t s z z'‖ ≤ 3 * r →
        ‖phys.ψ (t + s) (e.sctx.pathAt t s z) - phys.ψ (t + s) (e.sctx.pathAt t s z')‖ ≤
          2 * Λ := by
      intro s hs _
      show ‖(fluctCtx e b).ψ (t + s) ((fluctCtx e b).pathAt t s z) - (fluctCtx e b).ψ (t + s) ((fluctCtx e b).pathAt t s z')‖ ≤ 2 * Λ
      have := norm_sub_le ((fluctCtx e b).ψ (t + s) ((fluctCtx e b).pathAt t s z))
        ((fluctCtx e b).ψ (t + s) ((fluctCtx e b).pathAt t s z'))
      linarith [hψb _ (hsmem s hs) ((fluctCtx e b).pathAt t s z), hψb _ (hsmem s hs) ((fluctCtx e b).pathAt t s z')]
    have hU := capsDiff_gen (c := phys) hsh.char hN1 hl0 hΛ0 hψl hψc hr0 hQc hQb hQ0 hLQ0 hQl
      z z' w (by positivity) hW hρx hpx hp
    have hC := hLipD w ρ hp
    have e1 : (fluctCtx e b).primPQ (e.shellKernelLong N k) N l t w z' -
          (fluctCtx e b).primPQ (e.shellKernelLong N k) N l t z z' =
        ((fluctCtx e b).primPUncQ (e.shellKernelLong N k) N l t w z' -
          (fluctCtx e b).primPUncQ (e.shellKernelLong N k) N l t z z') +
        (((fluctCtx e b).primPQ (e.shellKernelLong N k) N l t w z' -
            (fluctCtx e b).primPUncQ (e.shellKernelLong N k) N l t w z') -
          ((fluctCtx e b).primPQ (e.shellKernelLong N k) N l t z z' -
            (fluctCtx e b).primPUncQ (e.shellKernelLong N k) N l t z z')) := by ring
    rw [e1]
    exact (abs_add_le _ _).trans (add_le_add hU hC)
  set V := visitTimeR (fluctCtx e b) (3 * r) l t z z' with hVdef
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨fun v hv => ?_, fun x hx => ?_⟩
  · -- the `v`-direction: `ρ = 2d`, `ρ_x = 2 l d`
    set d := ‖v - z.2‖ with hd
    have hd0 : 0 ≤ d := norm_nonneg _
    have hpath : ∀ s ∈ Set.Icc (0 : ℝ) l,
        ‖((fluctCtx e b).pathAt t s (z.1, v)).1 - ((fluctCtx e b).pathAt t s z).1‖ ≤ 2 * (l * d) ∧
          ‖(fluctCtx e b).pathAt t s (z.1, v) - (fluctCtx e b).pathAt t s z‖ ≤ 2 * d := by
      intro s hs
      obtain ⟨h1, h2⟩ := pathAt_sub_le_gen (c := e.sctx) hsh.char hL0 hl0.le hLl hLl2
        (fun s hs x y => hsh.lip _ (hsmem s hs) x y) (z.1, v) z hs
      simp only [sub_self, norm_zero, zero_add] at h1 h2
      have hld : l * d ≤ d := mul_le_of_le_one_left hd0 hl1.le
      have h1' : ‖((fluctCtx e b).pathAt t s (z.1, v)).1 - ((fluctCtx e b).pathAt t s z).1‖ ≤ 2 * (l * d) := h1
      have h2' : ‖((fluctCtx e b).pathAt t s (z.1, v)).2 - ((fluctCtx e b).pathAt t s z).2‖ ≤ d + l * d := h2
      refine ⟨h1', ?_⟩
      rw [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub]
      exact ⟨by linarith, by linarith⟩
    have hρx : 2 * (l * d) ≤ r := by nlinarith
    have key := hcore (z.1, v) (2 * d) (2 * (l * d)) hρx (fun s hs => (hpath s hs).1)
      (fun s hs => (hpath s hs).2)
    exact key.trans (rowgS_arith_v hNpos hr0 hl0.le hd0 hV0 hAQ0 hLQ0 hCp0 (abs_nonneg _)
      (capAux_lScale_rpow_nonneg N σ) hΛ)
  · -- the `x`-direction: `ρ = ρ_x = 2d`
    set d := ‖x - z.1‖ with hd
    have hd0 : 0 ≤ d := norm_nonneg _
    have hpath : ∀ s ∈ Set.Icc (0 : ℝ) l,
        ‖((fluctCtx e b).pathAt t s (x, z.2)).1 - ((fluctCtx e b).pathAt t s z).1‖ ≤ 2 * d ∧
          ‖(fluctCtx e b).pathAt t s (x, z.2) - (fluctCtx e b).pathAt t s z‖ ≤ 2 * d := by
      intro s hs
      obtain ⟨h1, h2⟩ := pathAt_sub_le_gen (c := e.sctx) hsh.char hL0 hl0.le hLl hLl2
        (fun s hs x y => hsh.lip _ (hsmem s hs) x y) (x, z.2) z hs
      simp only [sub_self, norm_zero, mul_zero, add_zero, zero_add] at h1 h2
      have h1' : ‖((fluctCtx e b).pathAt t s (x, z.2)).1 - ((fluctCtx e b).pathAt t s z).1‖ ≤ 2 * d := h1
      have h2' : ‖((fluctCtx e b).pathAt t s (x, z.2)).2 - ((fluctCtx e b).pathAt t s z).2‖ ≤ d := h2
      refine ⟨h1', ?_⟩
      rw [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub]
      exact ⟨h1', by linarith⟩
    have hρx : 2 * d ≤ r := by linarith
    have key := hcore (x, z.2) (2 * d) (2 * d) hρx (fun s hs => (hpath s hs).1)
      (fun s hs => (hpath s hs).2)
    exact key.trans (rowgS_arith_x hNpos hr0 hr1 hl0.le hd0 hV0 hAQ0 hLQ0 hCp0 (abs_nonneg _)
      (capAux_lScale_rpow_nonneg N σ) hΛ)

end CoulombCutoff
