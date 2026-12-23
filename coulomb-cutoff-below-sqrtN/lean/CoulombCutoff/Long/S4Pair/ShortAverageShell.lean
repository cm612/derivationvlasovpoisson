module

public import CoulombCutoff.Long.S4Pair.Cap

/-! # Speed-sensitive shell envelopes for the rev3 short-time average -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- On a near shell with radius at most the initial relative speed, the score difference
retains a full factor of that speed. -/
theorem shortAvg_score_on_visit {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t l L Λ r : ℝ} (hL : 0 ≤ L) (hl0 : 0 < l) (hk : (L + 1) * 3 * l ≤ 1 / 32)
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ x y : Pos,
      ‖selfField c.ω c.f (t + s) x - selfField c.ω c.f (t + s) y‖ ≤ L * ‖x - y‖)
    (hΛ0 : 0 ≤ Λ) (hψb : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ w, ‖c.ψ (t + s) w‖ ≤ Λ)
    (hψl : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ a b, ‖c.ψ (t + s) a - c.ψ (t + s) b‖ ≤ Λ * ‖a - b‖)
    (hr0 : 0 < r) (z z' : Phase) (hru : r ≤ ‖z.2 - z'.2‖)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) l) (hsS : ‖c.relPos t s z z'‖ ≤ 3 * r) :
    ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤
      (2 * Λ * (24 * (L + 1) + 2)) * ‖z.2 - z'.2‖ := by
  refine (capAux_psi_visit hchar hL hl0 hk hLip hΛ0 hψb hψl hr0 z z' s hs hsS).trans
    ((min_le_right _ _).trans ?_)
  calc
    _ ≤ (Λ * (24 * (L + 1) + 2)) * (2 * ‖z.2 - z'.2‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- Primitive bounds with a score bound only during visits. Unlike a global score bound,
this permits the right side to retain the relative speed. -/
theorem shortAvg_uncentred_shell {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {N : ℕ} (hN : 1 ≤ N) {t l r W AQ : ℝ} (hl0 : 0 < l) (hr0 : 0 < r) (hW0 : 0 ≤ W)
    {Q : Pos → Pos} (hQb : ∀ x, ‖Q x‖ ≤ AQ / r ^ 2)
    (hQ0 : ∀ x, 2 * r < ‖x‖ → Q x = 0)
    (z z' : Phase)
    (hW : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖c.relPos t s z z'‖ ≤ 3 * r →
      ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤ W) :
    |c.primPUncQ Q N l t z z'| + l * |c.primBUncQ Q N l t z z'| ≤
      (N : ℝ)⁻¹ * (2 * W * AQ / r ^ 2 * visitTimeR c (3 * r) l t z z') := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set S : Set ℝ := {s : ℝ | ‖c.relPos t s z z'‖ ≤ 3 * r} with hSdef
  have hSm : MeasurableSet S :=
    (isClosed_le (capAux_continuous_relPos hchar t z z').norm
      continuous_const).measurableSet
  set M := W * AQ / r ^ 2 with hM
  set h : ℝ → ℝ := fun s => hQ (c.ψ (t + s)) Q (c.pathAt t s z)
    (c.pathAt t s z') with hh
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖h s‖ ≤ S.indicator (fun _ => M) s := by
    intro s hs
    by_cases hsS : s ∈ S
    · rw [Set.indicator_of_mem hsS, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have a1 := hW s hs hsS
      have a2 := hQb ((c.pathAt t s z).1 - (c.pathAt t s z').1)
      calc _ ≤ W * (AQ / r ^ 2) := mul_le_mul a1 a2 (norm_nonneg _) hW0
        _ = M := by rw [hM]; ring
    · rw [Set.indicator_of_notMem hsS]
      have hfar : 3 * r < ‖c.relPos t s z z'‖ := not_le.1 hsS
      have h0 : Q ((c.pathAt t s z).1 - (c.pathAt t s z').1) = 0 :=
        hQ0 _ (by show 2 * r < ‖c.relPos t s z z'‖; linarith)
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
  have hV : (volume (S ∩ Set.Ioc 0 l)).toReal = visitTimeR c (3 * r) l t z z' := rfl
  rw [hV] at hP hB
  set V := visitTimeR c (3 * r) l t z z' with hVdef
  have eP : |c.primPUncQ Q N l t z z'| =
      (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..l, (1 - s / l) * h s‖ := by
    unfold AvgCtx.primPUncQ
    rw [abs_mul, abs_of_pos (inv_pos.2 hNpos), Real.norm_eq_abs]
  have eB : l * |c.primBUncQ Q N l t z z'| =
      (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..l, h s‖ := by
    unfold AvgCtx.primBUncQ
    rw [abs_mul, abs_of_pos (inv_pos.2 (mul_pos hNpos hl0)), Real.norm_eq_abs]
    field_simp
    rfl
  rw [eP, eB]
  calc (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..l, (1 - s / l) * h s‖ + (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..l, h s‖
      ≤ (N : ℝ)⁻¹ * (M * V) + (N : ℝ)⁻¹ * (M * V) := by gcongr
    _ = _ := by rw [hM]; ring

/-- Anchored short-primitive increment bounds before estimating the actual duration. With
`W = O(Λ |u|)`, the spatial derivative and the velocity derivative both retain
the speed in the term from differentiating the kernel, not in the score derivative. -/
theorem shortAvg_uncentred_shell_lip {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t l L Λ AQ LQ r W : ℝ} {N : ℕ} (hN : 1 ≤ N) (hL : 0 ≤ L) (hl0 : 0 < l)
    (hk : (L + 1) * 3 * l ≤ 1 / 32)
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ x y : Pos,
      ‖selfField c.ω c.f (t + s) x - selfField c.ω c.f (t + s) y‖ ≤ L * ‖x - y‖)
    (hΛ0 : 0 ≤ Λ)
    (hψl : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ a b, ‖c.ψ (t + s) a - c.ψ (t + s) b‖ ≤ Λ * ‖a - b‖)
    (hψc : ∀ w, ContinuousOn (fun s => c.ψ (t + s) (c.pathAt t s w)) (Set.Icc 0 l))
    (hr0 : 0 < r) {Q : Pos → Pos} (hQc : Continuous Q) (_hAQ : 0 ≤ AQ)
    (hQb : ∀ x, ‖Q x‖ ≤ AQ / r ^ 2) (hQ0 : ∀ x, 2 * r < ‖x‖ → Q x = 0) (hLQ : 0 ≤ LQ)
    (hQl : ∀ x y, ‖Q x - Q y‖ ≤ LQ / r ^ 3 * ‖x - y‖) (z z' : Phase) (hW0 : 0 ≤ W)
    (hW : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖c.relPos t s z z'‖ ≤ 3 * r →
      ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤ W) :
    let V := visitTimeR c (3 * r) l t z z'
    (∀ x : Pos, ‖x - z.1‖ < r/2 →
      |c.primPUncQ Q N l t (x, z.2) z' - c.primPUncQ Q N l t z z'| ≤
      ((N : ℝ)⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ / r ^ 3) * V)) * ‖x - z.1‖) ∧
    (∀ v : Pos, ‖v - z.2‖ < r/2 →
      |c.primPUncQ Q N l t (z.1, v) z' - c.primPUncQ Q N l t z z'| ≤
      ((N : ℝ)⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ * l / r ^ 3) * V)) * ‖v - z.2‖) := by
  intro V
  have hl1 : l ≤ 1 := by nlinarith
  have hLl : L * l ≤ 1 / 2 := by nlinarith
  have hLl2 : L * l ^ 2 ≤ 1 / 4 := by
    have : L * l ^ 2 = (L * l) * l := by ring
    rw [this]
    have : 0 ≤ L * l := by positivity
    nlinarith
  constructor
  · intro x hx
    have hd0 : 0 ≤ ‖x - z.1‖ := norm_nonneg _
    have hp := fun s (hs : s ∈ Set.Icc (0 : ℝ) l) =>
      pathAt_sub_le_gen hchar hL hl0.le hLl hLl2 hLip (x, z.2) z hs
    have key := capsDiff_gen hchar hN hl0 hΛ0 hψl hψc hr0 hQc hQb hQ0 hLQ hQl z z' (x, z.2) hW0 hW
      (ρ := 2 * ‖x - z.1‖) (ρx := 2 * ‖x - z.1‖) (by linarith)
      (fun s hs => by simpa using (hp s hs).1)
      (fun s hs => by
        rw [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub]
        have h1 := (hp s hs).1
        have h2 := (hp s hs).2
        simp only [sub_self, norm_zero, mul_zero, add_zero, zero_add] at h1 h2
        exact ⟨h1, by linarith⟩)
    refine key.trans (le_of_eq ?_)
    ring
  · intro v hv
    have hd0 : 0 ≤ ‖v - z.2‖ := norm_nonneg _
    have hp := fun s (hs : s ∈ Set.Icc (0 : ℝ) l) =>
      pathAt_sub_le_gen hchar hL hl0.le hLl hLl2 hLip (z.1, v) z hs
    have hld : l * ‖v - z.2‖ ≤ ‖v - z.2‖ := mul_le_of_le_one_left hd0 hl1
    have key := capsDiff_gen hchar hN hl0 hΛ0 hψl hψc hr0 hQc hQb hQ0 hLQ hQl z z' (z.1, v) hW0 hW
      (ρ := 2 * ‖v - z.2‖) (ρx := 2 * (l * ‖v - z.2‖)) (by linarith)
      (fun s hs => by simpa using (hp s hs).1)
      (fun s hs => by
        rw [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub]
        have h1 := (hp s hs).1
        have h2 := (hp s hs).2
        simp only [sub_self, norm_zero, zero_add] at h1 h2
        exact ⟨by linarith, by linarith⟩)
    refine key.trans (le_of_eq ?_)
    ring

/-- The moderate-speed shell envelope in the actual long-paper environment.
The cost is proportional to the characteristic visit time, before replacing that time
by a translated actual-tube duration. The two anchored increment bounds include the centring cost and
permit summing before applying the totalized gradients. -/
theorem shortAvg_speed_shell : CapShell fun N σ C e t l k z z' =>
    let r := shellScaleLong e.β N k
    let u := ‖z.2 - z'.2‖
    let V := visitTimeR e.ctx (3 * r) l t z z'
    r ≤ u →
      (|e.ctx.primBUncQ (e.shellKernelLong N k) N l t z z'| ≤
        C * lScale N ^ σ * (u / ((N : ℝ)*l*r^2)) * V) ∧
      (∀ x : Pos, ‖x - z.1‖ < r/2 →
        |e.ctx.primPQ (e.shellKernelLong N k) N l t (x,z.2) z' -
          e.ctx.primPQ (e.shellKernelLong N k) N l t z z'| ≤
        (C * lScale N ^ σ * ((1/r^2 + u/r^3)/(N : ℝ)) * V +
          C * lScale N ^ σ * (l*r/(N : ℝ))) * ‖x - z.1‖) ∧
      (∀ v : Pos, ‖v - z.2‖ < r/2 →
        |e.ctx.primPQ (e.shellKernelLong N k) N l t (z.1,v) z' -
          e.ctx.primPQ (e.shellKernelLong N k) N l t z z'| ≤
        (C * lScale N ^ σ * ((1/r^2 + l*u/r^3)/(N : ℝ)) * V +
          C * lScale N ^ σ * (l*r/(N : ℝ))) * ‖v - z.2‖) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, hL0, hK0, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨Cp, hCp0, hCp⟩ := capAux_projSecond_lip hD.datum.n_gt (K := K)
  obtain ⟨LQ, hLQ0, hLQ⟩ := shellKernelLong_lipschitz hD.profile C₀
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1
    (δ := 1 / (96 * (L + 1))) (by positivity)
  refine ⟨(4 * (|C₀| + 1) + LQ) * (4 * (24 * (L + 1) + 2) + 2 + 2*Cp) * |Cs (σ / 42)|, max N₄ 2, ?_⟩
  intro f φ N Kε ob hS hN t ht l hl k hk z z'
  obtain ⟨hsh, hgK, hgfd, hgC2, hgpos, hprob, hsc, hdiff, hgc⟩ := henv f φ N Kε ob hS
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN1 : 1 ≤ N := by have := (le_max_right _ _).trans hN; omega
  obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hτδ := hN₄ N ((le_max_left _ _).trans hN)
  have hk' : (L + 1) * 3 * l ≤ 1 / 32 := by
    have h1 : l ≤ 1 / (96 * (L + 1)) := hlτ.trans hτδ
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith
  have hl1 : l < 1 := by nlinarith
  have hsmem : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hsmem' : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Ioo (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hb := fun s hs => capAux_score_bounds (hsc (σ / 42) (by positivity) (t + s) (hsmem s hs))
  have hψb : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ w, ‖e.vctx.ψ (t + s) w‖ ≤ |Cs (σ / 42)| * lScale N ^ σ :=
    fun s hs w => (hb s hs w).1
  have hψl : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ a b, ‖e.vctx.ψ (t + s) a - e.vctx.ψ (t + s) b‖ ≤
      |Cs (σ / 42)| * lScale N ^ σ * ‖a - b‖ := fun s hs a b =>
    capAux_score_lip (fun w => hdiff _ (hsmem' s hs) w) (fun w => (hb s hs w).2) a b
  have hψc := cap_continuousOn_psi_path (c := e.vctx) hsh.vctx.char
    (fun τ hτ z => (hdiff τ hτ z).continuousAt) ht hl1
  have hr0 := shellScaleLong_pos β hN1 k
  have hr4τ := shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1 hk
  have hr1 : shellScaleLong β N k ≤ 1 := by
    have h1 : 4 * tauLong β κ N ≤ 4 * (1 / (96 * (L + 1))) := by linarith
    have h2 : 4 * (1 / (96 * (L + 1))) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; nlinarith
    linarith
  have hQshell := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k
  have hQl := hLQ e rfl hD.ω_mem N hN1 hS.kernel k hr4τ
  have hQb : ∀ x, ‖e.shellKernelLong N k x‖ ≤ 4 * (|C₀| + 1) / shellScaleLong β N k ^ 2 := by
    intro x
    by_cases hx : ‖x‖ ≤ 2 * shellScaleLong β N k
    · exact (hQshell x).1 hx
    · rw [(hQshell x).2 (not_le.1 hx), norm_zero]; positivity
  have hQc := cap_continuous_of_lip (by positivity) hQl
  intro r' u' V' hru
  let Λ := |Cs (σ / 42)| * lScale N ^ σ
  let AQ := 4 * (|C₀| + 1)
  let A := 24 * (L + 1) + 2
  let r := shellScaleLong β N k
  let u := ‖z.2 - z'.2‖
  let V := visitTimeR e.ctx (3*r) l t z z'
  have hu : 0 ≤ u := norm_nonneg _
  have hΛ : 0 ≤ Λ := mul_nonneg (abs_nonneg _) (capAux_lScale_rpow_nonneg N σ)
  have hAQ : 0 ≤ AQ := by dsimp [AQ]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hψb' : ∀ τ ∈ Set.Icc (-1 : ℝ) (T+1), ∀ z, ‖e.ctx.ψ τ z‖ ≤ Λ := fun τ hτ z =>
    (capAux_score_bounds (hsc (σ / 42) (by positivity) τ hτ) z).1
  have hpc : ∀ w, Continuous fun s => e.ctx.pathAt t s w := fun w =>
    capAux_continuous_path (c := e.vctx) hsh.vctx.char t w
  have iU : ∀ w, IntervalIntegrable (fun s => e.ctx.Ukernel (e.shellKernelLong N k) (t + s)
      (e.ctx.pathAt t s w) (e.ctx.pathAt t s z')) MeasureTheory.volume 0 l := fun w =>
    capAux_intervalIntegrable_Ukernel (c := e.ctx) hpc hgc
      (fun τ hτ z => (hgpos τ hτ z).le) hprob (fun τ hτ z => (hdiff τ hτ z).continuousAt) hψb' ht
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
      (e.ctx.ψ (t + s)) Λ hd'.continuous (hψb' _ hmem) (hψl s hs') (e.shellKernelLong N k) AQ r
      hr0 hAQ hQc hQb (fun x hx => (hQshell x).2 hx) (e.ctx.pathAt t s w) (e.ctx.pathAt t s z)
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left (hp s hs') (by positivity)
  have hW : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖e.sctx.relPos t s z z'‖ ≤ 3 * r →
      ‖e.vctx.ψ (t + s) (e.vctx.pathAt t s z) -
        e.vctx.ψ (t + s) (e.vctx.pathAt t s z')‖ ≤ 2*Λ*A*u :=
    shortAvg_score_on_visit (c := e.vctx) hsh.vctx.char hL0 hl0 hk'
      (fun s hs x y => hsh.vctx.lip _ (hsmem s hs) x y) hΛ hψb hψl hr0 z z' hru
  have hW0 : 0 ≤ 2*Λ*A*u := by positivity
  have hB := shortAvg_uncentred_shell (c := e.vctx) hsh.vctx.char hN1 hl0 hr0 hW0 hQb
    (fun x hx => (hQshell x).2 hx) z z' hW
  obtain ⟨hX, hU⟩ := shortAvg_uncentred_shell_lip (c := e.vctx) hsh.vctx.char hN1 hL0 hl0 hk'
    (fun s hs x y => hsh.vctx.lip _ (hsmem s hs) x y) hΛ hψl hψc hr0 hQc hAQ hQb
    (fun x hx => (hQshell x).2 hx) hLQ0 hQl z z' hW0 hW
  have hB' : |e.ctx.primBUncQ (e.shellKernelLong N k) N l t z z'| ≤
      (4*A*AQ) * Λ * (u / ((N : ℝ)*l*r^2)) * V := by
    have hh := (le_add_of_nonneg_left (abs_nonneg (e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z'))).trans hB
    rw [← le_div_iff₀' hl0] at hh
    refine hh.trans_eq ?_
    change ((N : ℝ)⁻¹ * (2 * (2*Λ*A*u) * AQ / r^2 * V)) / l = _
    field_simp
    <;> ring
  let D := (AQ+LQ)*(4*A+2+2*Cp)
  have hc : 0 ≤ AQ+LQ := add_nonneg hAQ hLQ0
  have hC1 : 4*A*AQ ≤ D := by dsimp [D]; nlinarith [mul_nonneg hA hLQ0, mul_nonneg hc hCp0]
  have hC2 : 2*AQ ≤ D := by
    dsimp [D]; nlinarith [mul_nonneg hA hAQ, mul_nonneg hA hLQ0, mul_nonneg hc hCp0]
  have hC3 : 4*A*LQ ≤ D := by dsimp [D]; nlinarith [mul_nonneg hA hAQ, mul_nonneg hc hCp0]
  have hC4 : 2*Cp*AQ ≤ D := by
    dsimp [D]; nlinarith [mul_nonneg hA hc, mul_nonneg hCp0 hLQ0]
  have comb (w : Phase) (d : ℝ) (hd : 0 ≤ d)
      (hp : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖e.ctx.pathAt t s w - e.ctx.pathAt t s z‖ ≤ 2*d) :
      |e.ctx.primPQ (e.shellKernelLong N k) N l t w z' - e.ctx.primPQ (e.shellKernelLong N k) N l t z z'| ≤
        |e.ctx.primPUncQ (e.shellKernelLong N k) N l t w z' - e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z'| +
          (D*Λ*(l*r/(N : ℝ)))*d := by
    have H := hLipD w (2*d) hp
    have e₁ : e.ctx.primPQ (e.shellKernelLong N k) N l t w z' -
        e.ctx.primPQ (e.shellKernelLong N k) N l t z z' =
      (e.ctx.primPUncQ (e.shellKernelLong N k) N l t w z' -
        e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z') +
      ((e.ctx.primPQ (e.shellKernelLong N k) N l t w z' -
        e.ctx.primPUncQ (e.shellKernelLong N k) N l t w z') -
      (e.ctx.primPQ (e.shellKernelLong N k) N l t z z' -
        e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z')) := by ring
    rw [e₁]
    refine (abs_add_le _ _).trans (add_le_add le_rfl (H.trans ?_))
    change Cp * Λ * AQ * r * (2*d) * l / (N : ℝ) ≤ _
    calc _ = (2*Cp*AQ)*Λ*(l*r/(N : ℝ))*d := by ring
      _ ≤ _ := by gcongr
  have coeff (Q : ℝ) (hQ' : 0 ≤ Q) :
      (N : ℝ)⁻¹ * (2 * (Λ * AQ / r ^ 2 + (2*Λ*A*Q) * LQ / r ^ 3) * V) ≤
      D*Λ*((1/r^2 + Q/r^3)/(N : ℝ))*V := by
    calc _ = (2*AQ * (1/r^2) + 4*A*LQ * (Q/r^3)) * (Λ/ (N : ℝ)) * V := by ring
      _ ≤ (D * (1/r^2) + D * (Q/r^3)) * (Λ/ (N : ℝ)) * V := by gcongr
      _ = _ := by ring
  have hLl : L*l ≤ 1/2 := by nlinarith
  have hLl2 : L*l^2 ≤ 1/4 := by
    have : L*l^2 = (L*l)*l := by ring
    rw [this]
    have : 0 ≤ L*l := by positivity
    nlinarith
  have coeff_eq : ((4 * (|C₀| + 1) + LQ) * (4 * (24 * (L + 1) + 2) + 2 + 2*Cp) *
      |Cs (σ / 42)|) * lScale N ^ σ = D*Λ := by
    dsimp [D,AQ,A,Λ]
    ring
  rw [coeff_eq]
  refine ⟨hB'.trans (by
    change _ ≤ D*Λ*(u / ((N : ℝ)*l*r^2))*V
    gcongr), ?_, ?_⟩
  · intro x hx
    let d := ‖x-z.1‖
    have hd : 0 ≤ d := norm_nonneg _
    have hlip := comb (x,z.2) d hd (fun s hs => by
      obtain ⟨h1,h2⟩ := pathAt_sub_le_gen (c := e.vctx) hsh.vctx.char hL0 hl0.le hLl hLl2
        (fun s hs x y => hsh.vctx.lip _ (hsmem s hs) x y) (x,z.2) z hs
      simp only [sub_self,norm_zero,mul_zero,add_zero,zero_add] at h1 h2
      rw [norm_prod_le_iff,Prod.fst_sub,Prod.snd_sub]
      have h2' : ‖(e.ctx.pathAt t s (x,z.2)).2 - (e.ctx.pathAt t s z).2‖ ≤ d := h2
      exact ⟨h1, h2'.trans (by linarith)⟩)
    refine hlip.trans ?_
    have h := (hX x hx).trans (mul_le_mul_of_nonneg_right (coeff u hu) hd)
    exact (add_le_add h (le_refl (D*Λ*(l*r/(N : ℝ))*d))).trans_eq (by
      change _ = (D*Λ*((1/r^2 + u/r^3)/(N : ℝ))*V + D*Λ*(l*r/(N : ℝ)))*d
      ring)
  · intro v hv
    let d := ‖v-z.2‖
    have hd : 0 ≤ d := norm_nonneg _
    have hld : l*d ≤ d := mul_le_of_le_one_left hd hl1.le
    have hlip := comb (z.1,v) d hd (fun s hs => by
      obtain ⟨h1,h2⟩ := pathAt_sub_le_gen (c := e.vctx) hsh.vctx.char hL0 hl0.le hLl hLl2
        (fun s hs x y => hsh.vctx.lip _ (hsmem s hs) x y) (z.1,v) z hs
      simp only [sub_self,norm_zero,zero_add] at h1 h2
      rw [norm_prod_le_iff,Prod.fst_sub,Prod.snd_sub]
      have h1' : ‖(e.ctx.pathAt t s (z.1,v)).1 - (e.ctx.pathAt t s z).1‖ ≤ 2*(l*d) := h1
      have h2' : ‖(e.ctx.pathAt t s (z.1,v)).2 - (e.ctx.pathAt t s z).2‖ ≤ d+l*d := h2
      exact ⟨h1'.trans (by linarith), h2'.trans (by linarith)⟩)
    refine hlip.trans ?_
    have hcv : (N : ℝ)⁻¹ * (2*(Λ*AQ/r^2 + (2*Λ*A*u)*LQ*l/r^3)*V) ≤
        D*Λ*((1/r^2 + l*u/r^3)/(N : ℝ))*V := by
      convert coeff (l*u) (by positivity) using 1 <;> ring
    have h := (hU v hv).trans (mul_le_mul_of_nonneg_right hcv hd)
    exact (add_le_add h (le_refl (D*Λ*(l*r/(N : ℝ))*d))).trans_eq (by
      change _ = (D*Λ*((1/r^2 + l*u/r^3)/(N : ℝ))*V + D*Λ*(l*r/(N : ℝ)))*d
      ring)

end CoulombCutoff
