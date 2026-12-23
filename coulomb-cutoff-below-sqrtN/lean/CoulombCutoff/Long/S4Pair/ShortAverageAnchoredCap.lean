module

public import CoulombCutoff.Long.S4Pair.Cap

/-! The uncentred primitive admits a single anchored increment envelope
with both visit-time and speed-gain estimates. -/

@[expose] public section

namespace CoulombCutoff
open MeasureTheory

theorem shortAvg_anchored_gen {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t l L Λ AQ LQ r : ℝ} {N : ℕ} (hN : 1 ≤ N) (hL : 0 ≤ L) (hl0 : 0 < l)
    (hk : (L + 1) * 3 * l ≤ 1 / 32)
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ x y : Pos,
      ‖selfField c.ω c.f (t + s) x - selfField c.ω c.f (t + s) y‖ ≤ L * ‖x - y‖)
    (hΛ0 : 0 ≤ Λ) (hψb : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ w, ‖c.ψ (t + s) w‖ ≤ Λ)
    (hψl : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ a b, ‖c.ψ (t + s) a - c.ψ (t + s) b‖ ≤ Λ * ‖a - b‖)
    (hψc : ∀ w, ContinuousOn (fun s => c.ψ (t + s) (c.pathAt t s w)) (Set.Icc 0 l))
    (hr0 : 0 < r) (hr1 : r ≤ 1) {Q : Pos → Pos} (hQc : Continuous Q) (hAQ : 0 ≤ AQ)
    (hQb : ∀ x, ‖Q x‖ ≤ AQ / r ^ 2) (hQ0 : ∀ x, 2 * r < ‖x‖ → Q x = 0) (hLQ : 0 ≤ LQ)
    (hQl : ∀ x y, ‖Q x - Q y‖ ≤ LQ / r ^ 3 * ‖x - y‖) (z z' : Phase) :
    ∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧
      (∀ x : Pos, ‖x-z.1‖ < r/2 →
        |c.primPUncQ Q N l t (x,z.2) z' - c.primPUncQ Q N l t z z'| ≤ X * ‖x-z.1‖) ∧
      (∀ v : Pos, ‖v-z.2‖ < r/2 →
        |c.primPUncQ Q N l t (z.1,v) z' - c.primPUncQ Q N l t z z'| ≤ Y * ‖v-z.2‖) ∧
      (X + l⁻¹ * Y ≤ 16 * (24 * (L + 1) + 2) ^ 2 * (AQ + LQ) * Λ / (N * r ^ 2)) ∧
      (r ≤ 2 * l → X + l⁻¹ * Y ≤
        16 * (24 * (L + 1) + 2) ^ 2 * (AQ + LQ) * Λ /
          (N * r ^ 2 * angleBr (z.2 - z'.2))) ∧
      X ≤ (N : ℝ)⁻¹ * (2 * (Λ * AQ + 2 * Λ * LQ) / r ^ 3 * visitTimeR c (3*r) l t z z') ∧
      Y ≤ (N : ℝ)⁻¹ * (2 * (Λ * AQ + 2 * Λ * LQ) * (r+l) / r ^ 3 *
        visitTimeR c (3*r) l t z z') := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hl1 : l ≤ 1 := by nlinarith
  have hLl : L * l ≤ 1 / 2 := by nlinarith
  have hLl2 : L * l ^ 2 ≤ 1 / 4 := by
    have : L * l ^ 2 = (L * l) * l := by ring
    rw [this]
    have : 0 ≤ L * l := by positivity
    nlinarith
  set u := ‖z.2 - z'.2‖ with hu
  set A := 24 * (L + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  set V := visitTimeR c (3 * r) l t z z' with hV
  obtain ⟨hV0, hVl, hVu⟩ := visitTimeR_bounds hchar hL hl0 hk hLip hr0 z z'
  set W := min (2 * Λ) (Λ * (A + 2) * (r + u)) with hWdef
  have hW0 : 0 ≤ W := le_min (by positivity) (by positivity)
  have hW := fun s hs hsS => capAux_psi_visit hchar hL hl0 hk hLip hΛ0 hψb hψl hr0 z z' s hs hsS
  have hr2 : 0 < r / 2 := half_pos hr0
  let X := (N : ℝ)⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ / r ^ 3) * V)
  let Y := (N : ℝ)⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ * l / r ^ 3) * V)
  have gX (x : Pos) (hx : ‖x-z.1‖ < r/2) :
      |c.primPUncQ Q N l t (x,z.2) z' - c.primPUncQ Q N l t z z'| ≤ X * ‖x-z.1‖ := by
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
    dsimp [X]
    ring
  have gV (v : Pos) (hv : ‖v-z.2‖ < r/2) :
      |c.primPUncQ Q N l t (z.1,v) z' - c.primPUncQ Q N l t z z'| ≤ Y * ‖v-z.2‖ := by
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
    dsimp [Y]
    ring
  have hU1 := one_le_angleBr (z.2 - z'.2)
  have hh := capGrad_arith hNpos hΛ0 hAQ hLQ hA0 hr0 hr1 hl0 hl1 hU1
    (fun h => angleBr_le_two h) (fun h => angleBr_le_two_mul h) hV0 hVl hVu hW0
    (min_le_left _ _) (min_le_right _ _) (X := X) (Y := Y) le_rfl le_rfl
  have hW' : W ≤ 2*Λ := min_le_left _ _
  refine ⟨X, Y, by dsimp [X]; positivity, by dsimp [Y]; positivity, gX, gV, hh.1, hh.2, ?_, ?_⟩
  · have hr' : Λ * AQ * r ≤ Λ * AQ := mul_le_of_le_one_right (by positivity) hr1
    have h1 : Λ * AQ * r + W * LQ ≤ Λ * AQ + 2*Λ*LQ :=
      add_le_add hr' (mul_le_mul_of_nonneg_right hW' hLQ)
    have hx : Λ * AQ / r^2 + W * LQ / r^3 = (Λ * AQ * r + W * LQ)/r^3 := by
      field_simp
    dsimp [X]
    rw [hx]
    calc _ ≤ (N : ℝ)⁻¹ * (2 * ((Λ * AQ + 2*Λ*LQ)/r^3) * V) := by gcongr
      _ = _ := by ring
  · have h1 : Λ * AQ * r + W * LQ * l ≤ (Λ * AQ + 2*Λ*LQ)*(r+l) := by
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW' hLQ) hl0.le
      have h3 : 0 ≤ Λ * AQ * l := by positivity
      have h4 : 0 ≤ 2*Λ*LQ*r := by positivity
      nlinarith
    have hy : Λ * AQ / r^2 + W * LQ * l / r^3 = (Λ * AQ * r + W * LQ * l)/r^3 := by
      field_simp
    dsimp [Y]
    rw [hy]
    calc _ ≤ (N : ℝ)⁻¹ * (2 * (((Λ * AQ + 2*Λ*LQ)*(r+l))/r^3) * V) := by gcongr
      _ = _ := by ring

/-- Far/high and slow regions can share a single anchored envelope without
summing totalized gradients of the individual shells. -/
theorem shortAvg_anchored_shell : CapShell fun N σ C e t l k z z' =>
    let r := shellScaleLong e.β N k
    let Q := e.shellKernelLong N k
    let P := fun a => e.ctx.primPUncQ Q N l t a z'
    let V := visitTimeR e.ctx (3*r) l t z z'
    0 ≤ C ∧ ∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧
      (∀ x : Pos, ‖x-z.1‖ < r/2 → |P (x,z.2) - P z| ≤ X * ‖x-z.1‖) ∧
      (∀ v : Pos, ‖v-z.2‖ < r/2 → |P (z.1,v) - P z| ≤ Y * ‖v-z.2‖) ∧
      (X + l⁻¹*Y ≤ C*lScale N ^ σ / (N*r^2)) ∧
      (r ≤ 2*l → X + l⁻¹*Y ≤ C*lScale N ^ σ / (N*r^2*angleBr (z.2-z'.2))) ∧
      X ≤ C*lScale N ^ σ*V/(N*r^3) ∧
      Y ≤ C*lScale N ^ σ*(r+l)*V/(N*r^3) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, hL0, hK0, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨LQ, hLQ0, hLQ⟩ := shellKernelLong_lipschitz hD.profile C₀
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1
    (δ := 1 / (96 * (L + 1))) (by positivity)
  let D := (4 * (|C₀| + 1) + LQ) * |Cs (σ / 42)|
  let S := 16 * (24 * (L + 1) + 2) ^ 2
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hS4 : 4 ≤ S := by
    dsimp [S]
    have h : 2 ≤ 24 * (L+1) + 2 := by nlinarith
    nlinarith
  refine ⟨S*D, max N₄ 2, ?_⟩
  intro f φ N Kε ob hS hN t ht l hl k hk z z'
  obtain ⟨hsh, -, -, -, -, -, hsc, hdiff, -⟩ := henv f φ N Kε ob hS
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
  have hQ := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k
  have hQl := hLQ e rfl hD.ω_mem N hN1 hS.kernel k hr4τ
  have hQb : ∀ x, ‖e.shellKernelLong N k x‖ ≤ 4 * (|C₀| + 1) / shellScaleLong β N k ^ 2 := by
    intro x
    by_cases hx : ‖x‖ ≤ 2 * shellScaleLong β N k
    · exact (hQ x).1 hx
    · rw [(hQ x).2 (not_le.1 hx), norm_zero]; positivity
  have hQc := cap_continuous_of_lip (by positivity) hQl
  obtain ⟨X, Y, hX0, hY0, hX, hY, hbase, hfast, hXv, hYv⟩ := shortAvg_anchored_gen (c := e.vctx) hsh.vctx.char hN1 hL0 hl0 hk'
    (fun s hs x y => hsh.vctx.lip _ (hsmem s hs) x y)
    (mul_nonneg (abs_nonneg _) (capAux_lScale_rpow_nonneg N σ)) hψb hψl hψc hr0 hr1 hQc
    (by positivity) hQb (fun x hx => (hQ x).2 hx) hLQ0 hQl z z'
  have hLσ : 0 ≤ lScale N ^ σ := capAux_lScale_rpow_nonneg N σ
  have hC0' : 0 ≤ S*D := mul_nonneg (by linarith) hD0
  have hsmall : 2 * (|Cs (σ / 42)| * lScale N ^ σ * (4 * (|C₀| + 1)) +
          2 * (|Cs (σ / 42)| * lScale N ^ σ) * LQ) ≤ (S*D)*lScale N ^ σ := by
    calc _ ≤ 4 * (D*lScale N ^ σ) := by
          dsimp [D]
          have hp : 0 ≤ |Cs (σ / 42)| * lScale N ^ σ * (4*(|C₀|+1)) := by positivity
          nlinarith
      _ ≤ _ := by
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_right hS4 (mul_nonneg hD0 hLσ))
  have hV0 : 0 ≤ visitTimeR e.vctx (3 * shellScaleLong β N k) l t z z' :=
    ENNReal.toReal_nonneg
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨hC0', X, Y, hX0, hY0, hX, hY, hbase.trans (le_of_eq ?_),
    fun h => (hfast h).trans (le_of_eq ?_), ?_, ?_⟩
  · dsimp [S,D]
    ring
  · dsimp [S,D]
    ring
  · let r := shellScaleLong β N k
    let V := visitTimeR e.vctx (3*r) l t z z'
    change X ≤ (S*D)*lScale N ^ σ * V/((N : ℝ)*r^3)
    refine hXv.trans ?_
    calc _ ≤ (N : ℝ)⁻¹ * (((S*D)*lScale N ^ σ) / r ^ 3 * V) := by gcongr
      _ = _ := by
        have hr : r ≠ 0 := hr0.ne'
        field_simp [hr, hn0.ne'] <;> ring
  · let r := shellScaleLong β N k
    let V := visitTimeR e.vctx (3*r) l t z z'
    change Y ≤ (S*D)*lScale N ^ σ*(r+l)*V/((N : ℝ)*r^3)
    refine hYv.trans ?_
    calc _ ≤ (N : ℝ)⁻¹ * (((S*D)*lScale N ^ σ) * (r+l) / r ^ 3 * V) := by gcongr
      _ = _ := by
        have hr : r ≠ 0 := hr0.ne'
        field_simp [hr, hn0.ne'] <;> ring

end CoulombCutoff
