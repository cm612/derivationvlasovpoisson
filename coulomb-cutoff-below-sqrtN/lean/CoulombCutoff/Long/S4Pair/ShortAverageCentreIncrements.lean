module

public import CoulombCutoff.Long.S4Pair.Cap
public import CoulombCutoff.Long.S4Pair.RowgAux
public import CoulombCutoff.Long.S4Pair.ShortAverageDeterministic

/-! The Lipschitz increment of a shell's one-body centring term. No
differentiability of individual shell primitives is needed. -/

@[expose] public section

namespace CoulombCutoff
open MeasureTheory

theorem shortAvg_centre_increments : CapShell fun N σ C e t l k z z' =>
    let r := shellScaleLong e.β N k
    let Q := e.shellKernelLong N k
    let D := fun w => e.ctx.primPQ Q N l t w z' - e.ctx.primPUncQ Q N l t w z'
    (∀ x : Pos, |D (x, z.2) - D z| ≤ C * lScale N ^ σ * l * r / N * ‖x-z.1‖) ∧
    (∀ v : Pos, |D (z.1, v) - D z| ≤ C * lScale N ^ σ * l * r / N * ‖v-z.2‖) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, hL0, hK0, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨Cp, hCp0, hCp⟩ := capAux_projSecond_lip hD.datum.n_gt (K := K)
  obtain ⟨LQ, hLQ0, hLQ⟩ := shellKernelLong_lipschitz hD.profile C₀
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1
    (δ := 1 / (96 * (L + 1))) (by positivity)
  refine ⟨2 * Cp * |Cs (σ / 42)| * (4 * (|C₀| + 1)), max N₄ 2, ?_⟩
  intro f φ N Kε ob hS hN t ht l hl k hk z z'
  obtain ⟨hsh, hgK, hgfd, hgC2, hgpos, hprob, hsc, hdiff, hgc⟩ := henv f φ N Kε ob hS
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN1 : 1 ≤ N := by have := (le_max_right _ _).trans hN; omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hk' : (L + 1) * 3 * l ≤ 1 / 32 := by
    have h1 : l ≤ 1 / (96 * (L + 1)) := hlτ.trans (hN₄ N ((le_max_left _ _).trans hN))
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
  set r := shellScaleLong β N k with hr
  have hr0 : 0 < r := shellScaleLong_pos β hN1 k
  set AQ := 4 * (|C₀| + 1) with hAQ
  have hAQ0 : 0 ≤ AQ := by positivity
  have hQk := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k
  have hQb : ∀ x, ‖e.shellKernelLong N k x‖ ≤ AQ / r ^ 2 := by
    intro x
    by_cases hx : ‖x‖ ≤ 2 * r
    · exact (hQk x).1 hx
    · rw [(hQk x).2 (not_le.1 hx), norm_zero]; positivity
  have hQ0 : ∀ x, 2 * r < ‖x‖ → e.shellKernelLong N k x = 0 := fun x hx => (hQk x).2 hx
  have hQc := cap_continuous_of_lip (by positivity)
    (hLQ e rfl hD.ω_mem N hN1 hS.kernel k (shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1 hk))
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
    have hb := capAux_score_bounds (hsc (σ / 42) (by positivity) (t + s) hmem)
    have hψl : ∀ a b, ‖e.ctx.ψ (t + s) a - e.ctx.ψ (t + s) b‖ ≤ Λ * ‖a - b‖ := fun a b =>
      capAux_score_lip (fun w => hdiff _ (hsmem' s hs') w) (fun w => (hb w).2) a b
    have := hCp e.g (t + s) (hgK _ hmem) (hgfd _ hmem)
      ((hgC2 _ hmem).differentiable (by norm_num)) (fun w => (hgpos _ hmem w).le) (hprob _ hmem)
      (e.ctx.ψ (t + s)) Λ hd'.continuous (hψb _ hmem) hψl (e.shellKernelLong N k) AQ r hr0
      hAQ0 hQc hQb hQ0 (e.ctx.pathAt t s w) (e.ctx.pathAt t s z)
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left (hp s hs') (by positivity)
  -- the `x`-direction
  have gX (x : Pos) :
      |(e.ctx.primPQ (e.shellKernelLong N k) N l t (x, z.2) z' -
          e.ctx.primPUncQ (e.shellKernelLong N k) N l t (x, z.2) z') -
        (e.ctx.primPQ (e.shellKernelLong N k) N l t z z' -
          e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z')| ≤
        2 * Cp * Λ * AQ * r * l / N * ‖x - z.1‖ := by
    have hp : ∀ s ∈ Set.Icc (0 : ℝ) l,
        ‖e.ctx.pathAt t s (x, z.2) - e.ctx.pathAt t s z‖ ≤ 2 * ‖x - z.1‖ := by
      intro s hs
      obtain ⟨h1, h2⟩ := pathAt_sub_le_gen (c := e.vctx) hsh.vctx.char hL0 hl0.le hLl hLl2
        (fun s hs x y => hsh.vctx.lip _ (hsmem s hs) x y) (x, z.2) z hs
      simp only [sub_self, norm_zero, mul_zero, add_zero, zero_add] at h1 h2
      have h2' : ‖(e.ctx.pathAt t s (x, z.2)).2 - (e.ctx.pathAt t s z).2‖ ≤ ‖x - z.1‖ := h2
      rw [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub]
      exact ⟨h1, by linarith [norm_nonneg (x - z.1)]⟩
    refine (hLipD (x, z.2) _ hp).trans (le_of_eq ?_)
    ring
  -- the `v`-direction
  have gV (v : Pos) :
      |(e.ctx.primPQ (e.shellKernelLong N k) N l t (z.1, v) z' -
          e.ctx.primPUncQ (e.shellKernelLong N k) N l t (z.1, v) z') -
        (e.ctx.primPQ (e.shellKernelLong N k) N l t z z' -
          e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z')| ≤
        2 * Cp * Λ * AQ * r * l / N * ‖v - z.2‖ := by
    have hp : ∀ s ∈ Set.Icc (0 : ℝ) l,
        ‖e.ctx.pathAt t s (z.1, v) - e.ctx.pathAt t s z‖ ≤ 2 * ‖v - z.2‖ := by
      intro s hs
      obtain ⟨h1, h2⟩ := pathAt_sub_le_gen (c := e.vctx) hsh.vctx.char hL0 hl0.le hLl hLl2
        (fun s hs x y => hsh.vctx.lip _ (hsmem s hs) x y) (z.1, v) z hs
      simp only [sub_self, norm_zero, zero_add] at h1 h2
      have hld : l * ‖v - z.2‖ ≤ ‖v - z.2‖ := mul_le_of_le_one_left (norm_nonneg _) hl1.le
      have h1' : ‖(e.ctx.pathAt t s (z.1, v)).1 - (e.ctx.pathAt t s z).1‖ ≤ 2 * (l * ‖v - z.2‖) :=
        h1
      have h2' : ‖(e.ctx.pathAt t s (z.1, v)).2 - (e.ctx.pathAt t s z).2‖ ≤
          ‖v - z.2‖ + l * ‖v - z.2‖ := h2
      rw [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub]
      exact ⟨by linarith, by linarith⟩
    refine (hLipD (z.1, v) _ hp).trans (le_of_eq ?_)
    ring
  constructor
  · intro x
    refine (gX x).trans (le_of_eq ?_)
    rw [hΛ]
    ring
  · intro v
    refine (gV v).trans (le_of_eq ?_)
    rw [hΛ]
    ring

/-- The one-body part can be charged with a constant complete graph,
because the sum of the shell radii costs only the outer cutoff. -/
theorem shortAvg_centre_sum {β κ C : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hβ : β ∈ Set.Icc (1/2 : ℝ) (14/25)) (hκ : κ ∈ Set.Ioo (0 : ℝ) (1/100000))
    (hC : 0 ≤ C) (G : Finset (Fin N)) (cost : ℕ → Fin N → Fin N → ℝ)
    (hcost : ∀ k ≤ shellCountLong β κ N, ∀ i j, cost k i j ≤ C * shellScaleLong β N k / N) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, if i ∈ G ∧ j ∈ G then 0 else
      ∑ k ∈ Finset.range (shellCountLong β κ N+1), cost k i j) ≤
        16 * C * tauLong β κ N * (Gᶜ.card : ℝ) := by
  classical
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ := capAux_tauLong_pos β κ hN
  let F := Finset.range (shellCountLong β κ N+1)
  have hpair (i j : Fin N) : ∑ k ∈ F, cost k i j ≤ 8*C*tauLong β κ N/N := by
    calc _ ≤ ∑ k ∈ F, C * shellScaleLong β N k / N :=
          Finset.sum_le_sum fun k hk => hcost k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) i j
      _ = C * (∑ k ∈ F, shellScaleLong β N k) / N := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ _ := by
        rw [show 8*C*tauLong β κ N = C * (8*tauLong β κ N) by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (shellScaleLong_sum_le hβ hκ hN) hC) hn.le
  have hrow (i : Fin N) : ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) ≤ N := by
    simpa using (show ((Finset.univ.erase i).card : ℝ) ≤ N by
      exact_mod_cast ((Finset.card_le_card (Finset.erase_subset i Finset.univ)).trans_eq
        (by simp : (Finset.univ : Finset (Fin N)).card = N)))
  refine (shortAvg_graph_omitted G (fun _ _ => 1) hn.le
    (by positivity : 0 ≤ 8*C*tauLong β κ N/N) (fun _ _ => by norm_num)
    (fun _ _ => rfl) hrow (fun i j => ∑ k ∈ F, cost k i j)
    (fun i j _ => by simpa using hpair i j)).trans_eq ?_
  field_simp
  <;> ring

end CoulombCutoff
