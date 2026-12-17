module

public import CoulombCutoff.Long.S6Visits.Parameters
public import CoulombCutoff.Long.S6Visits.SumProb
public import CoulombCutoff.Long.S2Law.Transfer
public import CoulombCutoff.Long.S2Law.Deduction

/-!
# The union bound along the flow (rev3 §6.1, auxiliary)

Auxiliary file for `pair_count_sum_union` and `extra_count_sum_union` (rev3 L2113-2126; node B.6.5):
the part of the proof that is common to both, namely the combination of Theorem 1 relative to `g`
(`long_deduction`, clause 1: `|log ratio| ≤ C p` on `[0, T]` outside probability `C N^{-D}`), the
transfer `eq:transfer` (`transfer_g`) at the `K ≲ N` deterministic start times, and the numerical
inequality `K e^{-p} ≲_D N^{-D}`.

Lean form: `visitUnion_numeric` is the elementary inequality (`1/H ≤ N²`, `p ≥ N^{1/11}`,
`y^q e^{-y} ≤ (2q)^q`); `visitUnion_core` takes the abstract exceptional sets `S_k` with
`μ_{t_k}^{⊗N}(S_k) ≤ e^{-(B+1) p}` and bounds the `initialLaw`-measure of `{Φ_{t_k} Z₀ ∈ S_k for
some k < K}`.  Theorem 1 relative to `g` is used through `long_deduction`, whose hypotheses
`LogCorrectionStatement`, `PathsStatement` (Propositions 5 and 6) are taken as arguments.

Main declarations: `visitUnion_numeric`, `visitUnion_core`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `y^q e^{-y} ≤ (2q)^q` for `y ≥ 0`, `q > 0` (auxiliary; B.6.5). -/
theorem visitUnion_pow_exp_le {q : ℝ} (hq : 0 < q) {y : ℝ} (hy : 0 ≤ y) :
    y ^ q * Real.exp (-y) ≤ (2 * q) ^ q := by
  have h2q : 0 < 2 * q := by positivity
  have h1 : y / (2 * q) ≤ Real.exp (y / (2 * q)) := by
    have := Real.add_one_le_exp (y / (2 * q)); linarith
  have h2 : (y / (2 * q)) ^ q ≤ Real.exp (y / 2) := by
    calc (y / (2 * q)) ^ q ≤ (Real.exp (y / (2 * q))) ^ q :=
          Real.rpow_le_rpow (by positivity) h1 hq.le
      _ = Real.exp (y / 2) := by
          rw [← Real.exp_mul]; congr 1; field_simp
  have h3 : y ^ q = (2 * q) ^ q * (y / (2 * q)) ^ q := by
    rw [← Real.mul_rpow h2q.le (by positivity)]; congr 1; field_simp
  rw [h3]
  have h4 : Real.exp (y / 2) * Real.exp (-y) ≤ 1 := by
    rw [← Real.exp_add]; apply Real.exp_le_one_iff.mpr; linarith
  have h5 : 0 ≤ (2 * q) ^ q := by positivity
  calc (2 * q) ^ q * (y / (2 * q)) ^ q * Real.exp (-y)
      ≤ (2 * q) ^ q * Real.exp (y / 2) * Real.exp (-y) := by gcongr
    _ = (2 * q) ^ q * (Real.exp (y / 2) * Real.exp (-y)) := by ring
    _ ≤ (2 * q) ^ q * 1 := by gcongr
    _ = _ := mul_one _

/-- `1 ≤ H N²` for `H = d_* ε/η` (auxiliary; B.6.5): from `d_* ≥ 1/N` and `η ≤ 1 ≤ N ε`. -/
theorem visitUnion_one_le_step {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N) : 1 ≤ visitStep β κ N * (N : ℝ) ^ 2 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hn0 _
  have hη : 0 < etaScale β N := Real.rpow_pos_of_pos (mul_pos hn0 hε) _
  have hη1 := visitPar_eta_le_one (by linarith [hβ.2] : β ≤ 1) hN
  have hNε : 1 ≤ (N : ℝ) * cutoffScale β N := by
    unfold cutoffScale
    have : (N : ℝ) * (N : ℝ) ^ (-β) = (N : ℝ) ^ (1 - β) := by
      rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]
    rw [this]
    exact Real.one_le_rpow hn (by linarith [hβ.2])
  have hd := visitPar_inv_le_dStar hβ hκ hN
  have hd0 : 0 < dStar β κ N := lt_of_lt_of_le (inv_pos.mpr hn0) hd
  unfold visitStep
  have h1 : etaScale β N ≤ (N : ℝ) * cutoffScale β N := hη1.trans hNε
  rw [div_mul_eq_mul_div, one_le_div hη]
  have h3 : (N : ℝ)⁻¹ * cutoffScale β N * (N : ℝ) ^ 2 ≤ dStar β κ N * cutoffScale β N * (N : ℝ) ^ 2 := by
    gcongr
  have h4 : (N : ℝ)⁻¹ * cutoffScale β N * (N : ℝ) ^ 2 = (N : ℝ) * cutoffScale β N := by
    field_simp
  linarith

/-- `p ≥ N^{1/11}` (auxiliary; B.6.5): `p = N^{α_β + 10κ/42}` with `α_β ≥ (4β-1)/11 ≥ 1/11`. -/
theorem visitUnion_p_ge {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (1 / 11 : ℝ) ≤ pLong β κ N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hα1 : (4 * β - 1) / 11 ≤ alphaBeta β := le_max_left _ _
  have hp : pLong β κ N = (N : ℝ) ^ (alphaBeta β + 10 * κ / 42) := by
    unfold pLong aExp
    rw [visitPar_L, visitPar_aZero]; congr 1; ring
  rw [hp]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hβ.1, hκ.1])

/-- **The numerical inequality of the union bound** (rev3 L2126, B.6.5): `K ≤ L/H` with `H ≥ N⁻²`
and `e^{-p} ≲ N^{-D-2}` (`p ≥ N^{1/11}`) give `K e^{-p} ≤ C_u N^{-D}` for all `N ≥ 2`. -/
theorem visitUnion_numeric {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) (D L : ℝ) (hL : 0 ≤ L) :
    ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ N : ℕ, 2 ≤ N → ∀ K : ℕ, (K : ℝ) ≤ L / visitStep β κ N →
      (K : ℝ) * Real.exp (-pLong β κ N) ≤ Cu * (N : ℝ) ^ (-D) := by
  set q : ℝ := 11 * (|D| + 2) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨L * (2 * q) ^ q, by positivity, fun N hN K hK => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hn0 : (0 : ℝ) < N := by linarith
  have hpb := visitPar_p_bounds hβ hκ hN1
  have hpg := visitUnion_p_ge hβ hκ hN1
  have hH := visitUnion_one_le_step hβ hκ.1 hN1
  have hH0 : 0 < visitStep β κ N := by
    have := visitPar_dStar β κ hN1
    unfold visitStep
    have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hn0 _
    have hη : 0 < etaScale β N := Real.rpow_pos_of_pos (mul_pos hn0 hε) _
    have hd : 0 < dStar β κ N := by rw [this]; exact Real.rpow_pos_of_pos hn0 _
    positivity
  have hK2 : (K : ℝ) ≤ L * (N : ℝ) ^ 2 := by
    refine hK.trans ?_
    rw [div_le_iff₀ hH0]
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * (visitStep β κ N * (N : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  have hp0 : 0 < pLong β κ N := lt_of_lt_of_le one_pos hpb.1
  -- `N^{D+2} ≤ p^q`
  have hNp : (N : ℝ) ^ (-D) ≥ 0 := by positivity
  have hD2 : (N : ℝ) ^ (D + 2) ≤ pLong β κ N ^ q := by
    calc (N : ℝ) ^ (D + 2) ≤ (N : ℝ) ^ (q / 11) := by
          apply Real.rpow_le_rpow_of_exponent_le hn
          rw [hq]; have := le_abs_self D; linarith
      _ = ((N : ℝ) ^ (1 / 11 : ℝ)) ^ q := by
          rw [← Real.rpow_mul hn0.le]; congr 1; ring
      _ ≤ pLong β κ N ^ q := Real.rpow_le_rpow (by positivity) hpg hq0.le
  have hexp := visitUnion_pow_exp_le hq0 hp0.le
  have hdec : (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ (D + 2) * (N : ℝ) ^ (-D) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_natCast]; congr 1; push_cast; ring
  calc (K : ℝ) * Real.exp (-pLong β κ N)
      ≤ (L * (N : ℝ) ^ 2) * Real.exp (-pLong β κ N) := by gcongr
    _ = L * ((N : ℝ) ^ (D + 2) * Real.exp (-pLong β κ N)) * (N : ℝ) ^ (-D) := by
        rw [hdec]; ring
    _ ≤ L * (pLong β κ N ^ q * Real.exp (-pLong β κ N)) * (N : ℝ) ^ (-D) := by gcongr
    _ ≤ L * (2 * q) ^ q * (N : ℝ) ^ (-D) := by gcongr

/-- **The union bound along the flow** (rev3 L2113-2126, R3.6.5; B.6.5): there are `B ≥ 0` and `C_p`
such that for any `K ≤ L/H` deterministic times `t_k ∈ [0, T]` and sets `S_k` of `μ_{t_k}^{⊗N}`-outer
measure `≤ e^{-(B+1) p}`, the set of `Z₀` with `Φ_{t_k} Z₀ ∈ S_k` for some `k < K` has
`initialLaw`-outer measure `≤ C_p N^{-D}` (`long_deduction` clause 1 for the event `|log ratio| ≤ B p`,
`transfer_g` at each `t_k`, union bound, `visitUnion_numeric`). -/
theorem visitUnion_core (hlog : LogCorrectionStatement) (hpaths : PathsStatement) :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D L : ℝ, 0 < D → 0 ≤ L → ∃ B : ℝ, 0 ≤ B ∧ ∃ Cp : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ K : ℕ, (K : ℝ) ≤ L / visitStep β κ N → ∀ t : ℕ → ℝ, (∀ k < K, t k ∈ Set.Icc (0 : ℝ) T) →
    ∀ S : ℕ → Set (Config N),
      (∀ k < K, Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) (t k))
          (S k) ≤ ENNReal.ofReal (Real.exp (-((B + 1) * pLong β κ N)))) →
      initialLaw fin N {Z₀ | ∃ k < K, Φ (t k) Z₀ ∈ S k} ≤ ENNReal.ofReal (Cp * (N : ℝ) ^ (-D)) := by
  intro ω T β c κ W n fin ϕ Cg hD C₀ D L hD0 hL
  obtain ⟨Cd, hCd⟩ := long_deduction hlog hpaths ω T β c κ W n fin ϕ Cg hD C₀ D hD0
  obtain ⟨Cu, hCu0, hCu⟩ := visitUnion_numeric hD.beta_mem hD.kappa_mem D L hL
  set B : ℝ := max Cd 0 with hB
  refine ⟨B, le_max_right _ _, B + Cu, fun f φ hsol N hN Kε hK Φ hΦ K hKL t ht S hS => ?_⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNp : 0 ≤ (N : ℝ) ^ (-D) := by positivity
  obtain ⟨hbad, -, -⟩ := hCd f φ hsol N hN Kε hK Φ hΦ
  set Bad : Set (Config N) := {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cd * etaScale β N) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀| ≤ Cd * pLong β κ N)} with hBad
  set Ev : ℕ → Set (Config N) := fun k => {Z₀ | Φ (t k) Z₀ ∈ S k ∧
    logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin (t k) Z₀ ≤ B * pLong β κ N} with hEv
  have hsub : {Z₀ | ∃ k < K, Φ (t k) Z₀ ∈ S k} ⊆ Bad ∪ ⋃ k ∈ Finset.range K, Ev k := by
    intro Z₀ ⟨k, hk, hkS⟩
    by_cases hg : Z₀ ∈ Bad
    · exact Or.inl hg
    · refine Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hk) ⟨hkS, ?_⟩)
      have hg' : ¬ ¬ _ := hg
      have := (not_not.mp hg').2 (t k) (ht k hk)
      have hp0 : 0 ≤ pLong β κ N := by unfold pLong lScale; positivity
      calc _ ≤ |logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin (t k) Z₀| := le_abs_self _
        _ ≤ Cd * pLong β κ N := this
        _ ≤ B * pLong β κ N := by gcongr; exact le_max_left _ _
  have hEvle : ∀ k < K, initialLaw fin N (Ev k) ≤ ENNReal.ofReal (Real.exp (-pLong β κ N)) := by
    intro k hk
    have h1 := transfer_g ω T β c κ W n fin ϕ Cg hD C₀ f φ hsol N hN Kε hK Φ hΦ (t k) (ht k hk) B (S k)
    refine h1.trans ?_
    calc ENNReal.ofReal (Real.exp (B * pLong β κ N)) *
          Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) (t k)) (S k)
        ≤ ENNReal.ofReal (Real.exp (B * pLong β κ N)) *
          ENNReal.ofReal (Real.exp (-((B + 1) * pLong β κ N))) := by gcongr; exact hS k hk
      _ = ENNReal.ofReal (Real.exp (B * pLong β κ N) * Real.exp (-((B + 1) * pLong β κ N))) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ = _ := by
          congr 1; rw [← Real.exp_add]; congr 1; ring
  calc initialLaw fin N {Z₀ | ∃ k < K, Φ (t k) Z₀ ∈ S k}
      ≤ initialLaw fin N (Bad ∪ ⋃ k ∈ Finset.range K, Ev k) := measure_mono hsub
    _ ≤ initialLaw fin N Bad + initialLaw fin N (⋃ k ∈ Finset.range K, Ev k) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Cd * (N : ℝ) ^ (-D)) +
        ∑ k ∈ Finset.range K, initialLaw fin N (Ev k) := by
        gcongr
        exact measure_biUnion_finset_le _ _
    _ ≤ ENNReal.ofReal (B * (N : ℝ) ^ (-D)) +
        ∑ k ∈ Finset.range K, ENNReal.ofReal (Real.exp (-pLong β κ N)) := by
        gcongr with k hk
        · exact le_max_left _ _
        · exact hEvle k (Finset.mem_range.mp hk)
    _ = ENNReal.ofReal (B * (N : ℝ) ^ (-D)) +
        ENNReal.ofReal ((K : ℝ) * Real.exp (-pLong β κ N)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        simp
    _ = ENNReal.ofReal (B * (N : ℝ) ^ (-D) + (K : ℝ) * Real.exp (-pLong β κ N)) :=
        (ENNReal.ofReal_add (by positivity [le_max_right Cd 0]) (by positivity)).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have := hCu N hN K hKL
        linarith

/-- `H ≤ 1` (auxiliary; B.6.5), from `H ≤ η ≤ 1`. -/
theorem visitUnion_step_le_one {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) : visitStep β κ N ≤ 1 := by
  obtain ⟨c, -, hc⟩ := visit_parameters hβ hκ
  exact (hc N hN).2.2.2.trans (visitPar_eta_le_one (by linarith [hβ.2]) hN)

/-- `H > 0` (auxiliary; B.6.5). -/
theorem visitUnion_step_pos {β κ : ℝ} {N : ℕ} (hN : 1 ≤ N) : 0 < visitStep β κ N := by
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hn0 _
  have hη : 0 < etaScale β N := Real.rpow_pos_of_pos (mul_pos hn0 hε) _
  have hd : 0 < dStar β κ N := by rw [visitPar_dStar β κ hN]; exact Real.rpow_pos_of_pos hn0 _
  unfold visitStep; positivity

/-- The number of subintervals: `⌈(b-a)/H⌉ ≤ (2 h₀ + 1)/H` for `b - a ≤ 2 h₀`, `H ≤ 1`, and the
start of each subinterval lies in `[a, b)` (auxiliary; B.6.5). -/
theorem visitUnion_ceil_le {H a b h₀ : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (hab : a ≤ b)
    (hlen : b - a ≤ 2 * h₀) : ((⌈(b - a) / H⌉₊ : ℕ) : ℝ) ≤ (2 * h₀ + 1) / H := by
  have h1 : ((⌈(b - a) / H⌉₊ : ℕ) : ℝ) < (b - a) / H + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hH0.le)
  have h2 : (b - a) / H ≤ 2 * h₀ / H := div_le_div_of_nonneg_right hlen hH0.le
  have h3 : (1 : ℝ) ≤ 1 / H := by rw [le_div_iff₀ hH0]; linarith
  have : (2 * h₀ + 1) / H = 2 * h₀ / H + 1 / H := by ring
  linarith

/-- For `k < ⌈(b-a)/H⌉`: `a + kH ∈ [a, b)`, and the shortened length lies in `[0, H]`. -/
theorem visitUnion_index {H a b : ℝ} (hH0 : 0 < H) {k : ℕ} (hk : k < ⌈(b - a) / H⌉₊) :
    a + k * H < b ∧ 0 ≤ min H (b - (a + k * H)) ∧ min H (b - (a + k * H)) ≤ H := by
  have h1 : (k : ℝ) < (b - a) / H := Nat.lt_ceil.mp hk
  rw [lt_div_iff₀ hH0] at h1
  refine ⟨by linarith, le_min hH0.le (by linarith), min_le_left _ _⟩

end CoulombCutoff
