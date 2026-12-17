module

public import CoulombCutoff.Long.S2Law.DeductionAux3
public import CoulombCutoff.Long.S2Law.Parameters
public import CoulombCutoff.Long.S2Law.LogDerivative

/-!
# Auxiliary facts for the deduction of Theorem 1 relative to `g` (rev3 §2.3): the paths event

Part of node B.2.12 (rev3 L700-733): the probabilistic part of the proof of Theorem 1 from
Propositions 5 and 6, clause 1 of `long_deduction`.

* `tendsto_pLong_atTop`, `tendsto_rpow_mul_exp_neg_pLong`: `p → ∞` and `N^a e^{-b p} → 0`
  (`p = L^a` is a positive power of `N`);
* `tendsto_lScale_rpow_neg`: `L^{-c} → 0` for `c > 0`;
* `measure_biUnion_le_card_mul`, `rpow_mul_le_rpow_neg`, `mul_rpow_cutoffScale_le`: union bound,
  `N^{a+D} e ≤ 1 ⇒ N^a e ≤ N^{-D}`, and `|λ̇| ≤ C_σ N^{1+1} ε^{-2} ≤ |C_σ| N^4`;
* `measurable_logRatio_prod`: joint measurability of `(t, Z₀) ↦ λ(t, Z₀)`;
* `occupation_of_near`: `eq:occ` for `Z̄` with ball factor `C₁ + C_s` and
  `d(Z_i, Z̄_i) ≤ C_s η` give `eq:occ` for `Z` with ball factor `C₁` (the paper's "the
  condition persists within `O(η)` of these paths", rev3 L662-663): velocity balls of radius
  `r + C_s η ≤ 3r/2` are covered by a fixed finite number of balls of radius `r`;
* `long_clause_one`: clause 1 of `long_deduction`.

Proof of `long_clause_one` (rev3 L700-733): `C = |C_L| + 1` from Proposition 5,
`B = 4 e^{(1+C)T}`, Proposition 6 with `B, D`, `occupation_prob_le` with ball factor `1 + |C_P|`,
`J = ⌊B⌋ + 2` values `A = j ∈ [2, J]` of the parameter in `eq:fixed` (sets `G_j`). Outside
the union of the events of Proposition 6, of `occupation_prob_le`, of the `R`-clause of
Proposition 5, the mesh events `{λ(m h) ≤ (j-1)p, Z(m h) ∈ G_j}` (each of probability
`≤ e^{(j-1)p} e^{-jp} = e^{-p}` by `eq:transfer`), the Fubini-Markov event of
`exceptional_times_small` and the lower mesh events `{λ(m h') ≤ -p}` (probability `≤ e^{-p}`
by `eq:transfer` with `B = -1`), `trajectory_core` applies. All these probabilities are
`O(N^{-D})` for `N ≥ N₂` (polynomially many events of probability `e^{-p}`), and for
`N < N₂` the bound is trivial.

Main declarations: `long_clause_one`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- `p = L^a → ∞` (B.2.12): `a = aExp β κ > 0` for `β ≥ 1/2`, `κ ≥ 0`. -/
theorem tendsto_pLong_atTop {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 ≤ κ) :
    Tendsto (fun N : ℕ => pLong β κ N) atTop atTop := by
  have ha : 0 < aExp β κ := by
    unfold aExp aZero aStar yExp
    have : 0 < (42 + 4 * (42 * β - 21)) / 11 := by
      apply div_pos _ (by norm_num); nlinarith
    have := le_max_left ((42 + 4 * (42 * β - 21)) / 11) ((29 * (42 * β - 21) - 21) / 10)
    linarith
  have h1 : Tendsto (fun N : ℕ => lScale N) atTop atTop := by
    unfold lScale
    exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_atTop ha).comp h1

/-- `N^a e^{-b p} → 0` for `b > 0` (B.2.12): `p = L^a = N^{a/42}` with `a = aExp β κ > 0`. -/
theorem tendsto_rpow_mul_exp_neg_pLong {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 ≤ κ) (a b : ℝ)
    (hb : 0 < b) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ a * Real.exp (-(b * pLong β κ N))) atTop (𝓝 0) := by
  set e : ℝ := aExp β κ / 42 with he
  have he0 : 0 < e := by
    have : 0 < aExp β κ := by
      unfold aExp aZero aStar yExp
      have : 0 < (42 + 4 * (42 * β - 21)) / 11 := by
        apply div_pos _ (by norm_num); nlinarith
      have := le_max_left ((42 + 4 * (42 * β - 21)) / 11) ((29 * (42 * β - 21) - 21) / 10)
      linarith
    positivity
  have hpe : ∀ N : ℕ, pLong β κ N = (N : ℝ) ^ e := by
    intro N
    unfold pLong lScale
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; rw [he]; ring
  have h1 : Tendsto (fun N : ℕ => pLong β κ N) atTop atTop := by
    simp_rw [hpe]
    exact (tendsto_rpow_atTop he0).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun x : ℝ => x ^ (a / e) * Real.exp (-(b * x))) atTop (𝓝 0) := by
    simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / e) b hb
  refine (h2.comp h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp, hpe]
  rw [← Real.rpow_mul hN0.le]
  congr 2
  field_simp

/-- `L^{-c} → 0` for `c > 0` (B.2.12). -/
theorem tendsto_lScale_rpow_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => lScale N ^ (-c)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => lScale N) atTop atTop := by
    unfold lScale
    exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hc).comp h1

/-- Joint measurability of `(t, Z₀) ↦ λ(t, Z₀) = log F_N(t, Z(t)) - log g_t^{⊗N}(Z(t))`
(B.2.12), for a jointly continuous flow, a jointly measurable `g` and a measurable `f_in`. -/
theorem measurable_logRatio_prod {N : ℕ} {Φ : ℝ → Config N → Config N}
    (hΦc : Continuous (fun q : ℝ × Config N => Φ q.1 q.2)) {g : ℝ → Phase → ℝ}
    (hg : Measurable (fun q : ℝ × Phase => g q.1 q.2)) {fin : Phase → ℝ} (hfin : Measurable fin) :
    Measurable (fun x : ℝ × Config N => logRatio Φ g fin x.1 x.2) := by
  have hc := hΦc.measurable
  have h1 : Measurable (fun x : ℝ × Config N => Φ x.1 x.2) := hc
  have h2 : Measurable (fun x : ℝ × Config N => Φ (-x.1) (Φ x.1 x.2)) :=
    hc.comp (measurable_fst.neg.prodMk h1)
  have hJ : Measurable (fun x : ℝ × Config N => jointDensity Φ fin x.1 (Φ x.1 x.2)) :=
    Finset.measurable_prod _ fun i _ => hfin.comp ((measurable_pi_apply i).comp h2)
  have hF : Measurable (fun x : ℝ × Config N => ∏ i, g x.1 ((Φ x.1 x.2) i)) :=
    Finset.measurable_prod _ fun i _ =>
      hg.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp h1))
  exact (Real.measurable_log.comp hJ).sub (Real.measurable_log.comp hF)

/-- **Persistence of `eq:occ` near the characteristics** (rev3 L656-663; B.2.12): for
`β ∈ [1/2, 14/25]` and `C₁, C_s, C₂` there are `N₁` and `C₂'` such that for `N ≥ N₁`, if `Z̄`
satisfies `eq:occ` with ball factor `C₁ + C_s` and constant `C₂` and `d(Z_i, Z̄_i) ≤ C_s η` for
all `i`, then `Z` satisfies `eq:occ` with ball factor `C₁` and constant `C₂'`.

Proof: a point of `Z` in `B_{C₁η}(x) × B_r(v)` comes from a point of `Z̄` in
`B_{(C₁+C_s)η}(x) × B_{r + C_s η}(v)`; for `N ≥ N₁`, `C_s η ≤ L^{-5}/2 ≤ r/2`
(`η = N^{-(1-β)/2} ≤ N^{-11/50}`, `L^{-5} = N^{-5/42}`), and
`B_{3r/2}(v) ⊆ ⋃_{u ∈ U} B_r(v + r u)` for a finite set `U` of centres of unit balls covering
the closed ball of radius `3/2` in `ℝ³` (compactness); hence `C₂' = #U · C₂`. -/
theorem occupation_of_near {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (C₁ Cs C₂ : ℝ) :
    ∃ N₁ : ℕ, ∃ C₂' : ℝ, ∀ N : ℕ, N₁ ≤ N → ∀ Z Zb : Config N,
      OccupationCondition β (C₁ + Cs) C₂ Zb →
      (∀ i, phaseDist (Z i) (Zb i) ≤ Cs * etaScale β N) →
      OccupationCondition β C₁ C₂' Z := by
  -- a finite cover of `closedBall 0 (3/2)` by unit balls
  obtain ⟨t, -, htf, hcov⟩ := (isCompact_closedBall (0 : Pos) (3 / 2)).finite_cover_balls one_pos
  -- `C_s η ≤ L^{-5}/2` for large `N`
  set e : ℝ := (1 - β) / 2 - 5 / 42 with he
  have he0 : 0 < e := by rw [he]; linarith [hβ.2]
  have hlim : Tendsto (fun N : ℕ => 2 * Cs * (N : ℝ) ^ (-e)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop he0).comp tendsto_natCast_atTop_atTop).const_mul (2 * Cs)
    rw [mul_zero] at this
    exact this
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((hlim.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1))
  refine ⟨N₁, htf.toFinset.card * C₂, ?_⟩
  intro N hN Z Zb hocc hnear x v r hr1 hr2
  obtain ⟨hsm, hN1⟩ := hN₁ N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL5 : lScale N ^ (-5 : ℝ) = (N : ℝ) ^ (-(5 / 42) : ℝ) := by
    unfold lScale; rw [← Real.rpow_mul hNpos.le]; norm_num
  have hηe : etaScale β N = (N : ℝ) ^ (-e) * (N : ℝ) ^ (-(5 / 42) : ℝ) := by
    unfold etaScale cutoffScale
    rw [← Real.rpow_add hNpos, show (N : ℝ) * (N : ℝ) ^ (-β) = (N : ℝ) ^ (1 - β) by
      rw [Real.rpow_sub hNpos, Real.rpow_one, Real.rpow_neg hNpos.le, div_eq_mul_inv],
      ← Real.rpow_mul hNpos.le]
    congr 1; rw [he]; ring
  have hr0 : 0 < r := lt_of_lt_of_le (by rw [hL5]; positivity) hr1
  have hηr : Cs * etaScale β N ≤ r / 2 := by
    rw [hηe]
    have h5 : 0 < (N : ℝ) ^ (-(5 / 42) : ℝ) := by positivity
    have : 2 * Cs * (N : ℝ) ^ (-e) * (N : ℝ) ^ (-(5 / 42) : ℝ) ≤ 1 * (N : ℝ) ^ (-(5 / 42) : ℝ) :=
      mul_le_mul_of_nonneg_right hsm.le h5.le
    have hr1' : (N : ℝ) ^ (-(5 / 42) : ℝ) ≤ r := hL5 ▸ hr1
    linarith
  set η := etaScale β N with hη
  set Su : Pos → Finset (Fin N) := fun u => (Finset.univ : Finset (Fin N)).filter
    (fun i => ‖(Zb i).1 - x‖ < (C₁ + Cs) * η ∧ ‖(Zb i).2 - (v + r • u)‖ < r) with hSu
  have hsub : (Finset.univ : Finset (Fin N)).filter
      (fun i => ‖(Z i).1 - x‖ < C₁ * η ∧ ‖(Z i).2 - v‖ < r) ⊆ htf.toFinset.biUnion Su := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨-, hix, hiv⟩ := hi
    have hd := hnear i
    unfold phaseDist at hd
    have h1 : ‖(Z i).1 - (Zb i).1‖ ≤ Cs * η := by
      linarith [norm_nonneg ((Z i).2 - (Zb i).2)]
    have h2 : ‖(Z i).2 - (Zb i).2‖ ≤ Cs * η := by
      linarith [norm_nonneg ((Z i).1 - (Zb i).1)]
    have hx' : ‖(Zb i).1 - x‖ < (C₁ + Cs) * η := by
      calc ‖(Zb i).1 - x‖ = ‖((Z i).1 - x) - ((Z i).1 - (Zb i).1)‖ := by congr 1; abel
        _ ≤ ‖(Z i).1 - x‖ + ‖(Z i).1 - (Zb i).1‖ := norm_sub_le _ _
        _ < (C₁ + Cs) * η := by linarith
    have hv' : ‖(Zb i).2 - v‖ ≤ 3 / 2 * r := by
      calc ‖(Zb i).2 - v‖ = ‖((Z i).2 - v) - ((Z i).2 - (Zb i).2)‖ := by congr 1; abel
        _ ≤ ‖(Z i).2 - v‖ + ‖(Z i).2 - (Zb i).2‖ := norm_sub_le _ _
        _ ≤ 3 / 2 * r := by linarith
    set y : Pos := r⁻¹ • ((Zb i).2 - v) with hy
    have hyb : y ∈ Metric.closedBall (0 : Pos) (3 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right, hy, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hr0, inv_mul_le_iff₀ hr0]
      linarith
    obtain ⟨u, hut, hyu⟩ := Set.mem_iUnion₂.1 (hcov hyb)
    rw [Finset.mem_biUnion]
    refine ⟨u, htf.mem_toFinset.2 hut, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx', ?_⟩⟩
    rw [Metric.mem_ball, dist_eq_norm] at hyu
    have hyv : (Zb i).2 - (v + r • u) = r • (y - u) := by
      rw [hy, smul_sub, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]; abel
    rw [hyv, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    calc r * ‖y - u‖ < r * 1 := mul_lt_mul_of_pos_left hyu hr0
      _ = r := mul_one r
  calc (((Finset.univ : Finset (Fin N)).filter
        (fun i => ‖(Z i).1 - x‖ < C₁ * η ∧ ‖(Z i).2 - v‖ < r)).card : ℝ)
      ≤ ((htf.toFinset.biUnion Su).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ u ∈ htf.toFinset, ((Su u).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ htf.toFinset, C₂ * (Real.log N + N * η ^ 3 * r ^ 3) :=
        Finset.sum_le_sum fun u _ => hocc x (v + r • u) r hr1 hr2
    _ = htf.toFinset.card * C₂ * (Real.log N + N * η ^ 3 * r ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Union bound over a finite index set with a uniform bound (B.2.12). -/
theorem measure_biUnion_le_card_mul {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (A : ι → Set α) {e : ℝ}
    (h : ∀ i ∈ s, μ (A i) ≤ ENNReal.ofReal e) :
    μ (⋃ i ∈ s, A i) ≤ ENNReal.ofReal (s.card * e) := by
  calc μ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ (A i) := measure_biUnion_finset_le s A
    _ ≤ ∑ _i ∈ s, ENNReal.ofReal e := Finset.sum_le_sum h
    _ = ENNReal.ofReal (s.card * e) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]

/-- `x^{a+D} e ≤ 1` gives `x^a e ≤ x^{-D}` for `x > 0` (B.2.12). -/
theorem rpow_mul_le_rpow_neg {x : ℝ} (hx : 0 < x) {a D e : ℝ} (h : x ^ (a + D) * e ≤ 1) :
    x ^ a * e ≤ x ^ (-D) := by
  have h1 : x ^ (a + D) = x ^ a * x ^ D := Real.rpow_add hx a D
  have h2 : x ^ D * x ^ (-D) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  have h3 : 0 < x ^ (-D) := Real.rpow_pos_of_pos hx _
  calc x ^ a * e = x ^ a * e * (x ^ D * x ^ (-D)) := by rw [h2, mul_one]
    _ = x ^ (a + D) * e * x ^ (-D) := by rw [h1]; ring
    _ ≤ 1 * x ^ (-D) := mul_le_mul_of_nonneg_right h h3.le
    _ = x ^ (-D) := one_mul _

/-- `a N^{1+1} ε^{-2} ≤ |a| N^4` for `ε = N^{-β}`, `β ≤ 1`, `N ≥ 1` (B.2.12): the bound of
`logRatio_deriv_long` with `σ = 1`. -/
theorem mul_rpow_cutoffScale_le {β : ℝ} (hβ : β ≤ 1) {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    a * (N : ℝ) ^ (1 + 1 : ℝ) * (cutoffScale β N)⁻¹ ^ 2 ≤ |a| * (N : ℝ) ^ (4 : ℝ) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have he : (cutoffScale β N)⁻¹ ^ 2 = (N : ℝ) ^ (2 * β) := by
    unfold cutoffScale
    rw [← Real.rpow_neg hNpos.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    ring_nf
  have h22 : (N : ℝ) ^ (1 + 1 : ℝ) * (N : ℝ) ^ (2 * β) ≤ (N : ℝ) ^ (4 : ℝ) := by
    rw [← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  rw [he, mul_assoc]
  calc a * ((N : ℝ) ^ (1 + 1 : ℝ) * (N : ℝ) ^ (2 * β))
      ≤ |a| * ((N : ℝ) ^ (1 + 1 : ℝ) * (N : ℝ) ^ (2 * β)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |a| * (N : ℝ) ^ (4 : ℝ) := mul_le_mul_of_nonneg_left h22 (abs_nonneg _)

/-- **Clause 1 of Theorem 1 relative to `g`** (rev3 L700-733; B.2.12): with `initialLaw`-(outer)
probability `≥ 1 - C N^{-D}`, `d(Z_i(t), Z̄_i(t)) ≤ C η` and `|λ_g(t)| ≤ C p` on `[0, T]`. -/
theorem long_clause_one (hlog : LogCorrectionStatement) (hpaths : PathsStatement) :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D : ℝ, 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ C * etaScale β N) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀| ≤ C * pLong β κ N)} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  intro ω T β c κ W n fin ϕ Cg hdata C₀ D hD
  have hω := hdata.sign
  have hT := hdata.time_pos
  have hβ := hdata.beta_mem
  have hκ := hdata.kappa_mem
  obtain ⟨CL, c₁, kk, N₀, cR, CR, hc₁, hcR, hP5⟩ := hlog ω hω T hT β hβ c hdata.c_pos C₀ κ hκ W n
    fin hdata.datum ϕ hdata.mollifier Cg hdata.mollifierConstant
  set Cc : ℝ := |CL| + 1 with hCc
  have hCc0 : 0 < Cc := by positivity
  set B : ℝ := 4 * Real.exp ((1 + Cc) * T) with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨CP, hP6⟩ := hpaths ω hω T hT β hβ c hdata.c_pos C₀ κ hκ B D hB0 hD W n fin hdata.datum
    ϕ hdata.mollifier Cg hdata.mollifierConstant
  obtain ⟨C₂, CD, hOcc⟩ := occupation_prob_le ω hω T hT β hβ W n fin hdata.datum (1 + |CP|) D
    (by positivity) hD
  obtain ⟨N₁, C₂', hNear⟩ := occupation_of_near hβ 1 |CP| C₂
  obtain ⟨Cl, Cσ, hLD⟩ := logRatio_deriv_long ω T β c κ W n fin ϕ Cg hdata C₀
  set Cs : ℝ := |CP| + 1 with hCsdef
  have hCs0 : 0 < Cs := by positivity
  set CRc : ℝ := CR B Cs D with hCRc
  set cRc : ℝ := cR B Cs D with hcRc
  have hcRc0 : 0 < cRc := hcR B Cs D
  set J : ℕ := ⌊B⌋₊ + 2 with hJ
  have hJ1 : (1 : ℝ) ≤ J := by rw [hJ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊B⌋₊]
  set Kσ : ℝ := |Cσ 1| + 1 with hKσ
  have hKσ1 : 1 ≤ Kσ := by linarith [abs_nonneg (Cσ 1)]
  have hβ1 : 1 / 2 ≤ β := hβ.1
  have hκ0 : 0 ≤ κ := hκ.1.le
  have tl := fun (a b : ℝ) (hb : 0 < b) => tendsto_rpow_mul_exp_neg_pLong hβ1 hκ0 a b hb
  have ev := fun (a b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) =>
    ((tl a b hb).eventually (gt_mem_nhds hε)).mono fun N h => h.le
  -- the conditions on `N`
  have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ N₁ ≤ N ∧
      (∀ j ∈ Finset.range (J + 1), N₀ (j : ℝ) 1 C₂' ≤ N) ∧
      4 * |Cl| ≤ pLong β κ N ∧ lScale N ^ (-c₁) ≤ 1 / 16 ∧
      max CRc 0 * lScale N ^ (-cRc) ≤ 1 / 4 ∧
      (N : ℝ) ^ (4 : ℝ) * Real.exp (-((1 / 2) * pLong β κ N)) ≤ 1 / (16 * J * Kσ) ∧
      (N : ℝ) ^ kk * Real.exp (-((1 / 2) * pLong β κ N)) ≤ 1 / (16 * J) ∧
      (N : ℝ) ^ (kk + c₁ / 42 + D) * Real.exp (-(1 * pLong β κ N)) ≤ 1 / (2 * (T + 1) * J) ∧
      (N : ℝ) ^ D * Real.exp (-(1 * pLong β κ N)) ≤ 1 / (2 * J) ∧
      (N : ℝ) ^ (4 + D) * Real.exp (-(1 * pLong β κ N)) ≤ 1 / (2 * (T + 1) * Kσ) ∧
      (N : ℝ) ^ D * Real.exp (-((1 / 2) * pLong β κ N)) ≤ 1 / ((T + 1) * J) := by
    have hL1 : ∀ᶠ N : ℕ in atTop, lScale N ^ (-c₁) ≤ 1 / 16 :=
      ((tendsto_lScale_rpow_neg hc₁).eventually (gt_mem_nhds (by norm_num))).mono
        fun N h => h.le
    have hL2 : ∀ᶠ N : ℕ in atTop, max CRc 0 * lScale N ^ (-cRc) ≤ 1 / 4 := by
      have := (tendsto_lScale_rpow_neg hcRc0).const_mul (max CRc 0)
      rw [mul_zero] at this
      exact (this.eventually (gt_mem_nhds (by norm_num))).mono fun N h => h.le
    refine (eventually_ge_atTop 2).and ((eventually_ge_atTop N₁).and
      (((eventually_all_finset (Finset.range (J + 1))).2 fun (j : ℕ) _ =>
        eventually_ge_atTop (N₀ (j : ℝ) 1 C₂')).and
      (((tendsto_pLong_atTop hβ1 hκ0).eventually_ge_atTop (4 * |Cl|)).and (hL1.and (hL2.and
      ((ev 4 (1 / 2) _ (by norm_num) (by positivity)).and
      ((ev kk (1 / 2) _ (by norm_num) (by positivity)).and
      ((ev (kk + c₁ / 42 + D) 1 _ (by norm_num) (by positivity)).and
      ((ev D 1 _ (by norm_num) (by positivity)).and
      ((ev (4 + D) 1 _ (by norm_num) (by positivity)).and
      (ev D (1 / 2) _ (by norm_num) (by positivity))))))))))))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hev
  set C : ℝ := max (max |CP| B) (max (((N₂ : ℝ) + 1) ^ D) (|CP| + |CD| + |CRc| + 3)) with hC
  refine ⟨C, ?_⟩
  intro f φ hsol N hN Kε hK Φ hΦ
  have hprob := isProbabilityMeasure_initialLaw_of_isLongDatum hdata.datum N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hND0 : 0 < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hNpos _
  by_cases hNN : N₂ ≤ N
  swap
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hlt : (N : ℝ) ≤ (N₂ : ℝ) + 1 := by
      have : N < N₂ := not_le.1 hNN
      have : (N : ℝ) ≤ N₂ := by exact_mod_cast this.le
      linarith
    have hND : (N : ℝ) ^ D ≤ ((N₂ : ℝ) + 1) ^ D := Real.rpow_le_rpow hNpos.le hlt hD.le
    have hND' : 0 < (N : ℝ) ^ D := Real.rpow_pos_of_pos hNpos _
    rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, le_div_iff₀ hND']
    calc 1 * (N : ℝ) ^ D ≤ ((N₂ : ℝ) + 1) ^ D := by linarith
      _ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨-, hN₁, hN₀, hpCl, hLc₁, hLcR, hE1, hE2, hE3, hE4, hE5, hE6⟩ := hN₂ N hNN
  obtain ⟨hl0, hderiv, hRcalbd⟩ := hLD f φ hsol N hN Kε hK Φ hΦ
  obtain ⟨P, Q, R, hRm, hQR, hPid, hG, hRcl⟩ :=
    hP5 f hsol.solution hsol.initial hsol.dispersion φ hsol.characteristic N hN Kε hK
  have hP6' := hP6 f hsol.solution hsol.initial hsol.dispersion φ hsol.characteristic N hN Kε hK
    Φ hΦ
  have hOcc' := hOcc f hsol.solution hsol.initial φ hsol.characteristic N hN
  have hRcl' := hRcl B Cs D hB0 hCs0 hD Φ hΦ
  have htr := transfer_g ω T β c κ W n fin ϕ Cg hdata C₀ f φ hsol N hN Kε hK Φ hΦ
  obtain ⟨Cr, Cσ', Csα, hRD⟩ := referenceDensity_bounds hdata.sign hdata.time_pos hdata.datum
    hdata.mollifier hdata.mollifierConstant
  obtain ⟨hgC1, -, hRDt⟩ := hRD f hsol.solution hsol.initial φ hsol.characteristic N hN
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set p := pLong β κ N with hp
  set η := etaScale β N with hη
  set L₀ := lScale N with hL₀
  set X : ℝ := (N : ℝ) ^ (-D) with hX
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hp1 : 1 ≤ p := one_le_pLong hβ1 hκ0 hN1
  have hp0 : 0 < p := by linarith
  have hη0 : 0 ≤ η := by rw [hη]; unfold etaScale cutoffScale; positivity
  have hL₀0 : 0 < L₀ := by rw [hL₀]; unfold lScale; positivity
  have hJ0 : (0 : ℝ) < J := by linarith
  have hKσ0 : 0 < Kσ := by linarith
  have hfinm := (continuous_fin_of_isLongDatum hdata.datum).measurable
  have hΦc := continuous_particleFlow_of_isCutoffKernel hK hΦ
  have hgc : Continuous (fun q : ℝ × Phase => g q.1 q.2) := hgC1.continuous
  have hlm := measurable_logRatio_prod hΦc hgc.measurable hfinm
  -- the scales
  set q : ℝ := J * Real.exp (-((1 / 2) * p)) with hq
  have hq0 : 0 < q := mul_pos hJ0 (Real.exp_pos _)
  set δ : ℝ := L₀ ^ (-c₁) * p with hδ
  have hδ0 : 0 < δ := mul_pos (Real.rpow_pos_of_pos hL₀0 _) hp0
  have hNk : 0 < (N : ℝ) ^ kk := Real.rpow_pos_of_pos hNpos _
  set h : ℝ := δ / (N : ℝ) ^ kk with hh
  have hh0 : 0 < h := div_pos hδ0 hNk
  set Llam : ℝ := Kσ * (N : ℝ) ^ (4 : ℝ) with hLlam
  have hLlam0 : 0 < Llam := mul_pos hKσ0 (Real.rpow_pos_of_pos hNpos _)
  set h' : ℝ := p / Llam with hh'
  have hh'0 : 0 < h' := div_pos hp0 hLlam0
  set ρ : ℝ := max CRc 0 * L₀ ^ (-cRc) * p with hρ
  have hρ0 : 0 ≤ ρ :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_pos_of_pos hL₀0 _).le) hp0.le
  set M : ℕ := ⌊T / h⌋₊ with hM
  set M' : ℕ := ⌊T / h'⌋₊ with hM'
  -- the sets `G_j` of `eq:fixed` with `A = j`
  have hGj : ∀ j : ℕ, ∃ G : Set (ℝ × Config N), MeasurableSet G ∧ (2 ≤ j → j ≤ J →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        LogCorrectionBad ω f g Kε P Q R β κ CL c₁ j 1 C₂' t ⊆ Prod.mk t ⁻¹' G ∧
        Measure.pi (fun _ : Fin N => vlasovMeasure g t) (Prod.mk t ⁻¹' G) ≤
          ENNReal.ofReal (Real.exp (-(j * p)))) := by
    intro j
    by_cases hj : 2 ≤ j ∧ j ≤ J
    · obtain ⟨G, hGm, hGt⟩ := hG j (by exact_mod_cast (by omega : 1 ≤ j)) 1 C₂' one_pos
        (hN₀ j (Finset.mem_range.2 (by omega)))
      exact ⟨G, hGm, fun _ _ => hGt⟩
    · exact ⟨∅, MeasurableSet.empty, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose G hGm hGb using hGj
  -- the transfer events
  set Ev : ℝ → ℕ → Set (Config N) := fun s j =>
    {Z₀ | Φ s Z₀ ∈ Prod.mk s ⁻¹' G j ∧ logRatio Φ g fin s Z₀ ≤ ((j : ℝ) - 1) * p} with hEv
  have hEvb : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ j ∈ Finset.Icc 2 J,
      initialLaw fin N (Ev s j) ≤ ENNReal.ofReal (Real.exp (-p)) := by
    intro s hs j hj
    obtain ⟨hj2, hjJ⟩ := Finset.mem_Icc.1 hj
    calc initialLaw fin N (Ev s j)
        ≤ ENNReal.ofReal (Real.exp (((j : ℝ) - 1) * p)) *
            Measure.pi (fun _ : Fin N => vlasovMeasure g s) (Prod.mk s ⁻¹' G j) :=
          htr s hs ((j : ℝ) - 1) (Prod.mk s ⁻¹' G j)
      _ ≤ ENNReal.ofReal (Real.exp (((j : ℝ) - 1) * p)) *
            ENNReal.ofReal (Real.exp (-((j : ℝ) * p))) := by
          gcongr; exact (hGb j hj2 hjJ s hs).2
      _ = ENNReal.ofReal (Real.exp (-p)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring
  have hcard : ((Finset.Icc 2 J).card : ℝ) ≤ J := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : J + 1 - 2 ≤ J)
  -- the exceptional set in `[0, T] × Config N`
  set Ex : Set (ℝ × Config N) := ⋃ j ∈ Finset.Icc 2 J,
    {x : ℝ × Config N | (x.1, Φ x.1 x.2) ∈ G j ∧
      logRatio Φ g fin x.1 x.2 ≤ ((j : ℝ) - 1) * p} with hExdef
  have hExm : MeasurableSet Ex := by
    refine Finset.measurableSet_biUnion _ fun j _ => ?_
    exact ((hGm j).preimage (measurable_fst.prodMk hΦc.measurable)).inter
      (measurableSet_le hlm measurable_const)
  have hslice : ∀ t ∈ Set.Icc (0 : ℝ) T,
      initialLaw fin N {x | (t, x) ∈ Ex} ≤ ENNReal.ofReal (q ^ 2) := by
    intro t ht
    have hsub : {x | (t, x) ∈ Ex} ⊆ ⋃ j ∈ Finset.Icc 2 J, Ev t j := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
      exact Set.mem_iUnion₂.2 ⟨j, hj, hxj⟩
    calc initialLaw fin N {x | (t, x) ∈ Ex}
        ≤ initialLaw fin N (⋃ j ∈ Finset.Icc 2 J, Ev t j) := measure_mono hsub
      _ ≤ ENNReal.ofReal ((Finset.Icc 2 J).card * Real.exp (-p)) :=
          measure_biUnion_le_card_mul _ _ _ (hEvb t ht)
      _ ≤ ENNReal.ofReal (q ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hq2 : q ^ 2 = (J : ℝ) ^ 2 * Real.exp (-p) := by
            rw [hq, mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
          rw [hq2]
          have he := (Real.exp_pos (-p)).le
          linarith only [mul_le_mul_of_nonneg_right hcard he,
            mul_nonneg (mul_nonneg hJ0.le (sub_nonneg.2 hJ1)) he]
  have hexc := exceptional_times_small (initialLaw fin N) hExm (a := 0) (b := T) hT.le hq0 hslice
  -- the conditions on `N`, in product form
  have hXpos : 0 < X := hND0
  have h0X := hXpos.le
  have hK1 : (0 : ℝ) < 16 * J * Kσ := mul_pos (mul_pos (by norm_num) hJ0) hKσ0
  have hK2 : (0 : ℝ) < 16 * J := mul_pos (by norm_num) hJ0
  have hK3 : (0 : ℝ) < 2 * (T + 1) * J := mul_pos (mul_pos (by norm_num) (by linarith)) hJ0
  have hK4 : (0 : ℝ) < 2 * J := mul_pos (by norm_num) hJ0
  have hK5 : (0 : ℝ) < 2 * (T + 1) * Kσ := mul_pos (mul_pos (by norm_num) (by linarith)) hKσ0
  have hK6 : (0 : ℝ) < (T + 1) * J := mul_pos (by linarith) hJ0
  simp only [one_mul] at hE3 hE4 hE5
  have e1 := (le_div_iff₀ hK1).1 hE1
  have e2 := (le_div_iff₀ hK2).1 hE2
  have e3 : (N : ℝ) ^ kk * (N : ℝ) ^ (c₁ / 42) * (Real.exp (-p) * (2 * (T + 1) * J)) ≤ X := by
    rw [← Real.rpow_add hNpos]
    exact rpow_mul_le_rpow_neg hNpos (by rw [← mul_assoc]; exact (le_div_iff₀ hK3).1 hE3)
  have e4 : Real.exp (-p) * (2 * J) ≤ X := by
    have := rpow_mul_le_rpow_neg hNpos (a := 0) (D := D)
      (by rw [zero_add, ← mul_assoc]; exact (le_div_iff₀ hK4).1 hE4)
    rwa [Real.rpow_zero, one_mul] at this
  have e5 : (N : ℝ) ^ (4 : ℝ) * (Real.exp (-p) * (2 * (T + 1) * Kσ)) ≤ X :=
    rpow_mul_le_rpow_neg hNpos (by rw [← mul_assoc]; exact (le_div_iff₀ hK5).1 hE5)
  have e6 : Real.exp (-((1 / 2) * p)) * ((T + 1) * J) ≤ X := by
    have := rpow_mul_le_rpow_neg hNpos (a := 0) (D := D)
      (by rw [zero_add, ← mul_assoc]; exact (le_div_iff₀ hK6).1 hE6)
    rwa [Real.rpow_zero, one_mul] at this
  have hep := (Real.exp_pos (-p)).le
  -- the mesh events
  have hmh : ∀ m : ℕ, m ≤ M → (m : ℝ) * h ∈ Set.Icc (0 : ℝ) T := by
    intro m hmM
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hh0.le, ?_⟩
    have h1 : (m : ℝ) ≤ T / h :=
      (Nat.cast_le.2 hmM).trans (Nat.floor_le (div_nonneg hT.le hh0.le))
    rwa [le_div_iff₀ hh0] at h1
  have hmh' : ∀ m : ℕ, m ≤ M' → (m : ℝ) * h' ∈ Set.Icc (0 : ℝ) T := by
    intro m hmM
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hh'0.le, ?_⟩
    have h1 : (m : ℝ) ≤ T / h' :=
      (Nat.cast_le.2 hmM).trans (Nat.floor_le (div_nonneg hT.le hh'0.le))
    rwa [le_div_iff₀ hh'0] at h1
  set Smesh : Set (Config N) :=
    ⋃ m ∈ Finset.range (M + 1), ⋃ j ∈ Finset.Icc 2 J, Ev ((m : ℝ) * h) j with hSmesh
  have hmeshb : initialLaw fin N Smesh ≤ ENNReal.ofReal X := by
    have hb1 : ∀ m ∈ Finset.range (M + 1),
        initialLaw fin N (⋃ j ∈ Finset.Icc 2 J, Ev ((m : ℝ) * h) j) ≤
          ENNReal.ofReal (J * Real.exp (-p)) := by
      intro m hm
      refine (measure_biUnion_le_card_mul _ _ _
        (hEvb _ (hmh m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))))).trans ?_
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hep)
    refine (measure_biUnion_le_card_mul _ _ _ hb1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.card_range]; push_cast
    have hNkh : (N : ℝ) ^ kk * h = δ := by rw [hh]; field_simp
    have hLc : L₀ ^ (-c₁) * (N : ℝ) ^ (c₁ / 42) = 1 := by
      rw [hL₀]; unfold lScale
      rw [← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
      ring_nf; exact Real.rpow_zero _
    have hMle : (M : ℝ) ≤ T * ((N : ℝ) ^ kk * (N : ℝ) ^ (c₁ / 42)) := by
      refine (Nat.floor_le (div_nonneg hT.le hh0.le)).trans ?_
      rw [div_le_iff₀ hh0]
      have : T * ((N : ℝ) ^ kk * (N : ℝ) ^ (c₁ / 42)) * h =
          T * p * (L₀ ^ (-c₁) * (N : ℝ) ^ (c₁ / 42)) := by
        rw [show T * ((N : ℝ) ^ kk * (N : ℝ) ^ (c₁ / 42)) * h =
          T * (N : ℝ) ^ (c₁ / 42) * ((N : ℝ) ^ kk * h) by ring, hNkh, hδ]; ring
      rw [this, hLc]; linarith only [mul_le_mul_of_nonneg_left hp1 hT.le]
    have hP0 : 0 ≤ (N : ℝ) ^ kk * (N : ℝ) ^ (c₁ / 42) := by positivity
    linarith only [mul_le_mul_of_nonneg_right hMle (mul_nonneg hJ0.le hep), e3, e4,
      mul_nonneg (mul_nonneg hP0 hep) hJ0.le]
  set Slow : Set (Config N) := ⋃ m ∈ Finset.range (M' + 1),
    {Z₀ | Φ ((m : ℝ) * h') Z₀ ∈ (Set.univ : Set (Config N)) ∧
      logRatio Φ g fin ((m : ℝ) * h') Z₀ ≤ -1 * p} with hSlow
  have hlowb : initialLaw fin N Slow ≤ ENNReal.ofReal X := by
    have hb1 : ∀ m ∈ Finset.range (M' + 1), initialLaw fin N
        {Z₀ | Φ ((m : ℝ) * h') Z₀ ∈ (Set.univ : Set (Config N)) ∧
          logRatio Φ g fin ((m : ℝ) * h') Z₀ ≤ -1 * p} ≤ ENNReal.ofReal (Real.exp (-p)) := by
      intro m hm
      have hs := hmh' m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
      obtain ⟨-, hpos, hint, -⟩ := hRDt ((m : ℝ) * h') ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have := isProbabilityMeasure_vlasovMeasure_of_pos hpos hint
      refine (htr _ hs (-1) Set.univ).trans ?_
      rw [measure_univ, mul_one, neg_one_mul]
    refine (measure_biUnion_le_card_mul _ _ _ hb1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.card_range]; push_cast
    have hMle : (M' : ℝ) ≤ T * Llam := by
      refine (Nat.floor_le (div_nonneg hT.le hh'0.le)).trans ?_
      rw [hh', div_div_eq_mul_div]
      exact div_le_self (mul_nonneg hT.le hLlam0.le) hp1
    have hN4 : 0 ≤ (N : ℝ) ^ (4 : ℝ) := by positivity
    have : T * Llam * Real.exp (-p) = T * ((N : ℝ) ^ (4 : ℝ) * (Real.exp (-p) * Kσ)) := by
      rw [hLlam]; ring
    linarith only [mul_le_mul_of_nonneg_right hMle hep, this, e5, e4,
      mul_le_mul_of_nonneg_left hJ1 hep, mul_nonneg hN4 (mul_nonneg hep hKσ0.le)]
  set Sexc : Set (Config N) :=
    {x | ENNReal.ofReal q < volume {t | t ∈ Set.Icc (0 : ℝ) T ∧ (t, x) ∈ Ex}} with hSexc
  have hexcb : initialLaw fin N Sexc ≤ ENNReal.ofReal X := by
    refine hexc.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [sub_zero, hq]
    have he' := (Real.exp_pos (-((1 / 2) * p))).le
    linarith only [e6, mul_nonneg hJ0.le he']
  -- the a.e. events
  have hPid' : ∀ᵐ Z₀ ∂(initialLaw fin N), ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
      IntervalIntegrable (fun r => Q r (Φ r Z₀)) volume s t ∧
      P t (Φ t Z₀) - P s (Φ s Z₀) = ∫ r in s..t, Q r (Φ r Z₀) := by
    rw [initialLaw_eq_withDensity hfinm]
    exact (withDensity_absolutelyContinuous _ _).ae_le (hPid Φ hΦ)
  have hae := hl0.and hPid'
  set Sae : Set (Config N) := {Z₀ | ¬ (logRatio Φ g fin 0 Z₀ ≤ Cl ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
      IntervalIntegrable (fun r => Q r (Φ r Z₀)) volume s t ∧
      P t (Φ t Z₀) - P s (Φ s Z₀) = ∫ r in s..t, Q r (Φ r Z₀))} with hSae
  have hSae0 : initialLaw fin N Sae = 0 := ae_iff.1 hae
  -- the events of Propositions 5, 6 and of `occupation_prob_le`
  set S6 : Set (Config N) := {Z₀ | ∃ t ∈ Set.Icc (0 : ℝ) T,
      (∀ s ∈ Set.Ico (0 : ℝ) t, logRatio Φ g fin s Z₀ < B * p) ∧
      ∃ i, CP * η < phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))} with hS6
  set Socc : Set (Config N) := {Z₀ | ∃ t ∈ Set.Icc (0 : ℝ) T,
      ¬ OccupationCondition β (1 + |CP|) C₂ (fun i => φ t 0 (Z₀ i))} with hSocc
  set SR : Set (Config N) := {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
      (∀ t ∈ Set.Icc (0 : ℝ) ts, logRatio Φ g fin t Z₀ ≤ B * p ∧
        ∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * η) ∧
      CRc * L₀ ^ (-cRc) * p < ∫ t in (0 : ℝ)..ts, R t (Φ t Z₀)} with hSR
  have hP6b : initialLaw fin N S6 ≤ ENNReal.ofReal (|CP| * X) :=
    (hP6' : initialLaw fin N S6 ≤ ENNReal.ofReal (CP * X)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) h0X))
  have hOccb : initialLaw fin N Socc ≤ ENNReal.ofReal (|CD| * X) :=
    (hOcc' : initialLaw fin N Socc ≤ ENNReal.ofReal (CD * X)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) h0X))
  have hRb : initialLaw fin N SR ≤ ENNReal.ofReal (|CRc| * X) :=
    (hRcl' : initialLaw fin N SR ≤ ENNReal.ofReal (CRc * X)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) h0X))
  refine (measure_mono (μ := initialLaw fin N)
    (t := S6 ∪ Socc ∪ SR ∪ Smesh ∪ Slow ∪ Sexc ∪ Sae) ?_).trans ?_
  swap
  · have ha : 0 ≤ |CP| * X := mul_nonneg (abs_nonneg _) h0X
    have hb : 0 ≤ |CD| * X := mul_nonneg (abs_nonneg _) h0X
    have hc : 0 ≤ |CRc| * X := mul_nonneg (abs_nonneg _) h0X
    have hCbig : |CP| + |CD| + |CRc| + 3 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc initialLaw fin N (S6 ∪ Socc ∪ SR ∪ Smesh ∪ Slow ∪ Sexc ∪ Sae)
        ≤ ENNReal.ofReal (|CP| * X) + ENNReal.ofReal (|CD| * X) + ENNReal.ofReal (|CRc| * X) +
          ENNReal.ofReal X + ENNReal.ofReal X + ENNReal.ofReal X + 0 := by
          refine (measure_union_le _ _).trans (add_le_add ?_ hSae0.le)
          refine (measure_union_le _ _).trans (add_le_add ?_ hexcb)
          refine (measure_union_le _ _).trans (add_le_add ?_ hlowb)
          refine (measure_union_le _ _).trans (add_le_add ?_ hmeshb)
          refine (measure_union_le _ _).trans (add_le_add ?_ hRb)
          exact (measure_union_le _ _).trans (add_le_add hP6b hOccb)
      _ = ENNReal.ofReal ((|CP| + |CD| + |CRc| + 3) * X) := by
          rw [add_zero, ← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (by linarith) hc,
            ← ENNReal.ofReal_add (by linarith) h0X, ← ENNReal.ofReal_add (by linarith) h0X,
            ← ENNReal.ofReal_add (by linarith) h0X]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C * X) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCbig h0X)
  -- outside the bad events, `trajectory_core` applies
  intro Z₀ hZ₀
  by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  obtain ⟨⟨⟨⟨⟨⟨h6, hoc⟩, hRZ⟩, hme⟩, hlo⟩, hex⟩, hae0⟩ := hnot
  rw [Set.mem_ofPred_eq] at hZ₀
  apply hZ₀
  rw [hSae, Set.mem_ofPred_eq, not_not] at hae0
  obtain ⟨hl00, hPZ⟩ := hae0
  have hpathsZ : ∀ t ∈ Set.Icc (0 : ℝ) T, (∀ s ∈ Set.Ico (0 : ℝ) t,
      logRatio Φ g fin s Z₀ < B * p) → ∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ CP * η := by
    intro t ht hbef i
    by_contra hcon
    apply h6
    rw [hS6, Set.mem_ofPred_eq]
    exact ⟨t, ht, hbef, i, not_le.1 hcon⟩
  have hoccZ : ∀ t ∈ Set.Icc (0 : ℝ) T, (∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ CP * η) →
      OccupationCondition β 1 C₂' (Φ t Z₀) := by
    intro t ht hcl
    have hOb : OccupationCondition β (1 + |CP|) C₂ (fun i => φ t 0 (Z₀ i)) := by
      by_contra hcon
      apply hoc
      rw [hSocc, Set.mem_ofPred_eq]
      exact ⟨t, ht, hcon⟩
    exact hNear N hN₁ (Φ t Z₀) _ hOb fun i =>
      (hcl i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hη0)
  have hRbdZ : ∀ ts ∈ Set.Icc (0 : ℝ) T, (∀ t ∈ Set.Icc (0 : ℝ) ts,
      logRatio Φ g fin t Z₀ ≤ B * p ∧ ∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ CP * η) →
      ∫ t in (0 : ℝ)..ts, R t (Φ t Z₀) ≤ ρ := by
    intro ts hts hall
    by_contra hcon
    apply hRZ
    rw [hSR, Set.mem_ofPred_eq]
    refine ⟨ts, hts, fun t ht => ⟨(hall t ht).1, fun i => ((hall t ht).2 i).trans ?_⟩, ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self CP]) hη0
    · have : CRc * L₀ ^ (-cRc) * p ≤ ρ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_pos_of_pos hL₀0 _).le) hp0.le
      linarith [not_le.1 hcon]
  have hjj : ∀ x : ℝ, x ≤ B * p → 2 ≤ ⌊max x 0 / p⌋₊ + 2 ∧ ⌊max x 0 / p⌋₊ + 2 ≤ J ∧
      x ≤ (((⌊max x 0 / p⌋₊ + 2 : ℕ) : ℝ) - 1) * p ∧
      CL * ((⌊max x 0 / p⌋₊ + 2 : ℕ) : ℝ) * p ≤ Cc * (2 * p + max x 0) := by
    intro x hx
    have hy0 : 0 ≤ max x 0 / p := div_nonneg (le_max_right _ _) hp0.le
    have hyB : max x 0 / p ≤ B := by
      rw [div_le_iff₀ hp0]; exact max_le hx (mul_nonneg hB0.le hp0.le)
    refine ⟨by omega, ?_, ?_, ?_⟩
    · have := Nat.floor_le_floor (R := ℝ) hyB
      omega
    · have h1 := Nat.lt_floor_add_one (max x 0 / p)
      push_cast
      have h2 : max x 0 < ((⌊max x 0 / p⌋₊ : ℝ) + 1) * p := by rwa [div_lt_iff₀ hp0] at h1
      linarith only [h2, le_max_left x 0]
    · have h1 := Nat.floor_le hy0
      push_cast
      have h2 : (⌊max x 0 / p⌋₊ : ℝ) * p ≤ max x 0 := by rwa [le_div_iff₀ hp0] at h1
      have h3 : CL * ((⌊max x 0 / p⌋₊ : ℝ) + 2) * p ≤ |CL| * ((⌊max x 0 / p⌋₊ : ℝ) + 2) * p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          hp0.le
      have h4 : |CL| ≤ Cc := by linarith
      have h5 : 0 ≤ 2 * p + max x 0 := by linarith [le_max_right x 0]
      linarith only [h3, mul_le_mul_of_nonneg_left h2 (abs_nonneg CL),
        mul_le_mul_of_nonneg_right h4 h5]
  have hmeshZ : ∀ m : ℕ, (m : ℝ) * h ≤ T → OccupationCondition β 1 C₂' (Φ ((m : ℝ) * h) Z₀) →
      logRatio Φ g fin ((m : ℝ) * h) Z₀ ≤ B * p →
      |P ((m : ℝ) * h) (Φ ((m : ℝ) * h) Z₀)| ≤ δ := by
    intro m hmT hocm hlm'
    have hmM : m ≤ M := Nat.le_floor (by rw [le_div_iff₀ hh0]; exact hmT)
    have hs := hmh m hmM
    obtain ⟨hj2, hjJ, hjl, -⟩ := hjj _ hlm'
    set j := ⌊max (logRatio Φ g fin ((m : ℝ) * h) Z₀) 0 / p⌋₊ + 2 with hjdef
    have hnot : Φ ((m : ℝ) * h) Z₀ ∉
        LogCorrectionBad ω f g Kε P Q R β κ CL c₁ j 1 C₂' ((m : ℝ) * h) := by
      intro hbad
      apply hme
      rw [hSmesh]
      exact Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 (Nat.lt_succ_of_le hmM),
        Set.mem_iUnion₂.2 ⟨j, Finset.mem_Icc.2 ⟨hj2, hjJ⟩,
          (⟨(hGb j hj2 hjJ _ hs).1 hbad, hjl⟩ : Φ ((m : ℝ) * h) Z₀ ∈
            Prod.mk ((m : ℝ) * h) ⁻¹' G j ∧ _)⟩⟩
    simp only [LogCorrectionBad, Set.mem_ofPred_eq, not_and, not_or, not_lt] at hnot
    exact (hnot hocm).1
  have hgoodZ : ∀ t ∈ Set.Icc (0 : ℝ) T, t ∉ {t | t ∈ Set.Icc (0 : ℝ) T ∧ (t, Z₀) ∈ Ex} →
      OccupationCondition β 1 C₂' (Φ t Z₀) → logRatio Φ g fin t Z₀ ≤ B * p →
      |longRcal ω f g Kε t (Φ t Z₀) - Q t (Φ t Z₀)| ≤
        Cc * (2 * p + max (logRatio Φ g fin t Z₀) 0) + R t (Φ t Z₀) := by
    intro t ht htE hoct hlt
    obtain ⟨hj2, hjJ, hjl, hjC⟩ := hjj _ hlt
    set j := ⌊max (logRatio Φ g fin t Z₀) 0 / p⌋₊ + 2 with hjdef
    have hnot : Φ t Z₀ ∉ LogCorrectionBad ω f g Kε P Q R β κ CL c₁ j 1 C₂' t := by
      intro hbad
      apply htE
      refine (show t ∈ Set.Icc (0 : ℝ) T ∧ (t, Z₀) ∈ Ex from ⟨ht, ?_⟩)
      rw [hExdef]
      exact Set.mem_iUnion₂.2 ⟨j, Finset.mem_Icc.2 ⟨hj2, hjJ⟩,
        (⟨(hGb j hj2 hjJ t ht).1 hbad, hjl⟩ : (t, Φ t Z₀) ∈ G j ∧ _)⟩
    simp only [LogCorrectionBad, Set.mem_ofPred_eq, not_and, not_or, not_lt, ← hp] at hnot
    have := (hnot hoct).2
    linarith
  have hlowZ : ∀ m : ℕ, (m : ℝ) * h' ≤ T → -p ≤ logRatio Φ g fin ((m : ℝ) * h') Z₀ := by
    intro m hmT
    have hmM : m ≤ M' := Nat.le_floor (by rw [le_div_iff₀ hh'0]; exact hmT)
    by_contra hcon
    apply hlo
    rw [hSlow]
    exact Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 (Nat.lt_succ_of_le hmM),
      (⟨Set.mem_univ _, by linarith [not_le.1 hcon]⟩ : Φ ((m : ℝ) * h') Z₀ ∈
        (Set.univ : Set (Config N)) ∧ _)⟩
  have hlamLZ : ∀ t ∈ Set.Icc (0 : ℝ) T, |longRcal ω f g Kε t (Φ t Z₀)| ≤ Llam := by
    intro t ht
    refine (hRcalbd 1 one_pos t ht (Φ t Z₀)).trans ?_
    refine (mul_rpow_cutoffScale_le (by linarith [hβ.2]) hN1 (Cσ 1)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hQZ : ∀ t ∈ Set.Icc (0 : ℝ) T, |Q t (Φ t Z₀)| ≤ (N : ℝ) ^ kk := fun t ht => by
    have := hQR t ht (Φ t Z₀); linarith [this.1, this.2]
  have hR0Z : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ R t (Φ t Z₀) := fun t ht => (hQR t ht (Φ t Z₀)).1
  have hRmeas : Measurable (fun t => R t (Φ t Z₀)) := by
    have : Measurable (fun t : ℝ => (t, Φ t Z₀)) :=
      measurable_id.prodMk (hΦc.comp (continuous_id.prodMk continuous_const)).measurable
    exact hRm.comp this
  have hRint : ∀ t ∈ Set.Icc (0 : ℝ) T, IntervalIntegrable (fun s => R s (Φ s Z₀)) volume 0 t := by
    intro t ht
    refine IntegrableOn.intervalIntegrable ?_
    refine Measure.integrableOn_of_bounded (M := (N : ℝ) ^ kk) isCompact_uIcc.measure_lt_top.ne
      hRmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_uIcc fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have := hQR s ⟨hs.1, hs.2.trans ht.2⟩ (Φ s Z₀)
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    linarith [abs_nonneg (Q s (Φ s Z₀))]
  have hEm : MeasurableSet {t | t ∈ Set.Icc (0 : ℝ) T ∧ (t, Z₀) ∈ Ex} :=
    measurableSet_Icc.inter (measurable_prodMk_right hExm)
  have hEη : volume {t | t ∈ Set.Icc (0 : ℝ) T ∧ (t, Z₀) ∈ Ex} ≤ ENNReal.ofReal q := by
    by_contra hcon
    apply hex
    rw [hSexc, Set.mem_ofPred_eq]
    exact not_le.1 hcon
  have hLqh : (N : ℝ) ^ kk * h ≤ δ := le_of_eq (by rw [hh]; field_simp)
  have hLh : Llam * h' ≤ p := le_of_eq (by rw [hh']; field_simp)
  have hsmall : Cl + 4 * δ + ρ + (Llam + (N : ℝ) ^ kk) * q ≤ p := by
    have h1 : 4 * δ ≤ p / 4 := by
      rw [hδ]; linarith only [mul_le_mul_of_nonneg_right hLc₁ hp0.le]
    have h2 : ρ ≤ p / 4 := by
      rw [hρ]; linarith only [mul_le_mul_of_nonneg_right hLcR hp0.le]
    have h3 : (Llam + (N : ℝ) ^ kk) * q ≤ 1 / 8 := by
      have : (Llam + (N : ℝ) ^ kk) * q =
          ((N : ℝ) ^ (4 : ℝ) * Real.exp (-((1 / 2) * p)) * (16 * J * Kσ)) / 16 +
          ((N : ℝ) ^ kk * Real.exp (-((1 / 2) * p)) * (16 * J)) / 16 := by
        rw [hLlam, hq]; ring
      rw [this]; linarith only [e1, e2]
    linarith only [h1, h2, h3, le_abs_self Cl, hpCl, hp1]
  have hcore := trajectory_core (lam := fun t => logRatio Φ g fin t Z₀)
    (lam' := fun t => longRcal ω f g Kε t (Φ t Z₀))
    (pP := fun t => P t (Φ t Z₀)) (Qt := fun t => Q t (Φ t Z₀)) (Rt := fun t => R t (Φ t Z₀))
    (close := fun t => ∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ CP * η)
    (occ := fun t => OccupationCondition β 1 C₂' (Φ t Z₀))
    (E := {t | t ∈ Set.Icc (0 : ℝ) T ∧ (t, Z₀) ∈ Ex}) (L := Llam) (Lq := (N : ℝ) ^ kk)
    (c0 := Cl) hT.le hp0 hCc0 hB (fun t ht => hderiv Z₀ t ht) hlamLZ hPZ hQZ hR0Z hRint
    hpathsZ hoccZ hRbdZ hmeshZ hEm hEη hq0.le hgoodZ hlowZ hl00 hρ0 hh0 hh'0 hLqh hLh hsmall
  have hCPC : |CP| ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hBC : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨fun i t ht => ((hcore t ht).1 i).trans ?_, fun t ht => (hcore t ht).2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right ((le_abs_self CP).trans hCPC) hη0
  · exact mul_le_mul_of_nonneg_right hBC hp0.le

end CoulombCutoff
