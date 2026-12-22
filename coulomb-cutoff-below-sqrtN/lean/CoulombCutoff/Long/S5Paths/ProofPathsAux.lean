module

public import CoulombCutoff.Long.S5Paths.PathcountCore
public import CoulombCutoff.Long.S2Law.PropPaths
public import CoulombCutoff.Long.S2Law.OccupationAux
public import CoulombCutoff.Long.S1Intro.VacuumEst

/-!
# rev3 §5.7: the nearby labels (node B.5.11, tools for `ProofPaths`)

Proof of the near-label count of rev3 L1976-1978 (`NearLabelsStatement` of
`Long/S5Paths/ProofPaths.lean`, proved there as `near_labels` from `near_labels_aux`): in the
extended range, up to the stops, outside probability `O(N^{-D})`, at every time `a ≤ ts` every `i`
has at most `C L^{3.9}` labels `k ≠ i` with `d(Z_i(a), Z_k(a)) < L^{-6.35}`.

Route (the paper's, "inverse stability and a binomial estimate at time zero"):
* `nearAux_initial_close`: up to the stops `d(Z_i(a), Z̄_i(a)) ≤ C_s η` with `Z̄_i(a) = φ_{a,0}(Z_i(0))`,
  `η ≤ L^{-6.35}` and `φ_{0,a}` is `C_φ`-Lipschitz (`vp_bounds_long`, `vacuum_flow_lipschitz`), so
  `d(Z_i(a), Z_k(a)) < L^{-6.35}` gives `‖Z_i(0) - Z_k(0)‖ < C_φ (1 + 2C_s) L^{-6.35}`;
* the binomial tail at time zero is the row Bernstein inequality for the cylinder kernel
  `occKernel id r r` (`occBad_le`, `integral_occKernel_le`), with mean
  `≤ N f_∞ |B_1|² r⁶ ≲ N L^{-38.1} = L^{3.9}` and level `(D + 1) log N ≤ 11 (D + 1) L^{3.9}`;
* a union over the `N` centres.

Differs from the paper: the time-zero event is the Bernstein event `occBad` (not a binomial tail
computed by hand); the radius at time zero is in the max norm of `Phase`.

Main declarations: `near_labels_aux`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `N = L^{42}`. -/
theorem nearAux_N_eq {N : ℕ} : (N : ℝ) = lScale N ^ (42 : ℝ) := by
  unfold lScale
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

/-- `N L^{-38.1} = L^{3.9}`. -/
theorem nearAux_N_mul {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * lScale N ^ (-(38.1 : ℝ)) = lScale N ^ (3.9 : ℝ) := by
  have hL0 : 0 < lScale N := by
    unfold lScale; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  conv_lhs => rw [nearAux_N_eq]
  rw [← Real.rpow_add hL0]; norm_num

/-- `log N ≤ 11 L^{3.9}`. -/
theorem nearAux_log_le {N : ℕ} (hN : 1 ≤ N) : Real.log N ≤ 11 * lScale N ^ (3.9 : ℝ) := by
  have hL0 : 0 < lScale N := by
    unfold lScale; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hP0 : 0 < lScale N ^ (3.9 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have h1 : Real.log N = 42 / 3.9 * Real.log (lScale N ^ (3.9 : ℝ)) := by
    rw [Real.log_rpow hL0, nearAux_N_eq, Real.log_rpow hL0]; ring
  have h2 := Real.log_le_sub_one_of_pos hP0
  rw [h1]; nlinarith

/-- `η ≤ L^{-6.35}` for `β ≤ 14/25`. -/
theorem nearAux_eta_le {β : ℝ} (hβ : β ≤ 14 / 25) {N : ℕ} (hN : 1 ≤ N) :
    etaScale β N ≤ lScale N ^ (-(6.35 : ℝ)) := by
  have hL1 : 1 ≤ lScale N := by
    unfold lScale
    exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  rw [etaScale_eq β (by omega)]
  exact Real.rpow_le_rpow_of_exponent_le hL1 (by unfold QExp; linarith)

/-- **Inverse stability up to the stops** (rev3 L1976-1977): if `d(Z_i(a), φ_{a,0}(Z_i(0)))`,
`d(Z_k(a), φ_{a,0}(Z_k(0))) ≤ C_s η`, `η ≤ ρ`, `d(Z_i(a), Z_k(a)) < ρ` and `φ_{0,a}` is
`K`-Lipschitz (`K ≥ 1`, in the max norm) with `φ_{0,a} ∘ φ_{a,0} = id`, then
`‖Z_i(0) - Z_k(0)‖ < K (1 + 2C_s) ρ`. -/
theorem nearAux_initial_close {φ0 φa : Phase → Phase} {K Cs η ρ : ℝ} (hK : 1 ≤ K)
    (hLip : ∀ y z, ‖φ0 y - φ0 z‖ ≤ K * ‖y - z‖) (hinv : ∀ z, φ0 (φa z) = z)
    {zi zk wi wk : Phase} (hi : phaseDist wi (φa zi) ≤ Cs * η)
    (hk : phaseDist wk (φa zk) ≤ Cs * η) (hη : η ≤ ρ) (hCs : 0 < Cs)
    (hd : phaseDist wi wk < ρ) :
    ‖zk - zi‖ < K * (1 + 2 * Cs) * ρ := by
  have e1 : ‖φa zk - φa zi‖ < (1 + 2 * Cs) * ρ := by
    have a1 : ‖φa zk - wk‖ ≤ Cs * η := by
      rw [norm_sub_rev]; exact (vacuum_norm_sub_le_phaseDist _ _).trans hk
    have a2 : ‖wk - wi‖ < ρ := by
      rw [norm_sub_rev]; exact lt_of_le_of_lt (vacuum_norm_sub_le_phaseDist _ _) hd
    have a3 : ‖wi - φa zi‖ ≤ Cs * η := (vacuum_norm_sub_le_phaseDist _ _).trans hi
    have t1 : ‖φa zk - φa zi‖ ≤ ‖φa zk - wk‖ + ‖wk - wi‖ + ‖wi - φa zi‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (φa zk) wk (φa zi)
      have := norm_sub_le_norm_sub_add_norm_sub wk wi (φa zi)
      linarith
    nlinarith
  calc ‖zk - zi‖ = ‖φ0 (φa zk) - φ0 (φa zi)‖ := by rw [hinv, hinv]
    _ ≤ K * ‖φa zk - φa zi‖ := hLip _ _
    _ < K * ((1 + 2 * Cs) * ρ) := mul_lt_mul_of_pos_left e1 (by linarith)
    _ = K * (1 + 2 * Cs) * ρ := by ring

/-- The datum is bounded: `f_in ≤ F` (`f_in ≲ W ≲ ⟨v⟩^{-n} ≤ 1`). -/
theorem nearAux_fin_bound {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ z, fin z ≤ F := by
  obtain ⟨Cf, hCf0, hCf⟩ := hD.vpLong_fin_le
  obtain ⟨CW, hCW⟩ := hD.W_decay
  have hWle : ∀ z, W z ≤ |CW| := fun z => by
    have h1 : 1 ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) :=
      Real.one_le_sqrt.2 (by nlinarith [norm_nonneg z.2])
    have hs0 : 0 ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hs1 : Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [hD.n_gt])
    calc W z ≤ CW * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) := hCW z
      _ ≤ |CW| * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hs0
      _ ≤ |CW| := mul_le_of_le_one_right (abs_nonneg _) hs1
  exact ⟨Cf * |CW|, by positivity, fun z =>
    (hCf z).trans (mul_le_mul_of_nonneg_left (hWle z) hCf0)⟩

/-- `f_in dz` is a probability measure for a datum of `eq:data`. -/
theorem nearAux_isProb {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) :
    IsProbabilityMeasure (initialMeasure fin) := by
  refine ⟨?_⟩
  unfold initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hD.integrable
      (Filter.Eventually.of_forall fun z => hD.nonneg z), hD.integral_eq_one]
  simp

/-- **Number of nearby labels** (rev3 L1976-1978; B.5.11): the body of `NearLabelsStatement`.
Proof: inverse stability (`nearAux_initial_close`) reduces the event to the time-zero events
`occBad i id r r (D + 1)`, `r = K (1 + 2C_s) L^{-6.35}`, whose union has probability
`≤ N · N^{-(D+1)}` (`occBad_le`); the mean `(N - 1) ∫ k ≤ F |B_1|² K⁶(1 + 2C_s)⁶ L^{3.9}`
(`integral_occKernel_le`, `nearAux_N_mul`) and `log N ≤ 11 L^{3.9}` fix `C`. -/
theorem near_labels_aux :
    PathProbC fun N pd _ _ _ _ C ts Z₀ =>
      67 / 120 < pd.β ∧ ∃ a ∈ Set.Icc (0 : ℝ) ts, ∃ i : Fin N,
        C * lScale N ^ (3.9 : ℝ) <
          (((Finset.univ.erase i).filter (fun k =>
            phaseDist (pd.Φ a Z₀ i) (pd.Φ a Z₀ k) < lScale N ^ (-(6.35 : ℝ)))).card : ℝ) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hD
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  obtain ⟨Cφ, α, hCφ⟩ := vp_bounds_long ω hP.ω_mem T hP.T_pos W n fin hP.datum
  obtain ⟨F, hF0, hF⟩ := nearAux_fin_bound hP.datum
  have := nearAux_isProb hP.datum
  set K : ℝ := max Cφ 1 with hKdef
  have hK1 : 1 ≤ K := le_max_right _ _
  set V : ℝ := volume.real (Metric.ball (0 : Pos) 1) with hVdef
  have hV0 : 0 ≤ V := measureReal_nonneg
  set K₁ : ℝ := F * V ^ 2 * (K * (1 + 2 * Cs)) ^ 6 with hK₁def
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨2 * K₁ + 22 * (D + 1) + 1, fun f φ N Kε hS Φ hΦ => ?_⟩
  have hN : 2 ≤ N := hS.two_le
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL0 : 0 < lScale N := by unfold lScale; exact Real.rpow_pos_of_pos hN0 _
  have hBd := hCφ f hS.sol hS.init φ hS.char
  set ρ : ℝ := lScale N ^ (-(6.35 : ℝ)) with hρdef
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hL0 _
  set r : ℝ := K * (1 + 2 * Cs) * ρ with hrdef
  have hr0 : 0 ≤ r := by positivity
  set μ := initialMeasure fin
  -- the mean of the time-zero kernel
  have hmean : ∀ z, ((N - 1 : ℕ) : ℝ) * ∫ z', occKernel id r r z z' ∂μ ≤
      K₁ * lScale N ^ (3.9 : ℝ) := by
    intro z
    have hi := integral_occKernel_le hF0 hF (MeasurePreserving.id volume) hr0 hr0 z
    have hi0 : 0 ≤ ∫ z', occKernel id r r z z' ∂μ :=
      integral_nonneg fun z' => (occKernel_mem _ _ _ z z').1
    have hN' : ((N - 1 : ℕ) : ℝ) ≤ N := by
      exact_mod_cast Nat.sub_le N 1
    have hr6 : r ^ 6 = (K * (1 + 2 * Cs)) ^ 6 * lScale N ^ (-(38.1 : ℝ)) := by
      rw [hrdef, mul_pow, hρdef, ← Real.rpow_mul_natCast hL0.le]; norm_num
    calc ((N - 1 : ℕ) : ℝ) * ∫ z', occKernel id r r z z' ∂μ
        ≤ N * (F * V ^ 2 * r ^ 3 * r ^ 3) := mul_le_mul hN' hi hi0 hN0.le
      _ = K₁ * ((N : ℝ) * lScale N ^ (-(38.1 : ℝ))) := by
          rw [hK₁def]; linear_combination (N : ℝ) * F * V ^ 2 * hr6
      _ = K₁ * lScale N ^ (3.9 : ℝ) := by rw [nearAux_N_mul hN1]
  -- inclusion in the union of the time-zero Bernstein events
  have hsub : {Z₀ : Config N | ∃ ts ∈ Set.Icc (0 : ℝ) T,
      (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
        B Cs ts Z₀ ∧
      (67 / 120 < β ∧ ∃ a ∈ Set.Icc (0 : ℝ) ts, ∃ i : Fin N,
        (2 * K₁ + 22 * (D + 1) + 1) * lScale N ^ (3.9 : ℝ) <
          (((Finset.univ.erase i).filter (fun k =>
            phaseDist (Φ a Z₀ i) (Φ a Z₀ k) < lScale N ^ (-(6.35 : ℝ)))).card : ℝ))} ⊆
      ⋃ i : Fin N, occBad μ i id r r (D + 1) := by
    rintro Z₀ ⟨ts, hts, hstop, -, a, ha, i, hcnt⟩
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    have haT : a ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ha.1], by linarith [ha.2, hts.2]⟩
    have h0T : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith [hP.T_pos]⟩
    have hLip : ∀ y z, ‖φ 0 a y - φ 0 a z‖ ≤ K * ‖y - z‖ := fun y z =>
      (vacuum_flow_lipschitz hBd h0T haT y z).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hinv : ∀ z, φ 0 a (φ a 0 z) = z := fun z => by
      rw [IsVlasovCharacteristic.comp hω' hS.sol hS.char, hS.char.self]
    have hstopa := (hstop a ⟨ha.1, ha.2⟩).2
    have hη : etaScale β N ≤ ρ := nearAux_eta_le hP.β_mem.2 hN1
    -- each nearby label contributes `1`
    have hcard : (((Finset.univ.erase i).filter (fun k =>
        phaseDist (Φ a Z₀ i) (Φ a Z₀ k) < lScale N ^ (-(6.35 : ℝ)))).card : ℝ) ≤
        ∑ j ∈ Finset.univ.erase i, occKernel id r r (Z₀ i) (Z₀ j) := by
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hj
      · have hc := nearAux_initial_close hK1 hLip hinv (hstopa i) (hstopa j) hη hCs hj
        have hx : ‖(id (Z₀ j)).1 - (id (Z₀ i)).1‖ < r :=
          lt_of_le_of_lt (by rw [← Prod.fst_sub]; exact norm_fst_le _) hc
        have hv : ‖(id (Z₀ j)).2 - (id (Z₀ i)).2‖ < r :=
          lt_of_le_of_lt (by rw [← Prod.snd_sub]; exact norm_snd_le _) hc
        rw [occKernel_eq_one hx hv]
      · exact (occKernel_mem _ _ _ _ _).1
    show 2 * (((N - 1 : ℕ) : ℝ) * ∫ z', occKernel id r r (Z₀ i) z' ∂μ +
      (D + 1) * Real.log N * 1) ≤ ∑ j ∈ Finset.univ.erase i, occKernel id r r (Z₀ i) (Z₀ j)
    have hlog := nearAux_log_le hN1
    have hP0 : 0 < lScale N ^ (3.9 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have hm := hmean (Z₀ i)
    nlinarith
  -- the union bound
  have hNpow : (N : ℝ) * (N : ℝ) ^ (-(D + 1)) = (N : ℝ) ^ (-D) := by
    rw [show -(D + 1) = -D + -1 by ring, Real.rpow_add hN0, Real.rpow_neg_one]
    field_simp
  calc initialLaw fin N _ ≤ initialLaw fin N (⋃ i : Fin N, occBad μ i id r r (D + 1)) :=
        measure_mono hsub
    _ ≤ ∑ i : Fin N, initialLaw fin N (occBad μ i id r r (D + 1)) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal ((N : ℝ) ^ (-(D + 1))) :=
        Finset.sum_le_sum fun i _ => occBad_le hN1 i continuous_id r r (by linarith)
    _ = ENNReal.ofReal ((N : ℝ) * (N : ℝ) ^ (-(D + 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul hN0.le, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 * K₁ + 22 * (D + 1) + 1) * (N : ℝ) ^ (-D)) := by
        rw [hNpow]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ (N : ℝ) ^ (-D) := (Real.rpow_pos_of_pos hN0 _).le
        nlinarith

end CoulombCutoff
