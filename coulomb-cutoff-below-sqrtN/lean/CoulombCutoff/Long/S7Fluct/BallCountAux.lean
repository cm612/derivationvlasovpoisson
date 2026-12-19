module

public import CoulombCutoff.Long.S7Fluct.Pairings
public import CoulombCutoff.Long.S1Intro.VacuumEst

/-!
# Ball counting: the initial-time bound and the transfer (rev3 §7)

Support for `ball_count_bound` (rev3 L2282-2288, R3.7.5; node B.7.5): "with probability
`1 - O_D(N^{-D})` any ball of radius `1/R_*` contains `O_D(1)` of the marks `S_t(Z_i(t))`,
simultaneously in time (by `eq:max`, inverse stability and the conditional binomial bound at time
zero)".

* `ball_count_initial` (leaf, risk M): the binomial bound at time zero: for i.i.d. initial
  points with bounded density and a radius `r` with `N r⁶ ≤ A N^{-c₀}`, with probability
  `1 - O(N^{-D})` every Euclidean ball of radius `r` contains at most `C` of them;
* `crowd_transfer`: inverse stability, a crowded ball `B(ζ, ρ)` of marks `S_t Z_i(t)` at time `t`
  gives a crowded ball of radius `3 L (1 + |t|) ρ` of initial points, given `eq:max` with
  `(1 + |t|) C η ≤ ρ` and an `L`-Lipschitz backward flow;
* metric helpers comparing the Euclidean norm `|·|`, the max norm `‖·‖` and the paper's `d`.

Differs from the paper: none in substance; the binomial bound is stated for Euclidean balls of a
radius `r` with `N r⁶ ≤ A N^{-c₀}` (the paper's `N R_*^{-6} ≪ 1`).

Main declarations: `ball_count_initial`, `crowd_transfer`.
-/

@[expose] public section

namespace CoulombCutoff

namespace BallCountAux

open MeasureTheory

/-- A probability measure with a uniform bound `p` on Euclidean balls of radius `ρ`: under
`μ^{⊗(n+1)}`, the probability that the points `Z_{i.succAbove j}`, `j ∈ S`, all lie in the ball
of radius `ρ` around `Z_i` is at most `p^{|S|}` (cylinder sets of the product measure after
conditioning on `Z_i`, `measurePreserving_piFinSuccAbove`; B.7.5 helper). -/
theorem pi_cluster_le {μ : Measure Phase} [IsProbabilityMeasure μ] {n : ℕ} (i : Fin (n + 1))
    (S : Finset (Fin n)) {ρ : ℝ} {p : ENNReal}
    (hp : ∀ z, μ {w | phaseNormSq (w - z) < ρ ^ 2} ≤ p) :
    Measure.pi (fun _ : Fin (n + 1) => μ)
        {Z | ∀ j ∈ S, phaseNormSq (Z (i.succAbove j) - Z i) < ρ ^ 2} ≤ p ^ S.card := by
  classical
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  set B : Set (Phase × (Fin n → Phase)) := {q | ∀ j ∈ S, phaseNormSq (q.2 j - q.1) < ρ ^ 2}
    with hBdef
  have hcont : ∀ j : Fin n, Continuous (fun q : Phase × (Fin n → Phase) =>
      phaseNormSq (q.2 j - q.1)) := fun j => by
    unfold phaseNormSq
    fun_prop
  have hB : MeasurableSet B := by
    have e : B = ⋂ j ∈ S, {q : Phase × (Fin n → Phase) | phaseNormSq (q.2 j - q.1) < ρ ^ 2} := by
      ext q; simp [hBdef]
    rw [e]
    exact Finset.measurableSet_biInter _ fun j _ =>
      (isOpen_lt (hcont j) continuous_const).measurableSet
  have hpre : {Z : Fin (n + 1) → Phase | ∀ j ∈ S, phaseNormSq (Z (i.succAbove j) - Z i) < ρ ^ 2} =
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Phase) i ⁻¹' B := by
    ext Z
    simp [hBdef, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
      Fin.removeNth]
  rw [hpre, hmp.measure_preimage hB.nullMeasurableSet, Measure.prod_apply hB]
  have hslice : ∀ z : Phase, Prod.mk z ⁻¹' B =
      Set.univ.pi (fun j : Fin n => if j ∈ (S : Set (Fin n)) then
        {w : Phase | phaseNormSq (w - z) < ρ ^ 2} else Set.univ) := by
    intro z
    rw [Set.univ_pi_ite]
    ext Z
    simp [hBdef]
  have hle : ∀ z : Phase, Measure.pi (fun j : Fin n => μ) (Prod.mk z ⁻¹' B) ≤ p ^ S.card := by
    intro z
    rw [hslice z, Measure.pi_pi]
    have e : ∀ j : Fin n, μ (if j ∈ (S : Set (Fin n)) then
        {w : Phase | phaseNormSq (w - z) < ρ ^ 2} else Set.univ) =
        if j ∈ S then μ {w : Phase | phaseNormSq (w - z) < ρ ^ 2} else 1 := by
      intro j
      by_cases hj : j ∈ S
      · simp [hj]
      · simp [hj]
    simp_rw [e]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
    exact Finset.prod_le_pow_card _ _ _ fun j _ => hp z
  calc ∫⁻ z, Measure.pi (fun j : Fin n => μ) (Prod.mk z ⁻¹' B) ∂μ ≤ ∫⁻ _, p ^ S.card ∂μ :=
        lintegral_mono hle
    _ = p ^ S.card := by simp

/-- Euclidean balls of `ℝ⁶` have `f_in dz`-measure `≤ K ρ⁶` (`f_in ≤ C_f W ≤ C_f |C_W|`,
`vpLong_fin_le`, `W_decay`; the ball lies in the product of two balls of `ℝ³`, `addHaar_ball`;
B.7.5 helper). -/
theorem initialMeasure_euclBall_le {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hD : IsLongDatum W n fin) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Phase, ∀ ρ : ℝ, 0 ≤ ρ →
      initialMeasure fin {w | phaseNormSq (w - z) < ρ ^ 2} ≤ ENNReal.ofReal (K * ρ ^ 6) := by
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
  set M : ℝ := Cf * |CW| with hM
  have hM0 : 0 ≤ M := by positivity
  have hF : ∀ z, fin z ≤ M := fun z => (hCf z).trans (mul_le_mul_of_nonneg_left (hWle z) hCf0)
  set V : ENNReal := (volume : Measure Pos) (Metric.ball 0 1) with hV
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨M * V.toReal ^ 2, by positivity, fun z ρ hρ => ?_⟩
  have hsub : {w : Phase | phaseNormSq (w - z) < ρ ^ 2} ⊆ Metric.ball z.1 ρ ×ˢ Metric.ball z.2 ρ := by
    intro w hw
    simp only [Set.mem_ofPred_eq, phaseNormSq, Prod.fst_sub, Prod.snd_sub] at hw
    simp only [Set.mem_prod, Metric.mem_ball, dist_eq_norm]
    constructor
    · nlinarith [norm_nonneg (w.1 - z.1), norm_nonneg (w.2 - z.2)]
    · nlinarith [norm_nonneg (w.1 - z.1), norm_nonneg (w.2 - z.2)]
  have hball : ∀ x : Pos, (volume : Measure Pos) (Metric.ball x ρ) = ENNReal.ofReal (ρ ^ 3) * V := by
    intro x
    rw [Measure.addHaar_ball _ _ hρ, finrank_euclideanSpace_fin]
  calc initialMeasure fin {w | phaseNormSq (w - z) < ρ ^ 2}
      ≤ initialMeasure fin (Metric.ball z.1 ρ ×ˢ Metric.ball z.2 ρ) := measure_mono hsub
    _ ≤ ENNReal.ofReal M * (volume : Measure Phase) (Metric.ball z.1 ρ ×ˢ Metric.ball z.2 ρ) := by
        unfold initialMeasure
        rw [withDensity_apply _ (measurableSet_ball.prod measurableSet_ball)]
        calc ∫⁻ a in Metric.ball z.1 ρ ×ˢ Metric.ball z.2 ρ, ENNReal.ofReal (fin a)
            ≤ ∫⁻ _ in Metric.ball z.1 ρ ×ˢ Metric.ball z.2 ρ, ENNReal.ofReal M :=
              lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hF a)
          _ = _ := by rw [setLIntegral_const]
    _ = ENNReal.ofReal M * ((ENNReal.ofReal (ρ ^ 3) * V) * (ENNReal.ofReal (ρ ^ 3) * V)) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, hball, hball]
    _ = ENNReal.ofReal (M * V.toReal ^ 2 * ρ ^ 6) := by
        rw [← ENNReal.ofReal_toReal hVt, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM0]
        congr 1
        rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        ring
    _ = ENNReal.ofReal (M * V.toReal ^ 2 * ρ ^ 6) := rfl

/-- **Ball counting at time zero** (rev3 L2286-2288, "the conditional binomial bound at time
zero"; B.7.5 leaf, risk M): for a datum of `eq:data` (bounded density), `A`, `c₀ > 0`, `D > 0`
there is `C` such that for `N ≥ 2` and `r > 0` with `N r⁶ ≤ A N^{-c₀}`, outside an
`initialLaw`-outer measure `≤ C N^{-D}` every Euclidean ball of radius `r` contains at most `C`
initial points.
Informal proof: `f_in ≤ M` (`holder` at `s = 1/2` and `W_decay`); tile `ℝ⁶` by cubes of side `r`;
a ball of radius `r` meets at most `3⁶` cubes, so a ball with more than `3⁶ m` points gives a cube
with `m` points; for a fixed cube `Q`, `P(#{j : Z_j ∈ Q} ≥ m) ≤ C(N,m) μ(Q)^m` (cylinder sets of
the product measure); summing over cubes, `∑_Q μ(Q)^m ≤ (M r⁶)^{m-1}`, so the probability is
`≤ N (M N r⁶)^{m-1} ≤ C N^{1 - c₀ (m-1)} ≤ C N^{-D}` for `m - 1 ≥ (D + 1)/c₀`. -/
theorem ball_count_initial :
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
    ∀ A c₀ D : ℝ, 0 < c₀ → 0 < D → ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ r : ℝ, 0 < r →
      (N : ℝ) * r ^ 6 ≤ A * (N : ℝ) ^ (-c₀) →
      initialLaw fin N {Z₀ | ∃ ζ : Phase, C < ((Finset.univ.filter (fun i : Fin N =>
          phaseNormSq (Z₀ i - ζ) < r ^ 2)).card : ℝ)} ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  intro W n fin hD A c₀ D hc₀ hD0
  classical
  obtain ⟨K, hK0, hK⟩ := initialMeasure_euclBall_le hD
  set m : ℕ := ⌈(D + 1) / c₀⌉₊ with hm
  set P : ℝ := 64 * K * |A| with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨max (m : ℝ) (P ^ m), ?_⟩
  intro N hN r hr hNr
  have hprob : IsProbabilityMeasure (initialMeasure fin) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hD.integrable
        (Filter.Eventually.of_forall fun z => hD.nonneg z), hD.integral_eq_one]
    simp
  obtain ⟨n', rfl⟩ : ∃ n', N = n' + 1 := ⟨N - 1, by omega⟩
  set p : ENNReal := ENNReal.ofReal (K * (2 * r) ^ 6) with hpdef
  have hp : ∀ z, initialMeasure fin {w | phaseNormSq (w - z) < (2 * r) ^ 2} ≤ p :=
    fun z => hK z (2 * r) (by positivity)
  -- covering by clusters around one point
  have hcov : {Z₀ : Config (n' + 1) | ∃ ζ : Phase, max (m : ℝ) (P ^ m) <
      ((Finset.univ.filter (fun i : Fin (n' + 1) => phaseNormSq (Z₀ i - ζ) < r ^ 2)).card : ℝ)} ⊆
      ⋃ i : Fin (n' + 1), ⋃ S ∈ (Finset.univ : Finset (Fin n')).powersetCard m,
        {Z : Config (n' + 1) | ∀ j ∈ S, phaseNormSq (Z (i.succAbove j) - Z i) < (2 * r) ^ 2} := by
    intro Z ⟨ζ, hζ⟩
    set T := Finset.univ.filter (fun i : Fin (n' + 1) => phaseNormSq (Z i - ζ) < r ^ 2) with hT
    have hmT : m < T.card := by
      have : (m : ℝ) < T.card := (le_max_left _ _).trans_lt hζ
      exact_mod_cast this
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    set S' := Finset.univ.filter (fun j : Fin n' => i.succAbove j ∈ T) with hS'
    have hTsub : T ⊆ insert i (S'.map ⟨i.succAbove, Fin.succAbove_right_injective⟩) := by
      intro j hj
      rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨j', rfl⟩
      · rw [h]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨j', ?_, rfl⟩)
        simp [hS', hj]
    have hcard : m ≤ S'.card := by
      have := (Finset.card_le_card hTsub).trans (Finset.card_insert_le _ _)
      rw [Finset.card_map] at this
      omega
    obtain ⟨S, hSS', hScard⟩ := Finset.exists_subset_card_eq hcard
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨i, S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hScard⟩, fun j hj => ?_⟩
    have hj' : i.succAbove j ∈ T := (Finset.mem_filter.1 (hSS' hj)).2
    have h1 : phaseNormSq (Z (i.succAbove j) - ζ) < r ^ 2 := (Finset.mem_filter.1 hj').2
    have h2 : phaseNormSq (Z i - ζ) < r ^ 2 := (Finset.mem_filter.1 hi).2
    have hadd : ∀ a b : Phase, phaseNormSq (a + b) ≤ 2 * phaseNormSq a + 2 * phaseNormSq b := by
      intro a b
      unfold phaseNormSq
      simp only [Prod.fst_add, Prod.snd_add]
      have h1 := norm_add_le a.1 b.1
      have h2 := norm_add_le a.2 b.2
      nlinarith [norm_nonneg (a.1 + b.1), norm_nonneg (a.2 + b.2), norm_nonneg a.1,
        norm_nonneg b.1, norm_nonneg a.2, norm_nonneg b.2, sq_nonneg (‖a.1‖ - ‖b.1‖),
        sq_nonneg (‖a.2‖ - ‖b.2‖)]
    have h3 := hadd (Z (i.succAbove j) - ζ) (ζ - Z i)
    have e : phaseNormSq (ζ - Z i) = phaseNormSq (Z i - ζ) := by
      unfold phaseNormSq
      simp only [Prod.fst_sub, Prod.snd_sub]
      rw [norm_sub_rev ζ.1, norm_sub_rev ζ.2]
    rw [show Z (i.succAbove j) - ζ + (ζ - Z i) = Z (i.succAbove j) - Z i by abel, e] at h3
    nlinarith
  -- union bound
  have hU : initialLaw fin (n' + 1) {Z₀ : Config (n' + 1) | ∃ ζ : Phase, max (m : ℝ) (P ^ m) <
      ((Finset.univ.filter (fun i : Fin (n' + 1) => phaseNormSq (Z₀ i - ζ) < r ^ 2)).card : ℝ)} ≤
      ((n' + 1 : ℕ) : ENNReal) * ((n'.choose m : ℕ) : ENNReal) * p ^ m := by
    refine (measure_mono hcov).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    have hi : ∀ i : Fin (n' + 1), initialLaw fin (n' + 1) (⋃ S ∈ (Finset.univ :
        Finset (Fin n')).powersetCard m, {Z : Config (n' + 1) | ∀ j ∈ S,
          phaseNormSq (Z (i.succAbove j) - Z i) < (2 * r) ^ 2}) ≤ ((n'.choose m : ℕ) : ENNReal) * p ^ m := by
      intro i
      refine (measure_biUnion_finset_le _ _).trans ?_
      calc ∑ S ∈ (Finset.univ : Finset (Fin n')).powersetCard m, initialLaw fin (n' + 1)
            {Z : Config (n' + 1) | ∀ j ∈ S, phaseNormSq (Z (i.succAbove j) - Z i) < (2 * r) ^ 2}
          ≤ ∑ S ∈ (Finset.univ : Finset (Fin n')).powersetCard m, p ^ m := by
            refine Finset.sum_le_sum fun S hS => ?_
            have := pi_cluster_le (μ := initialMeasure fin) i S hp
            rwa [(Finset.mem_powersetCard.1 hS).2] at this
        _ = _ := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  refine hU.trans ?_
  -- arithmetic
  set Nr : ℝ := ((n' + 1 : ℕ) : ℝ) with hNrdef
  have hN1 : (1 : ℝ) ≤ Nr := by rw [hNrdef]; exact_mod_cast (by omega : 1 ≤ n' + 1)
  have hNpos : (0 : ℝ) < Nr := by linarith
  have hch : ((n'.choose m : ℕ) : ℝ) ≤ Nr ^ m := by
    have h1 : n'.choose m ≤ n' ^ m := Nat.choose_le_pow n' m
    have h2 : (n' : ℝ) ^ m ≤ Nr ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by rw [hNrdef]; push_cast; linarith) m
    calc ((n'.choose m : ℕ) : ℝ) ≤ ((n' ^ m : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (n' : ℝ) ^ m := by push_cast; ring
      _ ≤ Nr ^ m := h2
  have hNp : Nr * (K * (2 * r) ^ 6) ≤ P * Nr ^ (-c₀) := by
    have : Nr * (K * (2 * r) ^ 6) = 64 * K * (Nr * r ^ 6) := by ring
    rw [this, hP]
    have h1 : Nr * r ^ 6 ≤ |A| * Nr ^ (-c₀) :=
      hNr.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hNpos.le _))
    calc 64 * K * (Nr * r ^ 6) ≤ 64 * K * (|A| * Nr ^ (-c₀)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 64 * K * |A| * Nr ^ (-c₀) := by ring
  have hmc : D + 1 ≤ c₀ * m := by
    have := Nat.le_ceil ((D + 1) / c₀)
    rw [← hm] at this
    rw [div_le_iff₀ hc₀] at this
    linarith
  have hpow : Nr * (Nr ^ (-c₀)) ^ m ≤ Nr ^ (-D) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    calc Nr * Nr ^ (-c₀ * (m : ℝ)) = Nr ^ (1 + -c₀ * (m : ℝ)) := by
          rw [Real.rpow_add hNpos, Real.rpow_one]
      _ ≤ Nr ^ (-D) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hreal : Nr * ((n'.choose m : ℕ) : ℝ) * (K * (2 * r) ^ 6) ^ m ≤
      max (m : ℝ) (P ^ m) * Nr ^ (-D) := by
    have hk0 : 0 ≤ K * (2 * r) ^ 6 := by positivity
    calc Nr * ((n'.choose m : ℕ) : ℝ) * (K * (2 * r) ^ 6) ^ m
        ≤ Nr * Nr ^ m * (K * (2 * r) ^ 6) ^ m := by gcongr
      _ = Nr * (Nr * (K * (2 * r) ^ 6)) ^ m := by ring
      _ ≤ Nr * (P * Nr ^ (-c₀)) ^ m := by
          gcongr
      _ = P ^ m * (Nr * (Nr ^ (-c₀)) ^ m) := by ring
      _ ≤ P ^ m * Nr ^ (-D) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ max (m : ℝ) (P ^ m) * Nr ^ (-D) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hNpos.le _)
  calc ((n' + 1 : ℕ) : ENNReal) * ((n'.choose m : ℕ) : ENNReal) * p ^ m
      = ENNReal.ofReal (Nr * ((n'.choose m : ℕ) : ℝ) * (K * (2 * r) ^ 6) ^ m) := by
        rw [hpdef, ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), hNrdef, ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (max (m : ℝ) (P ^ m) * Nr ^ (-D)) := ENNReal.ofReal_le_ofReal hreal


/-- `|S_s u - S_s w| ≤ (1 + |s|)|u - w|` in the max norm. -/
theorem norm_xShear_sub_le (s : ℝ) (u w : Phase) :
    ‖xShear s u - xShear s w‖ ≤ (1 + |s|) * ‖u - w‖ := by
  simp only [xShear, Prod.norm_def, Prod.mk_sub_mk, Prod.fst_sub, Prod.snd_sub]
  have h1 : ‖(u - w).1‖ ≤ ‖u - w‖ := norm_fst_le _
  have h2 : ‖(u - w).2‖ ≤ ‖u - w‖ := norm_snd_le _
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
  have e : u.1 + s • u.2 - (w.1 + s • w.2) = (u.1 - w.1) + s • (u.2 - w.2) := by
    rw [smul_sub]; abel
  rw [e]
  have h3 := norm_add_le (u.1 - w.1) (s • (u.2 - w.2))
  rw [norm_smul, Real.norm_eq_abs] at h3
  have hs := abs_nonneg s
  have m1 : ‖u.1 - w.1‖ ≤ max ‖u.1 - w.1‖ ‖u.2 - w.2‖ := le_max_left _ _
  have m2 : ‖u.2 - w.2‖ ≤ max ‖u.1 - w.1‖ ‖u.2 - w.2‖ := le_max_right _ _
  have m0 : 0 ≤ ‖u.2 - w.2‖ := norm_nonneg _
  refine max_le ?_ ?_
  · nlinarith
  · nlinarith

/-- `d(S_s x, S_s y) ≤ (1 + |s|) d(x, y)`. -/
theorem phaseDist_xShear_le (s : ℝ) (x y : Phase) :
    phaseDist (xShear s x) (xShear s y) ≤ (1 + |s|) * phaseDist x y := by
  unfold phaseDist xShear
  simp only
  have e : x.1 + s • x.2 - (y.1 + s • y.2) = (x.1 - y.1) + s • (x.2 - y.2) := by
    rw [smul_sub]; abel
  rw [e]
  have h3 := norm_add_le (x.1 - y.1) (s • (x.2 - y.2))
  rw [norm_smul, Real.norm_eq_abs] at h3
  have hs := abs_nonneg s
  nlinarith [norm_nonneg (x.1 - y.1), norm_nonneg (x.2 - y.2)]

/-- `|x - y|² ≤ d(x, y)²` (the Euclidean distance is below the paper's `d`). -/
theorem phaseNormSq_le_phaseDist (x y : Phase) : phaseNormSq (x - y) ≤ phaseDist x y ^ 2 := by
  unfold phaseNormSq phaseDist
  simp only [Prod.fst_sub, Prod.snd_sub]
  nlinarith [norm_nonneg (x.1 - y.1), norm_nonneg (x.2 - y.2)]

/-- `|u|² ≤ 2 ‖u‖²` (max norm). -/
theorem phaseNormSq_le_two_norm_sq (u : Phase) : phaseNormSq u ≤ 2 * ‖u‖ ^ 2 := by
  unfold phaseNormSq
  have h1 : ‖u.1‖ ≤ ‖u‖ := norm_fst_le u
  have h2 : ‖u.2‖ ≤ ‖u‖ := norm_snd_le u
  nlinarith [norm_nonneg u.1, norm_nonneg u.2]

/-- `‖u‖² ≤ |u|²` (max norm below Euclidean). -/
theorem norm_sq_le_phaseNormSq (u : Phase) : ‖u‖ ^ 2 ≤ phaseNormSq u := by
  unfold phaseNormSq
  rw [Prod.norm_def]
  rcases le_total ‖u.1‖ ‖u.2‖ with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg ‖u.1‖]
  · rw [max_eq_left h]; nlinarith [sq_nonneg ‖u.2‖]

/-- `|a + b|² ≤ 2|a|² + 2|b|²`. -/
theorem phaseNormSq_add_le2 (a b : Phase) :
    phaseNormSq (a + b) ≤ 2 * phaseNormSq a + 2 * phaseNormSq b := by
  unfold phaseNormSq
  simp only [Prod.fst_add, Prod.snd_add]
  have h1 := norm_add_le a.1 b.1
  have h2 := norm_add_le a.2 b.2
  nlinarith [norm_nonneg (a.1 + b.1), norm_nonneg (a.2 + b.2), norm_nonneg a.1, norm_nonneg b.1,
    norm_nonneg a.2, norm_nonneg b.2, sq_nonneg (‖a.1‖ - ‖b.1‖), sq_nonneg (‖a.2‖ - ‖b.2‖)]

/-- **Transfer of a crowded ball to time zero** (inverse stability): if `d(z_t, y) ≤ δ`,
`(1 + |t|) δ ≤ ρ`, `|S_t z_t - ζ| < ρ`, and `z_0 = φ_0(S_t^{-1} S_t y)` with `φ_0` `L`-Lipschitz (max
norm), then `|z_0 - φ_0(S_t^{-1} ζ)| < 3 L (1 + |t|) ρ`. -/
theorem crowd_transfer {φ0 : Phase → Phase} {L t δ ρ : ℝ} (hL : 0 < L)
    (hlip : ∀ a b, ‖φ0 a - φ0 b‖ ≤ L * ‖a - b‖) {z0 zt y ζ : Phase}
    (hinv : φ0 (xShear t (xShear (-t) y)) = z0)
    (hd : phaseDist zt y ≤ δ) (hδ : (1 + |t|) * δ ≤ ρ) (hρ : 0 ≤ ρ)
    (hz : phaseNormSq (xShear (-t) zt - ζ) < ρ ^ 2) :
    phaseNormSq (z0 - φ0 (xShear t ζ)) < (3 * L * (1 + |t|) * ρ) ^ 2 := by
  set a := xShear (-t) y
  have h1 : phaseNormSq (xShear (-t) zt - a) ≤ ρ ^ 2 := by
    refine (phaseNormSq_le_phaseDist _ _).trans ?_
    have hsh := phaseDist_xShear_le (-t) zt y
    rw [abs_neg] at hsh
    have h0 : 0 ≤ phaseDist (xShear (-t) zt) (xShear (-t) y) := by
      unfold phaseDist; positivity
    have hle : phaseDist (xShear (-t) zt) (xShear (-t) y) ≤ ρ := by
      have : (1 + |t|) * phaseDist zt y ≤ (1 + |t|) * δ :=
        mul_le_mul_of_nonneg_left hd (by linarith [abs_nonneg t])
      linarith
    nlinarith
  have h2 : phaseNormSq (a - ζ) < 4 * ρ ^ 2 := by
    have := phaseNormSq_add_le2 (a - xShear (-t) zt) (xShear (-t) zt - ζ)
    rw [show a - xShear (-t) zt + (xShear (-t) zt - ζ) = a - ζ by abel] at this
    have e : phaseNormSq (a - xShear (-t) zt) = phaseNormSq (xShear (-t) zt - a) := by
      unfold phaseNormSq; simp only [Prod.fst_sub, Prod.snd_sub]
      rw [norm_sub_rev (a.1), norm_sub_rev a.2]
    linarith
  have h3 : ‖z0 - φ0 (xShear t ζ)‖ ≤ L * ((1 + |t|) * ‖a - ζ‖) := by
    rw [← hinv]
    exact (hlip _ _).trans (mul_le_mul_of_nonneg_left (norm_xShear_sub_le t a ζ) hL.le)
  have h4 : ‖a - ζ‖ < 2 * ρ := by
    have := norm_sq_le_phaseNormSq (a - ζ)
    nlinarith [norm_nonneg (a - ζ)]
  have h5 := phaseNormSq_le_two_norm_sq (z0 - φ0 (xShear t ζ))
  have ht := abs_nonneg t
  have h6 : ‖z0 - φ0 (xShear t ζ)‖ ≤ L * (1 + |t|) * (2 * ρ) := by
    calc _ ≤ L * ((1 + |t|) * ‖a - ζ‖) := h3
      _ ≤ L * ((1 + |t|) * (2 * ρ)) := by gcongr
      _ = _ := by ring
  have h7 : 0 ≤ ‖z0 - φ0 (xShear t ζ)‖ := norm_nonneg _
  have hpos : 0 < L * (1 + |t|) := mul_pos hL (by linarith)
  have h8 : ‖z0 - φ0 (xShear t ζ)‖ ^ 2 ≤ (L * (1 + |t|) * (2 * ρ)) ^ 2 :=
    pow_le_pow_left₀ h7 h6 2
  have hρ' : 0 < ρ := by
    by_contra hcon
    have : ρ = 0 := le_antisymm (not_lt.1 hcon) hρ
    rw [this] at h4; linarith [norm_nonneg (a - ζ)]
  nlinarith [mul_pos hpos hρ']

end BallCountAux

end CoulombCutoff
