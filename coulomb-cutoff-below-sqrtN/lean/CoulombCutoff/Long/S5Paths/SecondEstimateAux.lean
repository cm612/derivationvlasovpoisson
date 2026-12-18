module

public import CoulombCutoff.Long.S5Paths.SlowPartners
public import CoulombCutoff.Long.S5Paths.Exponents
public import CoulombCutoff.Short.S3Product.ForceRows
public import CoulombCutoff.Infra.Probability.Bernstein

/-!
# rev3 §5.5: auxiliary lemmas for the second estimate (node B.5.10)

Auxiliary file for `second_estimate` (rev3 L1870-1882).  For a prescribed set `I` of `n` labels at
the product law, the truncated counts `X_k = min(D, #{j ∈ I : R(z_j, z_k)})`, `k ∉ I`, are
conditionally on `(z_j)_{j ∈ I}` independent, `[0, D]`-valued, with mean `≤ n p` (`p` the row
bound of `R`).  Bernstein (`bernstein_sum_le`) gives
`P(∑_k X_k ≥ 2(n N p + t D)) ≤ e^{-t}` for each `I` (`secAux_trunc_fixed`, after conditioning on
the coordinates of `I`, `secAux_pi_piecewise_le`), and the union over the `binom(N, n) ≤ N^n` sets
`I` gives `N^n e^{-t}` (`secAux_trunc_tail`).  With `t = 𝒫/2` and `n log N ≤ 𝒫/4`
(`secAux_nSet_log_le`) this is `e^{-𝒫/4}`.

The row bound `p ≲ K W min(W³,1)(l + Kη)²` is `eq:pathtube` (`pathtube_bound`) on `[0, K]` from the
start `a + qK`; since `a + qK + K` may exceed `T` by less than `K ≤ 1`, the path tube estimate is
used up to `T + 1` (`PathtubeExtStatement`, `pathtube_bound_ext`: the proof of `pathtube_bound`
with the constants `secAux_consts_ext` of `pathAux_consts` for the horizon `T + 1`).

Differs from the paper: explicit constant `2` in Bernstein; the union over `I` is inside the
product law (the transfer to the actual law is `second_transfer`, `ProofPaths.lean`).

Main declarations: `secAux_pi_piecewise_le`, `secAux_trunc_fixed`, `secAux_trunc_tail`,
`secAux_nSet_log_le`, `PathtubeExtStatement`, `pathtube_bound_ext`, `secAux_second_estimate`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Metric

section Generic

variable {α : Type*} [MeasurableSpace α]

omit [MeasurableSpace α] in
/-- Updating one coordinate outside `I` before freezing the coordinates of `I`. -/
theorem secAux_piecewise_update {N : ℕ} (I : Finset (Fin N)) {i : Fin N} (hi : i ∉ I)
    (y Z : Fin N → α) (z : α) :
    I.piecewise y (Function.update Z i z) = (insert i I).piecewise (Function.update y i z) Z := by
  funext j
  by_cases hj : j ∈ I
  · have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [Finset.piecewise_eq_of_mem _ _ _ hj,
      Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_insert_of_mem hj), Function.update_of_ne hji]
  · by_cases hji : j = i
    · subst hji
      rw [Finset.piecewise_eq_of_notMem _ _ _ hj,
        Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_insert_self _ _), Function.update_self,
        Function.update_self]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hj,
        Finset.piecewise_eq_of_notMem _ _ _ (by simp [hj, hji]), Function.update_of_ne hji]

/-- Freezing the coordinates of `I` is measurable. -/
theorem secAux_measurable_piecewise {N : ℕ} (I : Finset (Fin N)) (y : Fin N → α) :
    Measurable (fun Z : Fin N → α => I.piecewise y Z) := by
  refine measurable_pi_iff.2 (fun j => ?_)
  by_cases hj : j ∈ I
  · simp only [Finset.piecewise_eq_of_mem _ _ _ hj]; exact measurable_const
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ hj]; exact measurable_pi_apply j

/-- **Conditioning on the coordinates of a finite set** (Fubini): if, for every value `y` of the
coordinates in `I`, the event with these coordinates frozen has probability `≤ q`, then the event
has probability `≤ q`.  Induction on `I` with `pi_centre_le`. -/
theorem secAux_pi_piecewise_le (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ}
    (I : Finset (Fin N)) :
    ∀ B : Set (Fin N → α), MeasurableSet B → ∀ q : ENNReal,
      (∀ y : Fin N → α, Measure.pi (fun _ : Fin N => μ) {Z | I.piecewise y Z ∈ B} ≤ q) →
      Measure.pi (fun _ : Fin N => μ) B ≤ q := by
  induction I using Finset.induction_on with
  | empty =>
    intro B _ q hq
    have hne : (Set.univ : Set α).Nonempty := nonempty_of_measure_ne_zero (μ := μ) (by simp)
    obtain ⟨z, -⟩ := hne
    simpa only [Finset.piecewise_empty, Set.ofPred_mem_eq] using hq (fun _ => z)
  | insert i I hi ih =>
    intro B hB q hq
    refine ih B hB q (fun y => ?_)
    have hB' : MeasurableSet {Z : Fin N → α | I.piecewise y Z ∈ B} :=
      secAux_measurable_piecewise I y hB
    refine pi_centre_le μ i _ hB' q (fun z => ?_)
    have := hq (Function.update y i z)
    simpa only [Set.mem_ofPred_eq, secAux_piecewise_update I hi] using this

/-- **Bernstein for the truncated counts at frozen marks of `I`** (rev3 L1873-1879): for fixed
marks `y_j`, `j ∈ I`, the variables `min(D, #{j ∈ I : (y_j, z_k) ∈ R})`, `k ∉ I`, are independent,
`[0, D]`-valued, with mean `≤ |I| p`; their sum exceeds `2(|I| N p + t D)` with probability
`≤ e^{-t}` (`bernstein_sum_le`). -/
theorem secAux_trunc_fixed (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ}
    (I : Finset (Fin N)) (R : Set (α × α)) (hR : MeasurableSet R) {p D t : ℝ} (hD : 0 < D)
    (ht : 0 ≤ t) (hp0 : 0 ≤ p) (hp : ∀ z, μ {z' | (z, z') ∈ R} ≤ ENNReal.ofReal p)
    (y : Fin N → α) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | 2 * ((I.card : ℝ) * N * p + t * D) ≤
        ∑ k ∈ Iᶜ, min D (∑ j ∈ I, R.indicator (1 : α × α → ℝ) (y j, Z k))} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  set G : α → ℝ := fun w => min D (∑ j ∈ I, R.indicator (1 : α × α → ℝ) (y j, w)) with hG
  have hRj : ∀ j, MeasurableSet {w : α | (y j, w) ∈ R} := fun j =>
    hR.preimage (measurable_const.prodMk measurable_id)
  have hcard : ∀ w, ∑ j ∈ I, R.indicator (1 : α × α → ℝ) (y j, w) =
      ∑ j ∈ I, Set.indicator {w : α | (y j, w) ∈ R} (1 : α → ℝ) w := by
    intro w
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : (y j, w) ∈ R
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show w ∈ {w : α | (y j, w) ∈ R} from h)]
      rfl
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show w ∉ {w : α | (y j, w) ∈ R} from h)]
  have hGm : Measurable G := by
    refine Measurable.min measurable_const ?_
    have : (fun w => ∑ j ∈ I, R.indicator (1 : α × α → ℝ) (y j, w)) =
        fun w => ∑ j ∈ I, Set.indicator {w : α | (y j, w) ∈ R} (1 : α → ℝ) w := funext hcard
    rw [this]
    exact Finset.measurable_sum _ (fun j _ => measurable_const.indicator (hRj j))
  have hG0 : ∀ w, 0 ≤ G w := fun w => le_min hD.le (Finset.sum_nonneg (fun j _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  have hGD : ∀ w, G w ≤ D := fun w => min_le_left _ _
  have hGint : ∫ w, G w ∂μ ≤ I.card * p := by
    have hind : ∀ j ∈ I, Integrable (Set.indicator {w : α | (y j, w) ∈ R} (1 : α → ℝ)) μ :=
      fun j _ => (integrable_const (1 : ℝ)).indicator (hRj j)
    have hsumI : Integrable (fun w => ∑ j ∈ I, Set.indicator {w : α | (y j, w) ∈ R}
        (1 : α → ℝ) w) μ := integrable_finsetSum _ hind
    calc ∫ w, G w ∂μ ≤ ∫ w, ∑ j ∈ I, Set.indicator {w : α | (y j, w) ∈ R} (1 : α → ℝ) w ∂μ := by
          refine integral_mono ?_ hsumI (fun w => ?_)
          · exact (integrable_const D).mono' hGm.aestronglyMeasurable
              (Filter.Eventually.of_forall fun w => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hG0 w)]; exact hGD w)
          · rw [← hcard w]; exact min_le_right _ _
      _ = ∑ j ∈ I, μ.real {w : α | (y j, w) ∈ R} := by
          rw [integral_finsetSum _ hind]
          exact Finset.sum_congr rfl (fun j _ => integral_indicator_one (hRj j))
      _ ≤ ∑ _j ∈ I, p := Finset.sum_le_sum (fun j _ => by
          rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hp0 (hp (y j)))
      _ = I.card * p := by rw [Finset.sum_const, nsmul_eq_mul]
  set S : Finset (Fin N) := Iᶜ with hS
  set P := Measure.pi (fun _ : Fin N => μ) with hP
  set X : Fin S.card → (Fin N → α) → ℝ :=
    fun a Z => G (Z ((S.equivFin.symm a : S) : Fin N)) with hX
  have hXm : ∀ a, Measurable (X a) := fun a => hGm.comp (measurable_pi_apply _)
  have hind : iIndepFun X P := indep_coords μ S G hGm
  have hbd : ∀ a, ∀ᵐ Z ∂P, X a Z ∈ Set.Icc (0 : ℝ) D := fun a =>
    Filter.Eventually.of_forall (fun Z => ⟨hG0 _, hGD _⟩)
  have hint : ∀ a, ∫ Z, X a Z ∂P = ∫ w, G w ∂μ := fun a =>
    integral_pi_eval μ _ G hGm.aestronglyMeasurable
  have hB := bernstein_sum_le P X D hD hXm hind hbd t ht
  refine le_trans (measure_mono ?_) hB
  intro Z hZ
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  have e1 : ∑ k ∈ S, G (Z k) = ∑ a, X a Z := (sum_equivFin_symm S (fun k => G (Z k))).symm
  have e2 : ∑ a, ∫ Z, X a Z ∂P ≤ (I.card : ℝ) * N * p := by
    simp only [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hSN : (S.card : ℝ) ≤ N := by
      have := Finset.card_le_univ S
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hIp : 0 ≤ (I.card : ℝ) * p := by positivity
    calc (S.card : ℝ) * ∫ w, G w ∂μ ≤ S.card * (I.card * p) :=
          mul_le_mul_of_nonneg_left hGint (Nat.cast_nonneg _)
      _ ≤ N * (I.card * p) := mul_le_mul_of_nonneg_right hSN hIp
      _ = (I.card : ℝ) * N * p := by ring
  have e3 : ∑ k ∈ S, G (Z k) =
      ∑ k ∈ Iᶜ, min D (∑ j ∈ I, R.indicator (1 : α × α → ℝ) (y j, Z k)) := rfl
  rw [← e3, e1] at hZ
  linarith

/-- **The truncated pair count for all prescribed sets** (rev3 L1870-1882): under `μ^{⊗N}`, for a
measurable relation `R` with row bound `p`, the probability that some set `I` of `n` labels has
`∑_{k ∉ I} min(D, #{j ∈ I : (z_j, z_k) ∈ R}) ≥ 2(n N p + t D)` is `≤ N^n e^{-t}`. -/
theorem secAux_trunc_tail (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ}
    (R : Set (α × α)) (hR : MeasurableSet R) {p D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t) (hp0 : 0 ≤ p)
    (hp : ∀ z, μ {z' | (z, z') ∈ R} ≤ ENNReal.ofReal p) (n : ℕ) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ I : Finset (Fin N), I.card = n ∧ 2 * ((n : ℝ) * N * p + t * D) ≤
        ∑ k ∈ Iᶜ, min D (∑ j ∈ I, R.indicator (1 : α × α → ℝ) (Z j, Z k))} ≤
      ENNReal.ofReal ((N : ℝ) ^ n * Real.exp (-t)) := by
  set P := Measure.pi (fun _ : Fin N => μ) with hP
  set E : Finset (Fin N) → Set (Fin N → α) := fun I => {Z | 2 * ((n : ℝ) * N * p + t * D) ≤
    ∑ k ∈ Iᶜ, min D (∑ j ∈ I, R.indicator (1 : α × α → ℝ) (Z j, Z k))} with hE
  have hsub : {Z | ∃ I : Finset (Fin N), I.card = n ∧ 2 * ((n : ℝ) * N * p + t * D) ≤
      ∑ k ∈ Iᶜ, min D (∑ j ∈ I, R.indicator (1 : α × α → ℝ) (Z j, Z k))} ⊆
      ⋃ I ∈ Finset.powersetCard n (Finset.univ : Finset (Fin N)), E I := by
    rintro Z ⟨I, hI, hZ⟩
    exact Set.mem_biUnion (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hI⟩) hZ
  have hEm : ∀ I, MeasurableSet (E I) := by
    intro I
    refine measurableSet_le measurable_const (Finset.measurable_sum _ (fun k _ => ?_))
    refine Measurable.min measurable_const (Finset.measurable_sum _ (fun j _ => ?_))
    exact (measurable_const.indicator hR).comp
      ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
  have hterm : ∀ I ∈ Finset.powersetCard n (Finset.univ : Finset (Fin N)),
      P (E I) ≤ ENNReal.ofReal (Real.exp (-t)) := by
    intro I hI
    have hcard : I.card = n := (Finset.mem_powersetCard.1 hI).2
    refine secAux_pi_piecewise_le μ I (E I) (hEm I) _ (fun y => ?_)
    refine le_trans (measure_mono ?_) (secAux_trunc_fixed μ I R hR hD ht hp0 hp y)
    intro Z hZ
    simp only [hE, Set.mem_ofPred_eq] at hZ ⊢
    rw [hcard]
    refine hZ.trans (le_of_eq (Finset.sum_congr rfl (fun k hk => ?_)))
    have hk' : k ∉ I := Finset.mem_compl.1 hk
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.piecewise_eq_of_mem _ _ _ hj, Finset.piecewise_eq_of_notMem _ _ _ hk']
  refine le_trans (measure_mono hsub) ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact_mod_cast Nat.choose_le_pow N n

end Generic

/-! ### The scale facts and the exponent `n log N ≤ 𝒫/4` -/

/-- The printed constants of the two ranges, as needed here. -/
theorem secAux_range_consts {β : ℝ} :
    14 ≤ (rangeOf β).eV ∧ (rangeOf β).eV ≤ 14.31 ∧ 1.13 ≤ (rangeOf β).eTheta ∧
      (rangeOf β).eTheta ≤ 1.43 ∧ (rangeOf β).zOff ≤ 4.26 ∧
      (rangeOf β).eSlow - (rangeOf β).zOff ≤ 0.75 ∧ (rangeOf β).eP = (rangeOf β).eN + 0.005 ∧
      0 < (rangeOf β).eN := by
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  rcases hr with hr | hr <;> rw [hr] <;> norm_num [stdRange, extRange]

/-- Elementary facts on a path scale: `0 ≤ a` and `a + L_J ≤ T` (as `pathcount_scale_basic`). -/
theorem secAux_scale_basic {r : PathRange} {N : ℕ} {T Δ U H a LJ : ℝ}
    (hs : IsPathScale r N T Δ U H a LJ) (hH : 0 < H) (hΔ : 0 < Δ) (hT : 0 < T) :
    0 ≤ a ∧ a + LJ ≤ T := by
  rcases hs with ⟨hH1, ha, hLJ, -, -⟩ | ⟨-, -, -, ⟨q, p, ha, -, -⟩, -, -, haT⟩
  · subst hH1 ha hLJ
    exact ⟨le_rfl, by linarith⟩
  · refine ⟨?_, haT⟩
    rw [ha]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔ.le) (mul_nonneg (Nat.cast_nonneg _) hH.le)

/-- **`K ≤ 1` and `η ≤ W`** (rev3 L1824, L1870-1879): on a path scale with `W = L^{-w} ≥ V`,
`0 < K ≤ 1` (`γ_1 ≥ 0`) and `η ≤ V ≤ W` (`(eV + θ)/3 ≤ Q`). -/
theorem secAux_scale_KW {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 2 ≤ N)
    {T Δ U H a LJ w : ℝ} (hs : IsPathScale (rangeOf β) N T Δ U H a LJ)
    (hVW : (rangeOf β).Vcut N H U ≤ lScale N ^ (-w)) :
    0 < (rangeOf β).Ksc N H U w ∧ (rangeOf β).Ksc N H U w ≤ 1 ∧
      etaScale β N ≤ lScale N ^ (-w) := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, -, h0, h1, z0, z1, -, -⟩ := scale_exponents hr hN hs
  obtain ⟨heV, heV', heT, heT', hzO, hzS, -, -⟩ := secAux_range_consts (β := β)
  have hHinv : H⁻¹ = lScale N ^ hExpo N H := by
    rw [show hExpo N H = -Real.logb (lScale N) H from rfl, Real.rpow_neg hL0.le,
      Real.rpow_logb hL0 hL.ne' hH0]
  have hV : (rangeOf β).Vcut N H U =
      lScale N ^ (hExpo N H + -((rangeOf β).eV + (rangeOf β).theta N H U) / 3) := by
    unfold PathRange.Vcut
    rw [hHinv, ← Real.rpow_add hL0]
  rw [hV, Real.rpow_le_rpow_left_iff hL] at hVW
  have hθ : (rangeOf β).theta N H U =
      (rangeOf β).eTheta + hExpo N H / 2 - 3 * (rangeOf β).zStar N H U / 2 := rfl
  have hγ : 0 ≤ (rangeOf β).gamma1 N H U w := by
    unfold PathRange.gamma1
    rw [hθ] at hVW ⊢
    rcases le_total w 0 with hw | hw
    · rw [max_eq_right hw]; linarith
    · rw [max_eq_left hw]; linarith
  refine ⟨Real.rpow_pos_of_pos hL0 _, Real.rpow_le_one_of_one_le_of_nonpos hL.le (by linarith), ?_⟩
  rw [etaScale_eq β (by omega : 0 < N)]
  refine (Real.rpow_le_rpow_left_iff hL).2 ?_
  have hQ : 9.24 ≤ QExp β := by unfold QExp; linarith [hβ.2]
  rw [hθ] at hVW
  linarith

/-- **`n log N = o(𝒫)`** (rev3 L1881-1882): for `N` large and every path scale,
`n log N ≤ 𝒫/4` (`n ≤ 2 L^{eN}`, `log N = 42 log L`, `log L ≤ 400 L^{0.0025}`,
`𝒫 = L^{eN} L^{0.005}`). -/
theorem secAux_nSet_log_le {β : ℝ} : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ T Δ U H a LJ : ℝ,
    IsPathScale (rangeOf β) N T Δ U H a LJ →
    ((rangeOf β).nSet N H U : ℝ) * Real.log N ≤ (rangeOf β).Pcal N / 4 := by
  have hev : ∀ᶠ N : ℕ in Filter.atTop, (134400 : ℝ) ≤ (N : ℝ) ^ ((1 / 42 : ℝ) * 0.0025) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < (1 / 42 : ℝ) * 0.0025 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop _)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hev.and (Filter.eventually_ge_atTop 2))
  refine ⟨N₁, fun N hN T Δ U H a LJ hs => ?_⟩
  obtain ⟨hx, hN2⟩ := hN₁ N hN
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨-, -, -, -, z0, -, -, -⟩ := scale_exponents hr hN2 hs
  obtain ⟨-, -, -, -, -, -, hPN, heN⟩ := secAux_range_consts (β := β)
  set x : ℝ := lScale N ^ (0.0025 : ℝ) with hxdef
  have hxN : x = (N : ℝ) ^ ((1 / 42 : ℝ) * 0.0025) := by
    rw [hxdef]; unfold lScale; rw [← Real.rpow_mul hN0.le]
  rw [← hxN] at hx
  set E : ℝ := lScale N ^ (rangeOf β).eN with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow hL.le heN.le
  have hn : ((rangeOf β).nSet N H U : ℝ) ≤ 2 * E := by
    unfold PathRange.nSet
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ lScale N ^ ((rangeOf β).eN -
      (rangeOf β).zStar N H U) from (Real.rpow_pos_of_pos hL0 _).le)
    have h2 : lScale N ^ ((rangeOf β).eN - (rangeOf β).zStar N H U) ≤ E :=
      Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
    linarith
  have hlogN : Real.log N = 42 * Real.log (lScale N) := by
    unfold lScale; rw [Real.log_rpow hN0]; ring
  have hlogL : Real.log (lScale N) ≤ 400 * x := by
    have := Real.log_le_rpow_div hL0.le (show (0 : ℝ) < 0.0025 by norm_num)
    have e : lScale N ^ (0.0025 : ℝ) / 0.0025 = 400 * x := by rw [hxdef]; ring
    linarith
  have hP : (rangeOf β).Pcal N = E * (x * x) := by
    have hx2 : lScale N ^ (0.005 : ℝ) = x * x := by
      rw [hxdef, ← Real.rpow_add hL0]; norm_num
    unfold PathRange.Pcal
    rw [hPN, Real.rpow_add hL0, hx2]
  have hlog0 : 0 ≤ Real.log (lScale N) := Real.log_nonneg hL.le
  have hx0 : 0 ≤ x := by positivity
  rw [hP, hlogN]
  have hE0 : 0 ≤ E := by linarith
  calc ((rangeOf β).nSet N H U : ℝ) * (42 * Real.log (lScale N))
      ≤ (2 * E) * (42 * (400 * x)) := by
        refine mul_le_mul hn (by linarith) (by positivity) (by positivity)
    _ = E * x * 33600 := by ring
    _ ≤ E * x * (x / 4) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = E * (x * x) / 4 := by ring

/-! ### The path tube estimate up to `T + 1` (leaf) -/

/-- **`eq:pathtube` up to `T + 1`** (rev3 L1642-1655; B.5.5): `PathtubeStatement` with the interval
`[t₀, t₀ + L_J]` allowed to end in `[T, T + 1]` (the start `t₀ ∈ [0, T]` is unchanged).  Used for
the second estimate, whose smaller interval `[a + qK, a + qK + K]` may pass `T` by `≤ K ≤ 1`. -/
def PathtubeExtStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cp : ℝ, 1 ≤ Cp → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε →
    ∀ t₀ ∈ Set.Icc (0 : ℝ) T, ∀ H LJ Wsp l : ℝ, 0 < H → H ≤ 1 → 0 ≤ LJ → LJ ≤ Cp * H →
      t₀ + LJ ≤ T + 1 → etaScale β N ≤ Wsp → 0 < l → l ≤ Cp * H * Wsp →
    ∀ z : Phase, ∀ e : ℝ → Pos, e 0 = 0 →
      (∀ s s', ‖e s - e s'‖ ≤ Cp * etaScale β N * |s - s'|) →
      vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t₀
          {z' | phaseDist z z' ≤ Cp * Wsp ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos φ t₀ s z + e s - refPos φ t₀ s z'‖ ≤ l} ≤
        ENNReal.ofReal (C * H * Wsp * min (Wsp ^ 3) 1 * l ^ 2)

/-- The constants of `pathAux_consts` for an arbitrary horizon `T' > 0` (the proof of
`pathAux_consts` verbatim with `T'` in place of `T`; of `PairSol` only `sol`, `init`, `char`,
`two_le` are used). -/
theorem secAux_consts_ext {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) (T' : ℝ)
    (hT'0 : 0 < T') :
    ∃ G R Lip : ℝ, 0 ≤ G ∧ 0 ≤ R ∧ 0 ≤ Lip ∧
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε →
        (∀ t ∈ Set.Icc (0 : ℝ) T', ∀ z, 0 ≤ referenceDensity ϕ Cg W fin φ N t z ∧
            referenceDensity ϕ Cg W fin φ N t z ≤ G) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T', ∀ x : Pos,
            ∫⁻ v : Pos, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t (x, v)) ≤
              ENNReal.ofReal R) ∧
        (∀ s ∈ Set.Icc (-1 : ℝ) (T' + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T' + 1),
            ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖) := by
  obtain ⟨Cb, α, hCb⟩ := vp_bounds_long ω hP.ω_mem T' hT'0 W n fin hP.datum
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hP.ω_mem hT'0 hP.datum hP.mollifier
    hP.moll_const
  obtain ⟨CW, hCW⟩ := hP.datum.W_decay
  have hn0 : 0 ≤ n := by linarith [hP.datum.n_gt]
  have hT := hT'0
  set Cb' := |Cb| with hCb'
  set D : ℝ := Cb' * (T' + 1 - -1) * T' with hD
  have hD0 : 0 ≤ D := mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) hT.le
  set I : ℝ := ∫ v : Pos, angleBr v ^ (-n) with hI
  have hint := vpLong_integrable_angleBr_rpow_neg hP.datum.n_gt
  have hI0 : 0 ≤ I := integral_nonneg fun v => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hAng : ∀ w : Pos, angleBr w ^ (-n) ≤ 1 := fun w => by
    have h1 : 1 ≤ angleBr w := by
      unfold angleBr
      exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖w‖])
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  refine ⟨|Cr| * |CW|, |Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * I)),
    |Cb|, by positivity, by positivity, abs_nonneg _, ?_⟩
  intro f φ N Kε hS
  have hB := hCb f hS.sol hS.init φ hS.char
  obtain ⟨-, -, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  have hgpos : ∀ t ∈ Set.Icc (0 : ℝ) T', ∀ z, 0 < referenceDensity ϕ Cg W fin φ N t z := by
    intro t ht z
    obtain ⟨-, hpos, -⟩ := hbt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hpos z
  have hgW : ∀ t ∈ Set.Icc (0 : ℝ) T', ∀ z, referenceDensity ϕ Cg W fin φ N t z ≤
      |Cr| * transportedWeight W φ t z := by
    intro t ht z
    obtain ⟨-, hpos, -, -, -, -, hb, -⟩ := hbt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hb z
    have h2 : ‖fderiv ℝ (referenceDensity ϕ Cg W fin φ N t) z‖ +
        referenceDensity ϕ Cg W fin φ N t z *
          ‖score (referenceDensity ϕ Cg W fin φ N) t z‖ ^ 2 ≥ 0 := by
      have := hpos z; positivity
    have h3 : referenceDensity ϕ Cg W fin φ N t z ≤ Cr * transportedWeight W φ t z := by linarith
    exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hP.datum.W_pos _).le)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht z
    refine ⟨(hgpos t ht z).le, (hgW t ht z).trans ?_⟩
    have hW := hCW (φ 0 t z)
    have : transportedWeight W φ t z ≤ |CW| := by
      unfold transportedWeight
      refine hW.trans ?_
      calc CW * Real.sqrt (1 + ‖(φ 0 t z).2‖ ^ 2) ^ (-n)
          ≤ |CW| * Real.sqrt (1 + ‖(φ 0 t z).2‖ ^ 2) ^ (-n) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        _ ≤ |CW| * 1 := mul_le_mul_of_nonneg_left (hAng _) (abs_nonneg _)
        _ = |CW| := mul_one _
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  · intro t ht x
    have hdisp : ∀ v : Pos, ‖v - (φ 0 t (x, v)).2‖ ≤ D := by
      intro v
      have hE : ∀ τ ∈ Set.Icc (-1 : ℝ) (T' + 1), ∀ y, ‖selfField ω f τ y‖ ≤ Cb' := fun τ hτ y =>
        (hB.field_le τ hτ y).trans (le_abs_self _)
      have h := vpLong_char_free_dist_le hS.char hE (abs_nonneg _) (by linarith)
        (a := -1) (b := T' + 1) (t := t) ⟨by linarith, by linarith⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (x, v)
      have h2 : ‖(φ 0 t (x, v)).2 - v‖ ≤ ‖φ 0 t (x, v) - (x - t • v, v)‖ := by
        have := norm_snd_le (φ 0 t (x, v) - (x - t • v, v))
        simpa using this
      rw [norm_sub_rev]
      refine h2.trans (h.trans ?_)
      rw [hD]
      have : |t| ≤ T' := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
      exact mul_le_mul_of_nonneg_left this (mul_nonneg (abs_nonneg _) (by linarith))
    have hle : ∀ v : Pos, referenceDensity ϕ Cg W fin φ N t (x, v) ≤
        |Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n))) := by
      intro v
      have hpe := angleBr_rpow_le hn0 v (φ 0 t (x, v)).2 (hdisp v)
      have hW := hCW (φ 0 t (x, v))
      have hWn : transportedWeight W φ t (x, v) ≤
          |CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n)) := by
        unfold transportedWeight
        refine hW.trans ?_
        have : Real.sqrt (1 + ‖(φ 0 t (x, v)).2‖ ^ 2) ^ (-n) =
            angleBr (φ 0 t (x, v)).2 ^ (-n) := rfl
        rw [this]
        calc CW * angleBr (φ 0 t (x, v)).2 ^ (-n) ≤ |CW| * angleBr (φ 0 t (x, v)).2 ^ (-n) :=
              mul_le_mul_of_nonneg_right (le_abs_self _)
                (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
          _ ≤ _ := mul_le_mul_of_nonneg_left hpe (abs_nonneg _)
      exact (hgW t ht (x, v)).trans (mul_le_mul_of_nonneg_left hWn (abs_nonneg _))
    calc ∫⁻ v : Pos, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t (x, v))
        ≤ ∫⁻ v : Pos, ENNReal.ofReal
            (|Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n)))) :=
          lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hle v)
      _ = ENNReal.ofReal (∫ v : Pos,
            |Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n)))) := by
          rw [ofReal_integral_eq_lintegral_ofReal ((hint.const_mul _).const_mul _ |>.const_mul _)
            (Filter.Eventually.of_forall fun v => by
              have : 0 ≤ angleBr v ^ (-n) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
              positivity)]
      _ = _ := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
  · intro s hs t ht z z'
    have hfl := (hB.flow_bounds s hs t ht)
    have hd : Differentiable ℝ (φ s t) := hfl.1.differentiable (by norm_num)
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ s t) (s := Set.univ)
      (x := z') (y := z) (fun x _ => hd x) (fun x _ => (hfl.2 x).1) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
    refine h.trans ?_
    rw [norm_sub_rev z z']
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)


/-- rev3 L1642-1655 (B.5.5).  The proof of `pathtube_bound` verbatim, with the constants of
`secAux_consts_ext` for the horizon `T + 1`: the mesh points `t₀ + kδ` lie in `[0, T + 1]`. -/
theorem pathtube_bound_ext : PathtubeExtStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Cp hCp
  obtain ⟨G, R, Lip, hG0, hR0, hLip0, hcon⟩ := secAux_consts_ext hP (T + 1) (by linarith [hP.T_pos])
  set c₃ : ℝ := (volume (ball (0 : Pos) 1)).toReal with hc₃
  set K : ℝ := Lip * Cp + Cp with hK
  set K₁ : ℝ := 8 * c₃ * (c₃ * G * (Lip * Cp) ^ 3 + R) with hK₁
  have hc₃0 : 0 ≤ c₃ := ENNReal.toReal_nonneg
  have hCp0 : 0 < Cp := by linarith
  have hK1 : Cp ≤ K := by nlinarith [mul_nonneg hLip0 hCp0.le]
  have hK0 : 0 < K := by linarith
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨K₁ * (Cp * K + 2 * Cp), ?_⟩
  intro f φ N Kε hS t₀ ht₀ H LJ Wsp l hH hH1 hLJ0 hLJ hTJ hη hl hlW z e he0 heL
  obtain ⟨hGd, hRd, hLipf⟩ := hcon f φ N Kε hS
  have hω := hP.ω_mem
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  have hWpos : 0 < Wsp := by
    by_contra hcon'
    push Not at hcon'
    nlinarith [mul_nonneg hCp0.le hH.le]
  set δ : ℝ := l / (K * Wsp) with hδ
  have hδ0 : 0 < δ := by positivity
  have hKWδ : K * Wsp * δ = l := by rw [hδ]; field_simp
  set m : ℕ := ⌈LJ / δ⌉₊ with hm
  have hTt₀ : t₀ ∈ Set.Icc (0 : ℝ) T := ht₀
  -- the mesh points
  have hmesh : ∀ k : ℕ, (k : ℝ) * δ ≤ LJ → t₀ + (k : ℝ) * δ ∈ Set.Icc (0 : ℝ) (T + 1) :=
    fun k hk => ⟨by have := ht₀.1; have : 0 ≤ (k : ℝ) * δ := by positivity
                    linarith, by linarith⟩
  -- the event is covered by the mesh sets
  set E : Set Phase := {z' | phaseDist z z' ≤ Cp * Wsp ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
    ‖refPos φ t₀ s z + e s - refPos φ t₀ s z'‖ ≤ l} with hE
  set Ek : ℕ → Set Phase := fun k => {z' | (k : ℝ) * δ ≤ LJ ∧ ‖refPos φ t₀ (k * δ) z' -
      (refPos φ t₀ (k * δ) z + e (k * δ))‖ ≤ 2 * l ∧
      ‖refVel φ t₀ (k * δ) z' - refVel φ t₀ (k * δ) z‖ ≤ Lip * Cp * Wsp} with hEk
  have hcover : E ⊆ ⋃ k ∈ Finset.range (m + 1), Ek k := by
    rintro z' ⟨hd, s, hs, hz'⟩
    set k : ℕ := ⌊s / δ⌋₊ with hk
    have hk1 : (k : ℝ) * δ ≤ s := by
      have := Nat.floor_le (show 0 ≤ s / δ from div_nonneg hs.1 hδ0.le)
      rw [le_div_iff₀ hδ0] at this; exact this
    have hk2 : s - (k : ℝ) * δ ≤ δ := by
      have := Nat.lt_floor_add_one (s / δ)
      rw [div_lt_iff₀ hδ0] at this; nlinarith
    have hkm : k ≤ m :=
      (Nat.floor_mono (div_le_div_of_nonneg_right hs.2 hδ0.le)).trans (Nat.floor_le_ceil _)
    have hkLJ : (k : ℝ) * δ ≤ LJ := hk1.trans hs.2
    have hk0 : 0 ≤ (k : ℝ) * δ := by positivity
    have hk01 : (k : ℝ) * δ ∈ Set.Icc (0 : ℝ) LJ := ⟨hk0, hkLJ⟩
    have hrel := pathAux_relpos_le hS.char ht₀.1 hTJ hLipf hd hk01 hs hLip0
    have hv := pathAux_relvel_le (φ := φ) ht₀.1 hTJ hLipf hd hk01 hLip0
    have hss : ‖s - (k : ℝ) * δ‖ ≤ δ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hk2
    have hee : ‖e s - e ((k : ℝ) * δ)‖ ≤ Cp * Wsp * δ := by
      refine (heL s ((k : ℝ) * δ)).trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left hη hCp0.le)
        (by rwa [Real.norm_eq_abs] at hss) (abs_nonneg _) (by positivity)
    have hsum : Lip * (Cp * Wsp) * δ + Cp * Wsp * δ = l := by rw [← hKWδ, hK]; ring
    rw [Set.mem_iUnion₂]
    refine ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hkm), hkLJ, ?_, ?_⟩
    · have hrel' : ‖(refPos φ t₀ s z' - refPos φ t₀ s z) -
          (refPos φ t₀ ((k : ℝ) * δ) z' - refPos φ t₀ ((k : ℝ) * δ) z)‖ ≤
          Lip * (Cp * Wsp) * δ := hrel.trans (mul_le_mul_of_nonneg_left hss (by positivity))
      have hid : refPos φ t₀ ((k : ℝ) * δ) z' - (refPos φ t₀ ((k : ℝ) * δ) z + e ((k : ℝ) * δ)) =
          -(refPos φ t₀ s z + e s - refPos φ t₀ s z') -
            ((refPos φ t₀ s z' - refPos φ t₀ s z) -
              (refPos φ t₀ ((k : ℝ) * δ) z' - refPos φ t₀ ((k : ℝ) * δ) z)) +
            (e s - e ((k : ℝ) * δ)) := by abel
      show ‖refPos φ t₀ ((k : ℝ) * δ) z' - (refPos φ t₀ ((k : ℝ) * δ) z + e ((k : ℝ) * δ))‖ ≤ 2 * l
      rw [hid]
      refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) hee).trans ?_)
      rw [norm_neg]
      linarith
    · show ‖refVel φ t₀ ((k : ℝ) * δ) z' - refVel φ t₀ ((k : ℝ) * δ) z‖ ≤ Lip * Cp * Wsp
      rw [mul_assoc]; exact hv
  have hterm : ∀ k ∈ Finset.range (m + 1), vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t₀ (Ek k) ≤
      ENNReal.ofReal (K₁ * l ^ 3 * min (Wsp ^ 3) 1) := by
    intro k _
    by_cases hk : (k : ℝ) * δ ≤ LJ
    · have hbox := pathAux_box_le (ι := initialReference ϕ Cg W fin N) hω' hS.sol hS.char
        (g := referenceDensity ϕ Cg W fin φ N) (fun t z => rfl) hGd hRd (t₀ := t₀)
        (s := (k : ℝ) * δ) (hmesh k hk) (refPos φ t₀ ((k : ℝ) * δ) z + e ((k : ℝ) * δ))
        (refVel φ t₀ ((k : ℝ) * δ) z) (r := 2 * l) (ρ := Lip * Cp * Wsp) (by positivity)
        (by positivity)
      refine (measure_mono ?_).trans (hbox.trans (pathtube_box_const hG0 hR0 hLip0 hCp hWpos hl))
      rintro z' ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
    · have : Ek k = ∅ := by
        ext z'; simp only [hEk, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hk h.1
      rw [this, measure_empty]; exact bot_le
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm1 : (m : ℝ) < LJ / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hLJ0 hδ0.le)
  have hm2 : (m : ℝ) * δ < LJ + δ := by
    have := mul_lt_mul_of_pos_right hm1 hδ0
    rwa [add_mul, div_mul_cancel₀ _ hδ0.ne', one_mul] at this
  have hm3 : ((m : ℝ) + 1) * l ≤ (Cp * K + 2 * Cp) * H * Wsp := by
    have h4 := mul_lt_mul_of_pos_right hm2 (mul_pos hK0 hWpos)
    have e1 : (m : ℝ) * δ * (K * Wsp) = m * l := by rw [← hKWδ]; ring
    have e2 : (LJ + δ) * (K * Wsp) = LJ * (K * Wsp) + l := by rw [← hKWδ]; ring
    rw [e1, e2] at h4
    have h5 : LJ * (K * Wsp) ≤ Cp * H * (K * Wsp) :=
      mul_le_mul_of_nonneg_right hLJ (by positivity)
    have h6 : l ≤ Cp * H * Wsp := hlW
    nlinarith
  have hM0 : 0 ≤ min (Wsp ^ 3) 1 := le_min (by positivity) zero_le_one
  have hl2 : 0 ≤ l ^ 2 := by positivity
  calc ((m : ℝ) + 1) * (K₁ * l ^ 3 * min (Wsp ^ 3) 1)
      = K₁ * min (Wsp ^ 3) 1 * l ^ 2 * (((m : ℝ) + 1) * l) := by ring
    _ ≤ K₁ * min (Wsp ^ 3) 1 * l ^ 2 * ((Cp * K + 2 * Cp) * H * Wsp) :=
        mul_le_mul_of_nonneg_left hm3 (by positivity)
    _ = _ := by ring

/-! ### The second estimate -/

open Classical in
/-- **The second estimate** (rev3 L1870-1882; B.5.10) in the form of `SecondEstimateStatement`
(`ThirdParticle.lean`), from the path tube estimate up to `T + 1`.  Proof: the relation
`d(z_j, z_k) ≤ C_c W`, `min_{s ∈ [0,K]} |x_s(z_j) - x_s(z_k)| ≤ C_c(l + Kη)` is closed and has row
mass `p ≤ |C_1| C_c² K W min(W³,1)(l + Kη)²` (`PathtubeExtStatement` with `C_p = 3 C_c`,
`H = L_J = K ≤ 1`, using `l ≤ 2KW` (`l_add_Hxi_le_KW`) and `η ≤ W` (`secAux_scale_KW`));
`secAux_trunc_tail` with `t = 𝒫/2`, `D = D_*` gives `N^n e^{-𝒫/2} ≤ e^{-𝒫/4}` for `N ≥ N₀`
(`secAux_nSet_log_le`); for `N < N₀ ≤ C` the event is empty (`∑_{k ∉ I} min(D_*, ·) ≤ N D_* ≤
C 𝒫 D_*`). -/
theorem secAux_second_estimate (hpt : PathtubeExtStatement) :
    PathDet fun N _ _ Cc C e U H a LJ =>
    let r := rangeOf e.β
    0 < C ∧ ∀ w l : ℝ, r.Vcut N H U ≤ lScale N ^ (-w) → cutoffScale e.β N ≤ l → l ≤ r.bsc N →
    ∀ q : ℕ, (q : ℝ) * r.Ksc N H U w ≤ LJ →
      Measure.pi (fun _ : Fin N => vlasovMeasure e.g (a + q * r.Ksc N H U w))
        {Z | ∃ I : Finset (Fin N), I.card = r.nSet N H U ∧
          C * (r.nSet N H U * N * r.Ksc N H U w * lScale N ^ (-w) * min ((lScale N ^ (-w)) ^ 3) 1 *
                (l + r.Ksc N H U w * etaScale e.β N) ^ 2 +
              r.Pcal N * r.Dstar e.β N H U w l) <
            ∑ k ∈ Iᶜ, min (r.Dstar e.β N H U w l)
              ((I.filter (fun j => phaseDist (Z j) (Z k) ≤ Cc * lScale N ^ (-w) ∧
                ∃ s ∈ Set.Icc (0 : ℝ) (r.Ksc N H U w),
                  ‖refPos e.φ (a + q * r.Ksc N H U w) s (Z j) -
                    refPos e.φ (a + q * r.Ksc N H U w) s (Z k)‖ ≤
                  Cc * (l + r.Ksc N H U w * etaScale e.β N))).card : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-(r.Pcal N / C))) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc hΔ hCc
  obtain ⟨C₁, hC₁⟩ := hpt ω T β c C₀ κ χ W n fin ϕ Cg hP (3 * Cc) (by linarith)
  obtain ⟨N₀, hN₀⟩ := secAux_nSet_log_le (β := β)
  refine ⟨max (max (2 * |C₁| * Cc ^ 2) 4) (N₀ : ℝ), ?_⟩
  intro f φ N Kε hS U H a LJ hsc
  dsimp only
  refine ⟨lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
  intro w l hVW hεl hlb q hqK
  set C : ℝ := max (max (2 * |C₁| * Cc ^ 2) 4) (N₀ : ℝ) with hC
  set r := rangeOf β with hr
  set K := r.Ksc N H U w with hK
  set Wv := lScale N ^ (-w) with hWv
  set η := etaScale β N with hη
  set D := r.Dstar β N H U w l with hD
  set P := r.Pcal N with hPdef
  set nn := r.nSet N H U with hnn
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set t₀ := a + q * K with ht₀
  have hN2 := hS.two_le
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hT := hP.T_pos
  have hrr : r = stdRange ∨ r = extRange := by
    rw [hr]; unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, hU0, -, -, -, -, -, -⟩ := scale_exponents hrr hN2 hsc
  obtain ⟨hK0, hK1, hηW⟩ := secAux_scale_KW hP.β_mem hN2 hsc hVW
  have hW0 : 0 < Wv := Real.rpow_pos_of_pos hL0 _
  have hlKW := l_add_Hxi_le_KW hP.β_mem hN2 hsc hlb (w := w)
  have hη0 : 0 < η := by rw [hη, etaScale_eq β (by omega : 0 < N)]; exact Real.rpow_pos_of_pos hL0 _
  have hξ0 : 0 < r.xi β N H U := mul_pos hη0 (Real.rpow_pos_of_pos hL0 _)
  have hε0 : 0 < cutoffScale β N := by
    unfold cutoffScale; exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hl0 : 0 < l := lt_of_lt_of_le hε0 hεl
  have hl2 : l ≤ 2 * (K * Wv) := by
    have : 0 ≤ H * r.xi β N H U := (mul_pos hH0 hξ0).le
    linarith
  obtain ⟨ha0, haLJ⟩ := secAux_scale_basic hsc hH0 hΔ hT
  have hqK0 : 0 ≤ (q : ℝ) * K := by positivity
  have ht₀T : t₀ ∈ Set.Icc (0 : ℝ) T := ⟨by positivity, by linarith⟩
  have hμ : IsProbabilityMeasure (vlasovMeasure g t₀) := vlasovMeasure_ref_isProb hP hS ht₀T
  -- the relation
  set R : Set (Phase × Phase) := {qq | phaseDist qq.1 qq.2 ≤ Cc * Wv ∧
    ∃ s ∈ Set.Icc (0 : ℝ) K, ‖refPos φ t₀ s qq.1 - refPos φ t₀ s qq.2‖ ≤ Cc * (l + K * η)}
    with hR
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hRm : MeasurableSet R := by
    have hex := isClosed_exists_refPos_le_loc hω' hS.sol hS.char t₀ K (Cc * (l + K * η))
    have hd : Continuous (fun qq : Phase × Phase => phaseDist qq.1 qq.2) := by
      unfold phaseDist; fun_prop
    have : R = {qq : Phase × Phase | phaseDist qq.1 qq.2 ≤ Cc * Wv} ∩
        {qq : Phase × Phase | ∃ s ∈ Set.Icc (0 : ℝ) K,
          ‖refPos φ t₀ s qq.1 - refPos φ t₀ s qq.2‖ ≤ Cc * (l + K * η)} := by
      ext qq; simp only [hR, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [this]
    exact ((isClosed_le hd continuous_const).measurableSet).inter hex.measurableSet
  -- the row bound
  set p : ℝ := |C₁| * K * Wv * min (Wv ^ 3) 1 * (Cc * (l + K * η)) ^ 2 with hp
  have hm0 : 0 ≤ min (Wv ^ 3) 1 := le_min (by positivity) zero_le_one
  have hp0 : 0 ≤ p := by positivity
  have hrow : ∀ z, vlasovMeasure g t₀ {z' | (z, z') ∈ R} ≤ ENNReal.ofReal p := by
    intro z
    have hlr : Cc * (l + K * η) ≤ 3 * Cc * K * Wv := by
      have h1 : K * η ≤ K * Wv := mul_le_mul_of_nonneg_left hηW hK0.le
      nlinarith
    have hb := hC₁ f φ N Kε hS t₀ ht₀T K K Wv (Cc * (l + K * η)) hK0 hK1 hK0.le
      (by nlinarith) (by linarith) hηW (by positivity) hlr z (fun _ => 0) rfl
      (fun s s' => by simp only [sub_self, norm_zero]; positivity)
    refine (measure_mono ?_).trans (hb.trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro z' ⟨h1, s, hs, h2⟩
      refine ⟨h1.trans (by nlinarith), s, hs, ?_⟩
      simpa only [add_zero] using h2
    · have : C₁ ≤ |C₁| := le_abs_self _
      have h0 : 0 ≤ K * Wv * min (Wv ^ 3) 1 * (Cc * (l + K * η)) ^ 2 := by positivity
      calc C₁ * K * Wv * min (Wv ^ 3) 1 * (Cc * (l + K * η)) ^ 2
          = C₁ * (K * Wv * min (Wv ^ 3) 1 * (Cc * (l + K * η)) ^ 2) := by ring
        _ ≤ |C₁| * (K * Wv * min (Wv ^ 3) 1 * (Cc * (l + K * η)) ^ 2) :=
            mul_le_mul_of_nonneg_right this h0
        _ = p := by rw [hp]; ring
  -- positivity of `D_*` and `𝒫`
  have hF : 1 ≤ r.Fnet β N H U w := by
    unfold PathRange.Fnet
    have : 0 ≤ K * η / (H * r.xi β N H U) := by positivity
    linarith
  have hD0 : 0 < D := by
    rw [hD]; unfold PathRange.Dstar
    have : 0 ≤ (N : ℝ) * K * Wv * (l + H * r.xi β N H U) ^ 2 * min (U ^ 3) 1 :=
      mul_nonneg (by positivity) (le_min (by positivity) zero_le_one)
    exact mul_pos (Real.rpow_pos_of_pos hL0 _) (by linarith)
  have hP1 : 1 ≤ P := by
    rw [hPdef]; unfold PathRange.Pcal
    obtain ⟨-, -, -, -, -, -, hPN, heN⟩ := secAux_range_consts (β := β)
    exact Real.one_le_rpow hL.le (by rw [hPN]; linarith)
  have hX0 : 0 ≤ (nn : ℝ) * N * K * Wv * min (Wv ^ 3) 1 * (l + K * η) ^ 2 := by positivity
  have hC4 : 4 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCC : 2 * |C₁| * Cc ^ 2 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCN : (N₀ : ℝ) ≤ C := le_max_right _ _
  by_cases hsmall : N < N₀
  · -- small `N`: the event is empty
    refine le_trans (measure_mono (t := ∅) ?_) (by rw [measure_empty]; exact zero_le)
    rintro Z ⟨I, -, hlt⟩
    have hsum : ∑ k ∈ Iᶜ, min D ((I.filter (fun j => phaseDist (Z j) (Z k) ≤ Cc * Wv ∧
        ∃ s ∈ Set.Icc (0 : ℝ) K, ‖refPos φ t₀ s (Z j) - refPos φ t₀ s (Z k)‖ ≤
          Cc * (l + K * η))).card : ℝ) ≤ N * D := by
      refine (Finset.sum_le_sum (fun k _ => min_le_left _ _)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hD0.le
      have := Finset.card_le_univ Iᶜ
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hNC : (N : ℝ) ≤ C := le_trans (by exact_mod_cast hsmall.le) hCN
    have h1 : (N : ℝ) * D ≤ C * (P * D) := by
      have : (N : ℝ) ≤ C * P := le_trans hNC (le_mul_of_one_le_right (by linarith) hP1)
      nlinarith
    have h2 : C * (P * D) ≤ C * ((nn : ℝ) * N * K * Wv * min (Wv ^ 3) 1 * (l + K * η) ^ 2 +
        P * D) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact absurd hlt (not_lt.2 (hsum.trans (h1.trans h2)))
  push Not at hsmall
  have hnlog := hN₀ N hsmall T Δ U H a LJ hsc
  refine le_trans (measure_mono ?_) ((secAux_trunc_tail (vlasovMeasure g t₀) R hRm hD0
    (by linarith : (0 : ℝ) ≤ P / 2) hp0 hrow nn).trans ?_)
  · rintro Z ⟨I, hI, hlt⟩
    have hcnt : ∀ k, ((I.filter (fun j => phaseDist (Z j) (Z k) ≤ Cc * Wv ∧
        ∃ s ∈ Set.Icc (0 : ℝ) K, ‖refPos φ t₀ s (Z j) - refPos φ t₀ s (Z k)‖ ≤
          Cc * (l + K * η))).card : ℝ) = ∑ j ∈ I, R.indicator (1 : Phase × Phase → ℝ) (Z j, Z k) := by
      intro k
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : phaseDist (Z j) (Z k) ≤ Cc * Wv ∧
          ∃ s ∈ Set.Icc (0 : ℝ) K, ‖refPos φ t₀ s (Z j) - refPos φ t₀ s (Z k)‖ ≤ Cc * (l + K * η)
      · rw [Set.indicator_of_mem (show (Z j, Z k) ∈ R from h), ite_eq_left_of_eq_true _ _ (eq_true h)]
        simp only [Nat.cast_one, Pi.one_apply]
      · rw [Set.indicator_of_notMem (show (Z j, Z k) ∉ R from h),
          ite_eq_right_of_eq_false _ _ (eq_false h)]
        simp only [Nat.cast_zero]
    refine ⟨I, hI, le_trans ?_ (le_of_lt (lt_of_lt_of_eq hlt
      (Finset.sum_congr rfl (fun k _ => by rw [hcnt k]))))⟩
    have e1 : 2 * ((nn : ℝ) * N * p + P / 2 * D) =
        2 * |C₁| * Cc ^ 2 * ((nn : ℝ) * N * K * Wv * min (Wv ^ 3) 1 * (l + K * η) ^ 2) +
          P * D := by rw [hp]; ring
    rw [e1]
    have hPD : 0 ≤ P * D := by positivity
    calc 2 * |C₁| * Cc ^ 2 * ((nn : ℝ) * N * K * Wv * min (Wv ^ 3) 1 * (l + K * η) ^ 2) + P * D
        ≤ C * ((nn : ℝ) * N * K * Wv * min (Wv ^ 3) 1 * (l + K * η) ^ 2) + C * (P * D) :=
          add_le_add (mul_le_mul_of_nonneg_right hCC hX0) (le_mul_of_one_le_left hPD (by linarith))
      _ = C * ((nn : ℝ) * N * K * Wv * min (Wv ^ 3) 1 * (l + K * η) ^ 2 + P * D) := by ring
  · refine ENNReal.ofReal_le_ofReal ?_
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hpow : (N : ℝ) ^ nn = Real.exp (nn * Real.log N) := by
      rw [Real.exp_natCast_mul, Real.exp_log hN0]
    rw [hpow, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : P / C ≤ P / 4 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hC4
    linarith

end CoulombCutoff
