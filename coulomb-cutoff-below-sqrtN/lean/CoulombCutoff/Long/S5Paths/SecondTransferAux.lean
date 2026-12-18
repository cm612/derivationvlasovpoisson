module

public import CoulombCutoff.Long.S5Paths.ThirdParticle

/-!
# rev3 §5.5: the second estimate at the actual law, on a grid of tests (node B.5.10)

Auxiliary file for `second_transfer` (rev3 L1870-1882, "we can transfer this estimate for all
choices of `I`").

* `secondBadSetLvl`: the exceptional set of the second estimate with an arbitrary truncation level
  `D` in place of `D_*` (`secondBadSet` of `ProofPaths.lean` is `secondBadSetLvl` at `D = D_*`,
  definitionally).
* `secTrans_second_estimate`: the second estimate at the product law `μ_{a+qK}^{⊗N}` with an
  explicit *positive* constant and an arbitrary level `D > 0` (the proof of
  `secAux_second_estimate`, which only uses `D > 0`).  `SecondEstimateStatement` itself is
  satisfied by the constant `C = 0` (`exp(-(𝒫/0)) = 1`), so it carries no information.
* `secTrans_time_union`: `eq:transfer` (`transfer_g`) at finitely many deterministic times up to
  the stop.
* `SecondTransferGridStatement`, `second_transfer_grid`: the transfer to `initialLaw`, up to the
  stops, outside probability `C N^{-D}`, for all starts `a + qK ≤ ts`, all scales, and the grid
  tests `W = V 2^m`, `l = min(ε 2^j, b)` (`m, j ≤ N`), for any positive truncation level.

Differs from the paper: the tests are restricted to a grid (the paper's "replacing `(l, W)` by
the next dyadic values" is left to the deterministic step, where it costs a restart of the
reference paths from the start of the new smaller interval; with a real `w` the start `a + qK(w)`
moves with `w`, and a fixed-test estimate does not cover it).

Main declarations: `secondBadSetLvl`, `secTrans_second_estimate`, `secTrans_time_union`,
`wGrid`, `lGrid`, `SecondTransferGridStatement`, `second_transfer_grid`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

open Classical in
/-- The exceptional set of the second estimate (rev3 L1870-1882) for a start `a + qK` with the
truncation level `D`: some set `I` of `n` labels has truncated pair count
`∑_{k ∉ I} min(D, #{j ∈ I : d(z_j, z_k) ≤ C_c W, min_{[0,K]} |x_s(z_j) - x_s(z_k)| ≤ C_c(l + Kη)})`
above `C(n N K W min(W³,1)(l + Kη)² + 𝒫 D)`. -/
def secondBadSetLvl (β : ℝ) (N : ℕ) (φ : ℝ → ℝ → Phase → Phase) (Cc C U H a w l D : ℝ)
    (q : ℕ) : Set (Config N) :=
  {Z | ∃ I : Finset (Fin N), I.card = (rangeOf β).nSet N H U ∧
    C * ((rangeOf β).nSet N H U * N * (rangeOf β).Ksc N H U w * lScale N ^ (-w) *
          min ((lScale N ^ (-w)) ^ 3) 1 *
          (l + (rangeOf β).Ksc N H U w * etaScale β N) ^ 2 +
        (rangeOf β).Pcal N * D) <
      ∑ k ∈ Iᶜ, min D
        ((I.filter (fun j => phaseDist (Z j) (Z k) ≤ Cc * lScale N ^ (-w) ∧
          ∃ s ∈ Set.Icc (0 : ℝ) ((rangeOf β).Ksc N H U w),
            ‖refPos φ (a + q * (rangeOf β).Ksc N H U w) s (Z j) -
                refPos φ (a + q * (rangeOf β).Ksc N H U w) s (Z k)‖ ≤
              Cc * (l + (rangeOf β).Ksc N H U w * etaScale β N))).card : ℝ)}

open Classical in
/-- **The second estimate with a positive constant and any level** (rev3 L1870-1882; B.5.10):
the proof of `secAux_second_estimate` (`SecondEstimateAux.lean`) with the truncation level `D > 0`
arbitrary and the constant `C ≥ 4` exhibited. -/
theorem secTrans_second_estimate :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∀ Δ Cc : ℝ, 0 < Δ → 1 ≤ Cc → ∃ C : ℝ, 0 < C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ U H a LJ : ℝ,
      IsPathScale (rangeOf β) N T Δ U H a LJ →
    ∀ w l : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) → cutoffScale β N ≤ l →
    l ≤ (rangeOf β).bsc N → ∀ q : ℕ, (q : ℝ) * (rangeOf β).Ksc N H U w ≤ LJ →
    ∀ D : ℝ, 0 < D →
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
          (a + q * (rangeOf β).Ksc N H U w))
        (secondBadSetLvl β N φ Cc C U H a w l D q) ≤
        ENNReal.ofReal (Real.exp (-((rangeOf β).Pcal N / C))) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc hΔ hCc
  obtain ⟨C₁, hC₁⟩ := pathtube_bound_ext ω T β c C₀ κ χ W n fin ϕ Cg hP (3 * Cc) (by linarith)
  obtain ⟨N₀, hN₀⟩ := secAux_nSet_log_le (β := β)
  refine ⟨max (max (2 * |C₁| * Cc ^ 2) 4) (N₀ : ℝ),
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
  intro f φ N Kε hS U H a LJ hsc w l hVW hεl hlb q hqK D hD0
  set C : ℝ := max (max (2 * |C₁| * Cc ^ 2) 4) (N₀ : ℝ) with hC
  have hC4 : 4 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  set r := rangeOf β with hr
  set K := r.Ksc N H U w with hK
  set Wv := lScale N ^ (-w) with hWv
  set η := etaScale β N with hη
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
  have hP1 : 1 ≤ P := by
    rw [hPdef]; unfold PathRange.Pcal
    obtain ⟨-, -, -, -, -, -, hPN, heN⟩ := secAux_range_consts (β := β)
    exact Real.one_le_rpow hL.le (by rw [hPN]; linarith)
  have hX0 : 0 ≤ (nn : ℝ) * N * K * Wv * min (Wv ^ 3) 1 * (l + K * η) ^ 2 := by positivity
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

/-- **Transfer at finitely many deterministic times** (rev3 L683-689, `eq:transfer`): if for every
index `x` of a finite family with `t x ∈ [0, T]` the product law `μ_{t x}^{⊗N}` gives `S x`
probability `≤ E`, then up to the stop the event that some `t x ≤ ts` has `Φ_{t x}(Z₀) ∈ S x`
has `initialLaw`-measure `≤ |F| e^{B p} E` (as `initialLaw_scale_union`). -/
theorem secTrans_time_union {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} {ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (B Cs : ℝ) {ι : Type*} (F : Finset ι) (t : ι → ℝ)
    (S : ι → Set (Config N)) (E : ℝ)
    (hE : ∀ x ∈ F, t x ∈ Set.Icc (0 : ℝ) T →
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) (t x)) (S x) ≤
        ENNReal.ofReal E) :
    initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
        (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
          B Cs ts Z₀ ∧
        ∃ x ∈ F, t x ∈ Set.Icc (0 : ℝ) ts ∧ Φ (t x) Z₀ ∈ S x} ≤
      ENNReal.ofReal ((F.card : ℝ) * (Real.exp (B * pLong β κ N) * E)) := by
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hP.ω_mem, hP.T_pos, hP.β_mem, hP.c_pos, hP.κ_mem, hP.datum, hP.mollifier, hP.moll_const⟩
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hN2 := hS.two_le
  set Ev : ι → Set (Config N) := fun x =>
    {Z₀ | t x ∈ Set.Icc (0 : ℝ) T ∧ Φ (t x) Z₀ ∈ S x ∧
      logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin (t x) Z₀ ≤ B * pLong β κ N} with hEv
  have hsub : {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
        (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
          B Cs ts Z₀ ∧
        ∃ x ∈ F, t x ∈ Set.Icc (0 : ℝ) ts ∧ Φ (t x) Z₀ ∈ S x} ⊆ ⋃ x ∈ F, Ev x := by
    rintro Z₀ ⟨ts, hts, hbs, x, hx, htx, hmem⟩
    exact Set.mem_iUnion₂.2 ⟨x, hx, ⟨⟨htx.1, htx.2.trans hts.2⟩, hmem, (hbs (t x) htx).1⟩⟩
  refine le_trans (measure_mono hsub) ?_
  refine (measure_biUnion_finset_le F Ev).trans ?_
  have hterm : ∀ x ∈ F, initialLaw fin N (Ev x) ≤
      ENNReal.ofReal (Real.exp (B * pLong β κ N) * E) := by
    intro x hx
    by_cases ha : t x ∈ Set.Icc (0 : ℝ) T
    · have := transfer_g ω T β c κ W n fin ϕ Cg hLD C₀ f φ hLS N hN2 Kε hS.kernel Φ hΦ (t x) ha B
        (S x)
      refine le_trans (measure_mono ?_) (this.trans ?_)
      · intro Z₀ hZ; exact ⟨hZ.2.1, hZ.2.2⟩
      · rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul' le_rfl (hE x hx ha)
    · have : Ev x = ∅ := by
        ext Z₀; simp only [hEv, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => ha h.1
      rw [this, measure_empty]; exact zero_le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]

/-- The grid speeds `W = V 2^m` (`w = -log_L(V 2^m)`). -/
noncomputable def wGrid (β : ℝ) (N : ℕ) (H U : ℝ) (m : ℕ) : ℝ :=
  -Real.logb (lScale N) ((rangeOf β).Vcut N H U * 2 ^ m)

/-- The grid radii `l = min(ε 2^j, b)`. -/
noncomputable def lGrid (β : ℝ) (N : ℕ) (j : ℕ) : ℝ :=
  min (cutoffScale β N * 2 ^ j) ((rangeOf β).bsc N)

/-- **`K ≥ 1/N`** on a path scale: `γ_1 ≤ (eV + eTheta + zOff/2)/2 < 42`. -/
theorem secTrans_K_ge {β : ℝ} {N : ℕ} (hN : 2 ≤ N) {T Δ U H a LJ : ℝ}
    (hs : IsPathScale (rangeOf β) N T Δ U H a LJ) (w : ℝ) :
    (N : ℝ)⁻¹ ≤ (rangeOf β).Ksc N H U w := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨-, -, h0, h1, z0, -, -, -⟩ := scale_exponents hr hN hs
  obtain ⟨-, heV', -, heT', hzO, -, -, -⟩ := secAux_range_consts (β := β)
  have hNL : (N : ℝ)⁻¹ = lScale N ^ (-(42 : ℝ)) := by
    unfold lScale
    rw [← Real.rpow_mul hN0.le, show (1 / 42 : ℝ) * -42 = -1 by norm_num, Real.rpow_neg_one]
  rw [hNL]
  unfold PathRange.Ksc
  refine Real.rpow_le_rpow_of_exponent_le hL.le ?_
  unfold PathRange.gamma1 PathRange.theta
  have : 0 ≤ max w 0 := le_max_right _ _
  linarith

/-- **The large-`N` arithmetic of the transfer**: `A N⁵ e^{B p} e^{-𝒫/C} ≤ N^{-D}` for `N` large
(`p = L^a ≤ 𝒫 L^{-0.0028}` by `aExp_le_std/ext`, `𝒫 ≥ L⁵`, `log N = 42 log L`). -/
theorem secTrans_arith {β κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) (hβ : β ≤ 14 / 25)
    {A B C D : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      A * (N : ℝ) ^ 5 * (Real.exp (B * pLong β κ N) * Real.exp (-((rangeOf β).Pcal N / C))) ≤
        (N : ℝ) ^ (-D) := by
  set Y : ℝ := 2 * C * (42 * (5 + D) + Real.log A) with hY
  have ev1 : ∀ᶠ N : ℕ in Filter.atTop, 2 * B * C ≤ (N : ℝ) ^ ((1 / 42 : ℝ) * 0.0028) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < (1 / 42 : ℝ) * 0.0028 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop _)
  have ev2 : ∀ᶠ N : ℕ in Filter.atTop, Y ≤ (N : ℝ) ^ ((1 / 42 : ℝ) * 4) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < (1 / 42 : ℝ) * 4 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop _)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ((ev1.and ev2).and (Filter.eventually_ge_atTop 2))
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨⟨h1, h2⟩, hN2⟩ := hN₁ N hN
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLpow : ∀ x : ℝ, (N : ℝ) ^ ((1 / 42 : ℝ) * x) = lScale N ^ x := by
    intro x; unfold lScale; rw [← Real.rpow_mul hN0.le]
  rw [hLpow] at h1 h2
  have hlogN : Real.log N = 42 * Real.log (lScale N) := by
    unfold lScale; rw [Real.log_rpow hN0]; ring
  set L := lScale N with hLdef
  set P := (rangeOf β).Pcal N with hPdef
  -- `p ≤ 𝒫 L^{-0.0028}`
  have hp : pLong β κ N ≤ P * L ^ (-(0.0028 : ℝ)) := by
    rw [hPdef]; unfold pLong PathRange.Pcal
    rw [← Real.rpow_add hL0]
    refine Real.rpow_le_rpow_of_exponent_le hL.le ?_
    unfold rangeOf
    split_ifs with h
    · have := aExp_le_std h hκ.2
      norm_num [stdRange]; linarith
    · have := aExp_le_ext hβ hκ.2
      norm_num [extRange]; linarith
  have hP0 : 0 ≤ P := by rw [hPdef]; unfold PathRange.Pcal; positivity
  have hBp : B * pLong β κ N ≤ P / (2 * C) := by
    have hx : 0 < L ^ (0.0028 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have hinv : L ^ (-(0.0028 : ℝ)) = (L ^ (0.0028 : ℝ))⁻¹ := Real.rpow_neg hL0.le _
    rw [hinv] at hp
    have h3 : B * pLong β κ N ≤ B * (P * (L ^ (0.0028 : ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left hp hB.le
    have h4 : B * (P * (L ^ (0.0028 : ℝ))⁻¹) ≤ P / (2 * C) := by
      rw [div_eq_mul_inv, show B * (P * (L ^ (0.0028 : ℝ))⁻¹) = P * (B / L ^ (0.0028 : ℝ)) by
        field_simp]
      refine mul_le_mul_of_nonneg_left ?_ hP0
      rw [div_le_iff₀ hx, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    linarith
  -- `𝒫 ≥ L⁵`
  have hP5 : L ^ (5 : ℝ) ≤ P := by
    rw [hPdef]; unfold PathRange.Pcal
    refine Real.rpow_le_rpow_of_exponent_le hL.le ?_
    unfold rangeOf; split_ifs <;> norm_num [stdRange, extRange]
  have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hL5 : L ^ (5 : ℝ) = L * L ^ (4 : ℝ) := by
    rw [show (5 : ℝ) = 1 + 4 by norm_num, Real.rpow_add hL0, Real.rpow_one]
  have hmain : Real.log A + (5 + D) * Real.log N ≤ P / (2 * C) := by
    rw [hlogN]
    have h5 : L * Y ≤ P :=
      calc L * Y ≤ L * L ^ (4 : ℝ) := mul_le_mul_of_nonneg_left h2 hL0.le
        _ = L ^ (5 : ℝ) := hL5.symm
        _ ≤ P := hP5
    have h6 : Real.log A + (5 + D) * (42 * Real.log L) ≤ L * (42 * (5 + D) + Real.log A) := by
      nlinarith [hlogL]
    rw [le_div_iff₀ (by positivity)]
    calc (Real.log A + (5 + D) * (42 * Real.log L)) * (2 * C)
        ≤ L * (42 * (5 + D) + Real.log A) * (2 * C) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = L * Y := by rw [hY]; ring
      _ ≤ P := h5
  have hA0 : 0 < A := by linarith
  have e1 : A * (N : ℝ) ^ 5 * (Real.exp (B * pLong β κ N) * Real.exp (-(P / C))) =
      Real.exp (Real.log A + 5 * Real.log N + B * pLong β κ N - P / C) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hA0, Real.exp_neg,
      show (5 : ℝ) * Real.log N = ((5 : ℕ) : ℝ) * Real.log N by norm_num,
      Real.exp_natCast_mul, Real.exp_log hN0]
    field_simp
  rw [e1, Real.rpow_def_of_pos hN0]
  refine Real.exp_le_exp.2 ?_
  have : P / (2 * C) + P / (2 * C) = P / C := by field_simp; ring
  nlinarith

/-- **The second estimate at the actual law, on the grid of tests** (rev3 L1870-1882; B.5.10;
proposed replacement of `SecondTransferStatement`): for every `C_c ≥ 1` and every positive
truncation level `lev N H U w l` there are `C₂` and `C` such that, up to the stops, outside
`initialLaw`-probability `C N^{-D}`, no start `a + qK ≤ ts` (`qK ≤ L_J`) of a smaller interval of
any scale and grid test `W = V 2^m`, `l = min(ε 2^j, b)` (`m, j ≤ N`, `ε ≤ l`) has its
configuration in `secondBadSetLvl` at the level `lev`. -/
def SecondTransferGridStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc₂ D : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc₂ → 0 < D →
  ∀ lev : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ,
    (∀ N : ℕ, ∀ H U w l : ℝ, 2 ≤ N → 0 < H → 0 < U → 0 < lev N H U w l) →
  ∃ C₂ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
          (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
            B Cs ts Z₀ ∧
          ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧
          ∃ m j q : ℕ, m ≤ N ∧ j ≤ N ∧ cutoffScale β N ≤ lGrid β N j ∧
            (q : ℝ) * (rangeOf β).Ksc N H U (wGrid β N H U m) ≤ LJ ∧
            a + q * (rangeOf β).Ksc N H U (wGrid β N H U m) ≤ ts ∧
            Φ (a + q * (rangeOf β).Ksc N H U (wGrid β N H U m)) Z₀ ∈
              secondBadSetLvl β N φ Cc₂ C₂ U H a (wGrid β N H U m) (lGrid β N j)
                (lev N H U (wGrid β N H U m) (lGrid β N j)) q} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- rev3 L1870-1882 (B.5.10).  Proof: `secTrans_second_estimate` (constant `C₂ > 0`) at each
start `a + qK` of the finite family `scaleFamily × [0, N]² × [0, ⌈max(T,1)⌉ N]` (`K ≥ 1/N`,
`secTrans_K_ge`; `L_J ≤ max(T,1)`), `secTrans_time_union` (`eq:transfer`), the count
`≤ A N⁵` of the family and `secTrans_arith`; small `N` are absorbed in `C`. -/
theorem second_transfer_grid : SecondTransferGridStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc₂ D hB hCs hΔ hCc hD lev hlev
  obtain ⟨C₂, hC₂0, hC₂⟩ := secTrans_second_estimate ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc₂ hΔ hCc
  have hT := hP.T_pos
  set cT : ℝ := (⌈T / Δ⌉₊ : ℝ) + 1 with hcT
  set cM : ℝ := (⌈max T 1⌉₊ : ℝ) with hcM
  set A : ℝ := 4 * (1 + 3 * cT * (Δ + 2)) * (cM + 1) with hA
  have hcT0 : 1 ≤ cT := by rw [hcT]; have := Nat.cast_nonneg (α := ℝ) ⌈T / Δ⌉₊; linarith
  have hcM0 : 0 ≤ cM := Nat.cast_nonneg _
  have hA1 : 1 ≤ A := by
    rw [hA]
    have : 0 ≤ 3 * cT * (Δ + 2) := by positivity
    nlinarith
  obtain ⟨N₀, hN₀⟩ := secTrans_arith hP.κ_mem hP.β_mem.2 hA1 hB hC₂0 hD
  refine ⟨C₂, 1 + (N₀ : ℝ) ^ D, ?_⟩
  intro f φ N Kε hS Φ hΦ
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : (0 : ℝ) < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hN0 _
  have hprobm : IsProbabilityMeasure (initialMeasure fin) := midAux_isProb hP.datum
  have hprob : IsProbabilityMeasure (initialLaw fin N) := by
    unfold initialLaw; infer_instance
  by_cases hsmall : N < N₀
  · refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N : ℝ) ^ D ≤ (N₀ : ℝ) ^ D :=
      Real.rpow_le_rpow hN0.le (by exact_mod_cast hsmall.le) hD.le
    have h3 : (N : ℝ) ^ (-D) * (N : ℝ) ^ D = 1 := by
      rw [← Real.rpow_add hN0]; simp
    have h2 : (0 : ℝ) < (N : ℝ) ^ D := Real.rpow_pos_of_pos hN0 _
    nlinarith
  push Not at hsmall
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hrr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set r := rangeOf β with hr
  -- the finite family of starts and grid tests
  set Qm : ℕ := ⌈max T 1⌉₊ * N + 1 with hQm
  set F : Finset ((ℝ × ℝ × ℝ) × ℕ × ℕ × ℕ) := scaleFamily r N T Δ ×ˢ
    (Finset.range (N + 1) ×ˢ (Finset.range (N + 1) ×ˢ Finset.range Qm)) with hF
  set tt : (ℝ × ℝ × ℝ) × ℕ × ℕ × ℕ → ℝ := fun x =>
    x.1.2.2 + x.2.2.2 * r.Ksc N x.1.2.1 x.1.1 (wGrid β N x.1.2.1 x.1.1 x.2.1) with htt
  set S : (ℝ × ℝ × ℝ) × ℕ × ℕ × ℕ → Set (Config N) := fun x =>
    {Z | (∃ LJ : ℝ, IsPathScale r N T Δ x.1.1 x.1.2.1 x.1.2.2 LJ ∧
        (x.2.2.2 : ℝ) * r.Ksc N x.1.2.1 x.1.1 (wGrid β N x.1.2.1 x.1.1 x.2.1) ≤ LJ) ∧
      cutoffScale β N ≤ lGrid β N x.2.2.1 ∧
      Z ∈ secondBadSetLvl β N φ Cc₂ C₂ x.1.1 x.1.2.1 x.1.2.2 (wGrid β N x.1.2.1 x.1.1 x.2.1)
        (lGrid β N x.2.2.1)
        (lev N x.1.2.1 x.1.1 (wGrid β N x.1.2.1 x.1.1 x.2.1) (lGrid β N x.2.2.1)) x.2.2.2}
    with hSdef
  set E : ℝ := Real.exp (-(r.Pcal N / C₂)) with hE
  have hbound : ∀ x ∈ F, tt x ∈ Set.Icc (0 : ℝ) T →
      Measure.pi (fun _ : Fin N => vlasovMeasure g (tt x)) (S x) ≤ ENNReal.ofReal E := by
    intro x _ _
    by_cases hc : (∃ LJ : ℝ, IsPathScale r N T Δ x.1.1 x.1.2.1 x.1.2.2 LJ ∧
        (x.2.2.2 : ℝ) * r.Ksc N x.1.2.1 x.1.1 (wGrid β N x.1.2.1 x.1.1 x.2.1) ≤ LJ) ∧
        cutoffScale β N ≤ lGrid β N x.2.2.1
    · obtain ⟨⟨LJ, hsc, hqK⟩, hεl⟩ := hc
      obtain ⟨hH0, hU0, -⟩ := scale_exponents hrr hN2 hsc
      have hV0 : 0 < r.Vcut N x.1.2.1 x.1.1 := by
        unfold PathRange.Vcut; exact mul_pos (inv_pos.2 hH0) (Real.rpow_pos_of_pos hL0 _)
      have hVW : r.Vcut N x.1.2.1 x.1.1 ≤ lScale N ^ (-(wGrid β N x.1.2.1 x.1.1 x.2.1)) := by
        unfold wGrid
        rw [neg_neg, Real.rpow_logb hL0 hL.ne' (by positivity)]
        exact le_mul_of_one_le_right hV0.le (one_le_pow₀ (by norm_num))
      refine le_trans (measure_mono (fun Z hZ => hZ.2.2)) ?_
      exact hC₂ f φ N Kε hS x.1.1 x.1.2.1 x.1.2.2 LJ hsc _ _ hVW hεl (min_le_right _ _) x.2.2.2
        hqK _ (hlev N _ _ _ _ hN2 hH0 hU0)
    · have : S x = ∅ := by
        ext Z; simp only [hSdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hc ⟨h.1, h.2.1⟩
      rw [this, measure_empty]; exact zero_le
  have hU := secTrans_time_union hP hS hΦ B Cs F tt S E hbound
  -- the cardinality of the family
  have hcard : (F.card : ℝ) ≤ A * (N : ℝ) ^ 5 := by
    have hc1 := scaleFamily_card_le r N T Δ
    have hceil : (⌈Δ * N⌉₊ : ℝ) ≤ Δ * N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hSF : ((scaleFamily r N T Δ).card : ℝ) ≤ (1 + 3 * cT * (Δ + 2)) * (N : ℝ) ^ 2 := by
      have : ((scaleFamily r N T Δ).card : ℝ) ≤
          N + 3 * N * (((⌈T / Δ⌉₊ : ℝ) + 1) * ((⌈Δ * N⌉₊ : ℝ) + 1)) := by exact_mod_cast hc1
      refine this.trans ?_
      rw [← hcT]
      have h1 : (⌈Δ * N⌉₊ : ℝ) + 1 ≤ (Δ + 2) * N := by nlinarith
      have h2 : 3 * N * (cT * ((⌈Δ * N⌉₊ : ℝ) + 1)) ≤ 3 * N * (cT * ((Δ + 2) * N)) := by
        gcongr
      nlinarith
    have hQ : (Qm : ℝ) ≤ (cM + 1) * N := by
      rw [hQm]; push_cast; rw [← hcM]; nlinarith
    rw [hF]
    simp only [Finset.card_product, Finset.card_range]
    push_cast
    have hN1' : ((N : ℝ) + 1) ≤ 2 * N := by linarith
    calc ((scaleFamily r N T Δ).card : ℝ) * (((N : ℝ) + 1) * (((N : ℝ) + 1) * (Qm : ℝ)))
        ≤ ((1 + 3 * cT * (Δ + 2)) * (N : ℝ) ^ 2) * ((2 * N) * ((2 * N) * ((cM + 1) * N))) := by
          gcongr
      _ = A * (N : ℝ) ^ 5 := by rw [hA]; ring
  refine le_trans (measure_mono ?_) (hU.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, m, j, q, hm, hj, hεl, hqK, hqts, hmem⟩
    obtain ⟨hH0, hU0, h0, -⟩ := scale_exponents hrr hN2 hsc
    obtain ⟨ha0, -⟩ := secAux_scale_basic hsc hH0 hΔ hT
    have hK0 : 0 < r.Ksc N H U (wGrid β N H U m) := Real.rpow_pos_of_pos hL0 _
    refine ⟨ts, hts, hbs, ((U, H, a), m, j, q), ?_, ⟨by positivity, hqts⟩, ⟨⟨LJ, hsc, hqK⟩, hεl, hmem⟩⟩
    refine Finset.mem_product.2 ⟨mem_scaleFamily hrr hN2 hΔ hsc (hat.trans hts.2), ?_⟩
    refine Finset.mem_product.2 ⟨Finset.mem_range.2 (show m < N + 1 by omega),
      Finset.mem_product.2 ⟨Finset.mem_range.2 (show j < N + 1 by omega),
        Finset.mem_range.2 ?_⟩⟩
    -- `q ≤ max(T,1) N`
    have hKN := secTrans_K_ge hN2 hsc (wGrid β N H U m)
    have hH1 : H ≤ 1 := by
      have hHL : H = lScale N ^ (-hExpo N H) := by
        rw [hExpo, neg_neg, Real.rpow_logb hL0 hL.ne' hH0]
      rw [hHL]; exact Real.rpow_le_one_of_one_le_of_nonpos hL.le (by linarith)
    have hLJ := multAux_LJ_le hsc hH0
    have hLJ1 : LJ ≤ max T 1 := hLJ.trans (by
      have := le_max_right T 1; nlinarith)
    have hq1 : (q : ℝ) * (N : ℝ)⁻¹ ≤ max T 1 :=
      (mul_le_mul_of_nonneg_left hKN (Nat.cast_nonneg _)).trans (hqK.trans hLJ1)
    have hq2 : (q : ℝ) ≤ max T 1 * N := by
      rw [← div_eq_mul_inv, div_le_iff₀ hN0] at hq1; exact hq1
    have hq3 : (q : ℝ) ≤ (⌈max T 1⌉₊ : ℝ) * N :=
      hq2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hN0.le)
    have : q ≤ ⌈max T 1⌉₊ * N := by exact_mod_cast hq3
    show q < ⌈max T 1⌉₊ * N + 1
    omega
  · have hNd := hN₀ N hsmall
    have hE0 : 0 ≤ Real.exp (B * pLong β κ N) * E := by positivity
    calc (F.card : ℝ) * (Real.exp (B * pLong β κ N) * E)
        ≤ A * (N : ℝ) ^ 5 * (Real.exp (B * pLong β κ N) * E) :=
          mul_le_mul_of_nonneg_right hcard hE0
      _ ≤ (N : ℝ) ^ (-D) := hNd
      _ ≤ (1 + (N₀ : ℝ) ^ D) * (N : ℝ) ^ (-D) := by
          have : 0 ≤ (N₀ : ℝ) ^ D := by positivity
          nlinarith

end CoulombCutoff
