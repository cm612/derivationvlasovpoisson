module

public import VPFPChaos.Setting.Noise
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Maximal bound for the oscillation of a Brownian path

For a path `w : C(ℝ≥0, Pos)` and `a h : ℝ≥0`, `oscSup a h w` is the supremum of `‖w u - w a‖`
over `u ∈ [a, a+h]`.

* `measurable_oscSup`: `oscSup a h` is measurable (the supremum is a countable supremum over
  dyadic grid points).
* `wiener_osc_tail`: for a Wiener measure `W`, `W (r ≤ oscSup a h) ≤ C exp (-r²/(C h))`.
  The constant can be taken universal (`C = 18`).
* `wiener_osc_moment`: `∫ oscSup a h ^ q ≤ K_q h^{q/2}` for `q ≥ 1`.

The tail proof: for one real coordinate, the dyadic increments of a Brownian motion are
independent centred Gaussians, so `exp (λ S_k)` is a nonnegative submartingale for the discrete
filtration of the increments (Doob's maximal inequality `MeasureTheory.maximal_ineq`). Letting
the dyadic mesh go to zero and the threshold go to `r`, and using `‖x‖ ≤ ∑ |x i|`, gives the bound.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- `sup_{a ≤ u ≤ a+h} ‖w u - w a‖`. -/
noncomputable def oscSup (a h : ℝ≥0) (w : C(ℝ≥0, Pos)) : ℝ :=
  ⨆ u : Set.Icc a (a + h), ‖w u - w a‖

/-- The function `u ↦ ‖w u - w a‖` is continuous. -/
lemma continuous_osc_fn (a : ℝ≥0) (w : C(ℝ≥0, Pos)) :
    Continuous fun u : ℝ≥0 => ‖w u - w a‖ :=
  (w.continuous.sub continuous_const).norm

lemma bddAbove_osc (a h : ℝ≥0) (w : C(ℝ≥0, Pos)) :
    BddAbove (Set.range fun u : Set.Icc a (a + h) => ‖w u - w a‖) := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a) (b := a + h)).image
    (continuous_osc_fn a w)).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact hM ⟨(u : ℝ≥0), u.2, rfl⟩

lemma le_oscSup {a h : ℝ≥0} {w : C(ℝ≥0, Pos)} {u : ℝ≥0} (hu : u ∈ Set.Icc a (a + h)) :
    ‖w u - w a‖ ≤ oscSup a h w :=
  le_ciSup (bddAbove_osc a h w) (⟨u, hu⟩ : Set.Icc a (a + h))

lemma oscSup_nonneg (a h : ℝ≥0) (w : C(ℝ≥0, Pos)) : 0 ≤ oscSup a h w := by
  unfold oscSup
  exact Real.iSup_nonneg fun _ => norm_nonneg _

lemma oscSup_zero (a : ℝ≥0) (w : C(ℝ≥0, Pos)) : oscSup a 0 w = 0 := by
  refine le_antisymm ?_ (oscSup_nonneg a 0 w)
  haveI : Nonempty (Set.Icc a (a + 0)) := ⟨⟨a, by simp⟩⟩
  unfold oscSup
  refine ciSup_le fun u => ?_
  have hu : (u : ℝ≥0) = a := le_antisymm (by simpa using u.2.2) u.2.1
  simp [hu]

/-- Dyadic grid point `a + k h / 2^m` of level `m`. -/
noncomputable def gridPt (a h : ℝ≥0) (m k : ℕ) : ℝ≥0 := a + (k : ℝ≥0) * (h / 2 ^ m)

lemma gridPt_zero (a h : ℝ≥0) (m : ℕ) : gridPt a h m 0 = a := by
  simp [gridPt]

lemma gridPt_mem {a h : ℝ≥0} {m k : ℕ} (hk : k ≤ 2 ^ m) : gridPt a h m k ∈ Set.Icc a (a + h) := by
  refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right ?_ a⟩
  have hk' : (k : ℝ≥0) ≤ 2 ^ m := by exact_mod_cast hk
  have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
  calc (k : ℝ≥0) * (h / 2 ^ m) ≤ (2 ^ m : ℝ≥0) * (h / 2 ^ m) := by gcongr
    _ = h := NNReal.eq (by push_cast; field_simp)

lemma gridPt_double (a h : ℝ≥0) (m k : ℕ) : gridPt a h (m + 1) (2 * k) = gridPt a h m k := by
  unfold gridPt
  congr 1
  apply NNReal.eq
  have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
  push_cast
  rw [pow_succ]
  field_simp

/-- Every point of `[a, a+h]` lies in `[g, g + h/2^m)` for a grid point `g` of level `m`. -/
lemma exists_grid_near {a h u : ℝ≥0} (hh : 0 < h) (hu : u ∈ Set.Icc a (a + h)) (m : ℕ) :
    ∃ k : ℕ, k ≤ 2 ^ m ∧ gridPt a h m k ≤ u ∧ u < gridPt a h m k + h / 2 ^ m := by
  set δ : ℝ≥0 := h / 2 ^ m with hδdef
  have hδ : 0 < δ := by positivity
  have hhδ : (2 ^ m : ℝ≥0) * δ = h := by
    have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [hδdef]
    exact NNReal.eq (by push_cast; field_simp)
  have hux : u = a + (u - a) := (add_tsub_cancel_of_le hu.1).symm
  have hxh : u - a ≤ h := tsub_le_iff_right.2 (by simpa [add_comm] using hu.2)
  set x : ℝ≥0 := u - a with hx
  set k := ⌊x / δ⌋₊ with hk
  have h1 : (k : ℝ≥0) ≤ x / δ := Nat.floor_le (zero_le)
  have h2 : x / δ < k + 1 := Nat.lt_floor_add_one _
  have h3 : (k : ℝ≥0) * δ ≤ x := (le_div_iff₀ hδ).1 h1
  have h4 : x < (k + 1) * δ := (div_lt_iff₀ hδ).1 h2
  have hk2 : (k : ℝ≥0) ≤ 2 ^ m := by
    refine le_of_mul_le_mul_right ?_ hδ
    rw [hhδ]
    exact h3.trans hxh
  refine ⟨k, by exact_mod_cast hk2, ?_, ?_⟩
  · unfold gridPt
    rw [← hδdef]
    calc a + (k : ℝ≥0) * δ ≤ a + x := add_le_add_right h3 a
      _ = u := hux.symm
  · unfold gridPt
    rw [← hδdef]
    calc u = a + x := hux
      _ < a + (k + 1) * δ := add_lt_add_right h4 a
      _ = a + (k : ℝ≥0) * δ + δ := by ring

/-- Near each point of `[a, a+h]` the oscillation is approximated by grid values. -/
lemma exists_grid_gt {a h : ℝ≥0} {w : C(ℝ≥0, Pos)} (hh : 0 < h) {u : ℝ≥0}
    (hu : u ∈ Set.Icc a (a + h)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m k : ℕ, k ≤ 2 ^ m ∧ ‖w u - w a‖ - ε < ‖w (gridPt a h m k) - w a‖ := by
  obtain ⟨δ0, hδ0, hcont⟩ := Metric.continuous_iff.1 (continuous_osc_fn a w) u ε hε
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((h : ℝ) / δ0) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨k, hk, hle, hlt⟩ := exists_grid_near hh hu n
  refine ⟨n, k, hk, ?_⟩
  have hdist : dist (gridPt a h n k) u < δ0 := by
    rw [NNReal.dist_eq, abs_sub_lt_iff]
    have hle' : (gridPt a h n k : ℝ) ≤ u := by exact_mod_cast hle
    have hlt' : (u : ℝ) < gridPt a h n k + h / 2 ^ n := by exact_mod_cast hlt
    have hsz : (h : ℝ) / 2 ^ n < δ0 := by
      rw [div_lt_iff₀ hδ0] at hn
      rw [div_lt_iff₀ (by positivity)]
      linarith
    constructor <;> linarith
  have := hcont _ hdist
  rw [Real.dist_eq, abs_lt] at this
  linarith [this.1, this.2]

/-- The oscillation is a countable supremum over dyadic grid points. -/
lemma oscSup_eq_grid_sup {a h : ℝ≥0} (hh : 0 < h) (w : C(ℝ≥0, Pos)) :
    oscSup a h w = ⨆ p : (Σ m : ℕ, Fin (2 ^ m + 1)), ‖w (gridPt a h p.1 p.2.1) - w a‖ := by
  haveI : Nonempty (Set.Icc a (a + h)) := ⟨⟨a, by simp [hh.le]⟩⟩
  haveI : Nonempty (Σ m : ℕ, Fin (2 ^ m + 1)) := ⟨⟨0, 0⟩⟩
  have hbdd : BddAbove (Set.range fun p : (Σ m : ℕ, Fin (2 ^ m + 1)) =>
      ‖w (gridPt a h p.1 p.2.1) - w a‖) := by
    refine ⟨oscSup a h w, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact le_oscSup (gridPt_mem (Nat.lt_succ_iff.1 p.2.2))
  apply le_antisymm
  · unfold oscSup
    refine ciSup_le fun u => le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨m, k, hk, hlt⟩ := exists_grid_gt (w := w) hh u.2 hε
    have hmem : (⟨m, ⟨k, Nat.lt_succ_of_le hk⟩⟩ : Σ m : ℕ, Fin (2 ^ m + 1)) =
        ⟨m, ⟨k, Nat.lt_succ_of_le hk⟩⟩ := rfl
    have := le_ciSup hbdd (⟨m, ⟨k, Nat.lt_succ_of_le hk⟩⟩ : Σ m : ℕ, Fin (2 ^ m + 1))
    simp only at this
    linarith
  · refine ciSup_le fun p => ?_
    exact le_oscSup (gridPt_mem (Nat.lt_succ_iff.1 p.2.2))

lemma measurable_oscSup (a h : ℝ≥0) : Measurable (oscSup a h) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ h from zero_le) with hh | hh
  · have : oscSup a h = fun _ => 0 := funext fun w => by rw [← hh, oscSup_zero]
    rw [this]
    exact measurable_const
  · have : oscSup a h = fun w => ⨆ p : (Σ m : ℕ, Fin (2 ^ m + 1)),
        ‖w (gridPt a h p.1 p.2.1) - w a‖ :=
      funext fun w => oscSup_eq_grid_sup hh w
    rw [this]
    haveI : Nonempty (Σ m : ℕ, Fin (2 ^ m + 1)) := ⟨⟨0, 0⟩⟩
    exact Measurable.iSup fun p =>
      ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).norm

/-- The filtration generated by the first `k` increments `D 0, …, D (k-1)`. -/
noncomputable def incrFilt {Ω : Type*} {m0 : MeasurableSpace Ω} (D : ℕ → Ω → ℝ)
    (hD : ∀ i, Measurable (D i)) : Filtration ℕ m0 where
  seq k := ⨆ i ∈ {j : ℕ | j < k}, MeasurableSpace.comap (D i) inferInstance
  mono' k l hkl := biSup_mono fun i (hi : i < k) => lt_of_lt_of_le hi hkl
  le' k := iSup₂_le fun i _ => (hD i).comap_le

/-- **Doob's maximal inequality for Gaussian-type increments.** For independent increments
`D i` with `E exp(t D i) = exp(v i t²/2)` and `t ≥ 0`, the probability that some partial sum
`S_k = D 0 + … + D (k-1)`, `k ≤ n`, reaches `r` is at most `exp (-t r + t² V / 2)`,
`V = ∑_{i<n} v i`. -/
lemma gauss_max_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : ℕ → Ω → ℝ} {v : ℕ → ℝ} (hD : ∀ i, Measurable (D i)) (hind : iIndepFun D P)
    (hv : ∀ i, 0 ≤ v i) {t : ℝ} (ht : 0 ≤ t)
    (hint : ∀ i, Integrable (fun ω => Real.exp (t * D i ω)) P)
    (hmgf : ∀ i, ∫ ω, Real.exp (t * D i ω) ∂P = Real.exp (v i * t ^ 2 / 2))
    (n : ℕ) (r : ℝ) :
    P {ω | ∃ k, k ≤ n ∧ r ≤ ∑ i ∈ Finset.range k, D i ω} ≤
      ENNReal.ofReal (Real.exp (-(t * r) + (∑ i ∈ Finset.range n, v i) * t ^ 2 / 2)) := by
  set 𝒢 := incrFilt D hD with h𝒢
  set S : ℕ → Ω → ℝ := fun k => ∑ i ∈ Finset.range k, D i with hSdef
  set f : ℕ → Ω → ℝ := fun k ω => Real.exp (t * S k ω) with hfdef
  have hSω : ∀ k ω, S k ω = ∑ i ∈ Finset.range k, D i ω := fun k ω => Finset.sum_apply _ _ _
  have hDk : ∀ k i, i < k → Measurable[𝒢 k] (D i) := fun k i hi =>
    (comap_measurable (D i)).mono
      (le_iSup₂ (f := fun (j : ℕ) (_ : j ∈ {j : ℕ | j < k}) =>
        MeasurableSpace.comap (D j) inferInstance) i hi) le_rfl
  have hSm : ∀ k, Measurable[𝒢 k] (S k) := fun k => by
    have : S k = fun ω => ∑ i ∈ Finset.range k, D i ω := funext fun ω => hSω k ω
    rw [this]
    exact Finset.measurable_sum _ fun i hi => hDk k i (Finset.mem_range.1 hi)
  have hfm : ∀ k, StronglyMeasurable[𝒢 k] (f k) := fun k =>
    (Real.measurable_exp.comp (measurable_const.mul (hSm k))).stronglyMeasurable
  have hfint : ∀ k, Integrable (f k) P := fun k =>
    hind.integrable_exp_mul_sum hD (s := Finset.range k) (fun i _ => hint i)
  have hfun : ∀ n, f (n + 1) = fun ω => f n ω * Real.exp (t * D n ω) := by
    intro n
    funext ω
    have hsucc : S (n + 1) ω = S n ω + D n ω := by
      rw [hSω, hSω, Finset.sum_range_succ]
    simp only [hfdef, hsucc, mul_add, Real.exp_add]
  have hstep : ∀ n, f n ≤ᵐ[P] P[f (n + 1) | 𝒢 n] := by
    intro n
    have hprod : Integrable (f n * fun ω => Real.exp (t * D n ω)) P := by
      have := hfint (n + 1)
      rw [hfun n] at this
      exact this
    have hcm := condExp_mul_of_stronglyMeasurable_left (hfm n) hprod (hint n)
    have hiI : iIndep (fun i => MeasurableSpace.comap (D i) inferInstance) P :=
      (iIndepFun_iff_iIndep (fun _ => inferInstance) D P).1 hind
    have hle : ∀ i, MeasurableSpace.comap (D i) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
      fun i => (hD i).comap_le
    have hdisj : Disjoint {j : ℕ | j < n} ({n} : Set ℕ) :=
      Set.disjoint_singleton_right.2 (by simp)
    have hI := indep_iSup_of_disjoint hle hiI hdisj
    have hn1 : (⨆ i ∈ ({n} : Set ℕ), MeasurableSpace.comap (D i) inferInstance) =
        MeasurableSpace.comap (D n) inferInstance := by simp
    rw [hn1] at hI
    have hgm : StronglyMeasurable[MeasurableSpace.comap (D n) inferInstance]
        (fun ω => Real.exp (t * D n ω)) :=
      (Real.measurable_exp.comp (measurable_const.mul (comap_measurable (D n)))).stronglyMeasurable
    have hce := condExp_indep_eq (μ := P) (hD n).comap_le (𝒢.le n) hgm hI.symm
    have hone : 1 ≤ ∫ ω, Real.exp (t * D n ω) ∂P := by
      rw [hmgf n]
      exact Real.one_le_exp (by have := hv n; positivity)
    rw [hfun n]
    filter_upwards [hcm, hce] with ω h1 h2
    calc f n ω ≤ f n ω * ∫ ω', Real.exp (t * D n ω') ∂P :=
          le_mul_of_one_le_right (Real.exp_pos _).le hone
      _ = f n ω * P[fun ω' => Real.exp (t * D n ω') | 𝒢 n] ω := by rw [h2]
      _ = P[f n * fun ω' => Real.exp (t * D n ω') | 𝒢 n] ω := by rw [h1]; rfl
  have hnn : (0 : ℕ → Ω → ℝ) ≤ f := fun k ω => (Real.exp_pos _).le
  have hsub : Submartingale f 𝒢 P := submartingale_nat hfm hfint hstep
  set B : Set Ω := {ω | ((Real.toNNReal (Real.exp (t * r)) : ℝ≥0) : ℝ) ≤
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => f k ω} with hBdef
  have hAB : {ω | ∃ k, k ≤ n ∧ r ≤ ∑ i ∈ Finset.range k, D i ω} ⊆ B := by
    rintro ω ⟨k, hk, hrk⟩
    have hk' : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
    have hrS : r ≤ S k ω := by rw [hSω]; exact hrk
    refine le_trans ?_ (Finset.le_sup' (fun k => f k ω) hk')
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hrS ht)
  have hD' := maximal_ineq hsub hnn (ε := Real.toNNReal (Real.exp (t * r))) n
  have hintn : ∫ ω, f n ω ∂P = Real.exp ((∑ i ∈ Finset.range n, v i) * t ^ 2 / 2) := by
    have h1 : ∫ ω, f n ω ∂P = mgf (S n) P t := rfl
    rw [h1, hind.mgf_sum hD (Finset.range n)]
    have h2 : ∀ i, mgf (D i) P t = Real.exp (v i * t ^ 2 / 2) := fun i => hmgf i
    rw [Finset.prod_congr rfl fun i _ => h2 i, ← Real.exp_sum, Finset.sum_mul, Finset.sum_div]
  have hkey : ENNReal.ofReal (Real.exp (-(t * r))) * ENNReal.ofReal (Real.exp (t * r)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  have hnonneg_int : 0 ≤ᵐ[P] f n := ae_of_all _ fun ω => (Real.exp_pos _).le
  have hint_le : ENNReal.ofReal (∫ ω in B, f n ω ∂P) ≤ ENNReal.ofReal (∫ ω, f n ω ∂P) :=
    ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hfint n) hnonneg_int)
  rw [hintn] at hint_le
  calc P {ω | ∃ k, k ≤ n ∧ r ≤ ∑ i ∈ Finset.range k, D i ω} ≤ P B := measure_mono hAB
    _ = ENNReal.ofReal (Real.exp (-(t * r))) * (ENNReal.ofReal (Real.exp (t * r)) * P B) := by
        rw [← mul_assoc, hkey, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(t * r))) * ENNReal.ofReal (∫ ω in B, f n ω ∂P) :=
        mul_le_mul_of_nonneg_left hD' (by positivity)
    _ ≤ ENNReal.ofReal (Real.exp (-(t * r))) *
        ENNReal.ofReal (Real.exp ((∑ i ∈ Finset.range n, v i) * t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ENNReal.ofReal (Real.exp (-(t * r) + (∑ i ∈ Finset.range n, v i) * t ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- The Euclidean norm is bounded by the sum of the absolute values of the coordinates. -/
lemma norm_le_sum_abs (x : Pos) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun i _ => abs_nonneg (x i), ?_⟩
  have key := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin 3)))
    (f := fun i => |x i|) (fun i _ => abs_nonneg (x i))
  simpa only [Real.norm_eq_abs, sq_abs] using key

/-- The `i`-th coordinate process of a path is measurable at each time. -/
lemma measurable_coordProc (i : Fin 3) (t : ℝ≥0) : Measurable (coordProc i t) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (ContinuousMap.measurable_eval t)

/-- **One-sided dyadic tail.** For a pre-Brownian motion `B` (with measurable marginals), the
probability that some dyadic grid value of level `m` of `B - B a` reaches `c ≥ 0` is at most
`exp (-c²/(2h))`. -/
lemma dyadic_upper_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    {a h : ℝ≥0} (hh : 0 < h) (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    P {ω | ∃ k, k ≤ 2 ^ m ∧ c ≤ B (gridPt a h m k) ω - B a ω} ≤
      ENNReal.ofReal (Real.exp (-(c ^ 2) / (2 * h))) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  set D : ℕ → Ω → ℝ := fun j => B (gridPt a h m (j + 1)) - B (gridPt a h m j) with hDdef
  have hmono : Monotone (fun j => gridPt a h m j) := by
    intro i j hij
    unfold gridPt
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)) a
  have hind : iIndepFun D P := hB.hasIndepIncrements.nat hmono
  have hD : ∀ j, Measurable (D j) := fun j => (hBm _).sub (hBm _)
  have hvar : ∀ j : ℕ, nnDist ((gridPt a h m (j + 1) : ℝ≥0) : ℝ) ((gridPt a h m j : ℝ≥0) : ℝ) =
      h / 2 ^ m := by
    intro j
    apply NNReal.eq
    rw [coe_nnDist, Real.dist_eq]
    have hx : ((gridPt a h m (j + 1) : ℝ≥0) : ℝ) - ((gridPt a h m j : ℝ≥0) : ℝ) =
        ((h / 2 ^ m : ℝ≥0) : ℝ) := by
      unfold gridPt
      push_cast
      ring
    rw [hx, abs_of_nonneg (NNReal.coe_nonneg _)]
  have hlaw : ∀ j, HasLaw (D j) (gaussianReal 0 (h / 2 ^ m)) P := fun j => by
    have := hB.hasLaw_sub (gridPt a h m (j + 1)) (gridPt a h m j)
    rw [show nnDist (gridPt a h m (j + 1)).val (gridPt a h m j).val = h / 2 ^ m from hvar j] at this
    exact this
  set t : ℝ := c / (h : ℝ) with htdef
  have ht : 0 ≤ t := div_nonneg hc hh'.le
  have hint : ∀ j, Integrable (fun ω => Real.exp (t * D j ω)) P := by
    intro j
    have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := h / 2 ^ m) t
    rw [← (hlaw j).map_eq] at h1
    exact (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      (hlaw j).aemeasurable).1 h1
  have hmgf : ∀ j, ∫ ω, Real.exp (t * D j ω) ∂P =
      Real.exp (((h / 2 ^ m : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
    intro j
    have h1 := mgf_gaussianReal (hlaw j) t
    simp only [mgf, zero_mul, zero_add] at h1
    exact h1
  have htel : ∀ k ω, ∑ i ∈ Finset.range k, D i ω = B (gridPt a h m k) ω - B a ω := by
    intro k ω
    have := Finset.sum_range_sub (fun i => B (gridPt a h m i) ω) k
    simp only [gridPt_zero] at this
    exact this
  have hset : {ω | ∃ k, k ≤ 2 ^ m ∧ c ≤ B (gridPt a h m k) ω - B a ω} =
      {ω | ∃ k, k ≤ 2 ^ m ∧ c ≤ ∑ i ∈ Finset.range k, D i ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, htel]
  have hsum : ∑ _i ∈ Finset.range (2 ^ m), ((h / 2 ^ m : ℝ≥0) : ℝ) = h := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, NNReal.coe_div, NNReal.coe_pow]
    push_cast
    have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  have hbound := gauss_max_bound (P := P) (D := D) (v := fun _ => ((h / 2 ^ m : ℝ≥0) : ℝ))
    hD hind (fun _ => NNReal.coe_nonneg _) ht hint hmgf (2 ^ m) c
  rw [hset]
  refine hbound.trans (le_of_eq (congrArg ENNReal.ofReal (congrArg Real.exp ?_)))
  show -(t * c) + (∑ _i ∈ Finset.range (2 ^ m), ((h / 2 ^ m : ℝ≥0) : ℝ)) * t ^ 2 / 2 =
    -(c ^ 2) / (2 * h)
  rw [hsum, htdef]
  field_simp
  ring

/-- The event that some dyadic grid value of coordinate `i` deviates from its start by more
than `c`, at level `m`. -/
def evCoord (a h : ℝ≥0) (i : Fin 3) (m : ℕ) (c : ℝ) : Set C(ℝ≥0, Pos) :=
  {w | ∃ k, k ≤ 2 ^ m ∧ c < |w (gridPt a h m k) i - w a i|}

lemma evCoord_bound {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (i : Fin 3)
    {a h : ℝ≥0} (hh : 0 < h) (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    W (evCoord a h i m c) ≤ ENNReal.ofReal (Real.exp (-(c ^ 2) / (2 * h))) +
      ENNReal.ofReal (Real.exp (-(c ^ 2) / (2 * h))) := by
  haveI := hW.isProbabilityMeasure
  have hB : IsPreBrownianReal (coordProc i) W := (hW.isBrownianReal_coord i).toIsPreBrownianReal
  have hsub : evCoord a h i m c ⊆
      {w | ∃ k, k ≤ 2 ^ m ∧ c ≤ coordProc i (gridPt a h m k) w - coordProc i a w} ∪
      {w | ∃ k, k ≤ 2 ^ m ∧ c ≤ (-coordProc i) (gridPt a h m k) w - (-coordProc i) a w} := by
    rintro w ⟨k, hk, hlt⟩
    rcases lt_abs.1 hlt with h1 | h1
    · exact Or.inl ⟨k, hk, h1.le⟩
    · refine Or.inr ⟨k, hk, ?_⟩
      simp only [Pi.neg_apply, coordProc]
      linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  exact add_le_add (dyadic_upper_tail hB (measurable_coordProc i) hh m hc)
    (dyadic_upper_tail hB.neg (fun t => (measurable_coordProc i t).neg) hh m hc)

lemma evCoord_mono (a h : ℝ≥0) (i : Fin 3) (m : ℕ) (c : ℝ) :
    evCoord a h i m c ⊆ evCoord a h i (m + 1) c := by
  rintro w ⟨k, hk, hlt⟩
  refine ⟨2 * k, ?_, ?_⟩
  · rw [pow_succ]
    linarith
  · rw [gridPt_double]
    exact hlt

lemma union_coord_bound {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) {a h : ℝ≥0}
    (hh : 0 < h) (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    W (⋃ i : Fin 3, evCoord a h i m c) ≤
      ENNReal.ofReal (6 * Real.exp (-(c ^ 2) / (2 * h))) := by
  refine (measure_iUnion_fintype_le W _).trans ?_
  rw [Fin.sum_univ_three]
  have h0 := evCoord_bound hW 0 (a := a) hh m hc
  have h1 := evCoord_bound hW 1 (a := a) hh m hc
  have h2 := evCoord_bound hW 2 (a := a) hh m hc
  refine (add_le_add (add_le_add h0 h1) h2).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_ofNat]
  ring

/-- If the oscillation exceeds `s` then some dyadic grid value of some coordinate deviates by
more than `s / 3` at some level. -/
lemma osc_subset_union {a h : ℝ≥0} (hh : 0 < h) {w : C(ℝ≥0, Pos)} {s : ℝ} (hs : 0 < s)
    (hw : s < oscSup a h w) : ∃ m, w ∈ ⋃ i : Fin 3, evCoord a h i m (s / 3) := by
  have hw' : s < ⨆ u : Set.Icc a (a + h), ‖w u - w a‖ := hw
  haveI : Nonempty (Set.Icc a (a + h)) := ⟨⟨a, by simp [hh.le]⟩⟩
  obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup hw'
  have hu' : s < ‖w u - w a‖ := hu
  obtain ⟨m, k, hk, hlt⟩ := exists_grid_gt (w := w) hh u.2 (ε := ‖w u - w a‖ - s) (by linarith)
  have hgt : s < ‖w (gridPt a h m k) - w a‖ := by linarith
  have hsum := norm_le_sum_abs (w (gridPt a h m k) - w a)
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, s / 3 < |(w (gridPt a h m k) - w a) i| := by
    by_contra hcon
    push_neg at hcon
    have : ∑ i : Fin 3, |(w (gridPt a h m k) - w a) i| ≤ s := by
      rw [Fin.sum_univ_three]
      linarith [hcon 0, hcon 1, hcon 2]
    linarith
  refine ⟨m, Set.mem_iUnion.2 ⟨i, k, hk, ?_⟩⟩
  simpa using hi

/-- Bound for the event `{s < oscSup}` from the dyadic tail of the three coordinates. -/
lemma osc_event_bound {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) {a h : ℝ≥0}
    (hh : 0 < h) {s : ℝ} (hs : 0 < s) :
    W {w | s < oscSup a h w} ≤
      ENNReal.ofReal (6 * Real.exp (-((s / 3) ^ 2) / (2 * h))) := by
  have hsub : {w | s < oscSup a h w} ⊆ ⋃ m, ⋃ i : Fin 3, evCoord a h i m (s / 3) := by
    intro w hw
    obtain ⟨m, hm⟩ := osc_subset_union hh hs hw
    exact Set.mem_iUnion.2 ⟨m, hm⟩
  have hmono : Monotone (fun m => ⋃ i : Fin 3, evCoord a h i m (s / 3)) := by
    apply monotone_nat_of_le_succ
    intro m
    exact Set.iUnion_mono fun i => evCoord_mono a h i m (s / 3)
  have hbd : ∀ m, W ((fun m => ⋃ i : Fin 3, evCoord a h i m (s / 3)) m) ≤
      ENNReal.ofReal (6 * Real.exp (-((s / 3) ^ 2) / (2 * h))) :=
    fun m => union_coord_bound hW hh m (by positivity)
  have hlim := tendsto_measure_iUnion_atTop (μ := W) hmono
  have hU : W (⋃ m, ⋃ i : Fin 3, evCoord a h i m (s / 3)) ≤
      ENNReal.ofReal (6 * Real.exp (-((s / 3) ^ 2) / (2 * h))) :=
    le_of_tendsto hlim (Eventually.of_forall hbd)
  exact (measure_mono hsub).trans hU

/-- **Universal tail bound.** With `C = 18`, for every Wiener measure `W`,
`W (r ≤ oscSup a h) ≤ C exp (-r²/(C h))`. -/
theorem wiener_osc_tail_uniform : ∃ C : ℝ, 1 ≤ C ∧ ∀ W : Measure C(ℝ≥0, Pos),
    IsWienerMeasure W → ∀ (a h : ℝ≥0) (r : ℝ), 0 < h → 0 < r →
      W {w | r ≤ oscSup a h w} ≤ ENNReal.ofReal (C * Real.exp (-(r ^ 2) / (C * h))) := by
  refine ⟨18, by norm_num, fun W hW a h r hh hr => ?_⟩
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hcont : Continuous fun s : ℝ => 18 * Real.exp (-(s ^ 2) / (18 * (h : ℝ))) := by
    fun_prop
  have hF : Tendsto (fun s : ℝ => ENNReal.ofReal (18 * Real.exp (-(s ^ 2) / (18 * (h : ℝ)))))
      (𝓝[<] r) (𝓝 (ENNReal.ofReal (18 * Real.exp (-(r ^ 2) / (18 * (h : ℝ)))))) :=
    ((ENNReal.continuous_ofReal.comp hcont).tendsto r).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hF ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs
  refine (measure_mono (show {w | r ≤ oscSup a h w} ⊆ {w | s < oscSup a h w} from
    fun w hw => lt_of_lt_of_le hs.2 hw)).trans
    ((osc_event_bound hW hh hs.1).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hexp : -((s / 3) ^ 2) / (2 * (h : ℝ)) = -(s ^ 2) / (18 * (h : ℝ)) := by ring
  rw [hexp]
  have := Real.exp_pos (-(s ^ 2) / (18 * (h : ℝ)))
  linarith

/-- **Statement 3.** The Wiener tail bound with some constant `C ≥ 1`. -/
theorem wiener_osc_tail {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a h : ℝ≥0) (r : ℝ), 0 < h → 0 < r →
      W {w | r ≤ oscSup a h w} ≤ ENNReal.ofReal (C * Real.exp (-(r ^ 2) / (C * h))) := by
  obtain ⟨C, hC, H⟩ := wiener_osc_tail_uniform
  exact ⟨C, hC, fun a h r hh hr => H W hW a h r hh hr⟩

/-- The power-law integral `∫_0^x q t^(q-1) dt = x^q` for `q ≥ 1`, `x ≥ 0`. -/
lemma integral_q_mul_pow {q : ℝ} (hq : 1 ≤ q) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, q * t ^ (q - 1) = x ^ q := by
  have hq0 : q ≠ 0 := ne_of_gt (by linarith)
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  rw [show q - 1 + 1 = q by ring, Real.zero_rpow hq0, sub_zero]
  field_simp

/-- The density `t ↦ C q t^(q-1) exp(-t²/(C h))` written with a `rpow`-square, for the Gamma
integral. -/
noncomputable def tailDens (C q h : ℝ) (t : ℝ) : ℝ :=
  (C * q) * (t ^ (q - 1) * Real.exp (-(1 / (C * h)) * t ^ (2 : ℝ)))

/-- Layer-cake bound for the `q`-th moment of the oscillation, from the tail bound with
constant `C`. -/
lemma osc_lintegral_bound {W : Measure C(ℝ≥0, Pos)} {C : ℝ} (hC : 1 ≤ C)
    (hT : ∀ (a h : ℝ≥0) (r : ℝ), 0 < h → 0 < r →
      W {w | r ≤ oscSup a h w} ≤ ENNReal.ofReal (C * Real.exp (-(r ^ 2) / (C * h))))
    {q : ℝ} (hq : 1 ≤ q) (a h : ℝ≥0) (hh : 0 < h) :
    ∫⁻ w, ENNReal.ofReal (oscSup a h w ^ q) ∂W ≤
      ENNReal.ofReal (C * q * (C ^ (q / 2) * (1 / 2) * Real.Gamma (q / 2)) * (h : ℝ) ^ (q / 2)) := by
  have hC0 : 0 < C := by linarith
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hLC := lintegral_comp_eq_lintegral_meas_le_mul W (f := fun w => oscSup a h w)
    (g := fun t => q * t ^ (q - 1))
    (ae_of_all _ fun w => oscSup_nonneg a h w) (measurable_oscSup a h).aemeasurable
    (fun t _ => (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by linarith)
      )).intervalIntegrable _ _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
      mul_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt ht) _)))
  have hL : ∫⁻ w, ENNReal.ofReal (∫ t in (0 : ℝ)..oscSup a h w, q * t ^ (q - 1)) ∂W =
      ∫⁻ w, ENNReal.ofReal (oscSup a h w ^ q) ∂W :=
    lintegral_congr fun w => by rw [integral_q_mul_pow hq (oscSup_nonneg a h w)]
  rw [hL] at hLC
  rw [hLC]
  have hb : (0 : ℝ) < 1 / (C * h) := div_pos one_pos (mul_pos hC0 hh')
  have hGint : IntegrableOn (tailDens C q h) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (by linarith : (-1 : ℝ) < q - 1)
      two_pos hb).const_mul (C * q)
  have hGnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] tailDens C q h :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
      mul_nonneg (mul_nonneg hC0.le (by linarith))
        (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le))
  have hpt : ∀ t ∈ Ioi (0 : ℝ), W {w | t ≤ oscSup a h w} * ENNReal.ofReal (q * t ^ (q - 1)) ≤
      ENNReal.ofReal (tailDens C q h t) := by
    intro t ht
    have ht0 : 0 < t := ht
    have h1 := hT a h t hh' ht0
    have hexp : Real.exp (-(t ^ 2) / (C * h)) = Real.exp (-(1 / (C * h)) * t ^ (2 : ℝ)) := by
      rw [Real.rpow_two]
      congr 1
      ring
    calc W {w | t ≤ oscSup a h w} * ENNReal.ofReal (q * t ^ (q - 1))
        ≤ ENNReal.ofReal (C * Real.exp (-(t ^ 2) / (C * h))) *
            ENNReal.ofReal (q * t ^ (q - 1)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ENNReal.ofReal (C * Real.exp (-(t ^ 2) / (C * h)) * (q * t ^ (q - 1))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hC0.le (Real.exp_pos _).le)]
      _ = ENNReal.ofReal (tailDens C q h t) := by
          congr 1
          unfold tailDens
          rw [hexp]
          ring
  have hval : ∫ t in Ioi (0 : ℝ), tailDens C q h t =
      C * q * (C ^ (q / 2) * (1 / 2) * Real.Gamma (q / 2)) * (h : ℝ) ^ (q / 2) := by
    have hpow : (1 / (C * h) : ℝ) ^ (-(q / 2)) = C ^ (q / 2) * (h : ℝ) ^ (q / 2) := by
      rw [one_div, Real.inv_rpow (mul_nonneg hC0.le hh'.le),
        Real.rpow_neg (mul_nonneg hC0.le hh'.le), inv_inv, Real.mul_rpow hC0.le hh'.le]
    have hG := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q - 1) (b := 1 / (C * h))
      two_pos (by linarith) hb
    have e1 : -(q - 1 + 1) / 2 = -(q / 2) := by ring
    have e2 : (q - 1 + 1) / 2 = q / 2 := by ring
    rw [e1, e2, hpow] at hG
    unfold tailDens
    rw [integral_const_mul, hG]
    ring
  calc _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (tailDens C q h t) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), tailDens C q h t) :=
        (ofReal_integral_eq_lintegral_ofReal hGint hGnn).symm
    _ = _ := by rw [hval]

/-- **Statement 4.** Moments of the oscillation: `∫ oscSup^q ≤ K_q h^{q/2}` for `q ≥ 1`, with
the integrability of `oscSup^q`. -/
theorem wiener_osc_moment {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (q : ℝ) (hq : 1 ≤ q) :
    ∃ Kq : ℝ, 0 ≤ Kq ∧ ∀ a h : ℝ≥0, Integrable (fun w => oscSup a h w ^ q) W ∧
      ∫ w, oscSup a h w ^ q ∂W ≤ Kq * (h : ℝ) ^ (q / 2) := by
  obtain ⟨C, hC, hT⟩ := wiener_osc_tail_uniform
  have hT' := hT W hW
  haveI := hW.isProbabilityMeasure
  have hC0 : 0 ≤ C := by linarith
  have hΓ : 0 < Real.Gamma (q / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hK0 : 0 ≤ C * q * (C ^ (q / 2) * (1 / 2) * Real.Gamma (q / 2)) :=
    mul_nonneg (mul_nonneg hC0 (by linarith))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hC0 _) (by norm_num)) hΓ.le)
  refine ⟨C * q * (C ^ (q / 2) * (1 / 2) * Real.Gamma (q / 2)), hK0, fun a h => ?_⟩
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ h from zero_le) with h0 | hh
  · have hz : ∀ w, oscSup a h w ^ q = 0 := fun w => by
      rw [← h0, oscSup_zero, Real.zero_rpow (ne_of_gt (by linarith))]
    have hh0 : (h : ℝ) = 0 := by rw [← h0]; simp
    simp only [hz, integral_zero, hh0, Real.zero_rpow (ne_of_gt (by linarith : (0 : ℝ) < q / 2)),
      mul_zero]
    exact ⟨integrable_zero _ _ _, le_refl _⟩
  · have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    have hfin : ∫⁻ w, ENNReal.ofReal (oscSup a h w ^ q) ∂W < ⊤ :=
      lt_of_le_of_lt (osc_lintegral_bound hC hT' hq a h hh) ENNReal.ofReal_lt_top
    have hnn : 0 ≤ᵐ[W] fun w => oscSup a h w ^ q :=
      ae_of_all _ fun w => Real.rpow_nonneg (oscSup_nonneg a h w) _
    have hmeas : AEStronglyMeasurable (fun w => oscSup a h w ^ q) W :=
      ((measurable_oscSup a h).pow_const q).aestronglyMeasurable
    have hint : Integrable (fun w => oscSup a h w ^ q) W :=
      ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).2 hfin⟩
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hK0 (Real.rpow_nonneg hh'.le _)) (osc_lintegral_bound hC hT' hq a h hh)

end VPFPChaos
