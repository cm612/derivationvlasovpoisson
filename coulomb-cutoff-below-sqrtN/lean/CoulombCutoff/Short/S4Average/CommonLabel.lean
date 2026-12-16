module

public import CoulombCutoff.Short.S4Average.TwoTime
public import CoulombCutoff.Short.S4Average.CommonLabelAux
public import CoulombCutoff.Short.S4Average.Restrict
public import CoulombCutoff.Short.S4Average.Active
public import CoulombCutoff.Short.S4Average.Good
public import CoulombCutoff.Short.S4Average.Exponents
public import CoulombCutoff.Infra.Probability.Undecouple
public import CoulombCutoff.Short.S3Product.Disjoint
public import CoulombCutoff.Short.S3Product.ForceAssembly

/-!
# One partner: `j = k` in `eq:last`

Realises rev4 L667-690 (node A.S4.17; R4.4.17a): "for `j = k` the unrestricted absolute sum has
expectation `≲ 1`.  Differentiating `eq:primitive` costs `k_2(s) + s k_3(s)` inside the integral, up
to `C/N`.  Thus the expectation is bounded, up to logarithms, by
`1 + ∫_0^τ (1/(ε+s) + s/(ε+s)²) ds ≲ 1`.  For the absolute sum on `𝒢` the contribution incident to
each label is `≲ D₀ τ M² = o(1)` by `eq:active`.  Applying `eq:disjoint` with `r = 2` gives `o(p)`
with parameter `A`."
Lean form: `common_label_expectation` is the expectation bound
`E ∑_{i≠j} |g^τ_{ij}| |C_{ij}| ≤ C (log N)^κ` (a lower integral in `ℝ≥0∞`);
`common_label_bound` is the conclusion: on the event `ActiveBounds K`, with `𝒢 = goodSet K` and
`K = C₀ (log N)^{κ₀}` (any polylogarithmic constant), `|∑_{i≠j∈𝒢} g_{ij} · C_{ij}| ≤ δ p` outside
a set of parameter `A`, for every `δ > 0` (`o(p)`), `N₀` depending on `A, δ, C₀, κ₀`.
Proof: the expectation is `pair_sum_lintegral_le` (`CommonLabelAux.lean`, `κ = 4`).  For the
bound, `|∑_{i≠j∈𝒢} g_{ij} · C_{ij}| ≤ ∑_{i≠j} w_i w_j |g_{ij}| |C_{ij}|` (`w = 1` on `𝒢`), and
`eq:disjoint` (`disjoint_tuples_bound`, `r = 2`, `n = ⌈A p⌉`, `u = δ p`) is applied to the pair
weights `w_I = w_{I 0} w_{I 1}`; on `ActiveBounds K` the tuples through a label carry at most
`2 (K D₀ M)(K D₀ τ M)` (`commonLabel_row_le`), and `4 n · 2 K² D₀² τ M² ≤ δ p` for large `N`.
Differs from the paper: the weights of `eq:disjoint` are the products of the `χ`-weights `w_i`
(measurable, equal to `1` on `𝒢`), not the indicator of `𝒢`; the per-label bound is
`2 K² D₀² τ M²` (`= N^{-1/12}` up to logarithms) rather than `D₀ τ M²`.

Main declarations: `common_label_expectation`, `common_label_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter

/-- Expectation of the unrestricted absolute `j = k` sum is `≲ 1` (A.S4.17). -/
theorem common_label_expectation :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₁₇ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∫⁻ Z, ENNReal.ofReal (∑ i, ∑ j ∈ Finset.univ.erase i,
          ‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖Cik c.ω c.f t Z i j‖)
        ∂(Measure.pi (fun _ : Fin N => vlasovMeasure c.f t)) ≤
        ENNReal.ofReal (C₁₇ * Real.log N ^ κ) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C', -, N₀, hS⟩ := pair_sum_lintegral_le χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨C', ((4 : ℕ) : ℝ), max N₀ 1, ?_⟩
  intro N hN c hc t ht
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  rw [Real.rpow_natCast]
  have hΦm := measurable_pairTerm hχ hω hT hc' hN1 hc ht
  have hmeasZ : ∀ i j : Fin N, Measurable fun Z : Config N => ENNReal.ofReal
      (‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖c.cPair N t (Z i) (Z j)‖) := by
    intro i j
    have h : Measurable fun Z : Config N => (Z i, Z j) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have := (ENNReal.measurable_ofReal.comp hΦm).comp h
    exact this
  calc ∫⁻ Z, ENNReal.ofReal (∑ i, ∑ j ∈ Finset.univ.erase i,
          ‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖Cik c.ω c.f t Z i j‖)
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure c.f t) =
        ∫⁻ Z, ∑ i, ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal
          (‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖c.cPair N t (Z i) (Z j)‖)
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure c.f t) := by
        refine lintegral_congr fun Z => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => by positivity]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Cik_eq_cPair c t Z (Finset.ne_of_mem_erase hj).symm]
    _ = ∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ Z, ENNReal.ofReal
          (‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖c.cPair N t (Z i) (Z j)‖)
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure c.f t) := by
        rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hmeasZ i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_finsetSum _ fun j _ => hmeasZ i j]
    _ ≤ ENNReal.ofReal (C' * Real.log N ^ 4) := hS N ((le_max_left _ _).trans hN) c hc t ht

/-- The weights `w_i` are measurable functions of the configuration (`measurable_Hvisit`). -/
theorem AvgCtx.measurable_weight {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N)
    (t : ℝ) (i : Fin N) : Measurable (fun Z : Config N => c.weight N t Z i) := by
  have hH := AvgCtx.measurable_Hvisit hω hc hN t
  have hrow : Measurable (fun Z : Config N => c.rowH N t Z i) := by
    unfold AvgCtx.rowH
    refine Finset.measurable_sum _ fun k _ => ?_
    have h : Measurable fun Z : Config N => (Z i, Z k) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    have := hH.comp h
    exact this
  unfold AvgCtx.weight
  rw [hc.1]
  exact hχ.contDiff.continuous.measurable.comp (measurable_const.mul hrow)

/-- The ordered pairs through a label `i` carry at most `∑_{j ≠ i} (F i j + F j i)`. -/
theorem tuples_two_label_le {N : ℕ} (F : Fin N → Fin N → ℝ) (hF : ∀ a b, 0 ≤ F a b)
    (i : Fin N) :
    ∑ I ∈ (tuples N 2).filter (fun I => ∃ a, I a = i), F (I 0) (I 1) ≤
      ∑ j ∈ Finset.univ.erase i, F i j + ∑ j ∈ Finset.univ.erase i, F j i := by
  classical
  rw [Finset.sum_filter]
  have h : ∀ T : Fin 2 → Fin N, (if ∃ a, T a = i then F (T 0) (T 1) else 0) =
      (fun a b => if a = i ∨ b = i then F a b else 0) (T 0) (T 1) := by
    intro T; simp only [exists_fin_two_iff]
  rw [Finset.sum_congr rfl (fun T _ => h T),
    sum_tuples_two (fun a b => if a = i ∨ b = i then F a b else 0)]
  calc ∑ a, ∑ b ∈ Finset.univ.erase a, (if a = i ∨ b = i then F a b else 0) ≤
      ∑ a, ∑ b ∈ Finset.univ.erase a,
        ((if a = i then F a b else 0) + (if b = i then F a b else 0)) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb, hF]
    _ = ∑ a, ∑ b ∈ Finset.univ.erase a, (if a = i then F a b else 0) +
        ∑ a, ∑ b ∈ Finset.univ.erase a, (if b = i then F a b else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_add_distrib]
    _ = _ := by
        congr 1
        · rw [Finset.sum_eq_single i]
          · simp
          · intro a _ ha; simp [ha]
          · simp
        · rw [sum_erase_eq_ite]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_ite_eq']
          simp [Finset.mem_erase, ne_comm]

/-- **Per-label bound on `ActiveBounds K`**: with `F a b = w_a w_b |g_{ab}| |C_{ab}|`, both
`∑_{j≠i} F i j` and `∑_{j≠i} F j i` are `≤ (K D₀ M)(K D₀ τ M)` (`|C_{ab}| ≤ ∑_k |C_{ak}| ≤ K D₀ M`
on the row of an active label `a`, `∑_{j≠i} (|g_{ij}| + |g_{ji}|) ≤ K D₀ τ M`, `0 ≤ w ≤ 1`). -/
theorem commonLabel_row_le {c : AvgCtx} (hχ : IsCutoffProfile c.χ) {N : ℕ} {t K : ℝ}
    {Z : Config N} (hact : c.ActiveBounds N t Z K) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, c.weight N t Z i * c.weight N t Z j *
        (‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖c.cPair N t (Z i) (Z j)‖) ≤
      (K * D0Scale N * Mscale N) * (K * D0Scale N * tauScale N * Mscale N) ∧
    ∑ j ∈ Finset.univ.erase i, c.weight N t Z j * c.weight N t Z i *
        (‖c.gP N (tauScale N) t (Z j) (Z i)‖ * ‖c.cPair N t (Z j) (Z i)‖) ≤
      (K * D0Scale N * Mscale N) * (K * D0Scale N * tauScale N * Mscale N) := by
  have hw := fun j => weight_mem_Icc hχ N t Z j
  have hτ0 : 0 ≤ tauScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hXY : 0 ≤ (K * D0Scale N * Mscale N) * (K * D0Scale N * tauScale N * Mscale N) := by
    have e : (K * D0Scale N * Mscale N) * (K * D0Scale N * tauScale N * Mscale N) =
        (K * D0Scale N * Mscale N) ^ 2 * tauScale N := by ring
    rw [e]; positivity
  rcases (hw i).1.eq_or_lt with h0 | hpos
  · constructor
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun j _ => ?_)) hXY
      rw [← h0]; ring
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun j _ => ?_)) hXY
      rw [← h0]; ring
  obtain ⟨hC, hg⟩ := hact i hpos
  set X := K * D0Scale N * Mscale N with hX
  set Y := K * D0Scale N * tauScale N * Mscale N with hY
  have hX0 : 0 ≤ X := le_trans (Finset.sum_nonneg fun k _ => norm_nonneg _) hC
  have hrowC : ∀ a, 0 < c.weight N t Z a → ∀ b, ‖Cik c.ω c.f t Z a b‖ ≤ X := fun a ha b =>
    (Finset.single_le_sum (f := fun k => ‖Cik c.ω c.f t Z a k‖) (fun k _ => norm_nonneg _)
      (Finset.mem_univ b)).trans (hact a ha).1
  have hgi : ∑ j ∈ Finset.univ.erase i, ‖c.gP N (tauScale N) t (Z i) (Z j)‖ ≤ Y :=
    le_trans (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (norm_nonneg _)) hg
  have hgj : ∑ j ∈ Finset.univ.erase i, ‖c.gP N (tauScale N) t (Z j) (Z i)‖ ≤ Y :=
    le_trans (Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (norm_nonneg _)) hg
  constructor
  · calc ∑ j ∈ Finset.univ.erase i, c.weight N t Z i * c.weight N t Z j *
          (‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖c.cPair N t (Z i) (Z j)‖) ≤
        ∑ j ∈ Finset.univ.erase i, ‖c.gP N (tauScale N) t (Z i) (Z j)‖ * X := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          rw [← Cik_eq_cPair c t Z hij]
          have hww : c.weight N t Z i * c.weight N t Z j ≤ 1 := by
            nlinarith [(hw i).1, (hw i).2, (hw j).1, (hw j).2]
          calc c.weight N t Z i * c.weight N t Z j *
              (‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖Cik c.ω c.f t Z i j‖) ≤
              1 * (‖c.gP N (tauScale N) t (Z i) (Z j)‖ * X) :=
                mul_le_mul hww (mul_le_mul_of_nonneg_left (hrowC i hpos j) (norm_nonneg _))
                  (by positivity) zero_le_one
            _ = _ := one_mul _
      _ = (∑ j ∈ Finset.univ.erase i, ‖c.gP N (tauScale N) t (Z i) (Z j)‖) * X :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ Y * X := mul_le_mul_of_nonneg_right hgi hX0
      _ = X * Y := mul_comm _ _
  · calc ∑ j ∈ Finset.univ.erase i, c.weight N t Z j * c.weight N t Z i *
          (‖c.gP N (tauScale N) t (Z j) (Z i)‖ * ‖c.cPair N t (Z j) (Z i)‖) ≤
        ∑ j ∈ Finset.univ.erase i, ‖c.gP N (tauScale N) t (Z j) (Z i)‖ * X := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          rw [← Cik_eq_cPair c t Z hji]
          rcases (hw j).1.eq_or_lt with hj0 | hjpos
          · rw [← hj0, zero_mul, zero_mul]; positivity
          have hww : c.weight N t Z j * c.weight N t Z i ≤ 1 := by
            nlinarith [(hw i).1, (hw i).2, (hw j).1, (hw j).2]
          calc c.weight N t Z j * c.weight N t Z i *
              (‖c.gP N (tauScale N) t (Z j) (Z i)‖ * ‖Cik c.ω c.f t Z j i‖) ≤
              1 * (‖c.gP N (tauScale N) t (Z j) (Z i)‖ * X) :=
                mul_le_mul hww (mul_le_mul_of_nonneg_left (hrowC j hjpos i) (norm_nonneg _))
                  (by positivity) zero_le_one
            _ = _ := one_mul _
      _ = (∑ j ∈ Finset.univ.erase i, ‖c.gP N (tauScale N) t (Z j) (Z i)‖) * X :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ Y * X := mul_le_mul_of_nonneg_right hgj hX0
      _ = X * Y := mul_comm _ _

/-- **`j = k` terms of `eq:last` are `o(p)`** (A.S4.17; R4.4.17a). -/
theorem common_label_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ C₀ κ₀ : ℝ, ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | c.ActiveBounds N t Z (C₀ * Real.log N ^ κ₀) ∧
          δ * pScale N < |c.lastSumDiag N t Z (c.goodSet N t (C₀ * Real.log N ^ κ₀) Z)|} := by
  intro χ hχ ω hω T hT c' hc' C Ψ C₀ κ₀ A hA δ hδ
  obtain ⟨C', hC', N₁, hS⟩ := pair_sum_lintegral_le χ hχ ω hω T hT c' hc' C Ψ
  have hA0 : 0 < A := by linarith
  -- the two asymptotic conditions
  have hlim1 := (averaging_exponent_inequalities.2.2.2.2.2.2.2.2.1 (2 * κ₀)).2
  have ev1 : ∀ᶠ N : ℕ in atTop, Real.log N ^ (2 * κ₀) *
      (D0Scale N ^ 2 * tauScale N * Mscale N ^ 2) ≤ δ / (16 * A * (C₀ ^ 2 + 1)) :=
    hlim1.eventually (ge_mem_nhds (by positivity))
  have hlim2 := tendsto_log_mul_of_eq_rpow_aux4 ((4 : ℕ) : ℝ) (e := -(7 / 50 : ℝ)) (by norm_num)
    (g := fun N => (pScale N)⁻¹) (fun N _ => by
      simp only [pScale]; rw [Real.rpow_neg (Nat.cast_nonneg _)])
  have ev2 : ∀ᶠ N : ℕ in atTop, Real.log N ^ ((4 : ℕ) : ℝ) * (pScale N)⁻¹ ≤
      Real.exp (-1) * δ / (2 * C' + 1) :=
    hlim2.eventually (ge_mem_nhds (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (ev1.and ev2)
  refine ⟨max (max N₁ N₂) 3, ?_⟩
  intro N hN c hc t ht
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  obtain ⟨hlog, hratio0⟩ := hN₂ N hNN₂
  rw [Real.rpow_natCast] at hratio0
  have hχc : IsCutoffProfile c.χ := hc.1 ▸ hχ
  have adm := hc.2.2
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (adm.bounds t htm)
  have hτ0 : 0 ≤ tauScale N := (tauScale_pos hN1).le
  have hp1 : 1 ≤ pScale N := Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  set μ := vlasovMeasure c.f t with hμ
  set p := pScale N with hpdef
  set L := Real.log N with hL
  set K := C₀ * L ^ κ₀ with hK
  set u := δ * p with hu
  have hu0 : 0 < u := by positivity
  set n := ⌈A * p⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.ceil_pos.mpr (by positivity)
  have hnle : (n : ℝ) ≤ 2 * A * p := by
    have := Nat.ceil_lt_add_one (show 0 ≤ A * p by positivity)
    nlinarith
  have hnge : A * p ≤ n := Nat.le_ceil _
  -- the data of `eq:disjoint`
  have hΦm := measurable_pairTerm hχ hω hT hc' hN1 hc ht
  set Kf : (Fin 2 → Fin N) → (Fin 2 → Phase) → ℝ := fun _ y =>
    ‖c.gP N (tauScale N) t (y 0) (y 1)‖ * ‖c.cPair N t (y 0) (y 1)‖ with hKf
  set wI : (Fin 2 → Fin N) → Config N → ℝ := fun I Z =>
    c.weight N t Z (I 0) * c.weight N t Z (I 1) with hwI
  have hKm : ∀ I, Measurable (Kf I) := by
    intro I
    have h : Measurable fun y : Fin 2 → Phase => (y 0, y 1) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have := hΦm.comp h
    exact this
  have hK0 : ∀ I y, 0 ≤ Kf I y := fun I y => by simp only [hKf]; positivity
  have hwm : ∀ I, Measurable (wI I) := fun I =>
    (AvgCtx.measurable_weight hχ hω hc hN1 t (I 0)).mul
      (AvgCtx.measurable_weight hχ hω hc hN1 t (I 1))
  have hw01 : ∀ I Z, 0 ≤ wI I Z ∧ wI I Z ≤ 1 := by
    intro I Z
    have h0 := weight_mem_Icc hχc N t Z (I 0)
    have h1 := weight_mem_Icc hχc N t Z (I 1)
    simp only [hwI]
    exact ⟨mul_nonneg h0.1 h1.1, by nlinarith [h0.1, h0.2, h1.1, h1.2]⟩
  have hdisj := disjoint_tuples_bound μ (r := 2) (by norm_num) Kf hKm hK0 wI hwm hw01 n hn1 u hu0
  -- the expectation
  have hE : ∑ I ∈ tuples N 2, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
      ∂(Measure.pi fun _ : Fin N => μ) ≤ ENNReal.ofReal (C' * L ^ 4) := by
    have h := sum_tuples_two (fun a b => ∫⁻ Z, ENNReal.ofReal
      (‖c.gP N (tauScale N) t (Z a) (Z b)‖ * ‖c.cPair N t (Z a) (Z b)‖)
      ∂(Measure.pi fun _ : Fin N => μ))
    exact (le_of_eq h).trans (hS N hNN₁ c hc t ht)
  have hratio : 2 * (C' * L ^ 4) ≤ Real.exp (-1) * u := by
    have hp0 : 0 < p := by linarith
    rw [le_div_iff₀ (by positivity)] at hratio0
    have h1 : L ^ 4 * (2 * C' + 1) ≤ Real.exp (-1) * δ * p :=
      calc L ^ 4 * (2 * C' + 1) = L ^ 4 * p⁻¹ * (2 * C' + 1) * p := by field_simp
        _ ≤ Real.exp (-1) * δ * p := mul_le_mul_of_nonneg_right hratio0 hp0.le
    have h2 : 0 ≤ L ^ 4 := by positivity
    rw [hu]; nlinarith
  have hexp := ratio_pow_le_exp hu0 hE hratio n
  -- the event is contained in that of `eq:disjoint`
  unfold ParamExceptional
  refine le_trans (measure_mono ?_) (hdisj.trans (hexp.trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))))
  rintro Z ⟨hact, hbig⟩
  set F : Fin N → Fin N → ℝ := fun a b => c.weight N t Z a * c.weight N t Z b *
    (‖c.gP N (tauScale N) t (Z a) (Z b)‖ * ‖c.cPair N t (Z a) (Z b)‖) with hF
  have hF0 : ∀ a b, 0 ≤ F a b := by
    intro a b
    have h0 := weight_mem_Icc hχc N t Z a
    have h1 := weight_mem_Icc hχc N t Z b
    simp only [hF]
    exact mul_nonneg (mul_nonneg h0.1 h1.1) (by positivity)
  have hsumI : ∑ I ∈ tuples N 2, wI I Z * Kf I (fun a => Z (I a)) =
      ∑ a, ∑ b ∈ Finset.univ.erase a, F a b := sum_tuples_two F
  refine ⟨?_, fun i => ?_⟩
  · -- `u ≤ ∑_{i≠j} w_i w_j |g_{ij}| |C_{ij}|`
    rw [hsumI]
    refine hbig.le.trans ?_
    set G := c.goodSet N t K Z with hGdef
    have hG1 : ∀ i ∈ G, c.weight N t Z i = 1 := by
      intro i hi
      rw [hGdef, AvgCtx.goodSet, Finset.mem_inter] at hi
      have h1 := hi.1
      simp only [omitGood, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact weight_eq_one hχc hN1 t Z i h1.2
    calc |c.lastSumDiag N t Z G| ≤ ∑ i ∈ G, ∑ j ∈ G.erase i, F i j := by
          unfold AvgCtx.lastSumDiag
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          have hjG : j ∈ G := Finset.mem_of_mem_erase hj
          show _ ≤ c.weight N t Z i * c.weight N t Z j *
            (‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖c.cPair N t (Z i) (Z j)‖)
          rw [hG1 i hi, hG1 j hjG, one_mul, one_mul, ← Cik_eq_cPair c t Z hji.symm]
          exact abs_real_inner_le_norm _ _
      _ ≤ ∑ i ∈ G, ∑ j ∈ Finset.univ.erase i, F i j :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun j _ _ => hF0 i j
      _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, F i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            Finset.sum_nonneg fun j _ => hF0 i j
  · -- the tuples through a label carry `≤ 2 K² D₀² τ M²`
    have hl : ∑ I ∈ (tuples N 2).filter (fun I => ∃ a, I a = i),
        wI I Z * Kf I (fun a => Z (I a)) ≤
        ∑ j ∈ Finset.univ.erase i, F i j + ∑ j ∈ Finset.univ.erase i, F j i :=
      tuples_two_label_le F hF0 i
    have r1 : ∑ j ∈ Finset.univ.erase i, F i j ≤
        (K * D0Scale N * Mscale N) * (K * D0Scale N * tauScale N * Mscale N) :=
      (commonLabel_row_le hχc hact i).1
    have r2 : ∑ j ∈ Finset.univ.erase i, F j i ≤
        (K * D0Scale N * Mscale N) * (K * D0Scale N * tauScale N * Mscale N) :=
      (commonLabel_row_le hχc hact i).2
    set W := D0Scale N ^ 2 * tauScale N * Mscale N ^ 2 with hW
    have hW0 : 0 ≤ W := mul_nonneg (mul_nonneg (sq_nonneg _) hτ0) (sq_nonneg _)
    have hK2 : (K * D0Scale N * Mscale N) * (K * D0Scale N * tauScale N * Mscale N) =
        C₀ ^ 2 * (L ^ (2 * κ₀) * W) := by
      have e : (L ^ κ₀) ^ 2 = L ^ (2 * κ₀) := by
        rw [← Real.rpow_natCast (L ^ κ₀) 2, ← Real.rpow_mul hL0]
        congr 1; push_cast; ring
      rw [hK, hW, ← e]; ring
    have hV0 : 0 ≤ L ^ (2 * κ₀) * W := mul_nonneg (Real.rpow_nonneg hL0 _) hW0
    have hsum : ∑ I ∈ (tuples N 2).filter (fun I => ∃ a, I a = i),
        wI I Z * Kf I (fun a => Z (I a)) ≤ 2 * (C₀ ^ 2 * (L ^ (2 * κ₀) * W)) := by
      rw [← hK2]; linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc 2 * ((2 : ℕ) : ℝ) * (n : ℝ) * ∑ I ∈ (tuples N 2).filter (fun I => ∃ a, I a = i),
          wI I Z * Kf I (fun a => Z (I a)) ≤
        2 * ((2 : ℕ) : ℝ) * (n : ℝ) * (2 * (C₀ ^ 2 * (L ^ (2 * κ₀) * W))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 2 * ((2 : ℕ) : ℝ) * (2 * A * p) * (2 * ((C₀ ^ 2 + 1) * (L ^ (2 * κ₀) * W))) := by
          gcongr
          linarith
      _ ≤ 2 * ((2 : ℕ) : ℝ) * (2 * A * p) *
          (2 * ((C₀ ^ 2 + 1) * (δ / (16 * A * (C₀ ^ 2 + 1))))) := by
          gcongr
      _ = u := by
          rw [hu]; field_simp; push_cast; ring

end CoulombCutoff
