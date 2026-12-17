module

public import CoulombCutoff.Short.S4Average.AssemblyDefs
public import CoulombCutoff.Short.S2Log.Mesh
public import CoulombCutoff.Infra.Flow.Existence

/-!
# Assembly, clause 3: auxiliary lemmas

Auxiliary to `AssemblyBad.lean` (rev4 L739-746; node A.S4.23c, "Combining `eq:pairs`,
`eq:translation` and `eq:weights` gives `eq:fixed`").

* pair-sum bookkeeping: `sum_Ioi_add_swap` (`∑_{i<j} (b_{ij} + b_{ji}) = ∑_{i≠j} b_{ij}`) and
  `abs_sum_Ioi_le_of_vanish` (a pair sum vanishing on `𝒢 × 𝒢` is bounded by the rows of the
  omitted labels);
* `AvgCtx.primB_symm`: `B^l` is symmetric;
* `DNop_weight_eq_or_zero`: `𝔇_N w_i` (an `fderiv`) is the derivative of `w_i` along any particle
  flow where `w_i` is differentiable in `(t, Z)`, and `0` elsewhere;
* the deterministic decomposition of `Pfixed` and of `𝓡 - Qfixed` (`Pfixed_eq_decomp`,
  `Rcal_sub_Qfixed_eq`) and the bound on the weight-derivative sum (`abs_sum_DNop_le`);
* joint measurability on `[0,T] × Config N` (time clamped by `clampT`) of `Pfixed`, `𝓡`,
  `Qfixed` (`measurable_Pfixed_clamp`, `measurable_Rcal_clamp`, `measurable_Qfixed_clamp`): the
  centred kernel `U^Q_σ` is transported to base time `0` (`Ukernel_continuous_rep`, through
  `Wabs`), so `U`, `P^l`, `B^l` are jointly continuous in `(t, z, z')`; the weights are jointly
  continuous (`continuous_weight_joint`); `g^l` and `𝔇_N` (both `fderiv`s) are measurable by
  `measurable_fderiv_with_param`, `measurable_fderiv`.

Differs from the paper: the paper does not discuss measurability of the exceptional set nor the
regularity of the weights in `(t, Z)` (it uses `𝔇_N(w_i w_j)` as a derivative along the flow;
here `Qfixed` uses `𝔇_N w_i · w_j + w_i · 𝔇_N w_j`, and `𝔇_N w_i` is either the flow derivative
or `0`).

Main declarations: `sum_Ioi_add_swap`, `abs_sum_Ioi_le_of_vanish`, `DNop_weight_eq_or_zero`,
`Rcal_sub_Qfixed_eq`, `abs_sum_DNop_le`, `Ukernel_continuous_rep`, `measurable_Pfixed_clamp`,
`measurable_Rcal_clamp`, `measurable_Qfixed_clamp`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `∑_{i<j} (b_{ij} + b_{ji}) = ∑_i ∑_{j≠i} b_{ij}`. -/
theorem sum_Ioi_add_swap {N : ℕ} (b : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ Finset.Ioi i, (b i j + b j i) = ∑ i, ∑ j ∈ Finset.univ.erase i, b i j := by
  have hsplit : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, b i j =
      ∑ j ∈ Finset.Ioi i, b i j + ∑ j ∈ Finset.Iio i, b i j := by
    intro i
    have e : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      constructor
      · intro h
        rcases lt_or_gt_of_ne h with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact ne_of_gt h
        · exact ne_of_lt h
    rw [e, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_Ioi, Finset.mem_Iio] at h1 h2
    exact lt_asymm h1 h2
  have hswap : ∑ i, ∑ j ∈ Finset.Iio i, b i j = ∑ i, ∑ j ∈ Finset.Ioi i, b j i := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.Ioi j)]
    intro i j
    simp
  simp_rw [hsplit, Finset.sum_add_distrib, hswap]

/-- Exchange of the two indices in `∑_i ∑_{j≠i}`. -/
theorem sum_erase_comm {N : ℕ} (b : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, b i j = ∑ j, ∑ i ∈ Finset.univ.erase j, b i j := by
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.erase j)]
  intro i j
  simp only [Finset.mem_univ, Finset.mem_erase, true_and, and_true]
  exact ne_comm

/-- A pair sum vanishing on `𝒢 × 𝒢` is bounded by the rows and columns of the omitted labels. -/
theorem abs_sum_Ioi_le_of_vanish {N : ℕ} (E : Fin N → Fin N → ℝ) (𝒢 : Finset (Fin N))
    (hE : ∀ i ∈ 𝒢, ∀ j ∈ 𝒢, E i j = 0) :
    |∑ i, ∑ j ∈ Finset.Ioi i, E i j| ≤
      ∑ a ∈ 𝒢ᶜ, ∑ b ∈ Finset.univ.erase a, (|E a b| + |E b a|) := by
  set F : Fin N → Fin N → ℝ := fun i j => if i ∈ 𝒢 then 0 else |E i j| with hF
  set F' : Fin N → Fin N → ℝ := fun i j => if j ∈ 𝒢 then 0 else |E i j| with hF'
  have hF0 : ∀ i j, 0 ≤ F i j := fun i j => by
    simp only [hF]; split_ifs <;> simp
  have hF'0 : ∀ i j, 0 ≤ F' i j := fun i j => by
    simp only [hF']; split_ifs <;> simp
  have hpt : ∀ i j, |E i j| ≤ F i j + F' i j := by
    intro i j
    simp only [hF, hF']
    by_cases hi : i ∈ 𝒢
    · by_cases hj : j ∈ 𝒢
      · simp [hE i hi j hj]
      · simp [hi, hj]
    · by_cases hj : j ∈ 𝒢
      · simp [hi, hj]
      · simp only [hi, hj, ite_false]; linarith [abs_nonneg (E i j)]
  have hsub : ∀ i : Fin N, Finset.Ioi i ⊆ Finset.univ.erase i := fun i j hj =>
    Finset.mem_erase.2 ⟨ne_of_gt (Finset.mem_Ioi.1 hj), Finset.mem_univ _⟩
  have hcompl : ∀ (g : Fin N → ℝ), ∑ a ∈ 𝒢ᶜ, g a = ∑ a, if a ∉ 𝒢 then g a else 0 := by
    intro g
    rw [← Finset.sum_filter]
    congr 1
    ext a; simp
  calc |∑ i, ∑ j ∈ Finset.Ioi i, E i j|
      ≤ ∑ i, ∑ j ∈ Finset.Ioi i, |E i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j ∈ Finset.Ioi i, (F i j + F' i j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, (F i j + F' i j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (hsub i)
          (fun j _ _ => add_nonneg (hF0 i j) (hF'0 i j))
    _ = ∑ i, ∑ j ∈ Finset.univ.erase i, F i j + ∑ j, ∑ i ∈ Finset.univ.erase j, F' i j := by
        simp_rw [Finset.sum_add_distrib]
        rw [sum_erase_comm F']
    _ = ∑ a ∈ 𝒢ᶜ, ∑ b ∈ Finset.univ.erase a, (|E a b| + |E b a|) := by
        rw [hcompl, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a ∈ 𝒢
        · simp [hF, hF', ha]
        · simp [hF, hF', ha, Finset.sum_add_distrib]

/-- `B^l` is symmetric. -/
theorem AvgCtx.primB_symm (c : AvgCtx) (N : ℕ) (l t : ℝ) (a b : Phase) :
    c.primB N l t a b = c.primB N l t b a := by
  unfold AvgCtx.primB AvgCtx.primBQ
  congr 1
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  simp only [AvgCtx.Ukernel]
  rw [UQ_symm_odd _ _ _ (c.Ktau_neg N)]

/-- **`𝔇_N w_i` is the derivative along the flow, or `0`**: if `d` is the derivative of `w_i`
along a particle flow `Φ`, then `DNop w_i = d` where `w_i` is differentiable in `(t, Z)` (chain
rule along `s ↦ (t + s, Φ_s Z)` and uniqueness of the derivative), and `DNop w_i = 0` otherwise
(`fderiv_zero_of_not_differentiableAt`). -/
theorem DNop_weight_eq_or_zero {c : AvgCtx} {N : ℕ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel c.ω (shortCutoff N)) Φ) {t : ℝ} {Z : Config N}
    {i : Fin N} {d : ℝ} (hd : HasDNDerivAt Φ (fun s Y => c.weight N s Y i) t Z d) :
    DNop c.ω (fun s Y => c.weight N s Y i) t Z = d ∨
      DNop c.ω (fun s Y => c.weight N s Y i) t Z = 0 := by
  by_cases hW : DifferentiableAt ℝ (fun q : ℝ × Config N => c.weight N q.1 q.2 i) (t, Z)
  · left
    have hγ : HasDerivAt (fun s : ℝ => ((t + s, Φ s Z) : ℝ × Config N))
        ((1 : ℝ), particleField (maxCutoffKernel c.ω (shortCutoff N)) Z) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => t + s) 1 0 := (hasDerivAt_id 0).const_add t
      have h2 := hΦ.deriv Z 0
      rw [hΦ.zero] at h2
      exact h1.prodMk h2
    have hcomp := hW.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp [hΦ.zero])
    unfold DNop
    have := hcomp.unique hd
    simpa [hΦ.zero] using this
  · right
    unfold DNop
    rw [fderiv_zero_of_not_differentiableAt hW]
    rfl

/-- Bound on the weight-derivative sum `∑_{i<j} (d_i w_j + w_i d_j) X_{ij}` for symmetric `X`:
only labels with `d_i ≠ 0` contribute, through `d_i ∑_{j≠i} w_j X_{ij}`. -/
theorem abs_sum_DNop_le {N : ℕ} (w d : Fin N → ℝ) (X D : Fin N → Fin N → ℝ)
    (𝒢 : Finset (Fin N)) {Dm L : ℝ} (hDm : 0 ≤ Dm) (hL : 0 ≤ L)
    (hX : ∀ i j, X i j = X j i) (hD : ∀ i j, i < j → D i j = d i * w j + w i * d j)
    (hd𝒢 : ∀ i ∈ 𝒢, d i = 0)
    (hb : ∀ i, d i ≠ 0 → |d i| ≤ Dm ∧ |∑ j ∈ Finset.univ.erase i, w j * X i j| ≤ L) :
    |∑ i, ∑ j ∈ Finset.Ioi i, D i j * X i j| ≤ (𝒢ᶜ.card : ℝ) * (Dm * L) := by
  have e1 : ∑ i, ∑ j ∈ Finset.Ioi i, D i j * X i j =
      ∑ i, ∑ j ∈ Finset.Ioi i, (d i * w j * X i j + d j * w i * X j i) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    rw [hD i j (Finset.mem_Ioi.1 hj), hX j i]
    ring
  have e2 : ∑ i, ∑ j ∈ Finset.Ioi i, (d i * w j * X i j + d j * w i * X j i) =
      ∑ i, d i * ∑ j ∈ Finset.univ.erase i, w j * X i j := by
    rw [sum_Ioi_add_swap (fun i j => d i * w j * X i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hterm : ∀ i, |d i * ∑ j ∈ Finset.univ.erase i, w j * X i j| ≤
      if i ∈ 𝒢 then 0 else Dm * L := by
    intro i
    by_cases hi : i ∈ 𝒢
    · simp [hi, hd𝒢 i hi]
    · simp only [hi, ite_false]
      by_cases h0 : d i = 0
      · simp [h0]; positivity
      · rw [abs_mul]
        exact mul_le_mul (hb i h0).1 (hb i h0).2 (abs_nonneg _) hDm
  rw [e1, e2]
  calc |∑ i, d i * ∑ j ∈ Finset.univ.erase i, w j * X i j|
      ≤ ∑ i, |d i * ∑ j ∈ Finset.univ.erase i, w j * X i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (if i ∈ 𝒢 then 0 else Dm * L) := Finset.sum_le_sum fun i _ => hterm i
    _ = (𝒢ᶜ.card : ℝ) * (Dm * L) := by
        have hc : ∀ i, (if i ∈ 𝒢 then (0 : ℝ) else Dm * L) = if i ∈ 𝒢ᶜ then Dm * L else 0 := by
          intro i; by_cases h : i ∈ 𝒢 <;> simp [h]
        simp_rw [hc]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- Pairs off `𝒢 × 𝒢`, for the change of time: if `w = 1` on `𝒢`, `0 ≤ w ≤ 1` and `X, Y` are
symmetric, `|∑_{i<j} (1 - w_i w_j)(Y_{ij} - X_{ij})| ≤ 2 ∑_{a∉𝒢} ∑_{b≠a} (|X_{ab}| + |Y_{ab}|)`. -/
theorem abs_sum_offGood_le {N : ℕ} (w : Fin N → ℝ) (X Y : Fin N → Fin N → ℝ)
    (𝒢 : Finset (Fin N)) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hw𝒢 : ∀ i ∈ 𝒢, w i = 1)
    (hX : ∀ i j, X i j = X j i) (hY : ∀ i j, Y i j = Y j i) :
    |∑ i, ∑ j ∈ Finset.Ioi i, (1 - w i * w j) * (Y i j - X i j)| ≤
      ∑ a ∈ 𝒢ᶜ, ∑ b ∈ Finset.univ.erase a, 2 * (|X a b| + |Y a b|) := by
  refine (abs_sum_Ioi_le_of_vanish _ 𝒢 (fun i hi j hj => by
    rw [hw𝒢 i hi, hw𝒢 j hj]; ring)).trans ?_
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have hW : |1 - w a * w b| ≤ 1 := by
    have h1 : 0 ≤ w a * w b := mul_nonneg (hw0 a) (hw0 b)
    have h2 : w a * w b ≤ 1 := by nlinarith [hw0 a, hw0 b, hw1 a, hw1 b]
    rw [abs_le]; constructor <;> linarith
  have hab : |(1 - w a * w b) * (Y a b - X a b)| ≤ |X a b| + |Y a b| := by
    rw [abs_mul]
    calc |1 - w a * w b| * |Y a b - X a b| ≤ 1 * |Y a b - X a b| :=
          mul_le_mul_of_nonneg_right hW (abs_nonneg _)
      _ ≤ |X a b| + |Y a b| := by rw [one_mul]; linarith [abs_sub (Y a b) (X a b)]
  have hba : (1 - w b * w a) * (Y b a - X b a) = (1 - w a * w b) * (Y a b - X a b) := by
    rw [hX b a, hY b a, mul_comm (w b)]
  rw [hba]
  linarith

/-- Pairs off `𝒢 × 𝒢`, for the short derivative terms: if `w = 1` on `𝒢`, `0 ≤ w ≤ 1` and
`‖F_k‖ ≤ F₀`, then `|∑_{i<j} (1 - w_i w_j)(g_{ij}·F_i + g_{ji}·F_j)| ≤
2 F₀ ∑_{a∉𝒢} ∑_{b≠a} (‖g_{ab}‖ + ‖g_{ba}‖)`. -/
theorem abs_sum_offGood_inner_le {N : ℕ} (w : Fin N → ℝ) (g : Fin N → Fin N → Pos)
    (F : Fin N → Pos) (𝒢 : Finset (Fin N)) {F₀ : ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hw𝒢 : ∀ i ∈ 𝒢, w i = 1) (hF : ∀ k, ‖F k‖ ≤ F₀) :
    |∑ i, ∑ j ∈ Finset.Ioi i, (1 - w i * w j) * (inner ℝ (g i j) (F i) + inner ℝ (g j i) (F j))| ≤
      ∑ a ∈ 𝒢ᶜ, ∑ b ∈ Finset.univ.erase a, 2 * (F₀ * (‖g a b‖ + ‖g b a‖)) := by
  refine (abs_sum_Ioi_le_of_vanish _ 𝒢 (fun i hi j hj => by
    rw [hw𝒢 i hi, hw𝒢 j hj]; ring)).trans ?_
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have hW : |1 - w a * w b| ≤ 1 := by
    have h1 : 0 ≤ w a * w b := mul_nonneg (hw0 a) (hw0 b)
    have h2 : w a * w b ≤ 1 := by nlinarith [hw0 a, hw0 b, hw1 a, hw1 b]
    rw [abs_le]; constructor <;> linarith
  have hin : |inner ℝ (g a b) (F a) + inner ℝ (g b a) (F b)| ≤ F₀ * (‖g a b‖ + ‖g b a‖) := by
    refine (abs_add_le _ _).trans ?_
    have e1 := (abs_real_inner_le_norm (g a b) (F a)).trans
      (mul_le_mul_of_nonneg_left (hF a) (norm_nonneg _))
    have e2 := (abs_real_inner_le_norm (g b a) (F b)).trans
      (mul_le_mul_of_nonneg_left (hF b) (norm_nonneg _))
    nlinarith
  have hab : |(1 - w a * w b) * (inner ℝ (g a b) (F a) + inner ℝ (g b a) (F b))| ≤
      F₀ * (‖g a b‖ + ‖g b a‖) := by
    rw [abs_mul]
    calc _ ≤ 1 * |inner ℝ (g a b) (F a) + inner ℝ (g b a) (F b)| :=
          mul_le_mul_of_nonneg_right hW (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hin
  have hba : (1 - w b * w a) * (inner ℝ (g b a) (F b) + inner ℝ (g a b) (F a)) =
      (1 - w a * w b) * (inner ℝ (g a b) (F a) + inner ℝ (g b a) (F b)) := by ring
  rw [hba]
  linarith

/-- `P = ∑_{i<j} P^τ_{ij} + ∑_{i<j} (1 - w_i w_j)(P^m_{ij} - P^τ_{ij})` (`eq:weights`). -/
theorem AvgCtx.Pfixed_eq_decomp (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) :
    c.Pfixed N t Z = pairwiseSum (c.primP N (tauScale N) t) Z +
      ∑ i, ∑ j ∈ Finset.Ioi i, (1 - c.weight N t Z i * c.weight N t Z j) *
        (c.primP N (mScale N) t (Z i) (Z j) - c.primP N (tauScale N) t (Z i) (Z j)) := by
  unfold AvgCtx.Pfixed pairwiseSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The splitting `K_ε = K^τ + (K_ε - K^τ)` in `U` (`UQ_add`), on `[-1, T+1]`. -/
theorem UQ_maxCutoff_split {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1)) (z z' : Phase) :
    UQ (vlasovMeasure c.f t) (c.ψ t) (maxCutoffKernel c.ω (shortCutoff N)) z z' =
      UQ (vlasovMeasure c.f t) (c.ψ t) (c.Ktau N) z z' +
      UQ (vlasovMeasure c.f t) (c.ψ t)
        (fun x => maxCutoffKernel c.ω (shortCutoff N) x - c.Ktau N x) z z' := by
  have hprob : IsProbabilityMeasure (vlasovMeasure c.f t) :=
    vlasovMeasure_isProbability (hc.2.2.bounds t ht)
  obtain ⟨hKc, hKb⟩ := Ktau_continuous_bdd hχ hω hc hN
  have hε := shortCutoff_pos hN
  have hω' : c.ω ∈ ({1, -1} : Set ℝ) := hc.2.1 ▸ hω
  have hMc : Continuous (maxCutoffKernel c.ω (shortCutoff N)) :=
    maxCutoffKernel_continuous c.ω hε
  have hψm : Measurable (c.ψ t) := (hc.2.2.psi.contDiff t ht).continuous.measurable
  have e : maxCutoffKernel c.ω (shortCutoff N) =
      fun x => c.Ktau N x + (maxCutoffKernel c.ω (shortCutoff N) x - c.Ktau N x) := by
    funext x; abel
  conv_lhs => rw [e]
  refine UQ_add _ _ _ _ hψm ⟨Ψ, hc.2.2.psi.bound t ht⟩ hKc.measurable ⟨_, hKb⟩
    (hMc.sub hKc).measurable ⟨1 / shortCutoff N ^ 2 + 1 / shortCutoff N ^ 2, fun x => ?_⟩ z z'
  exact (norm_sub_le _ _).trans (add_le_add (maxCutoffKernel_norm_le hω' hε x) (hKb x))

/-- **The deterministic decomposition of `𝓡 - Q`** (`eq:translation`, `eq:weights`, the
splitting `K_ε = K^τ + (K_ε - K^τ)`): the `-U^{K^τ}/N` terms cancel and
`𝓡 - Q = -N⁻¹∑_{i<j} U^{K_ε-K^τ} - [∑_{i<j} B^τ + ∑_{i<j}(1 - w_iw_j)(B^m - B^τ)] - longSum
- ∑_{i<j}(1 - w_iw_j)(g^m_{ij}·ΔF_i + g^m_{ji}·ΔF_j) - ∑_{i<j} (𝔇_N w_i w_j + w_i 𝔇_N w_j)(P^τ - P^m)`.
-/
theorem AvgCtx.Rcal_sub_Qfixed_eq (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N)
    (hsplit : ∀ z z', UQ (vlasovMeasure c.f t) (c.ψ t) (maxCutoffKernel c.ω (shortCutoff N)) z z' =
      UQ (vlasovMeasure c.f t) (c.ψ t) (c.Ktau N) z z' +
      UQ (vlasovMeasure c.f t) (c.ψ t)
        (fun x => maxCutoffKernel c.ω (shortCutoff N) x - c.Ktau N x) z z') :
    Rcal c.ψ c.ω c.f N t Z - c.Qfixed N t Z =
      -((N : ℝ)⁻¹ * pairwiseSum (UQ (vlasovMeasure c.f t) (c.ψ t)
          (fun x => maxCutoffKernel c.ω (shortCutoff N) x - c.Ktau N x)) Z)
      - (pairwiseSum (c.primB N (tauScale N) t) Z +
          ∑ i, ∑ j ∈ Finset.Ioi i, (1 - c.weight N t Z i * c.weight N t Z j) *
            (c.primB N (mScale N) t (Z i) (Z j) - c.primB N (tauScale N) t (Z i) (Z j)))
      - c.longSum N t Z
      - ∑ i, ∑ j ∈ Finset.Ioi i, (1 - c.weight N t Z i * c.weight N t Z j) *
          (inner ℝ (c.gP N (mScale N) t (Z i) (Z j)) (forceDefect c.ω c.f t Z i) +
            inner ℝ (c.gP N (mScale N) t (Z j) (Z i)) (forceDefect c.ω c.f t Z j))
      - ∑ i, ∑ j ∈ Finset.Ioi i,
          (DNop c.ω (fun s Y => c.weight N s Y i) t Z * c.weight N t Z j +
            c.weight N t Z i * DNop c.ω (fun s Y => c.weight N s Y j) t Z) *
            (c.primP N (tauScale N) t (Z i) (Z j) - c.primP N (mScale N) t (Z i) (Z j)) := by
  have hL : c.longSum N t Z = ∑ i, ∑ j ∈ Finset.Ioi i,
      (c.weight N t Z i * c.weight N t Z j *
          inner ℝ (c.gP N (tauScale N) t (Z i) (Z j)) (forceDefect c.ω c.f t Z i) +
        c.weight N t Z j * c.weight N t Z i *
          inner ℝ (c.gP N (tauScale N) t (Z j) (Z i)) (forceDefect c.ω c.f t Z j)) := by
    unfold AvgCtx.longSum
    exact (sum_Ioi_add_swap (fun i j => c.weight N t Z i * c.weight N t Z j *
      inner ℝ (c.gP N (tauScale N) t (Z i) (Z j)) (forceDefect c.ω c.f t Z i))).symm
  rw [hL]
  unfold Rcal AvgCtx.Qfixed AvgCtx.Dpair pairwiseSum AvgCtx.Ukernel
  simp only [hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    neg_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `ActiveBounds` is monotone in the constant. -/
theorem AvgCtx.ActiveBounds.mono {c : AvgCtx} {N : ℕ} {t : ℝ} {Z : Config N} {K K' : ℝ}
    (hK : K ≤ K') (h : c.ActiveBounds N t Z K) : c.ActiveBounds N t Z K' := by
  intro i hi
  have hD : 0 ≤ D0Scale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hM : 0 ≤ Mscale N := inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _))
  have hτ : 0 ≤ tauScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  obtain ⟨h1, h2⟩ := h i hi
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hD) hM
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK hD) hτ) hM

/-- Union bound for product measures with real bounds. -/
theorem pi_union_le_ofReal {N : ℕ} {μ : Measure Phase} {S S' : Set (Config N)} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : Measure.pi (fun _ : Fin N => μ) S ≤ ENNReal.ofReal a)
    (hS' : Measure.pi (fun _ : Fin N => μ) S' ≤ ENNReal.ofReal b) :
    Measure.pi (fun _ : Fin N => μ) (S ∪ S') ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (measure_union_le _ _).trans (add_le_add hS hS')

/-- `U^Q_{t+s} = Wabs` (general base time; the transport identity of `Ukernel_eq_Wabs`). -/
theorem Ukernel_eq_Wabs_gen {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) {t : ℝ} (htm : t ∈ Set.Icc (-1 : ℝ) (T + 1))
    {l : ℝ} {Q : Pos → Pos} (hQc : Continuous Q) {s : ℝ} (hs : s ∈ Set.Icc 0 l)
    (hts : t + s ∈ Set.Icc (-1 : ℝ) (T + 1)) (a b : Phase) :
    c.Ukernel Q (t + s) a b =
      Wabs (vlasovMeasure c.f t) (hhC c t l Q) (zetaC c t l) s a b := by
  have hω' : c.ω = 1 ∨ c.ω = -1 := by rw [hcω]; simpa using hω
  have hmap := AvgCtx.map_pathAt hω' adm htm hts
  have hcl : clampT l s = s := clampT_of_mem hs
  have hψc : Continuous (c.ψ (t + s)) := (adm.psi.contDiff _ hts).continuous
  have hpc : Continuous (c.pathAt t s) :=
    (AvgCtx.continuous_pathAt_joint hω hcω adm t).comp (continuous_const.prodMk continuous_id)
  have hm : Measurable (fun p : Phase × Phase => hQ (c.ψ (t + s)) Q p.1 p.2) :=
    measurable_hQ _ Q hψc.measurable hQc.measurable
  have hcontr : Continuous fun p : Phase × Phase => hQ (c.ψ (t + s)) Q p.1 p.2 := by
    unfold hQ
    exact ((hψc.comp continuous_fst).sub (hψc.comp continuous_snd)).inner
      (hQc.comp ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)))
  unfold AvgCtx.Ukernel UQ projFirst projSecond Wabs hhC zetaC
  rw [hcl, ← hmap]
  have : IsProbabilityMeasure ((vlasovMeasure c.f t).map (c.pathAt t s)) := by
    rw [hmap]; exact vlasovMeasure_isProbability (adm.bounds _ hts)
  have e1 : ∀ F : Phase → ℝ, AEStronglyMeasurable F ((vlasovMeasure c.f t).map (c.pathAt t s)) →
      ∫ w, F w ∂((vlasovMeasure c.f t).map (c.pathAt t s)) =
        ∫ w, F (c.pathAt t s w) ∂(vlasovMeasure c.f t) := fun F hF =>
    integral_map hpc.aemeasurable hF
  have m1 : AEStronglyMeasurable (fun w => hQ (c.ψ (t + s)) Q w b)
      ((vlasovMeasure c.f t).map (c.pathAt t s)) :=
    (hcontr.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun w => hQ (c.ψ (t + s)) Q a w)
      ((vlasovMeasure c.f t).map (c.pathAt t s)) :=
    (hcontr.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have m3 : AEStronglyMeasurable (fun w => ∫ w', hQ (c.ψ (t + s)) Q w w'
      ∂((vlasovMeasure c.f t).map (c.pathAt t s)))
      ((vlasovMeasure c.f t).map (c.pathAt t s)) := by
    have := hm.stronglyMeasurable.integral_prod_right'
      (ν := (vlasovMeasure c.f t).map (c.pathAt t s))
    exact this.aestronglyMeasurable
  have e4 : ∀ w, ∫ w', hQ (c.ψ (t + s)) Q (c.pathAt t s w) w'
      ∂((vlasovMeasure c.f t).map (c.pathAt t s)) =
      ∫ w', hQ (c.ψ (t + s)) Q (c.pathAt t s w) (c.pathAt t s w') ∂(vlasovMeasure c.f t) := by
    intro w
    exact e1 (fun w' => hQ (c.ψ (t + s)) Q (c.pathAt t s w) w')
      ((hcontr.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  rw [e1 _ m1, e1 _ m2, e1 _ m3]
  simp only [e4]

/-- `hhC` is jointly continuous (general base time and length). -/
theorem hhC_continuous_gen {c : AvgCtx} {T c' C Ψ : ℝ} (adm : c.Admissible T c' C Ψ) {t l : ℝ}
    (hτm : ∀ s, t + clampT l s ∈ Set.Icc (-1 : ℝ) (T + 1)) {Q : Pos → Pos} (hQc : Continuous Q) :
    Continuous fun p : ℝ × Phase × Phase => hhC c t l Q p.1 p.2.1 p.2.2 := by
  have hψc : Continuous fun p : ℝ × Phase => c.ψ (t + clampT l p.1) p.2 :=
    adm.psi.continuousOn.comp_continuous
      ((continuous_const.add ((continuous_clampT l).comp continuous_fst)).prodMk continuous_snd)
      (fun p => ⟨hτm p.1, Set.mem_univ _⟩)
  unfold hhC hQ
  have h1 : Continuous fun p : ℝ × Phase × Phase => c.ψ (t + clampT l p.1) p.2.1 :=
    hψc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 : Continuous fun p : ℝ × Phase × Phase => c.ψ (t + clampT l p.1) p.2.2 :=
    hψc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact (h1.sub h2).inner (hQc.comp ((continuous_fst.comp (continuous_fst.comp continuous_snd)).sub
    (continuous_fst.comp (continuous_snd.comp continuous_snd))))

/-- `|hhC| ≤ 2ΨB` (general base time and length). -/
theorem hhC_abs_le_gen {c : AvgCtx} {T c' C Ψ : ℝ} (adm : c.Admissible T c' C Ψ) {t l : ℝ}
    (hτm : ∀ s, t + clampT l s ∈ Set.Icc (-1 : ℝ) (T + 1)) {Q : Pos → Pos} {B : ℝ}
    (hQb : ∀ x, ‖Q x‖ ≤ B) (s : ℝ) (a b : Phase) :
    |hhC c t l Q s a b| ≤ (Ψ + Ψ) * B :=
  abs_hQ_le _ Q (adm.psi.bound _ (hτm s)) hQb a b

/-- A jointly continuous representative of `(σ, a, b) ↦ U^Q_σ(a, b)` on `σ ∈ [0, T+1]`
(transport to base time `0`, `Ukernel_eq_Wabs_gen`, `Wabs_continuous`). -/
theorem Ukernel_continuous_rep {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) (hT : 0 ≤ T) {Q : Pos → Pos}
    (hQc : Continuous Q) {B : ℝ} (hQb : ∀ x, ‖Q x‖ ≤ B) :
    ∃ W : ℝ → Phase → Phase → ℝ, Continuous (fun p : ℝ × Phase × Phase => W p.1 p.2.1 p.2.2) ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) (T + 1), ∀ a b, c.Ukernel Q σ a b = W σ a b := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have hτm : ∀ s, 0 + clampT (T + 1) s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s => by
    have := clampT_mem (by linarith : (0 : ℝ) ≤ T + 1) s
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have := vlasovMeasure_isProbability (adm.bounds 0 h0)
  refine ⟨Wabs (vlasovMeasure c.f 0) (hhC c 0 (T + 1) Q) (zetaC c 0 (T + 1)), ?_, ?_⟩
  · exact Wabs_continuous _ _ _ (hhC_continuous_gen adm hτm hQc)
      (zetaC_continuous hω hcω adm 0 (T + 1)) (hhC_abs_le_gen adm hτm hQb)
  · intro σ hσ a b
    have hσ' : 0 + σ ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have := Ukernel_eq_Wabs_gen hω hcω adm h0 hQc hσ hσ' a b
    rwa [zero_add] at this

/-- `(t, z, z') ↦ U^Q_{clamp t}(z, z')` is jointly continuous. -/
theorem continuous_Ukernel_clamp {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) (hT : 0 ≤ T) {Q : Pos → Pos}
    (hQc : Continuous Q) {B : ℝ} (hQb : ∀ x, ‖Q x‖ ≤ B) :
    Continuous (fun p : ℝ × Phase × Phase => c.Ukernel Q (clampT T p.1) p.2.1 p.2.2) := by
  obtain ⟨W, hWc, hW⟩ := Ukernel_continuous_rep hω hcω adm hT hQc hQb
  have e : (fun p : ℝ × Phase × Phase => c.Ukernel Q (clampT T p.1) p.2.1 p.2.2) =
      fun p => W (clampT T p.1) p.2.1 p.2.2 := by
    funext p
    have := clampT_mem hT p.1
    exact hW _ ⟨this.1, by linarith [this.2]⟩ _ _
  rw [e]
  exact hWc.comp (((continuous_clampT T).comp continuous_fst).prodMk continuous_snd)

/-- `(t, z, z') ↦ ∫_0^l w(s) U^Q_{t+s}(z_s, z'_s) ds` is jointly continuous with clamped `t`,
for `0 ≤ l ≤ 1`. -/
theorem continuous_weighted_clamp {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) (hT : 0 ≤ T) {Q : Pos → Pos}
    (hQc : Continuous Q) {B : ℝ} (hQb : ∀ x, ‖Q x‖ ≤ B) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    {w : ℝ → ℝ} (hw : Continuous w) :
    Continuous (fun p : ℝ × Phase × Phase => c.weighted Q w l (clampT T p.1) p.2.1 p.2.2) := by
  obtain ⟨W, hWc, hW⟩ := Ukernel_continuous_rep hω hcω adm hT hQc hQb
  have hω' : c.ω = 1 ∨ c.ω = -1 := by rw [hcω]; simpa using hω
  have hφ := IsVlasovCharacteristic.continuous hω' adm.sol adm.char
  let F : ℝ × Phase × Phase → ℝ → ℝ := fun p s => w s *
    W (clampT T p.1 + s) (c.φ (clampT T p.1 + s) (clampT T p.1) p.2.1)
      (c.φ (clampT T p.1 + s) (clampT T p.1) p.2.2)
  have hFc : Continuous (Function.uncurry F) := by
    have ht : Continuous fun q : (ℝ × Phase × Phase) × ℝ => clampT T q.1.1 :=
      (continuous_clampT T).comp (continuous_fst.comp continuous_fst)
    have hts : Continuous fun q : (ℝ × Phase × Phase) × ℝ => clampT T q.1.1 + q.2 :=
      ht.add continuous_snd
    have h1 : Continuous fun q : (ℝ × Phase × Phase) × ℝ =>
        c.φ (clampT T q.1.1 + q.2) (clampT T q.1.1) q.1.2.1 :=
      hφ.comp (hts.prodMk (ht.prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst))))
    have h2 : Continuous fun q : (ℝ × Phase × Phase) × ℝ =>
        c.φ (clampT T q.1.1 + q.2) (clampT T q.1.1) q.1.2.2 :=
      hφ.comp (hts.prodMk (ht.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst))))
    exact (hw.comp continuous_snd).mul (hWc.comp (hts.prodMk (h1.prodMk h2)))
  have e : (fun p : ℝ × Phase × Phase => c.weighted Q w l (clampT T p.1) p.2.1 p.2.2) =
      fun p => ∫ s in (0 : ℝ)..l, F p s := by
    funext p
    unfold AvgCtx.weighted
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hl0] at hs
    have := clampT_mem hT p.1
    have hm : clampT T p.1 + s ∈ Set.Icc (0 : ℝ) (T + 1) :=
      ⟨by linarith [this.1, hs.1], by linarith [this.2, hs.2]⟩
    show w s * c.Ukernel Q (clampT T p.1 + s) (c.pathAt (clampT T p.1) s p.2.1)
        (c.pathAt (clampT T p.1) s p.2.2) = F p s
    rw [hW _ hm]
    rfl
  rw [e]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc 0 l

/-- `(t, z, z') ↦ H_t(z, z')` is jointly continuous (time included; `Iint` is a parametric
interval integral of a jointly continuous integrand). -/
theorem continuous_Hvisit_joint {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) {N : ℕ} (hN : 1 ≤ N) :
    Continuous (fun p : ℝ × Phase × Phase => c.Hvisit N p.1 p.2.1 p.2.2) := by
  have hω' : c.ω = 1 ∨ c.ω = -1 := by rw [hcω]; simpa using hω
  have hφ := IsVlasovCharacteristic.continuous hω' adm.sol adm.char
  have hI : Continuous (fun p : ℝ × Phase × Phase => c.Iint N p.1 p.2.1 p.2.2) := by
    unfold AvgCtx.Iint
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × Phase × Phase) (s : ℝ) => Real.exp (-|s| / tauScale N) * r0Scale N ^ 2 /
        (r0Scale N ^ 2 + ‖c.relPos p.1 s p.2.1 p.2.2‖ ^ 2) ^ (3 / 2 : ℝ)) ?_ _ _
    have ht : Continuous fun q : (ℝ × Phase × Phase) × ℝ => q.1.1 :=
      continuous_fst.comp continuous_fst
    have hp1 : Continuous (fun q : (ℝ × Phase × Phase) × ℝ => c.pathAt q.1.1 q.2 q.1.2.1) :=
      hφ.comp ((ht.add continuous_snd).prodMk
        (ht.prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst))))
    have hp2 : Continuous (fun q : (ℝ × Phase × Phase) × ℝ => c.pathAt q.1.1 q.2 q.1.2.2) :=
      hφ.comp ((ht.add continuous_snd).prodMk
        (ht.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst))))
    have h1 : Continuous (fun q : (ℝ × Phase × Phase) × ℝ =>
        ‖c.relPos q.1.1 q.2 q.1.2.1 q.1.2.2‖) :=
      ((continuous_fst.comp hp1).sub (continuous_fst.comp hp2)).norm
    have h2 : Continuous (fun q : (ℝ × Phase × Phase) × ℝ =>
        (r0Scale N ^ 2 + ‖c.relPos q.1.1 q.2 q.1.2.1 q.1.2.2‖ ^ 2) ^ (3 / 2 : ℝ)) :=
      (continuous_const.add (h1.pow 2)).rpow_const (fun q => Or.inr (by norm_num))
    have h3 : Continuous (fun q : (ℝ × Phase × Phase) × ℝ =>
        Real.exp (-|q.2| / tauScale N) * r0Scale N ^ 2) :=
      (Real.continuous_exp.comp ((continuous_snd.abs.neg).div_const _)).mul continuous_const
    have hr0 := r0Scale_pos hN
    exact h3.div h2 (fun q => by positivity)
  have h3 : Continuous (fun p : ℝ × Phase × Phase =>
      c.Iint N p.1 p.2.1 p.2.2 / (1 + c.Iint N p.1 p.2.1 p.2.2)) :=
    hI.div (continuous_const.add hI) (fun p => by
      have := c.Iint_nonneg N p.1 p.2.1 p.2.2; positivity)
  have hm := mScale_pos hN
  unfold AvgCtx.Hvisit
  refine h3.add ?_
  refine (continuous_const.add ((((continuous_fst.comp (continuous_fst.comp continuous_snd)).sub
    (continuous_fst.comp (continuous_snd.comp continuous_snd))).norm.pow 2).div_const _)).rpow_const
    (fun p => Or.inl ?_)
  show (1:ℝ) + ‖p.2.1.1 - p.2.2.1‖ ^ 2 / mScale N ^ 2 ≠ 0
  positivity

/-- The weight `w_i(t, Z)` is jointly continuous in `(t, Z)`. -/
theorem continuous_weight_joint {c : AvgCtx} {T c' C Ψ ω : ℝ} (hχ : IsCutoffProfile c.χ)
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) {N : ℕ}
    (hN : 1 ≤ N) (i : Fin N) :
    Continuous (fun q : ℝ × Config N => c.weight N q.1 q.2 i) := by
  have hH := continuous_Hvisit_joint hω hcω adm hN
  have hs : Continuous fun q : ℝ × Config N =>
      ∑ k ∈ Finset.univ.erase i, c.Hvisit N q.1 (q.2 i) (q.2 k) := by
    refine continuous_finsetSum _ fun k _ => ?_
    have hik : Continuous fun q : ℝ × Config N => (q.1, q.2 i, q.2 k) :=
      continuous_fst.prodMk (((continuous_apply i).comp continuous_snd).prodMk
        ((continuous_apply k).comp continuous_snd))
    have h := hH.comp hik
    simp only [Function.comp_def] at h
    exact h
  have h2 : Continuous fun q : ℝ × Config N =>
      (D0Scale N)⁻¹ * ∑ k ∈ Finset.univ.erase i, c.Hvisit N q.1 (q.2 i) (q.2 k) :=
    continuous_const.mul hs
  have h := hχ.contDiff.continuous.comp h2
  simp only [Function.comp_def] at h
  exact h

/-- `P^l`, `B^l` are jointly continuous in `(t, z, z')` with clamped `t`, `0 ≤ l ≤ 1`. -/
theorem continuous_primPB_clamp {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) (hT : 0 ≤ T) {N : ℕ}
    (hN : 1 ≤ N) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Continuous (fun p : ℝ × Phase × Phase => c.primP N l (clampT T p.1) p.2.1 p.2.2) ∧
      Continuous (fun p : ℝ × Phase × Phase => c.primB N l (clampT T p.1) p.2.1 p.2.2) := by
  obtain ⟨hKc, hKb⟩ := Ktau_continuous_bdd hχ hω hc hN
  constructor
  · have := continuous_weighted_clamp hω hc.2.1 hc.2.2 hT hKc hKb hl0 hl1
      (w := fun s => 1 - s / l) (by fun_prop)
    exact this.const_mul (N : ℝ)⁻¹
  · have := continuous_weighted_clamp hω hc.2.1 hc.2.2 hT hKc hKb hl0 hl1
      (w := fun _ => 1) continuous_const
    simp only [AvgCtx.weighted, one_mul] at this
    exact this.const_mul ((N : ℝ) * l)⁻¹

/-- `g^l = ∇_v P^l` is jointly measurable in `(t, z, z')` with clamped `t`. -/
theorem measurable_gP_clamp {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) (hT : 0 ≤ T) {N : ℕ}
    (hN : 1 ≤ N) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Measurable (fun p : ℝ × Phase × Phase => c.gP N l (clampT T p.1) p.2.1 p.2.2) := by
  have hP := (continuous_primPB_clamp hχ hω hc hT hN hl0 hl1).1
  let f : ℝ × Pos × Phase → Pos → ℝ := fun a v => c.primP N l (clampT T a.1) (a.2.1, v) a.2.2
  have hf : Continuous f.uncurry := by
    have : Continuous fun q : (ℝ × Pos × Phase) × Pos => (q.1.1, (q.1.2.1, q.2), q.1.2.2) :=
      (continuous_fst.comp continuous_fst).prodMk
        (((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst)))
    have h4 := hP.comp this
    simp only [Function.comp_def] at h4
    exact h4
  have h1 := measurable_fderiv_with_param ℝ hf
  have h2 : Measurable fun p : (ℝ × Pos × Phase) × Pos => gradient (f p.1) p.2 := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp h1
  have h3 : Measurable fun p : ℝ × Phase × Phase => ((p.1, p.2.1.1, p.2.2), p.2.1.2) :=
    (measurable_fst.prodMk ((measurable_snd.fst.fst).prodMk measurable_snd.snd)).prodMk
      measurable_snd.fst.snd
  have h5 := h2.comp h3
  unfold AvgCtx.gP gradV
  exact h5

/-- The particle force `F_i(Z)` is continuous in `Z` for a continuous kernel. -/
theorem continuous_particleForce_apply {N : ℕ} {K : Pos → Pos} (hK : Continuous K) (i : Fin N) :
    Continuous fun Z : Config N => particleForce K Z i := by
  have hs : Continuous fun Z : Config N => ∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1) := by
    refine continuous_finsetSum _ fun j _ => ?_
    have hij : Continuous fun Z : Config N => (Z i).1 - (Z j).1 :=
      (continuous_fst.comp (continuous_apply i)).sub (continuous_fst.comp (continuous_apply j))
    have h := hK.comp hij
    simp only [Function.comp_def] at h
    exact h
  exact hs.const_smul ((N : ℝ)⁻¹)

/-- The force defect `ΔF_i(t, Z)` is jointly continuous. -/
theorem continuous_forceDefect_joint {ω : ℝ} {f : ℝ → Phase → ℝ}
    (hfc : Continuous fun p : ℝ × Pos => selfField ω f p.1 p.2) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin N) :
    Continuous fun q : ℝ × Config N => forceDefect ω f q.1 q.2 i := by
  have h1 : Continuous fun q : ℝ × Config N =>
      particleForce (maxCutoffKernel ω (shortCutoff N)) q.2 i := by
    have h := (continuous_particleForce_apply (maxCutoffKernel_continuous ω (shortCutoff_pos hN))
      i).comp (continuous_snd (X := ℝ) (Y := Config N))
    simp only [Function.comp_def] at h
    exact h
  have h2 : Continuous fun q : ℝ × Config N => selfField ω f q.1 (q.2 i).1 := by
    have hx : Continuous fun q : ℝ × Config N => (q.1, (q.2 i).1) :=
      continuous_fst.prodMk (continuous_fst.comp ((continuous_apply i).comp continuous_snd))
    have h := hfc.comp hx
    simp only [Function.comp_def] at h
    exact h
  exact h1.sub h2

/-- `𝔇_N P` (an `fderiv`) is jointly measurable with clamped time. -/
theorem measurable_DNop_clamp {N : ℕ} (hN : 1 ≤ N) (ω : ℝ) (P : ℝ → Config N → ℝ) (T : ℝ) :
    Measurable (fun q : ℝ × Config N => DNop ω P (clampT T q.1) q.2) := by
  have hF : Measurable fun q : ℝ × Config N =>
      particleField (maxCutoffKernel ω (shortCutoff N)) q.2 := by
    refine Continuous.measurable (continuous_pi fun i => ?_)
    have h1 : Continuous fun q : ℝ × Config N => (q.2 i).2 :=
      continuous_snd.comp ((continuous_apply i).comp continuous_snd)
    have h2 : Continuous fun q : ℝ × Config N =>
        particleForce (maxCutoffKernel ω (shortCutoff N)) q.2 i := by
      have h := (continuous_particleForce_apply (maxCutoffKernel_continuous ω (shortCutoff_pos hN))
        i).comp (continuous_snd (X := ℝ) (Y := Config N))
      simp only [Function.comp_def] at h
      exact h
    exact h1.prodMk h2
  have hcl : Measurable fun q : ℝ × Config N => (clampT T q.1, q.2) :=
    (((continuous_clampT T).comp continuous_fst).prodMk continuous_snd).measurable
  have h1 := (measurable_fderiv ℝ (fun q : ℝ × Config N => P q.1 q.2)).comp hcl
  unfold DNop
  exact ContinuousLinearMap.measurable_apply₂.comp (h1.prodMk ((measurable_const : Measurable fun _ : ℝ × Config N => (1 : ℝ)).prodMk hF))

/-- Composition of a jointly measurable pair function with `(t, Z) ↦ (t, z_i, z_j)`. -/
theorem measurable_pair_comp {N : ℕ} {X : Type*} [MeasurableSpace X] {F : ℝ × Phase × Phase → X}
    (hF : Measurable F) (i j : Fin N) :
    Measurable fun q : ℝ × Config N => F (q.1, q.2 i, q.2 j) := by
  have hij : Continuous fun q : ℝ × Config N => (q.1, q.2 i, q.2 j) :=
    continuous_fst.prodMk (((continuous_apply i).comp continuous_snd).prodMk
      ((continuous_apply j).comp continuous_snd))
  exact hF.comp hij.measurable

/-- **Joint measurability of `P`** on `[0,T] × Config N` (time clamped to `[0,T]`). -/
theorem measurable_Pfixed_clamp :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 1 ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
      Measurable (fun q : ℝ × Config N => c.Pfixed N (clampT T q.1) q.2) := by
  intro χ hχ ω hω T hT c' _ C Ψ N hN c hc
  have hcf := hc
  obtain ⟨hcχ, hcω, adm⟩ := hc
  have hχc : IsCutoffProfile c.χ := hcχ ▸ hχ
  have hτ1 := tauScale_le_one hN
  have hPτ := (continuous_primPB_clamp hχ hω hcf hT.le hN (tauScale_pos hN).le hτ1).1
  have hPm := (continuous_primPB_clamp hχ hω hcf hT.le hN (mScale_pos hN).le
    ((mScale_le_tauScale hN).trans hτ1)).1
  have hcl : Continuous fun q : ℝ × Config N => (clampT T q.1, q.2) :=
    ((continuous_clampT T).comp continuous_fst).prodMk continuous_snd
  have hw : ∀ i, Measurable fun q : ℝ × Config N => c.weight N (clampT T q.1) q.2 i := fun i =>
    ((continuous_weight_joint hχc hω hcω adm hN i).comp hcl).measurable
  have hPτ' : ∀ i j : Fin N, Measurable fun q : ℝ × Config N =>
      c.primP N (tauScale N) (clampT T q.1) (q.2 i) (q.2 j) :=
    fun i j => measurable_pair_comp hPτ.measurable i j
  have hPm' : ∀ i j : Fin N, Measurable fun q : ℝ × Config N =>
      c.primP N (mScale N) (clampT T q.1) (q.2 i) (q.2 j) :=
    fun i j => measurable_pair_comp hPm.measurable i j
  have hterm : ∀ i j : Fin N, Measurable fun q : ℝ × Config N =>
      c.weight N (clampT T q.1) q.2 i * c.weight N (clampT T q.1) q.2 j *
          c.primP N (tauScale N) (clampT T q.1) (q.2 i) (q.2 j) +
        (1 - c.weight N (clampT T q.1) q.2 i * c.weight N (clampT T q.1) q.2 j) *
          c.primP N (mScale N) (clampT T q.1) (q.2 i) (q.2 j) := fun i j =>
    (((hw i).mul (hw j)).mul (hPτ' i j)).add
      ((measurable_const.sub ((hw i).mul (hw j))).mul (hPm' i j))
  have hsum : Measurable fun q : ℝ × Config N => ∑ i, ∑ j ∈ Finset.Ioi i,
      (c.weight N (clampT T q.1) q.2 i * c.weight N (clampT T q.1) q.2 j *
          c.primP N (tauScale N) (clampT T q.1) (q.2 i) (q.2 j) +
        (1 - c.weight N (clampT T q.1) q.2 i * c.weight N (clampT T q.1) q.2 j) *
          c.primP N (mScale N) (clampT T q.1) (q.2 i) (q.2 j)) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hterm i j
  exact hsum

/-- **Joint measurability of `𝓡`** on `[0,T] × Config N` (time clamped to `[0,T]`). -/
theorem measurable_Rcal_clamp :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 1 ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
      Measurable (fun q : ℝ × Config N => Rcal c.ψ ω c.f N (clampT T q.1) q.2) := by
  intro χ _ ω hω T hT c' _ C Ψ N hN c hc
  obtain ⟨-, hcω, adm⟩ := hc
  have hε := shortCutoff_pos hN
  have hU := continuous_Ukernel_clamp hω hcω adm hT.le (maxCutoffKernel_continuous ω hε)
    (maxCutoffKernel_norm_le hω hε)
  have hs : ∀ i j : Fin N, Measurable fun q : ℝ × Config N =>
      c.Ukernel (maxCutoffKernel ω (shortCutoff N)) (clampT T q.1) (q.2 i) (q.2 j) :=
    fun i j => measurable_pair_comp hU.measurable i j
  have hsum : Measurable fun q : ℝ × Config N => ∑ i, ∑ j ∈ Finset.Ioi i,
      c.Ukernel (maxCutoffKernel ω (shortCutoff N)) (clampT T q.1) (q.2 i) (q.2 j) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hs i j
  exact hsum.const_mul (-(N : ℝ)⁻¹)

/-- **Joint measurability of `Q`** on `[0,T] × Config N` (time clamped to `[0,T]`). -/
theorem measurable_Qfixed_clamp :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 1 ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
      Measurable (fun q : ℝ × Config N => c.Qfixed N (clampT T q.1) q.2) := by
  intro χ hχ ω hω T hT c' _ C Ψ N hN c hc
  have hcf := hc
  obtain ⟨hcχ, hcω, adm⟩ := hc
  have hχc : IsCutoffProfile c.χ := hcχ ▸ hχ
  have hτ1 := tauScale_le_one hN
  have hτ0 := (tauScale_pos hN).le
  have hm0 := (mScale_pos hN).le
  have hm1 := (mScale_le_tauScale hN).trans hτ1
  obtain ⟨hKc, hKb⟩ := Ktau_continuous_bdd hχ hω hcf hN
  have hcl : Continuous fun q : ℝ × Config N => (clampT T q.1, q.2) :=
    ((continuous_clampT T).comp continuous_fst).prodMk continuous_snd
  have hw : ∀ i, Measurable fun q : ℝ × Config N => c.weight N (clampT T q.1) q.2 i := fun i =>
    ((continuous_weight_joint hχc hω hcω adm hN i).comp hcl).measurable
  have hF : ∀ i, Measurable fun q : ℝ × Config N => forceDefect c.ω c.f (clampT T q.1) q.2 i :=
    fun i => ((continuous_forceDefect_joint adm.sol.field_continuous hN i).comp hcl).measurable
  have hU : ∀ i j : Fin N, Measurable fun q : ℝ × Config N =>
      c.Ukernel (c.Ktau N) (clampT T q.1) (q.2 i) (q.2 j) := fun i j =>
    measurable_pair_comp (continuous_Ukernel_clamp hω hcω adm hT.le hKc hKb).measurable i j
  have hP : ∀ l, 0 ≤ l → l ≤ 1 → ∀ i j : Fin N, Measurable fun q : ℝ × Config N =>
      c.primP N l (clampT T q.1) (q.2 i) (q.2 j) := fun l hl0 hl1 i j =>
    measurable_pair_comp (continuous_primPB_clamp hχ hω hcf hT.le hN hl0 hl1).1.measurable i j
  have hB : ∀ l, 0 ≤ l → l ≤ 1 → ∀ i j : Fin N, Measurable fun q : ℝ × Config N =>
      c.primB N l (clampT T q.1) (q.2 i) (q.2 j) := fun l hl0 hl1 i j =>
    measurable_pair_comp (continuous_primPB_clamp hχ hω hcf hT.le hN hl0 hl1).2.measurable i j
  have hg : ∀ l, 0 ≤ l → l ≤ 1 → ∀ i j : Fin N, Measurable fun q : ℝ × Config N =>
      c.gP N l (clampT T q.1) (q.2 i) (q.2 j) := fun l hl0 hl1 i j =>
    measurable_pair_comp (measurable_gP_clamp hχ hω hcf hT.le hN hl0 hl1) i j
  have hD : ∀ l, 0 ≤ l → l ≤ 1 → ∀ i j : Fin N, Measurable fun q : ℝ × Config N =>
      c.Dpair N l (clampT T q.1) q.2 i j := fun l hl0 hl1 i j => by
    have h : Measurable fun q : ℝ × Config N =>
        -(c.Ukernel (c.Ktau N) (clampT T q.1) (q.2 i) (q.2 j)) / N +
          c.primB N l (clampT T q.1) (q.2 i) (q.2 j) +
          inner ℝ (c.gP N l (clampT T q.1) (q.2 i) (q.2 j))
            (forceDefect c.ω c.f (clampT T q.1) q.2 i) +
          inner ℝ (c.gP N l (clampT T q.1) (q.2 j) (q.2 i))
            (forceDefect c.ω c.f (clampT T q.1) q.2 j) :=
      ((((hU i j).neg.div_const _).add (hB l hl0 hl1 i j)).add
        ((hg l hl0 hl1 i j).inner (hF i))).add ((hg l hl0 hl1 j i).inner (hF j))
    exact h
  have hterm : ∀ i j : Fin N, Measurable fun q : ℝ × Config N =>
      c.weight N (clampT T q.1) q.2 i * c.weight N (clampT T q.1) q.2 j *
          c.Dpair N (tauScale N) (clampT T q.1) q.2 i j +
        (1 - c.weight N (clampT T q.1) q.2 i * c.weight N (clampT T q.1) q.2 j) *
          c.Dpair N (mScale N) (clampT T q.1) q.2 i j +
        (DNop c.ω (fun s Y => c.weight N s Y i) (clampT T q.1) q.2 *
            c.weight N (clampT T q.1) q.2 j +
          c.weight N (clampT T q.1) q.2 i *
            DNop c.ω (fun s Y => c.weight N s Y j) (clampT T q.1) q.2) *
          (c.primP N (tauScale N) (clampT T q.1) (q.2 i) (q.2 j) -
            c.primP N (mScale N) (clampT T q.1) (q.2 i) (q.2 j)) := fun i j =>
    ((((hw i).mul (hw j)).mul (hD _ hτ0 hτ1 i j)).add
      ((measurable_const.sub ((hw i).mul (hw j))).mul (hD _ hm0 hm1 i j))).add
      ((((measurable_DNop_clamp hN c.ω _ T).mul (hw j)).add
        ((hw i).mul (measurable_DNop_clamp hN c.ω _ T))).mul
        ((hP _ hτ0 hτ1 i j).sub (hP _ hm0 hm1 i j)))
  have hsum : Measurable fun q : ℝ × Config N => ∑ i, ∑ j ∈ Finset.Ioi i,
      (c.weight N (clampT T q.1) q.2 i * c.weight N (clampT T q.1) q.2 j *
          c.Dpair N (tauScale N) (clampT T q.1) q.2 i j +
        (1 - c.weight N (clampT T q.1) q.2 i * c.weight N (clampT T q.1) q.2 j) *
          c.Dpair N (mScale N) (clampT T q.1) q.2 i j +
        (DNop c.ω (fun s Y => c.weight N s Y i) (clampT T q.1) q.2 *
            c.weight N (clampT T q.1) q.2 j +
          c.weight N (clampT T q.1) q.2 i *
            DNop c.ω (fun s Y => c.weight N s Y j) (clampT T q.1) q.2) *
          (c.primP N (tauScale N) (clampT T q.1) (q.2 i) (q.2 j) -
            c.primP N (mScale N) (clampT T q.1) (q.2 i) (q.2 j))) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hterm i j
  exact hsum

end CoulombCutoff
