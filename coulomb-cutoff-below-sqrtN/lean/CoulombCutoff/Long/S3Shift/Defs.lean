module

public import CoulombCutoff.Long.S3Shift.Two
public import CoulombCutoff.Short.S4Average.Restrict
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The change of variables: `d`, `A`, `B`, `J` (rev3 §3.2, `eq:d`)

Realises the definitions `eq:d` of rev3 (L945-958, R3.3.3; node B.3.3): `K^r = χ(|·|/r) K_ε`; for
the pair `i, k` (relative path `R_{-s} = x_{-s}(z_i) - x_{-s}(z_k)`, `z_s = φ_{t+s,t}(z)`):
`d_{ik} = -(1/N) ∫₀^m (1 - s/m) K^m(R_{-s}) ds`, `A_{ik} = (1/(N m)) ∫₀^m K^m(R_{-s}) ds`,
`B_{ik} = (C/N) ∫₀^m 1_{|R_{-s}| ≤ 4m} k_2(-s) ds`, `J_{ik} = (C m/N) ∫₀^m 1_{|R_{-s}| ≤ 4m}
k_3(-s) ds`, `k_j(s) = (ε + |R_s|)^{-j}`; a single index denotes summation in the second index and
self-interactions are set to zero; `B_{ik}` bounds `|d_{ik}| + m |A_{ik}|` and `J_{ik}` bounds
`|∇_v d_{ik}| + m |∇_x d_{ik}|` in either variable.

Lean form (the pair functions are functions of two phase points; the context is `AvgCtx`, with
`shiftCtx`; the cutoff kernel `K_ε` is an explicit argument; `m, ε, C` are explicit arguments,
instantiated later with `m = mLong`, `ε = cutoffScale`):
`AvgCtx.shiftK` (`K^r`), `AvgCtx.dPair`, `AvgCtx.aPair`, `AvgCtx.bPair`, `AvgCtx.jPair`,
`AvgCtx.bPlusPair`, and the row sums `velocityShift` (= `d_i`), `AvgCtx.aRow`, `AvgCtx.bRow`,
`AvgCtx.jRow`, `AvgCtx.bPlusRow`; `shiftInverse` is `S(Z) = Z - (0, d(Z))` (L1026).
`shift_domination` is the printed domination claim. `AvgCtx.bPairEnl`, `AvgCtx.jPairEnl` are
`B_{ik}, J_{ik}` with the support doubled (`|R_{-s}| ≤ 8m`): "we use the same estimates with any
fixed enlargement of the support" (L959); they are the enlarged majorants of L1045-1046 (B.3.9).
`dPair_transport` is the transport identity `D_0 d_{ik} = -K^m(x_i - x_k)/N + A_{ik}` that §4
states while deriving `eq:res` ("translating the integral in `eq:d`", L1094-1095); it is a claim
about the objects of `eq:d` and is placed here so that §4 can cite it.

Differs from the paper (Q16): the paper's "smooth majorant `B^+` of `B` with enlarged support,
obtained with a smooth cutoff and `(ε² + |R|²)⁻¹`" (L1006-1008) is read as
`B^+_{ik} = (C/N) ∫₀^m χ(|R_{-s}|/(4m)) (ε² + |R_{-s}|²)⁻¹ ds` (`bPlusPair`): it is `≥ B_{ik}`
(`(ε + r)⁻² ≤ (ε² + r²)⁻¹`, `χ(·/4m) = 1` on `|R| ≤ 4m`) with support `|R| ≤ 8m`. The domination
constant `C` of `B, J` is a free parameter; `shift_domination` shows that a suitable `C` exists.
The path integrals use `intervalIntegral` (`0 ≤ m`); for `i = k` the pair functions are used only
through the row sums, which omit the diagonal (`Finset.univ.erase i`).

Main declarations: `AvgCtx.shiftK`, `AvgCtx.dPair`, `AvgCtx.aPair`, `AvgCtx.bPair`,
`AvgCtx.jPair`, `AvgCtx.bPlusPair`, `AvgCtx.bPairEnl`, `AvgCtx.jPairEnl`, `velocityShift`,
`shiftInverse`, `shift_domination`, `dPair_transport`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `K^r(x) = χ(|x|/r) K_ε(x)` (rev3 L943-944; B.3.3). -/
noncomputable def AvgCtx.shiftK (c : AvgCtx) (Kε : Pos → Pos) (r : ℝ) (x : Pos) : Pos :=
  c.χ (‖x‖ / r) • Kε x

/-- `d_{ik} = -(1/N) ∫₀^m (1 - s/m) K^m(R_{-s}) ds` as a function of the two phase points
(rev3 `eq:d`, L947; B.3.3). -/
noncomputable def AvgCtx.dPair (c : AvgCtx) (Kε : Pos → Pos) (N : ℕ) (m t : ℝ) (z z' : Phase) :
    Pos :=
  -(N : ℝ)⁻¹ • ∫ s in (0 : ℝ)..m, (1 - s / m) • c.shiftK Kε m (c.relPos t (-s) z z')

/-- `A_{ik} = (1/(N m)) ∫₀^m K^m(R_{-s}) ds` (rev3 `eq:d`, L947; B.3.3). -/
noncomputable def AvgCtx.aPair (c : AvgCtx) (Kε : Pos → Pos) (N : ℕ) (m t : ℝ) (z z' : Phase) :
    Pos :=
  ((N : ℝ) * m)⁻¹ • ∫ s in (0 : ℝ)..m, c.shiftK Kε m (c.relPos t (-s) z z')

/-- `B_{ik} = (C/N) ∫₀^m 1_{|R_{-s}| ≤ 4m} k_2(-s) ds`, `k_2(s) = (ε + |R_s|)^{-2}`
(rev3 `eq:d`, L948-949; B.3.3). -/
noncomputable def AvgCtx.bPair (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) : ℝ :=
  Cb / N * ∫ s in (0 : ℝ)..m,
    if ‖c.relPos t (-s) z z'‖ ≤ 4 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(2 : ℝ)) else 0

/-- `J_{ik} = (C m/N) ∫₀^m 1_{|R_{-s}| ≤ 4m} k_3(-s) ds` (rev3 `eq:d`, L948-949; B.3.3). -/
noncomputable def AvgCtx.jPair (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) : ℝ :=
  Cb * m / N * ∫ s in (0 : ℝ)..m,
    if ‖c.relPos t (-s) z z'‖ ≤ 4 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(3 : ℝ)) else 0

/-- The smooth majorant `B^+_{ik} = (C/N) ∫₀^m χ(|R_{-s}|/(4m)) (ε² + |R_{-s}|²)⁻¹ ds` of `B_{ik}`
with enlarged support (rev3 L1006-1008, Q16; B.3.3, reading in the module docstring). -/
noncomputable def AvgCtx.bPlusPair (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) : ℝ :=
  Cb / N * ∫ s in (0 : ℝ)..m,
    c.χ (‖c.relPos t (-s) z z'‖ / (4 * m)) * (ε ^ 2 + ‖c.relPos t (-s) z z'‖ ^ 2)⁻¹

/-- `B_{ik}` with the support enlarged to `|R_{-s}| ≤ 8m`:
`(C/N) ∫₀^m 1_{|R_{-s}| ≤ 8m} k_2(-s) ds` (rev3 L959, "any fixed enlargement of the support";
the enlarged majorants of L1045-1046; B.3.3, B.3.9). -/
noncomputable def AvgCtx.bPairEnl (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) : ℝ :=
  Cb / N * ∫ s in (0 : ℝ)..m,
    if ‖c.relPos t (-s) z z'‖ ≤ 8 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(2 : ℝ)) else 0

/-- `J_{ik}` with the support enlarged to `|R_{-s}| ≤ 8m`:
`(C m/N) ∫₀^m 1_{|R_{-s}| ≤ 8m} k_3(-s) ds` (rev3 L959, L1045-1046; B.3.3, B.3.9). -/
noncomputable def AvgCtx.jPairEnl (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) : ℝ :=
  Cb * m / N * ∫ s in (0 : ℝ)..m,
    if ‖c.relPos t (-s) z z'‖ ≤ 8 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(3 : ℝ)) else 0

/-- `d_i(Z) = ∑_{k ≠ i} d_{ik}` (rev3 `eq:d`, "a single index denotes summation in the second
index", self-interactions excluded; B.3.3). -/
noncomputable def velocityShift (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ) (Z : Config N)
    (i : Fin N) : Pos :=
  ∑ k ∈ Finset.univ.erase i, c.dPair Kε N m t (Z i) (Z k)

/-- `A_i = ∑_{k ≠ i} A_{ik}` (B.3.3). -/
noncomputable def AvgCtx.aRow (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ) (Z : Config N)
    (i : Fin N) : Pos :=
  ∑ k ∈ Finset.univ.erase i, c.aPair Kε N m t (Z i) (Z k)

/-- `B_i = ∑_{k ≠ i} B_{ik}` (B.3.3). -/
noncomputable def AvgCtx.bRow (c : AvgCtx) (Cb ε : ℝ) {N : ℕ} (m t : ℝ) (Z : Config N)
    (i : Fin N) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, c.bPair Cb ε N m t (Z i) (Z k)

/-- `J_i = ∑_{k ≠ i} J_{ik}` (B.3.3). -/
noncomputable def AvgCtx.jRow (c : AvgCtx) (Cb ε : ℝ) {N : ℕ} (m t : ℝ) (Z : Config N)
    (i : Fin N) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, c.jPair Cb ε N m t (Z i) (Z k)

/-- `B^+_i = ∑_{k ≠ i} B^+_{ik}` (B.3.3). -/
noncomputable def AvgCtx.bPlusRow (c : AvgCtx) (Cb ε : ℝ) {N : ℕ} (m t : ℝ) (Z : Config N)
    (i : Fin N) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, c.bPlusPair Cb ε N m t (Z i) (Z k)

/-- `S(Z) = Z - (0, d(Z))`, the inverse of the change of velocities on the image of the good
set where the cutoff factor is one (rev3 L1026; B.3.3). -/
noncomputable def shiftInverse (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ) (Z : Config N) :
    Config N :=
  fun i => ((Z i).1, (Z i).2 - velocityShift c Kε m t Z i)

/-- `‖K_ε(x)‖ ≤ 4 max(1, |C₀|) (ε + |x|)^{-2}` for a kernel of the class `eq:core`, `|ω| ≤ 1`. -/
theorem cutoffKernel_norm_le_s3 {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    (hω : |ω| ≤ 1) (hε : 0 < ε) (x : Pos) :
    ‖Kε x‖ ≤ 4 * max 1 |C₀| * (ε + ‖x‖) ^ (-(2 : ℝ)) := by
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hes : 0 < ε + ‖x‖ := by linarith
  rw [Real.rpow_neg hes.le, Real.rpow_two]
  have hCm : 1 ≤ max 1 |C₀| := le_max_left _ _
  have key : ∀ a b : ℝ, 0 < a → 0 < b → b ≤ 2 * a → (a ^ 2)⁻¹ ≤ 4 * ((b ^ 2)⁻¹) := by
    intro a b ha hb hab
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  by_cases h : ε ≤ ‖x‖
  · rw [hK.eq_outside x h, coulombKernel]
    have hxp : 0 < ‖x‖ := hε.trans_le h
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (by positivity :
      0 ≤ ‖x‖ ^ 3)]
    have e : |ω| * (‖x‖ ^ 3)⁻¹ * ‖x‖ = |ω| * (‖x‖ ^ 2)⁻¹ := by field_simp
    rw [e]
    have h1 : (‖x‖ ^ 2)⁻¹ ≤ 4 * ((ε + ‖x‖) ^ 2)⁻¹ := key _ _ hxp hes (by linarith)
    calc |ω| * (‖x‖ ^ 2)⁻¹ ≤ 1 * (4 * ((ε + ‖x‖) ^ 2)⁻¹) :=
          mul_le_mul hω h1 (by positivity) (by norm_num)
      _ ≤ 4 * max 1 |C₀| * ((ε + ‖x‖) ^ 2)⁻¹ := by
          have : 0 ≤ ((ε + ‖x‖) ^ 2)⁻¹ := by positivity
          nlinarith
  · rw [not_le] at h
    have h0 : Kε 0 = 0 := by
      have := hK.odd 0
      rw [neg_zero] at this
      have h2 : Kε 0 + Kε 0 = 0 := by nth_rewrite 1 [this]; abel
      have : (2 : ℝ) • Kε 0 = 0 := by rw [two_smul]; exact h2
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    have h1 := hK.lipschitz x 0
    rw [h0, sub_zero, sub_zero] at h1
    have h2 : ‖Kε x‖ ≤ |C₀| * (ε ^ 2)⁻¹ := by
      refine h1.trans ?_
      calc C₀ * (ε ^ 3)⁻¹ * ‖x‖ ≤ |C₀| * (ε ^ 3)⁻¹ * ε := by
            gcongr
            · exact le_abs_self _
        _ = |C₀| * (ε ^ 2)⁻¹ := by field_simp
    have h3 : (ε ^ 2)⁻¹ ≤ 4 * ((ε + ‖x‖) ^ 2)⁻¹ := key _ _ hε hes (by linarith)
    calc ‖Kε x‖ ≤ |C₀| * (ε ^ 2)⁻¹ := h2
      _ ≤ max 1 |C₀| * (4 * ((ε + ‖x‖) ^ 2)⁻¹) :=
          mul_le_mul (le_max_right _ _) h3 (by positivity) (by positivity)
      _ = _ := by ring


/-- Bounds on the cut-off profile: `0 ≤ χ ≤ 1`, `χ(s) = 0` for `s ≥ 2`. -/
theorem IsCutoffProfile.zero_le {χ : ℝ → ℝ} (h : IsCutoffProfile χ) (s : ℝ) : 0 ≤ χ s := by
  rcases le_total 2 s with h2 | h2
  · rw [h.eq_zero s h2]
  · have := h.antitone h2; rw [h.eq_zero 2 le_rfl] at this; exact this

/-- **Value part of the domination** (rev3 L956-958; B.3.3): `|d_{ik}| + m |A_{ik}| ≤ B_{ik}` with
`C = 8 max(1, |C₀|)`, for a continuous relative path. -/
theorem dPair_aPair_le {c : AvgCtx} (hχ : IsCutoffProfile c.χ) {ω ε C₀ : ℝ} {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) (hω : |ω| ≤ 1) (hε : 0 < ε) {m : ℝ} (hm : 0 < m) (N : ℕ)
    (t : ℝ) (z z' : Phase) (hc : Continuous fun s : ℝ => c.relPos t (-s) z z') :
    ‖c.dPair Kε N m t z z'‖ + m * ‖c.aPair Kε N m t z z'‖ ≤
      c.bPair (8 * max 1 |C₀|) ε N m t z z' := by
  set Cm : ℝ := max 1 |C₀| with hCm
  have hCm1 : 1 ≤ Cm := le_max_left _ _
  set r : ℝ → Pos := fun s => c.relPos t (-s) z z' with hr
  set q : ℝ → ℝ := fun s => if ‖r s‖ ≤ 4 * m then (ε + ‖r s‖) ^ (-(2 : ℝ)) else 0 with hq
  have hq0 : ∀ s, 0 ≤ q s := fun s => by
    simp only [hq]; split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · exact le_rfl
  have hqb : ∀ s, q s ≤ (ε ^ 2)⁻¹ := fun s => by
    simp only [hq]; split_ifs
    · rw [Real.rpow_neg (by positivity), Real.rpow_two]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le (by linarith [norm_nonneg (r s)]) 2)
    · positivity
  have hqm : Measurable q := by
    simp only [hq]
    exact Measurable.ite (measurableSet_le hc.measurable.norm measurable_const)
      ((measurable_const.add hc.measurable.norm).pow_const _) measurable_const
  have hqi : ∀ a b : ℝ, IntervalIntegrable q volume a b := fun a b => by
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (M := (ε ^ 2)⁻¹) (by simp)
      hqm.aestronglyMeasurable (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hq0 s)]; exact hqb s)
  have hχc : Continuous c.χ := hχ.contDiff.continuous
  have hKc : Continuous Kε := by
    have : LipschitzWith (Real.toNNReal (C₀ * (ε ^ 3)⁻¹)) Kε :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm]
        refine (hK.lipschitz x y).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact this.continuous
  have hkc : Continuous fun s => c.shiftK Kε m (r s) :=
    (hχc.comp ((hc.norm).div_const m)).smul (hKc.comp hc)
  have hshift : ∀ s, ‖c.shiftK Kε m (r s)‖ ≤ 4 * Cm * q s := by
    intro s
    simp only [AvgCtx.shiftK, hq]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ.zero_le _)]
    split_ifs with h
    · calc c.χ (‖r s‖ / m) * ‖Kε (r s)‖ ≤ 1 * ‖Kε (r s)‖ :=
            mul_le_mul_of_nonneg_right (hχ.le_one _) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact cutoffKernel_norm_le_s3 hK hω hε _
    · rw [not_le] at h
      rw [hχ.eq_zero _ (by rw [le_div_iff₀ hm]; linarith), zero_mul]; simp
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun s => 4 * Cm * q s) volume a b := fun a b =>
    (hqi a b).const_mul _
  have hnorm : ‖∫ s in (0 : ℝ)..m, (1 - s / m) • c.shiftK Kε m (r s)‖ ≤
      ∫ s in (0 : ℝ)..m, 4 * Cm * q s := by
    refine intervalIntegral.norm_integral_le_of_norm_le hm.le (Filter.Eventually.of_forall
      fun s hs => ?_) (hint _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by rw [sub_nonneg, div_le_one hm]; exact hs.2)]
    calc (1 - s / m) * ‖c.shiftK Kε m (r s)‖ ≤ 1 * ‖c.shiftK Kε m (r s)‖ :=
          mul_le_mul_of_nonneg_right (by have : 0 ≤ s / m := div_nonneg hs.1.le hm.le; linarith)
            (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hshift s
  have hnorm2 : ‖∫ s in (0 : ℝ)..m, c.shiftK Kε m (r s)‖ ≤ ∫ s in (0 : ℝ)..m, 4 * Cm * q s :=
    intervalIntegral.norm_integral_le_of_norm_le hm.le (Filter.Eventually.of_forall fun s _ =>
      hshift s) (hint _ _)
  have hI : ∫ s in (0 : ℝ)..m, 4 * Cm * q s = 4 * Cm * ∫ s in (0 : ℝ)..m, q s :=
    intervalIntegral.integral_const_mul _ _
  have hI0 : 0 ≤ ∫ s in (0 : ℝ)..m, q s := intervalIntegral.integral_nonneg hm.le fun s _ => hq0 s
  unfold AvgCtx.dPair AvgCtx.aPair AvgCtx.bPair
  rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
    Nat.abs_cast, abs_mul, Nat.abs_cast, abs_of_pos hm]
  have hNn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have h1 : (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..m, (1 - s / m) • c.shiftK Kε m (r s)‖ ≤
      (N : ℝ)⁻¹ * (4 * Cm * ∫ s in (0 : ℝ)..m, q s) := by
    rw [← hI]; exact mul_le_mul_of_nonneg_left hnorm hNn
  have h2 : m * (((N : ℝ) * m)⁻¹ * ‖∫ s in (0 : ℝ)..m, c.shiftK Kε m (r s)‖) ≤
      (N : ℝ)⁻¹ * (4 * Cm * ∫ s in (0 : ℝ)..m, q s) := by
    have e : m * (((N : ℝ) * m)⁻¹ * ‖∫ s in (0 : ℝ)..m, c.shiftK Kε m (r s)‖) =
        (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..m, c.shiftK Kε m (r s)‖ := by
      have hm0 : m ≠ 0 := hm.ne'
      by_cases hN : (N : ℝ) = 0
      · simp [hN]
      · field_simp
    rw [e, ← hI]; exact mul_le_mul_of_nonneg_left hnorm2 hNn
  have e3 : 8 * Cm / (N : ℝ) * ∫ s in (0 : ℝ)..m, q s =
      (N : ℝ)⁻¹ * (4 * Cm * ∫ s in (0 : ℝ)..m, q s) +
        (N : ℝ)⁻¹ * (4 * Cm * ∫ s in (0 : ℝ)..m, q s) := by
    rw [div_eq_mul_inv]; ring
  show _ ≤ 8 * Cm / (N : ℝ) * ∫ s in (0 : ℝ)..m, q s
  rw [e3]
  linarith

/-- `B_{ik}` is monotone in `C` (nonnegative integrand). -/
theorem AvgCtx.bPair_mono (c : AvgCtx) {Cb Cb' ε : ℝ} (hCb : Cb ≤ Cb') (hε : 0 ≤ ε) (N : ℕ)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) :
    c.bPair Cb ε N m t z z' ≤ c.bPair Cb' ε N m t z z' := by
  unfold AvgCtx.bPair
  have hI : 0 ≤ ∫ s in (0 : ℝ)..m, (if ‖c.relPos t (-s) z z'‖ ≤ 4 * m then
      (ε + ‖c.relPos t (-s) z z'‖) ^ (-(2 : ℝ)) else 0) :=
    intervalIntegral.integral_nonneg hm fun s _ => by
      split_ifs
      · exact Real.rpow_nonneg (by positivity) _
      · exact le_rfl
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCb (Nat.cast_nonneg N)) hI

/-- `J_{ik}` is monotone in `C` (nonnegative integrand), for `m ≥ 0`. -/
theorem AvgCtx.jPair_mono (c : AvgCtx) {Cb Cb' ε : ℝ} (hCb : Cb ≤ Cb') (hε : 0 ≤ ε) (N : ℕ)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) :
    c.jPair Cb ε N m t z z' ≤ c.jPair Cb' ε N m t z z' := by
  unfold AvgCtx.jPair
  have hI : 0 ≤ ∫ s in (0 : ℝ)..m, (if ‖c.relPos t (-s) z z'‖ ≤ 4 * m then
      (ε + ‖c.relPos t (-s) z z'‖) ^ (-(3 : ℝ)) else 0) :=
    intervalIntegral.integral_nonneg hm fun s _ => by
      split_ifs
      · exact Real.rpow_nonneg (by positivity) _
      · exact le_rfl
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hm) (Nat.cast_nonneg N)) hI

/-- **Derivative part of the domination** (rev3 L956-958, B.3.3): there are `C`, `N₀` such that
`|∇_v d_{ik}| + m |∇_x d_{ik}| ≤ J_{ik}` in either variable, with `m = mLong`, `ε = cutoffScale`.
Route (rev3 L956-958; rev4 A.S4.1 `dvFlow_approx`): `∂_{(x,v)} d = -(1/N) ∫₀^m (1 - s/m) DK^m(R_{-s})
∂_{(x,v)} R_{-s} ds`; the flow satisfies `|∂_v x_{-s}| ≤ 2 s`, `|∂_x x_{-s}| ≤ 2` for `s ≤ m`
(Gronwall for the variational equation, `|∇E| ≤ C` from `VPBoundsLong.fderiv_field_le`, as in
`AvgCtx.pathAt_antiLip_gen`); `K_ε` is only Lipschitz, so one works with the local Lipschitz bound
`|K^m(x) - K^m(y)| ≲ (ε + |x|)^{-3} |x - y|` for `|x - y| ≤ (ε + |x|)/2`, `|x| ≤ 4m` (from
`IsCutoffKernel` for `|x| < 2ε`, and the smoothness of `K` outside) and bounds `‖fderiv‖` by the
local Lipschitz constant at differentiability points (`fderiv = 0` elsewhere). The support of `K^m`
is `|x| ≤ 2m`, the indicator in `J_{ik}` is `|R| ≤ 4m`, which absorbs the perturbation of `R`.
RISK: high (flow derivative estimate and local Lipschitz bookkeeping). -/
theorem shift_domination_deriv :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ : ℝ,
    ∃ Cb : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
      (let c := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ
       (‖fderiv ℝ (fun v : Pos => c.dPair Kε N (mLong β κ N) t (z.1, v) z') z.2‖ +
            mLong β κ N *
              ‖fderiv ℝ (fun x : Pos => c.dPair Kε N (mLong β κ N) t (x, z.2) z') z.1‖ ≤
          c.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z') ∧
        (‖fderiv ℝ (fun v : Pos => c.dPair Kε N (mLong β κ N) t z (z'.1, v)) z'.2‖ +
            mLong β κ N *
              ‖fderiv ℝ (fun x : Pos => c.dPair Kε N (mLong β κ N) t z (x, z'.2)) z'.1‖ ≤
          c.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z')) := by
  sorry

/-- **Domination** (rev3 L956-958, R3.3.3; B.3.3): for a datum, `C₀` and `χ` there are a
constant `C` (the `C` of `B_{ik}, J_{ik}`) and `N₀` such that for `N ≥ N₀`, `t ∈ [0, T]`, every
solution, `K_ε` of the class `eq:core` and pair of phase points, with `m = mLong`,
`ε = cutoffScale`: `|d_{ik}| + m |A_{ik}| ≤ B_{ik}`, and the derivatives of `d_{ik}` in the
velocity and position of either point satisfy `|∇_v d| + m |∇_x d| ≤ J_{ik}` (operator norms). -/
theorem shift_domination :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ : ℝ,
    ∃ Cb : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
      (let c := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ
       ‖c.dPair Kε N (mLong β κ N) t z z'‖ + mLong β κ N * ‖c.aPair Kε N (mLong β κ N) t z z'‖ ≤
          c.bPair Cb (cutoffScale β N) N (mLong β κ N) t z z' ∧
        (‖fderiv ℝ (fun v : Pos => c.dPair Kε N (mLong β κ N) t (z.1, v) z') z.2‖ +
            mLong β κ N *
              ‖fderiv ℝ (fun x : Pos => c.dPair Kε N (mLong β κ N) t (x, z.2) z') z.1‖ ≤
          c.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z') ∧
        (‖fderiv ℝ (fun v : Pos => c.dPair Kε N (mLong β κ N) t z (z'.1, v)) z'.2‖ +
            mLong β κ N *
              ‖fderiv ℝ (fun x : Pos => c.dPair Kε N (mLong β κ N) t z (x, z'.2)) z'.1‖ ≤
          c.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z')) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀
  obtain ⟨Cb₂, N₂, h₂⟩ := shift_domination_deriv ω T β c κ W n fin ϕ Cg hD χ hχ C₀
  have hβ : 1 / 2 ≤ β := hD.beta_mem.1
  have hω : |ω| ≤ 1 := by
    have h0 := hD.sign
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h | h <;> simp [h]
  refine ⟨max (8 * max 1 |C₀|) Cb₂, max N₂ 1, ?_⟩
  intro f φ hsol N hN Kε hK t ht z z'
  have hN2 : N₂ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNpos _
  have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNpos _) _
  obtain ⟨hd1, hd2⟩ := h₂ f φ hsol N hN2 Kε hK t ht z z'
  have hcont : Continuous fun s : ℝ =>
      (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos t (-s) z z' := by
    have hpc : ∀ w : Phase, Continuous (fun s : ℝ => φ (t + s) t w) := fun w => by
      have : Continuous (fun r : ℝ => φ r t w) :=
        continuous_iff_continuousAt.2 fun r => (hsol.characteristic.deriv t w r).continuousAt
      exact this.comp (continuous_const.add continuous_id)
    exact (continuous_fst.comp ((hpc z).comp continuous_neg)).sub
      (continuous_fst.comp ((hpc z').comp continuous_neg))
  have hv := dPair_aPair_le (c := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) hχ hK hω hε
    hm N t z z' hcont
  refine ⟨hv.trans ?_, ?_, ?_⟩
  · exact AvgCtx.bPair_mono _ (le_max_left _ _) hε.le N hm.le t z z'
  · exact hd1.trans (AvgCtx.jPair_mono _ (le_max_right _ _) hε.le N hm.le t z z')
  · exact hd2.trans (AvgCtx.jPair_mono _ (le_max_right _ _) hε.le N hm.le t z z')

/-- **Transport identity** `D_0 d_{ik} = -K^m(x_i - x_k)/N + A_{ik}` (rev3 L1094-1095: "Let `D_0`
denote differentiation along the Vlasov characteristics, including the time derivative.
Translating the integral in `eq:d` gives ..."; B.3.3, used by B.4.1): for a classical solution `f`
with characteristics `φ`, a profile `χ`, a kernel `K_ε` of the class `eq:core`, `m > 0` and every
`t, z, z'`, the map `h ↦ d_{ik}(t + h, φ_{t+h,t} z, φ_{t+h,t} z')` has derivative
`-N⁻¹ K^m(x - x') + A_{ik}(t, z, z')` at `h = 0`. Route: the group property of `φ` turns
`d(t + h, ·)` into `-(1/N) ∫_{h-m}^{h} (1 - (h - u)/m) K^m(R_u) du`; the fundamental theorem of
calculus (`u ↦ K^m(R_u)` is continuous since `K_ε` is Lipschitz and `χ` is `C²`). -/
theorem dPair_transport {ω : ℝ} {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) (g : ℝ → Phase → ℝ)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hf : IsClassicalVPSolution ω f)
    (hφ : IsVlasovCharacteristic ω f φ) {ε C₀ : ℝ} {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) (N : ℕ) {m : ℝ} (hm : 0 < m) (t : ℝ) (z z' : Phase) :
    HasDerivAt
      (fun h => (shiftCtx ω χ g f φ).dPair Kε N m (t + h) (φ (t + h) t z) (φ (t + h) t z'))
      (-((N : ℝ)⁻¹ • (shiftCtx ω χ g f φ).shiftK Kε m (z.1 - z'.1)) +
        (shiftCtx ω χ g f φ).aPair Kε N m t z z') 0 := by
  classical
  set c := shiftCtx ω χ g f φ with hc
  have hcomp : ∀ a b r : ℝ, ∀ w, φ a b (φ b r w) = φ a r w := fun a b r w =>
    IsVlasovCharacteristic.comp_aux hf hφ a b r w
  set R : ℝ → Pos := fun u => (φ (t + u) t z).1 - (φ (t + u) t z').1 with hR
  have hpcont : ∀ w : Phase, Continuous (fun u : ℝ => φ (t + u) t w) := fun w => by
    have : Continuous (fun r : ℝ => φ r t w) :=
      continuous_iff_continuousAt.2 fun r => (hφ.deriv t w r).continuousAt
    exact this.comp (continuous_const.add continuous_id)
  have hRc : Continuous R := ((continuous_fst.comp (hpcont z)).sub (continuous_fst.comp (hpcont z')))
  have hχc : Continuous χ := hχ.contDiff.continuous
  have hKc : Continuous Kε := by
    have : LipschitzWith (Real.toNNReal (C₀ * (ε ^ 3)⁻¹)) Kε :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm]
        refine (hK.lipschitz x y).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact this.continuous
  set k : ℝ → Pos := fun u => χ (‖R u‖ / m) • Kε (R u) with hkdef
  have hk : Continuous k := (hχc.comp ((hRc.norm).div_const m)).smul (hKc.comp hRc)
  have hkint : ∀ a b : ℝ, IntervalIntegrable k volume a b := fun a b => hk.intervalIntegrable a b
  have hkint' : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => u • k u) volume a b := fun a b =>
    (continuous_id.smul hk).intervalIntegrable a b
  set F : ℝ → Pos := fun x => ∫ u in (0 : ℝ)..x, k u with hFdef
  set H : ℝ → Pos := fun x => ∫ u in (0 : ℝ)..x, u • k u with hHdef
  have hFd : ∀ x, HasDerivAt F (k x) x := fun x => (hk.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hHd : ∀ x, HasDerivAt H (x • k x) x := fun x =>
    ((continuous_id.smul hk).integral_hasStrictDerivAt 0 x).hasDerivAt
  set Φ : ℝ → Pos := fun h => (1 - h / m) • (F h - F (h - m)) + (1 / m) • (H h - H (h - m))
    with hΦ
  have hrel : ∀ h s : ℝ, c.relPos (t + h) (-s) (φ (t + h) t z) (φ (t + h) t z') = R (h - s) := by
    intro h s
    simp only [AvgCtx.relPos, AvgCtx.pathAt, hc, shiftCtx, hR]
    rw [hcomp, hcomp, show t + h + -s = t + (h - s) by ring]
  have hfun : (fun h => c.dPair Kε N m (t + h) (φ (t + h) t z) (φ (t + h) t z')) =
      fun h => -((N : ℝ)⁻¹) • Φ h := by
    funext h
    unfold AvgCtx.dPair
    have e1 : (fun s : ℝ => (1 - s / m) • c.shiftK Kε m
        (c.relPos (t + h) (-s) (φ (t + h) t z) (φ (t + h) t z'))) =
        fun s => (fun u : ℝ => (1 - (h - u) / m) • k u) (h - s) := by
      funext s
      show (1 - s / m) • c.shiftK Kε m
        (c.relPos (t + h) (-s) (φ (t + h) t z) (φ (t + h) t z')) =
        (1 - (h - (h - s)) / m) • k (h - s)
      rw [hrel h s, show (1 - (h - (h - s)) / m) = 1 - s / m by ring]
      rfl
    rw [e1, intervalIntegral.integral_comp_sub_left (fun u : ℝ => (1 - (h - u) / m) • k u) h]
    simp only [sub_zero]
    have e2 : (fun u : ℝ => (1 - (h - u) / m) • k u) =
        fun u => (1 - h / m) • k u + (1 / m) • (u • k u) := by
      funext u; module
    have i1 : IntervalIntegrable (fun u : ℝ => (1 - h / m) • k u) volume (h - m) h :=
      (hkint (h - m) h).smul (1 - h / m)
    have i2 : IntervalIntegrable (fun u : ℝ => (1 / m) • (u • k u)) volume (h - m) h :=
      (hkint' (h - m) h).smul (1 / m)
    rw [e2, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_smul, intervalIntegral.integral_smul]
    have e3 : ∫ u in (h - m)..h, k u = F h - F (h - m) := by
      rw [hFdef]; simp only []
      rw [intervalIntegral.integral_interval_sub_left (hkint _ _) (hkint _ _)]
    have e4 : ∫ u in (h - m)..h, u • k u = H h - H (h - m) := by
      rw [hHdef]; simp only []
      rw [intervalIntegral.integral_interval_sub_left (hkint' _ _) (hkint' _ _)]
    rw [e3, e4]
  rw [hfun]
  -- derivative of `Φ`
  have hd1 : HasDerivAt (fun h : ℝ => F (h - m)) (k (0 - m)) 0 := by
    have := (hFd (0 - m)).comp_sub_const 0 m
    simpa using this
  have hd2 : HasDerivAt (fun h : ℝ => H (h - m)) ((0 - m) • k (0 - m)) 0 := by
    have := (hHd (0 - m)).comp_sub_const 0 m
    simpa using this
  have hdΦ : HasDerivAt Φ ((-(1 / m)) • (F 0 - F (0 - m)) + (1 - 0 / m) • (k 0 - k (0 - m)) +
      (1 / m) • ((0 : ℝ) • k 0 - (0 - m) • k (0 - m))) 0 := by
    have hA : HasDerivAt (fun h : ℝ => 1 - h / m) (-(1 / m)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).div_const m).const_sub 1
      simpa using this
    have hB : HasDerivAt (fun h : ℝ => F h - F (h - m)) (k 0 - k (0 - m)) 0 :=
      (hFd 0).sub hd1
    have hC : HasDerivAt (fun h : ℝ => H h - H (h - m)) ((0 : ℝ) • k 0 - (0 - m) • k (0 - m)) 0 :=
      (hHd 0).sub hd2
    exact ((hA.smul hB).add (hC.const_smul (1 / m))).congr_deriv (by abel)
  have hdd := hdΦ.const_smul (-((N : ℝ)⁻¹))
  refine hdd.congr_deriv ?_
  -- identify the derivative
  have hk0 : k 0 = c.shiftK Kε m (z.1 - z'.1) := by
    simp only [hkdef, hR, AvgCtx.shiftK, hc, shiftCtx, add_zero, hφ.self]
  have haP : c.aPair Kε N m t z z' = ((N : ℝ) * m)⁻¹ • (F 0 - F (0 - m)) := by
    unfold AvgCtx.aPair
    congr 1
    have e1 : (fun s : ℝ => c.shiftK Kε m (c.relPos t s z z')) = k := by
      funext s; simp only [hkdef, hR, AvgCtx.relPos, AvgCtx.pathAt, AvgCtx.shiftK, hc, shiftCtx]
    have e2 : ∫ s in (0 : ℝ)..m, c.shiftK Kε m (c.relPos t (-s) z z') = ∫ s in (0 : ℝ)..m, k (-s) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hkdef, hR, AvgCtx.relPos, AvgCtx.pathAt, AvgCtx.shiftK, hc, shiftCtx]
    rw [e2, intervalIntegral.integral_comp_neg (fun s => k s)]
    simp only [neg_zero, zero_sub]
    rw [hFdef]; simp only []
    rw [← intervalIntegral.integral_interval_sub_left (hkint _ _) (hkint _ _)]
  rw [haP, ← hk0]
  have hm0 : m ≠ 0 := hm.ne'
  have e1 : (1 / m) • ((0 : ℝ) • k 0 - (0 - m) • k (0 - m)) = k (0 - m) := by
    have hh : (1 / m) * m = 1 := by field_simp
    rw [show (1 / m) • ((0 : ℝ) • k 0 - (0 - m) • k (0 - m)) = ((1 / m) * m) • k (0 - m) by module,
      hh, one_smul]
  rw [e1]
  have e2 : ((N : ℝ) * m)⁻¹ = (N : ℝ)⁻¹ * m⁻¹ := mul_inv _ _
  rw [e2, mul_smul]
  simp only [zero_div, sub_zero, one_smul, neg_smul, one_div]
  module

end CoulombCutoff
