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
  sorry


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
