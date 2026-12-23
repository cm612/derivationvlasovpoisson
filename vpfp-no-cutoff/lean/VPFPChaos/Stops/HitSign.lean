module

public import VPFPChaos.Stops.Defs
public import VPFPChaos.Hierarchy.Stop
public import VPFPChaos.Hierarchy.Scales
public import VPFPChaos.Infra.ODE.Field
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Section 3 group A: the sign at the first approach (`hit_sign`, pathwise)

If a pair `(i, j)` is at distance `≤ r_*` at the exit time `ζ_1 ≤ T` (and the initial
configuration is not discarded), then `0 < ζ_1`; the distance equals `r_*` at a lattice
representative `x_i - x_j - y`; the relative velocity satisfies `⟪z, u⟫ ≤ 0`; and
`|u| ≤ 2 M √L`. The proof is pathwise: the distance is `≥ r_*` before `ζ_1` (goodness),
the left-minimum property of the squared distance at `ζ_1` gives the sign, and continuity
of the velocities gives the bound. -/

@[expose] public section

namespace VPFPChaos.Stops

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory
  Filter Topology Set
open scoped NNReal ENNReal
open Classical

variable {I : Interaction}

/-- `r_* ≤ N⁻¹` for `N ≥ 3`, both for attraction (`(N L)⁻¹`) and repulsion (`(N L²)⁻¹`). -/
theorem rStarE_le_inv (N : ℕ) (hN : 3 ≤ N) (ε : ℝ) : rStarE N ε ≤ (N : ℝ)⁻¹ := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_three
    linarith
  have hlog2 : 1 ≤ Real.log N ^ 2 := by nlinarith
  unfold rStarE rStar
  split_ifs
  · apply inv_anti₀ hNpos
    nlinarith
  · apply inv_anti₀ hNpos
    nlinarith

/-- `N⁻¹ ≤ D²` where `D = N^{-3/8}`, for `N ≥ 1`. -/
theorem inv_le_Dd_sq (N : ℕ) (hN : 1 ≤ N) : (N : ℝ)⁻¹ ≤ Dd N ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold Dd
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le hN1
  norm_num

/-- A lower bound at a positive time, from the values on the left. -/
theorem le_of_left_limit {f : ℝ → ℝ} (hf : Continuous f) {τ c : ℝ} (hτ : 0 < τ)
    (h : ∀ s, 0 < s → s < τ → c ≤ f s) : c ≤ f τ :=
  ge_of_tendsto ((hf.tendsto τ).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsLT hτ] with s hs using h s hs.1 hs.2)

/-- An upper bound at a positive time, from the values on the left. -/
theorem le_of_left_limit' {f : ℝ → ℝ} (hf : Continuous f) {τ c : ℝ} (hτ : 0 < τ)
    (h : ∀ s, 0 < s → s < τ → f s ≤ c) : f τ ≤ c :=
  le_of_tendsto ((hf.tendsto τ).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsLT hτ] with s hs using h s hs.1 hs.2)

/-- If `g` is differentiable at `τ > 0` with derivative `d` and `g τ ≤ g s` for `0 < s < τ`,
then `d ≤ 0` (a left-minimum at `τ`). -/
theorem sign_of_left_min {g : ℝ → ℝ} {d τ : ℝ} (hg : HasDerivAt g d τ) (hτ : 0 < τ)
    (h : ∀ s, 0 < s → s < τ → g τ ≤ g s) : d ≤ 0 := by
  by_contra hd
  push_neg at hd
  have hL : Tendsto (slope g τ) (𝓝[<] τ) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  obtain ⟨s, hs1, hs2⟩ :=
    ((hL.eventually (lt_mem_nhds hd)).and (Ioo_mem_nhdsLT hτ)).exists
  rw [slope_def_field] at hs1
  have hden : s - τ < 0 := by linarith [hs2.2]
  have hnum : 0 ≤ g s - g τ := by linarith [h s hs2.1 hs2.2]
  rcases div_pos_iff.1 hs1 with h1 | h1 <;> linarith [h1.1, h1.2]

/-- Left-minimum sign for the squared distance from a moving point `x s` to a fixed point `y`:
if `‖x s - y‖ ≥ r` before `τ` and `‖x τ - y‖ = r`, then `⟪x τ - y, v τ⟫ ≤ 0` when
`x` has derivative `v τ` at `τ`. -/
theorem inner_nonpos_of_left_min {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (x v : ℝ → Q) (y : Q) {τ r : ℝ} (hτ : 0 < τ) (hx : HasDerivAt x (v τ) τ)
    (hr : ∀ s, 0 < s → s < τ → r ≤ ‖x s - y‖) (hτn : ‖x τ - y‖ = r) :
    inner ℝ (x τ - y) (v τ) ≤ 0 := by
  have hg : HasDerivAt (fun s => ‖x s - y‖ ^ 2) (2 * inner ℝ (x τ - y) (v τ)) τ :=
    (hx.sub_const y).norm_sq
  have h := sign_of_left_min hg hτ (fun s hs0 hsτ => by
    show ‖x τ - y‖ ^ 2 ≤ ‖x s - y‖ ^ 2
    nlinarith [hr s hs0 hsτ, norm_nonneg (x τ - y), hτn])
  linarith

/-- The distance `rd` of two continuous position maps is continuous. -/
theorem continuous_rd_comp {α : Type*} [TopologicalSpace α] (G : Geometry) (f g : α → Pos)
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => rd G (f a) (g a) := by
  unfold rd
  exact (Metric.continuous_infDist_pt _).comp (hf.sub hg)

/-- **First approach, pathwise** (`hit_sign`). There is an `N0` (here `3`) such that, for
`N ≥ N0`, for `P`-a.e. path: if the exit time `ζ_1 ≤ T`, the initial configuration is not
discarded, and some pair `i ≠ j` is at distance `≤ r_*` at `ζ_1`, then `0 < ζ_1`, the distance
is exactly `r_*` at a lattice representative `x_i - x_j - y`, `⟪z, u⟫ ≤ 0` for the relative
position `z` and velocity `u`, and `|u| ≤ 2 M √L`. -/
theorem hit_sign : ∃ N0 : ℕ, ∀ D : ExitData I, N0 ≤ D.N → ∀ᵐ p ∂D.P, D.z1 p ≤ D.T →
    ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) →
    ∀ i j : Fin D.N, i ≠ j →
      rd I.geom (D.Zr (D.z1 p).toNNReal p i).1 (D.Zr (D.z1 p).toNNReal p j).1 ≤ rStarE D.N I.ε →
      0 < D.z1 p ∧ ∃ y ∈ I.geom.periods,
        ‖(D.Zr (D.z1 p).toNNReal p i).1 - (D.Zr (D.z1 p).toNNReal p j).1 - y‖ = rStarE D.N I.ε ∧
        inner ℝ ((D.Zr (D.z1 p).toNNReal p i).1 - (D.Zr (D.z1 p).toNNReal p j).1 - y)
          ((D.Zr (D.z1 p).toNNReal p i).2 - (D.Zr (D.z1 p).toNNReal p j).2) ≤ 0 ∧
        ‖(D.Zr (D.z1 p).toNNReal p i).2 - (D.Zr (D.z1 p).toNNReal p j).2‖ ≤
          2 * D.M * Real.sqrt (Lg D.N) := by
  refine ⟨3, fun D hN => ?_⟩
  filter_upwards [D.hZ.position] with p hpx hT hDisc
  intro i j hij hr
  have hζfin : D.z1 p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hT
  have hζpos : 0 < D.z1 p := by
    by_contra hle
    have hz0 : D.z1 p = 0 := le_antisymm (not_lt.1 hle) zero_le
    have hτ0 : (D.z1 p).toNNReal = 0 := by rw [hz0]; simp
    rw [hτ0] at hr
    unfold Disc at hDisc
    have hnd : Dd D.N ^ 2 < rd I.geom (D.Zr 0 p i).1 (D.Zr 0 p j).1 := by
      by_contra hc
      push_neg at hc
      exact hDisc (Or.inr ⟨i, j, hij, hc⟩)
    have h2 := rStarE_le_inv D.N hN I.ε
    have h3 := inv_le_Dd_sq D.N (by omega)
    exact lt_irrefl _ (hnd.trans_le (hr.trans (h2.trans h3)))
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ≥0, τ = (D.z1 p).toNNReal := ⟨_, rfl⟩
  rw [← hτdef] at hr ⊢
  have hζτ : (τ : ℝ≥0∞) = D.z1 p := by
    rw [hτdef]
    exact ENNReal.coe_toNNReal hζfin
  have hτpos : (0 : ℝ) < τ := by
    apply NNReal.coe_pos.2
    rw [hτdef]
    exact ENNReal.toNNReal_pos hζpos.ne' hζfin
  refine ⟨hζpos, ?_⟩
  -- continuity of the coordinates along real times
  have hc : Continuous fun s : ℝ => D.Zr s.toNNReal p :=
    (D.hZ.cont p).comp continuous_real_toNNReal
  have hX : ∀ k : Fin D.N, Continuous fun s : ℝ => (D.Zr s.toNNReal p k).1 := fun k => by
    have h1 : Continuous fun s : ℝ => D.Zr s.toNNReal p k := (continuous_apply k).comp hc
    exact continuous_fst.comp h1
  have hV : ∀ k : Fin D.N, Continuous fun s : ℝ => (D.Zr s.toNNReal p k).2 := fun k => by
    have h1 : Continuous fun s : ℝ => D.Zr s.toNNReal p k := (continuous_apply k).comp hc
    exact continuous_snd.comp h1
  have hR : ∀ k l : Fin D.N, Continuous fun s : ℝ =>
      rd I.geom (D.Zr s.toNNReal p k).1 (D.Zr s.toNNReal p l).1 := fun k l =>
    continuous_rd_comp I.geom _ _ (hX k) (hX l)
  -- goodness before the exit time
  have hgood : ∀ s : ℝ, 0 ≤ s → s < τ →
      Good I.ε I.geom D.N D.M D.A p.1.2 (D.Zr s.toNNReal p) := by
    intro s hs0 hsτ
    have hlt : s.toNNReal < τ := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs0]
      exact hsτ
    exact good_of_lt_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p s.toNNReal
      ((ENNReal.coe_lt_coe.2 hlt).trans_eq hζτ)
  -- the distance is at least `r_*` at the exit time
  have hrge : rStarE D.N I.ε ≤ rd I.geom (D.Zr τ p i).1 (D.Zr τ p j).1 := by
    have h := le_of_left_limit (hR i j) hτpos
      (fun s hs0 hsτ => ((hgood s hs0.le hsτ).1 i j hij).le)
    simpa [Real.toNNReal_coe] using h
  -- attainment of the lattice infimum
  obtain ⟨y, hy, hyd⟩ := (isClosed_periods I.geom).exists_infDist_eq_dist
    ⟨0, Geometry.zero_mem_periods I.geom⟩ ((D.Zr τ p i).1 - (D.Zr τ p j).1)
  have hnorm : ‖(D.Zr τ p i).1 - (D.Zr τ p j).1 - y‖ = rStarE D.N I.ε := by
    have hrd : rd I.geom (D.Zr τ p i).1 (D.Zr τ p j).1 =
        ‖(D.Zr τ p i).1 - (D.Zr τ p j).1 - y‖ := by
      unfold rd
      rw [hyd, dist_eq_norm]
    rw [← hrd]
    exact le_antisymm hr hrge
  -- derivative of the positions at the exit time
  have hxint : ∀ k : Fin D.N, ∀ s : ℝ, 0 ≤ s → (D.Zr s.toNNReal p k).1 =
      (D.Zr 0 p k).1 + ∫ u in (0 : ℝ)..s, (D.Zr u.toNNReal p k).2 := by
    intro k s hs0
    have h := hpx s.toNNReal k
    rwa [Real.coe_toNNReal s hs0] at h
  have hdX : ∀ k : Fin D.N, HasDerivAt (fun s : ℝ => (D.Zr s.toNNReal p k).1)
      ((D.Zr τ p k).2) (τ : ℝ) := by
    intro k
    have hc := ((Continuous.integral_hasStrictDerivAt (hV k) 0 (τ : ℝ)).hasDerivAt).const_add
      ((D.Zr 0 p k).1)
    have hev : (fun s : ℝ => (D.Zr s.toNNReal p k).1) =ᶠ[𝓝 (τ : ℝ)]
        (fun s : ℝ => (D.Zr 0 p k).1 + ∫ u in (0 : ℝ)..s, (D.Zr u.toNNReal p k).2) := by
      filter_upwards [Ioi_mem_nhds hτpos] with s hs
      exact hxint k s (le_of_lt hs)
    convert hc.congr_of_eventuallyEq hev using 1
    simp [Real.toNNReal_coe]
  have hxd : HasDerivAt (fun s : ℝ => (D.Zr s.toNNReal p i).1 - (D.Zr s.toNNReal p j).1)
      ((D.Zr τ p i).2 - (D.Zr τ p j).2) (τ : ℝ) := (hdX i).sub (hdX j)
  have hxv : HasDerivAt (fun s : ℝ => (D.Zr s.toNNReal p i).1 - (D.Zr s.toNNReal p j).1)
      ((fun s : ℝ => (D.Zr s.toNNReal p i).2 - (D.Zr s.toNNReal p j).2) (τ : ℝ)) (τ : ℝ) := by
    simpa [Real.toNNReal_coe] using hxd
  -- the distance from the lattice point is at least `r_*` before the exit time
  have hr' : ∀ s : ℝ, 0 < s → s < (τ : ℝ) →
      rStarE D.N I.ε ≤ ‖(D.Zr s.toNNReal p i).1 - (D.Zr s.toNNReal p j).1 - y‖ := by
    intro s hs0 hsτ
    have h1 := (hgood s hs0.le hsτ).1 i j hij
    have h2 : rd I.geom (D.Zr s.toNNReal p i).1 (D.Zr s.toNNReal p j).1 ≤
        ‖(D.Zr s.toNNReal p i).1 - (D.Zr s.toNNReal p j).1 - y‖ := by
      unfold rd
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hy
    exact le_trans h1.le h2
  have hτn : ‖(fun s : ℝ => (D.Zr s.toNNReal p i).1 - (D.Zr s.toNNReal p j).1) (τ : ℝ) - y‖
      = rStarE D.N I.ε := by
    simpa [Real.toNNReal_coe] using hnorm
  have hinner := inner_nonpos_of_left_min
    (fun s : ℝ => (D.Zr s.toNNReal p i).1 - (D.Zr s.toNNReal p j).1)
    (fun s : ℝ => (D.Zr s.toNNReal p i).2 - (D.Zr s.toNNReal p j).2) y hτpos hxv hr' hτn
  -- the velocities are bounded by `M √L` at the exit time
  have hB : ∀ k : Fin D.N, ‖(D.Zr τ p k).2 - B0eff I.geom p.1.2‖ ≤ D.M * Real.sqrt (Lg D.N) := by
    intro k
    have hf : Continuous fun s : ℝ => ‖(D.Zr s.toNNReal p k).2 - B0eff I.geom p.1.2‖ :=
      ((hV k).sub continuous_const).norm
    have h := le_of_left_limit' hf hτpos
      (fun s hs0 hsτ => ((hgood s hs0.le hsτ).2.1 k).le)
    simpa [Real.toNNReal_coe] using h
  refine ⟨y, hy, hnorm, ?_, ?_⟩
  · simpa [Real.toNNReal_coe] using hinner
  · have hdiff : (D.Zr τ p i).2 - (D.Zr τ p j).2 =
        ((D.Zr τ p i).2 - B0eff I.geom p.1.2) - ((D.Zr τ p j).2 - B0eff I.geom p.1.2) := by
      abel
    rw [hdiff]
    have hsub := norm_sub_le ((D.Zr τ p i).2 - B0eff I.geom p.1.2)
      ((D.Zr τ p j).2 - B0eff I.geom p.1.2)
    exact hsub.trans ((add_le_add (hB i) (hB j)).trans (le_of_eq (by ring)))

end VPFPChaos.Stops
