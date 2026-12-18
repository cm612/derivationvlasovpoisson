module

public import CoulombCutoff.Long.S5Paths.SlowPartners
public import CoulombCutoff.Long.S5Paths.Exponents
public import CoulombCutoff.Long.S5Paths.SecondEstimateAux

/-!
# rev3 §5.5: decomposition of the multiplicity bound `eq:multiplicity` (node B.5.10)

Auxiliary file for `multiplicity_bound` (rev3 L1854-1868).  The multiplicity statement is composed
(in `ThirdParticle.lean`, `multiplicity_of_parts`) from two statements, in the pattern of
`pathcount_of_partner` (`Pathcount.lean`):

* `MultDetStatement` (deterministic, the first paragraph of L1833-1846): up to the stops, an
  encounter of a possible partner `j` with a centre `k` within `l` at relative speed in `[W, 2W]` on
  the smaller interval `q`, before the individual stop of `j`, gives the reference test
  `multTest` of the first estimate (`d(z_j, z_i) ≲ U`, `d(z_j, z_k) ≲ W`,
  `|x_s(z_j) - x_s(z_k) - e(s)| ≲ l + Hξ` at some `s` of the interval) for a path `e` depending
  only on `k` (and the configuration), namely the actual error `e_k` (initial value `0`,
  Lipschitz `O(η)` up to the stops);
* `MultNetStatement` (probabilistic, L1847-1868): outside `initialLaw`-probability `O(N^{-D})`, for
  every scale, centre `i` and test `(w, l)` there is one omitted set `𝒪` of `≤ C_c ℳ` labels
  such that for every interval `q`, centre `k` and every admissible path `e`
  (`‖e(0)‖ ≤ C_c' H η`, Lipschitz `C_c' η`), at most `D_*` remaining possible partners pass the
  reference test.  This is the deletion argument of Lemma `delete` with the nets of
  representatives (`exp(O(F log N))` paths at precision `Hξ`) and the first estimate.

Differs from the paper: the net of representatives is internal to `MultNetStatement` (it is stated
for every admissible path, which is implied by the net statement at a doubled radius); the window of
the smaller interval in the test is `[qK, qK + min(K, L_J - qK)]` (the form of
`FirstEstimateStatement`).

Main declarations: `multTest`, `MultDetStatement`, `mult_det`, `MultNetStatement`, `mult_net`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- The reference test of the first estimate (rev3 L1838-1846) with comparison constant `C_c'`,
for the marks `z_i, z_k, z_j` at the start `a`, the smaller interval
`[qK, qK + min(K, L_J - qK)]` (elapsed time) and the path `e`:
`d(z_j, z_i) ≤ C_c' U`, `d(z_j, z_k) ≤ C_c' W` and
`|x_s(z_j) - x_s(z_k) - e(s)| ≤ C_c'(l + Hξ)` at some `s` of the interval. -/
def multTest (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (Cc U H a LJ w l : ℝ) (q : ℕ)
    (e : ℝ → Pos) (zi zk zj : Phase) : Prop :=
  phaseDist zj zi ≤ Cc * U ∧ phaseDist zj zk ≤ Cc * lScale N ^ (-w) ∧
  ∃ s ∈ Set.Icc ((q : ℝ) * (rangeOf β).Ksc N H U w)
      ((q : ℝ) * (rangeOf β).Ksc N H U w +
        min ((rangeOf β).Ksc N H U w) (LJ - q * (rangeOf β).Ksc N H U w)),
    ‖refPos φ a s zj - refPos φ a s zk - e s‖ ≤ Cc * (l + H * (rangeOf β).xi β N H U)

/-- **The deterministic part of the multiplicity bound** (rev3 L1833-1846; B.5.10): for the datum
and `B, C_s, Δ, C_c` there are `C_c' ≥ 1` and `N₀` such that, up to the stops, for every scale,
centre `i`, test `(w, l)`, smaller interval `q` and centre `k` there is a path `e` with
`‖e(0)‖ ≤ C_c' H η`, Lipschitz `C_c' η`, such that every possible partner `j ≠ k` of `i` meeting
`k` on the interval `q` before its individual stop passes `multTest` with `e`. -/
def MultDetStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc →
  ∃ Cc' : ℝ, 1 ≤ Cc' ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ Φ : ℝ → Config N → Config N,
    IsParticleFlow Kε Φ → ∀ Z₀ : Config N, ∀ ts ∈ Set.Icc (0 : ℝ) T,
    (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
      B Cs ts Z₀ →
    ∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ i : Fin N, ∀ w l : ℝ,
      (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) → cutoffScale β N ≤ l → l ≤ (rangeOf β).bsc N →
    ∀ q : ℕ, (q : ℝ) * (rangeOf β).Ksc N H U w ≤ LJ → ∀ k : Fin N,
    ∃ e : ℝ → Pos, ‖e 0‖ ≤ Cc' * H * etaScale β N ∧
      (∀ s s', ‖e s - e s'‖ ≤ Cc' * etaScale β N * |s - s'|) ∧
      ∀ j ∈ (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).partners
          Z₀ Cc U H a LJ i, j ≠ k →
        (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).MeetsBeforeStop
          Z₀ a ((rangeOf β).xi β N H U) j k (q * (rangeOf β).Ksc N H U w)
          (min ((q + 1) * (rangeOf β).Ksc N H U w) (min LJ (ts - a))) l (lScale N ^ (-w)) →
        multTest φ β N Cc' U H a LJ w l q e (Φ a Z₀ i) (Φ a Z₀ k) (Φ a Z₀ j)

/-! ### Deterministic ingredients (copies of the `pathcount_*` lemmas of `PathcountAux.lean`,
which is downstream of this file) -/

/-- `d` is symmetric. -/
theorem multAux_dist_comm (z z' : Phase) : phaseDist z z' = phaseDist z' z := by
  unfold phaseDist; rw [norm_sub_rev z.1, norm_sub_rev z.2]

/-- Triangle inequality for `d`. -/
theorem multAux_dist_triangle (z z' z'' : Phase) :
    phaseDist z z'' ≤ phaseDist z z' + phaseDist z' z'' := by
  unfold phaseDist
  have h1 : ‖z.1 - z''.1‖ ≤ ‖z.1 - z'.1‖ + ‖z'.1 - z''.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h2 : ‖z.2 - z''.2‖ ≤ ‖z.2 - z'.2‖ + ‖z'.2 - z''.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith

/-- `‖z - z'‖ ≤ d(z, z') ≤ 2 ‖z - z'‖` (the product norm is the maximum). -/
theorem multAux_norm_dist (z z' : Phase) :
    ‖z - z'‖ ≤ phaseDist z z' ∧ phaseDist z z' ≤ 2 * ‖z - z'‖ := by
  rw [Prod.norm_def, phaseDist, Prod.fst_sub, Prod.snd_sub]
  refine ⟨max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)),
    ?_⟩
  have := le_max_left ‖z.1 - z'.1‖ ‖z.2 - z'.2‖
  have := le_max_right ‖z.1 - z'.1‖ ‖z.2 - z'.2‖
  linarith

/-- The flow is `2 Lip`-Lipschitz for `d`. -/
theorem multAux_flow_dist {φ : ℝ → ℝ → Phase → Phase} {T Lip : ℝ}
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖) (hLip0 : 0 ≤ Lip)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T) (z z' : Phase) :
    phaseDist (φ s t z) (φ s t z') ≤ 2 * Lip * phaseDist z z' := by
  have h1 := (multAux_norm_dist (φ s t z) (φ s t z')).2
  have h2 := hLip s ⟨by linarith [hs.1], by linarith [hs.2]⟩ t
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ z z'
  have h3 := (multAux_norm_dist z z').1
  nlinarith

/-- **Stability from a start** (rev3 L1693-1702): up to the stop (`d(Z_j(t), φ_{t,0} Z_j(0)) ≤ C_s η`
on `[0, ts]`), the particles stay within `(1 + 2 Lip) C_s η` of the reference paths started at the
actual marks at `a`: `φ_{t,0} = φ_{t,a} ∘ φ_{a,0}` and the flow is Lipschitz. -/
theorem multAux_stab {N : ℕ} {φ : ℝ → ℝ → Phase → Phase} {Φ : ℝ → Config N → Config N}
    {Z₀ : Config N} {T Lip c ts a t : ℝ}
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖) (hLip0 : 0 ≤ Lip)
    (hcomp : ∀ s t r z, φ s t (φ t r z) = φ s r z)
    (hstop : ∀ t ∈ Set.Icc (0 : ℝ) ts, ∀ j, phaseDist (Φ t Z₀ j) (φ t 0 (Z₀ j)) ≤ c)
    (hts : ts ≤ T) (ha : 0 ≤ a) (hat : a ≤ t) (htts : t ≤ ts) (j : Fin N) :
    phaseDist (Φ t Z₀ j) (φ t a (Φ a Z₀ j)) ≤ (1 + 2 * Lip) * c := by
  have h1 := hstop t ⟨by linarith, htts⟩ j
  have h2 := hstop a ⟨ha, by linarith⟩ j
  have hc : φ t 0 (Z₀ j) = φ t a (φ a 0 (Z₀ j)) := (hcomp t a 0 (Z₀ j)).symm
  have h3 := multAux_flow_dist hLip hLip0 (s := t) (t := a) ⟨by linarith, by linarith⟩
    ⟨ha, by linarith⟩ (φ a 0 (Z₀ j)) (Φ a Z₀ j)
  rw [multAux_dist_comm (φ a 0 (Z₀ j))] at h3
  calc phaseDist (Φ t Z₀ j) (φ t a (Φ a Z₀ j))
      ≤ phaseDist (Φ t Z₀ j) (φ t 0 (Z₀ j)) + phaseDist (φ t 0 (Z₀ j)) (φ t a (Φ a Z₀ j)) :=
        multAux_dist_triangle _ _ _
    _ ≤ c + 2 * Lip * c := by
        rw [← hc] at h3
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * Lip)
        linarith
    _ = (1 + 2 * Lip) * c := by ring

/-- **The error is Lipschitz** (rev3 L1700-1702: `e_j(0) = 0`, `|\dot e_j| ≲ η`): if the actual
phase point stays within `C` of the reference path from the mark at `a` for elapsed times in
`[0, σ]`, then `s ↦ e_j(s)` is `C`-Lipschitz there (its derivative is `\dot e_j`, the velocity
error, mean value theorem). -/
theorem multAux_errPos_lip {N : ℕ} (pd : PathData N) (hΦ : IsParticleFlow pd.Kε pd.Φ)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hφ : IsVlasovCharacteristic ω f pd.φ) (Z₀ : Config N)
    (a σ C : ℝ) (j : Fin N)
    (hbd : ∀ s ∈ Set.Icc (0 : ℝ) σ,
      phaseDist (pd.Φ (a + s) Z₀ j) (pd.φ (a + s) a (pd.Φ a Z₀ j)) ≤ C) :
    ∀ s ∈ Set.Icc (0 : ℝ) σ, ∀ s' ∈ Set.Icc (0 : ℝ) σ,
      ‖pd.errPos Z₀ a s j - pd.errPos Z₀ a s' j‖ ≤ C * |s - s'| := by
  intro s hs s' hs'
  have hder : ∀ r ∈ Set.Icc (0 : ℝ) σ, HasDerivWithinAt (fun r => pd.errPos Z₀ a r j)
      ((pd.Φ (a + r) Z₀ j).2 - refVel pd.φ a r (pd.Φ a Z₀ j)) (Set.Icc (0 : ℝ) σ) r := by
    intro r _
    have h1 : HasDerivAt (fun r => pd.Φ (a + r) Z₀)
        (particleField pd.Kε (pd.Φ (a + r) Z₀)) r :=
      (hΦ.deriv Z₀ (a + r)).comp_const_add a r
    have h2 : HasDerivAt (fun r => (pd.Φ (a + r) Z₀ j).1) ((pd.Φ (a + r) Z₀ j).2) r := by
      have h1j := hasDerivAt_pi.1 h1 j
      exact (hasFDerivAt_fst (𝕜 := ℝ) (p := pd.Φ (a + r) Z₀ j)).comp_hasDerivAt r h1j
    have h3 := pathAux_refPos_hasDerivAt hφ a (pd.Φ a Z₀ j) r
    exact (h2.sub h3).hasDerivWithinAt
  have hbd' : ∀ r ∈ Set.Icc (0 : ℝ) σ,
      ‖(pd.Φ (a + r) Z₀ j).2 - refVel pd.φ a r (pd.Φ a Z₀ j)‖ ≤ C := by
    intro r hr
    refine le_trans ?_ (hbd r hr)
    unfold phaseDist refVel
    exact le_add_of_nonneg_left (norm_nonneg _)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd' (convex_Icc _ _) hs' hs
  rwa [Real.norm_eq_abs] at this

/-- **Distance of the marks of an encounter** (rev3 L1708-1712): if `Z_i, Z_j` are within `c` of
the reference paths `φ_{t,a} z_i, φ_{t,a} z_j`, then `d(Z_i, Z_j) ≤ 2c + 2 Lip d(z_i, z_j)` and
`d(z_i, z_j) ≤ 2 Lip (2c + d(Z_i, Z_j))` (`φ_{a,t} ∘ φ_{t,a} = id`). -/
theorem multAux_encounter_dist {φ : ℝ → ℝ → Phase → Phase} {T Lip : ℝ}
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖) (hLip0 : 0 ≤ Lip)
    (hcomp : ∀ s t r z, φ s t (φ t r z) = φ s r z) (hself : ∀ t z, φ t t z = z)
    {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    {zi zj Zi Zj : Phase} {c : ℝ} (hi : phaseDist Zi (φ t a zi) ≤ c)
    (hj : phaseDist Zj (φ t a zj) ≤ c) :
    phaseDist Zi Zj ≤ 2 * c + 2 * Lip * phaseDist zi zj ∧
      phaseDist zi zj ≤ 2 * Lip * (2 * c + phaseDist Zi Zj) := by
  have hf := multAux_flow_dist hLip hLip0 ht ha zi zj
  have hb := multAux_flow_dist hLip hLip0 ha ht (φ t a zi) (φ t a zj)
  rw [hcomp, hcomp, hself, hself] at hb
  have hj' : phaseDist (φ t a zj) Zj ≤ c := by rw [multAux_dist_comm]; exact hj
  have hi' : phaseDist (φ t a zi) Zi ≤ c := by rw [multAux_dist_comm]; exact hi
  have t1a := multAux_dist_triangle Zi (φ t a zj) Zj
  have t1b := multAux_dist_triangle Zi (φ t a zi) (φ t a zj)
  have t2a := multAux_dist_triangle (φ t a zi) Zj (φ t a zj)
  have t2b := multAux_dist_triangle (φ t a zi) Zi Zj
  have t2 : phaseDist (φ t a zi) (φ t a zj) ≤ phaseDist (φ t a zi) Zi + phaseDist Zi Zj +
      phaseDist Zj (φ t a zj) := by linarith
  refine ⟨by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ 2 * Lip)
  nlinarith

/-- **The error of `j` before its individual stop** (rev3 L1808-1809, L1836): if `|ė_j| < ξ` on
`[0, s)` then `|e_j(s)| ≤ ξ s` (`e_j(0) = 0`, `d/ds e_j = ė_j`, mean value inequality). -/
theorem multAux_errPos_indiv {N : ℕ} (pd : PathData N) (hΦ : IsParticleFlow pd.Kε pd.Φ)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hφ : IsVlasovCharacteristic ω f pd.φ) (Z₀ : Config N)
    (a ξ : ℝ) (j : Fin N) {s : ℝ} (hs : 0 ≤ s) (hind : pd.BeforeIndivStop Z₀ a ξ j s) :
    ‖pd.errPos Z₀ a s j‖ ≤ ξ * s := by
  have hder : ∀ r, HasDerivAt (fun r => pd.errPos Z₀ a r j) (pd.errVel Z₀ a r j) r := by
    intro r
    have h1 : HasDerivAt (fun r => pd.Φ (a + r) Z₀)
        (particleField pd.Kε (pd.Φ (a + r) Z₀)) r :=
      (hΦ.deriv Z₀ (a + r)).comp_const_add a r
    have h2 : HasDerivAt (fun r => (pd.Φ (a + r) Z₀ j).1) ((pd.Φ (a + r) Z₀ j).2) r := by
      have h1j := hasDerivAt_pi.1 h1 j
      exact (hasFDerivAt_fst (𝕜 := ℝ) (p := pd.Φ (a + r) Z₀ j)).comp_hasDerivAt r h1j
    have h3 := pathAux_refPos_hasDerivAt hφ a (pd.Φ a Z₀ j) r
    exact h2.sub h3
  have h0 : pd.errPos Z₀ a 0 j = 0 := by
    unfold PathData.errPos refPos
    rw [add_zero, hφ.self]
    exact sub_self _
  have := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := fun r => pd.errPos Z₀ a r j) (f' := fun r => pd.errVel Z₀ a r j) (C := ξ)
    (a := 0) (b := s) (fun r _ => (hder r).continuousAt.continuousWithinAt)
    (fun r _ => (hder r).hasDerivWithinAt) (fun r hr => (hind r hr).le) s ⟨hs, le_rfl⟩
  simpa only [h0, sub_zero] using this

/-- `b ≤ η ≤ W` and `ξ ≤ η` on a path scale with `W ≥ V` (`b_over_eta`, `θ ≥ 0`). -/
theorem multAux_scales {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 2 ≤ N)
    {T Δ U H a LJ w : ℝ} (hs : IsPathScale (rangeOf β) N T Δ U H a LJ)
    (hVW : (rangeOf β).Vcut N H U ≤ lScale N ^ (-w)) :
    (rangeOf β).bsc N ≤ etaScale β N ∧ etaScale β N ≤ lScale N ^ (-w) ∧
      0 < (rangeOf β).xi β N H U ∧ (rangeOf β).xi β N H U ≤ etaScale β N := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨-, -, h0, h1, z0, z1, -, -⟩ := scale_exponents hr hN hs
  obtain ⟨-, -, heT, -, hzO, hzS, -, -⟩ := secAux_range_consts (β := β)
  obtain ⟨-, -, hηW⟩ := secAux_scale_KW hβ hN hs hVW
  have hη : etaScale β N = lScale N ^ (-QExp β) := etaScale_eq β (by omega)
  have hQ : QExp β ≤ 10.5 := by unfold QExp; linarith [hβ.1]
  have heb : (rangeOf β).eb = -12.5 := by rcases hr with h | h <;> rw [h] <;> rfl
  refine ⟨?_, hηW, ?_, ?_⟩
  · unfold PathRange.bsc
    rw [hη, heb]
    exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
  · unfold PathRange.xi
    exact mul_pos (by rw [hη]; exact Real.rpow_pos_of_pos hL0 _) (Real.rpow_pos_of_pos hL0 _)
  · unfold PathRange.xi
    have hθ : 0 ≤ (rangeOf β).theta N H U := by
      unfold PathRange.theta; linarith
    have : lScale N ^ (-(rangeOf β).theta N H U) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL.le (by linarith)
    have hη0 : 0 < etaScale β N := by rw [hη]; exact Real.rpow_pos_of_pos hL0 _
    calc etaScale β N * lScale N ^ (-(rangeOf β).theta N H U) ≤ etaScale β N * 1 :=
          mul_le_mul_of_nonneg_left this hη0.le
      _ = etaScale β N := mul_one _

/-- `L_J ≤ max(T, 1) H` on a path scale. -/
theorem multAux_LJ_le {r : PathRange} {N : ℕ} {T Δ U H a LJ : ℝ}
    (hs : IsPathScale r N T Δ U H a LJ) (hH : 0 < H) : LJ ≤ max T 1 * H := by
  rcases hs with ⟨hH1, -, hLJ, -, -⟩ | ⟨-, -, -, -, -, hLJH, -⟩
  · subst hH1 hLJ; rw [mul_one]; exact le_max_left _ _
  · calc LJ ≤ H := hLJH
      _ = 1 * H := (one_mul H).symm
      _ ≤ max T 1 * H := mul_le_mul_of_nonneg_right (le_max_right _ _) hH.le

/-- rev3 L1833-1846 (B.5.10).  Proof: `e` is the actual error `e_k` clamped to
`[0, ts - a]`; it vanishes at `0` and is `C_st η`-Lipschitz (`multAux_stab`,
`multAux_errPos_lip`, `C_st = (1 + 2 L_p) C_s`).  At an encounter time `s`,
`x_s(z_j) - x_s(z_k) - e_k(s) = (X_j - X_k) - e_j(s)` with `|e_j(s)| ≤ ξ s ≤ ξ L_J ≤ max(T,1) Hξ`
(`multAux_errPos_indiv`), and `d(z_j, z_k) ≤ 2 L_p (2 C_st η + l + 2W) ≤ 2 L_p (2 C_st + 3) W`
(`multAux_encounter_dist`, `l ≤ b ≤ η ≤ W`). -/
theorem mult_det : MultDetStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc hB hCs hΔ hCc
  obtain ⟨G, R, Lip, -, -, hLip0, hcon⟩ := pathAux_consts hP
  have hT := hP.T_pos
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℝ, Lp = max Lip 1 := ⟨_, rfl⟩
  have hLp1 : 1 ≤ Lp := by rw [hLp]; exact le_max_right _ _
  have hLipLp : Lip ≤ Lp := by rw [hLp]; exact le_max_left _ _
  have hLp0 : 0 ≤ Lp := by linarith
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = (1 + 2 * Lp) * Cs := ⟨_, rfl⟩
  have hCst0 : 0 ≤ Cst := by rw [hCst]; exact mul_nonneg (by linarith) hCs.le
  obtain ⟨Cc', hCc'⟩ : ∃ Cc' : ℝ,
      Cc' = max (max Cc (max T 1)) (max Cst (2 * Lp * (2 * Cst + 3))) := ⟨_, rfl⟩
  have hc1 : Cc ≤ Cc' := by rw [hCc']; exact (le_max_left _ _).trans (le_max_left _ _)
  have hc2 : max T 1 ≤ Cc' := by rw [hCc']; exact (le_max_right _ _).trans (le_max_left _ _)
  have hc3 : Cst ≤ Cc' := by rw [hCc']; exact (le_max_left _ _).trans (le_max_right _ _)
  have hc4 : 2 * Lp * (2 * Cst + 3) ≤ Cc' := by
    rw [hCc']; exact (le_max_right _ _).trans (le_max_right _ _)
  have hT1 : 1 ≤ max T 1 := le_max_right _ _
  refine ⟨Cc', le_trans hCc hc1, 2, ?_⟩
  intro f φ N Kε hS hN Φ hΦ Z₀ ts hts hbs U H a LJ hsc hat i w l hVW hεl hlb q hqK k
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
    with hpd
  have hN2 : 2 ≤ N := hS.two_le
  obtain ⟨-, -, hLipφ⟩ := hcon f φ N Kε hS
  have hLipφ' : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lp * ‖z - z'‖ := fun s hs t ht z z' =>
    (hLipφ s hs t ht z z').trans (mul_le_mul_of_nonneg_right hLipLp (norm_nonneg _))
  have hcomp : ∀ s t r z, φ s t (φ t r z) = φ s r z :=
    IsVlasovCharacteristic.comp hω hS.sol hS.char
  have hself : ∀ t z, φ t t z = z := hS.char.self
  have hrr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, hU0, -, -, -, -, -, -⟩ := scale_exponents hrr hN2 hsc
  obtain ⟨hbη, hηW, hξ0, -⟩ := multAux_scales hP.β_mem hN2 hsc hVW
  obtain ⟨ha0, haLJ⟩ := secAux_scale_basic hsc hH0 hΔ hT
  have hLJH := multAux_LJ_le hsc hH0
  set η := etaScale β N with hη
  set ξ := (rangeOf β).xi β N H U with hξ
  set Wv := lScale N ^ (-w) with hWv
  set K := (rangeOf β).Ksc N H U w with hK
  have hη0 : 0 ≤ η := by
    rw [hη, etaScale_eq β (by omega : 0 < N)]
    exact (Real.rpow_pos_of_pos (by linarith [one_lt_lScale hN2]) _).le
  have hlW : l ≤ Wv := hlb.trans (hbη.trans hηW)
  set σ := ts - a with hσ
  have hσ0 : 0 ≤ σ := by rw [hσ]; linarith
  have htsT : ts ≤ T := hts.2
  -- stability from the start `a`
  have hstab : ∀ s ∈ Set.Icc (0 : ℝ) σ, ∀ j,
      phaseDist (Φ (a + s) Z₀ j) (φ (a + s) a (Φ a Z₀ j)) ≤ Cst * η := by
    intro s hs j
    have := multAux_stab hLipφ' hLp0 hcomp (fun t ht j => (hbs t ht).2 j) htsT ha0
      (t := a + s) (by linarith [hs.1]) (by linarith [hs.2, hσ]) j (Φ := Φ) (Z₀ := Z₀)
    rw [hCst]
    calc phaseDist (Φ (a + s) Z₀ j) (φ (a + s) a (Φ a Z₀ j)) ≤ (1 + 2 * Lp) * (Cs * η) := this
      _ = (1 + 2 * Lp) * Cs * η := by ring
  -- the path `e`
  have hclamp : ∀ s, max 0 (min s σ) ∈ Set.Icc (0 : ℝ) σ := fun s =>
    ⟨le_max_left _ _, max_le hσ0 (min_le_right _ _)⟩
  have hlipk := multAux_errPos_lip pd hΦ hS.char Z₀ a σ (Cst * η) k
    (fun s hs => hstab s hs k)
  refine ⟨fun s => pd.errPos Z₀ a (max 0 (min s σ)) k, ?_, ?_, ?_⟩
  · have h00 : max 0 (min 0 σ) = (0 : ℝ) := by rw [min_eq_left hσ0, max_self]
    simp only [h00]
    have h0 : pd.errPos Z₀ a 0 k = 0 := by
      simp only [hpd, PathData.errPos, refPos, add_zero, hself, sub_self]
    rw [h0, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) hH0.le) hη0
  · intro s s'
    have h1 := hlipk _ (hclamp s) _ (hclamp s')
    have h2 : |max 0 (min s σ) - max 0 (min s' σ)| ≤ |s - s'| := by
      rw [max_comm 0 (min s σ), max_comm 0 (min s' σ)]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      simp
    calc ‖pd.errPos Z₀ a (max 0 (min s σ)) k - pd.errPos Z₀ a (max 0 (min s' σ)) k‖
        ≤ Cst * η * |max 0 (min s σ) - max 0 (min s' σ)| := h1
      _ ≤ Cst * η * |s - s'| := mul_le_mul_of_nonneg_left h2 (mul_nonneg hCst0 hη0)
      _ ≤ Cc' * η * |s - s'| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc3 hη0) (abs_nonneg _)
  · intro j hj hjk hmeet
    obtain ⟨s, hs, hind, hxl, hvW⟩ := hmeet
    have hj' := (Finset.mem_filter.1 hj).2
    obtain ⟨-, -, hdij, -⟩ := hj'
    have hK0 : 0 ≤ K := by
      rw [hK]; exact (Real.rpow_pos_of_pos (by linarith [one_lt_lScale hN2]) _).le
    have hs0 : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg _) hK0) hs.1
    have hsK : s ≤ ((q : ℝ) + 1) * K := hs.2.trans (min_le_left _ _)
    have hsLJ : s ≤ LJ := hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsσ : s ≤ σ := hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsts : a + s ≤ ts := by rw [hσ] at hsσ; linarith
    refine ⟨?_, ?_, s, ⟨hs.1, ?_⟩, ?_⟩
    · rw [multAux_dist_comm]
      exact hdij.trans (mul_le_mul_of_nonneg_right hc1 hU0.le)
    · obtain ⟨-, hd⟩ := multAux_encounter_dist hLipφ' hLp0 hcomp hself (a := a) (t := a + s)
        ⟨ha0, by linarith⟩ ⟨by linarith, by linarith⟩ (hstab s ⟨hs0, hsσ⟩ j)
        (hstab s ⟨hs0, hsσ⟩ k)
      have hD : phaseDist (Φ (a + s) Z₀ j) (Φ (a + s) Z₀ k) ≤ l + 2 * Wv := by
        unfold phaseDist; linarith [hvW.2]
      calc phaseDist (Φ a Z₀ j) (Φ a Z₀ k)
          ≤ 2 * Lp * (2 * (Cst * η) + phaseDist (Φ (a + s) Z₀ j) (Φ (a + s) Z₀ k)) := hd
        _ ≤ 2 * Lp * (2 * (Cst * Wv) + (Wv + 2 * Wv)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : Cst * η ≤ Cst * Wv := mul_le_mul_of_nonneg_left hηW hCst0
            linarith
        _ = 2 * Lp * (2 * Cst + 3) * Wv := by ring
        _ ≤ Cc' * Wv := mul_le_mul_of_nonneg_right hc4 (Real.rpow_pos_of_pos
            (by linarith [one_lt_lScale hN2]) _).le
    · have : s - (q : ℝ) * K ≤ min K (LJ - q * K) := le_min (by linarith) (by linarith)
      linarith
    · have hcl : max 0 (min s σ) = s := by rw [min_eq_left hsσ, max_eq_right hs0]
      simp only [hcl]
      have hid : refPos φ a s (Φ a Z₀ j) - refPos φ a s (Φ a Z₀ k) - pd.errPos Z₀ a s k =
          ((Φ (a + s) Z₀ j).1 - (Φ (a + s) Z₀ k).1) - pd.errPos Z₀ a s j := by
        simp only [hpd, PathData.errPos]; abel
      rw [hid]
      have he := multAux_errPos_indiv pd hΦ hS.char Z₀ a ξ j hs0 hind
      have hξs : ξ * s ≤ max T 1 * (H * ξ) := by
        calc ξ * s ≤ ξ * (max T 1 * H) := mul_le_mul_of_nonneg_left (hsLJ.trans hLJH) hξ0.le
          _ = max T 1 * (H * ξ) := by ring
      have hl0 : 0 ≤ l := le_trans (by unfold cutoffScale; positivity) hεl
      calc ‖((Φ (a + s) Z₀ j).1 - (Φ (a + s) Z₀ k).1) - pd.errPos Z₀ a s j‖
          ≤ ‖(Φ (a + s) Z₀ j).1 - (Φ (a + s) Z₀ k).1‖ + ‖pd.errPos Z₀ a s j‖ := norm_sub_le _ _
        _ ≤ l + max T 1 * (H * ξ) := by linarith
        _ ≤ max T 1 * (l + H * ξ) := by nlinarith
        _ ≤ Cc' * (l + H * ξ) :=
            mul_le_mul_of_nonneg_right hc2 (by positivity)

/-- **The probabilistic part of the multiplicity bound** (rev3 L1847-1868; B.5.10): for the datum,
`B, C_s, Δ, C_c, C_c', D` there is `C` such that, up to the stops, outside `initialLaw`-probability
`C N^{-D}`, for every scale, centre `i` and test `(w, l)` there is one set `𝒪` of `≤ C_c ℳ`
labels such that for every smaller interval `q`, centre `k` and admissible path `e`
(`‖e(0)‖ ≤ C_c' H η`, Lipschitz `C_c' η`) at most `D_*` possible partners `j ≠ k` outside `𝒪`
pass `multTest` (constant `C_c'`). -/
def MultNetStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc Cc' D : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc → 1 ≤ Cc' → 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
          (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
            B Cs ts Z₀ ∧
          ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
          ∃ w l : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) ∧ cutoffScale β N ≤ l ∧
            l ≤ (rangeOf β).bsc N ∧
          ¬ ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ Cc * (rangeOf β).Mcal N H U ∧
            ∀ q : ℕ, (q : ℝ) * (rangeOf β).Ksc N H U w ≤ LJ → ∀ k : Fin N, ∀ e : ℝ → Pos,
              ‖e 0‖ ≤ Cc' * H * etaScale β N →
              (∀ s s', ‖e s - e s'‖ ≤ Cc' * etaScale β N * |s - s'|) →
              (((((⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).partners
                  Z₀ Cc U H a LJ i \ 𝒪).erase k).filter (fun j =>
                multTest φ β N Cc' U H a LJ w l q e (Φ a Z₀ i) (Φ a Z₀ k) (Φ a Z₀ j))).card : ℝ) ≤
                (rangeOf β).Dstar β N H U w l} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- rev3 L1847-1868 (B.5.10), leaf (risk H).  Informal proof (the paper's, "condition on `z_i` and
use the deletion argument of Lemma `delete` for all centres and intervals at once"):
(i) *Tests.*  `(w, l)` ranges over a continuum; replace `W` by the dyadic `W̄ ∈ [W, 2W]`, `l` by the
dyadic `l̄ ∈ [l, 2l]` (`dyadic_cover`): the test with `(w, l)` and path `e` implies the test with
`(w̄, l̄)` (constant `2C_c'`) on one of `≤ 4` consecutive smaller intervals of the `K(w̄)`-grid
(`K(w̄) ∈ [2^{-3/2}K(w), K(w)]`), and `D_*(w̄, l̄) ≤ 8 D_*(w, l)`; so it suffices to bound the
counts of the `O(log² N)` dyadic tests by `D_*/32`.  For a dyadic test, the paths `e` restricted to
a smaller interval have a net at precision `Hξ` of `exp(C F log N)` representatives
(initial values in a ball of radius `C_c' Hη` at step `Hξ`: `(C L^θ)^3`; increments by
`lip_path_net` with `λ = C_c' η`, length `≤ K`: `(2m+1)^{3(m+1)}`, `m = ⌈4C_c' Kη/(Hξ)⌉ ≤ 4C_c' F`);
the test with `e` implies the test with the representative at radius `2C_c'(l + Hξ)`.
(ii) *Product law.*  At a local start the marks are `μ_a^{⊗N}` after `eq:transfer`
(`initialLaw_scale_union`, cost `e^{Bp}`, `p ≤ 𝒫 ≤ ℳ`: `pLong_le_Pcal`, `Pcal_le_Mcal_local`); at
a global start (`a = 0`) they are `f_in^{⊗N}`, `f_in ≤ (1 + C_g) g_0` (`midAux_initial_le`).
Condition on `z_i` (`pi_centre_le`).  For each centre `k`, interval `q` and representative `e`,
the test of `j` has conditional probability `p ≤ C K W (l + Hξ)² min(U³,1)` (`first_estimate`
with constant `2C_c'`), so `N p ≤ C L^{-0.005} D_*`.
(iii) *Deletion.*  Remove greedily disjoint groups of `m = ⌊D_*/32⌋ + 1` labels passing a test with
a common (centre, interval, representative), centres allowed to be removed.  If more than
`C_c ℳ` labels must be removed, there are `g = ⌈C_c ℳ/m⌉` such groups; for fixed groups the
leaves that are not centres (`≥ g(m - 1)`) are independent given the other marks
(`pi_event_le`), probability `≤ (max(p, N^{-2}))^{g(m-1)}`; the choices cost
`(N · N^{O(1)} · e^{C F log N} · binom(N, m))^g`.  Since `m ≥ L^{0.005} F/32`, the total is
`≤ (C L^{-0.005})^{gm/2} ≤ e^{-c ℳ log N}`, and `e^{Bp} e^{-c ℳ log N} N^{O(1)} ≤ N^{-D}`. -/
theorem mult_net : MultNetStatement := by
  sorry

end CoulombCutoff
