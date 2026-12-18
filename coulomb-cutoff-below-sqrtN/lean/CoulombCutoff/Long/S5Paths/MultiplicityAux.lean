module

public import CoulombCutoff.Long.S5Paths.SlowPartners
public import CoulombCutoff.Long.S5Paths.Exponents
public import CoulombCutoff.Long.S5Paths.SecondEstimateAux
public import CoulombCutoff.Long.S5Paths.MultNetAux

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

`mult_net` is proved in three steps:
* `mult_net_of_start` (proved): union over the starts and `eq:transfer` (local starts, at the
  largest window `multNet_local_max`, `multNet_bad_mono`) and the global scales at time `0`
  reduce to `MultNetStartStatement`, the bad event `MultNetBad` of the marks at a fixed start
  under a product law `μ^{⊗N}`, `μ ≤ (1 + C_g) g_a dz`, with probability `≤ N^{-(D+2)} e^{-Bℳ}`;
* `mult_net_start_of_family` (proved): the generic deletion argument `multNet_delete`
  (`MultNetAux.lean`: greedy disjoint groups, conditioning on `z_i` and the centres, union bound)
  for each centre `i` and dyadic test of a finite test family;
* `mult_net_family` (leaf, risk H): the finite test family (`MultNetFamilyStatement`: dyadic
  tests, nets of representative paths, the probability of a test by the first estimate, the
  arithmetic of the exponents).

Differs from the paper: the net of representatives is internal to `MultNetStatement` (it is stated
for every admissible path, which is implied by the net statement at a doubled radius); the window of
the smaller interval in the test is `[qK, qK + min(K, L_J - qK)]` (the form of
`FirstEstimateStatement`).

The first estimate (`FirstEstimateStatement`, `first_estimate`, rev3 L1833-1853) is stated here
(moved from `ThirdParticle.lean`, orchestrator, DEVLOG 2026-12-18) so that the leaf
`mult_net_family` can use it.

Main declarations: `multTest`, `MultDetStatement`, `mult_det`, `MultNetStatement`, `mult_net`,
`multNetPartners`, `MultNetBad`, `MultNetStartStatement`, `mult_net_of_start`,
`MultNetFamilyStatement`, `mult_net_start_of_family`, `mult_net_family`, `mult_net_start`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- **First estimate** (rev3 L1833-1853; B.5.10; moved here from `ThirdParticle.lean`, DEVLOG 2026-12-18).  The printed hypothesis `l + Hξ ≲ KW` holds on
every scale (`l_add_Hxi_le_KW`) and is not assumed. -/
def FirstEstimateStatement : Prop :=
  PathDet fun N _ _ Cc C e U H a LJ =>
    let r := rangeOf e.β
    ∀ w l : ℝ, r.Vcut N H U ≤ lScale N ^ (-w) → cutoffScale e.β N ≤ l → l ≤ r.bsc N →
    ∀ zi zk : Phase, ∀ ee : ℝ → Pos, ‖ee 0‖ ≤ Cc * H * etaScale e.β N →
      (∀ s s', ‖ee s - ee s'‖ ≤ Cc * etaScale e.β N * |s - s'|) →
    ∀ s₀ Lk : ℝ, 0 ≤ s₀ → 0 ≤ Lk → Lk ≤ r.Ksc N H U w → s₀ + Lk ≤ LJ →
      vlasovMeasure e.g a {zj | phaseDist zj zi ≤ Cc * U ∧ phaseDist zj zk ≤ Cc * lScale N ^ (-w) ∧
        ∃ s ∈ Set.Icc s₀ (s₀ + Lk),
          ‖refPos e.φ a s zj - refPos e.φ a s zk - ee s‖ ≤ Cc * (l + H * r.xi e.β N H U)} ≤
        ENNReal.ofReal (C * r.Ksc N H U w * lScale N ^ (-w) *
          (l + H * r.xi e.β N H U) ^ 2 * min (U ^ 3) 1)

/-- rev3 L1833-1853 (B.5.10). Route: mesh argument of `eq:pathtube` with relative speed `O(W)`,
`l_add_Hxi_le_KW`. -/
theorem first_estimate : FirstEstimateStatement := by
  sorry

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

/-! ### Reduction of `mult_net` to a fixed start and to the deletion argument -/

open Classical in
/-- The possible partners of `i` for the marks `Z` at the start `a` (the mark-level form of
`PathData.partners`, `eq:possible`, rev3 L1708-1712). -/
noncomputable def multNetPartners (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) {N : ℕ} (Z : Config N)
    (Cc U H a LJ : ℝ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => j ≠ i ∧ U / Cc ≤ phaseDist (Z i) (Z j) ∧
    phaseDist (Z i) (Z j) ≤ Cc * U ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
      ‖refPos φ a s (Z i) - refPos φ a s (Z j)‖ ≤ Cc * H * etaScale β N)

/-- The bad event of `mult_net` for the marks `Z` at the start `(U, H, a)` with window `L_J`
(rev3 L1854-1868): some centre `i` and test `(w, l)` for which no set `𝒪` of `≤ C_c ℳ` labels
leaves at most `D_*` remaining possible partners passing `multTest` for every smaller interval
`q`, centre `k` and admissible path `e`. -/
def MultNetBad (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) {N : ℕ} (Cc Cc' U H a LJ : ℝ)
    (Z : Config N) : Prop :=
  ∃ i : Fin N, ∃ w l : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) ∧
    cutoffScale β N ≤ l ∧ l ≤ (rangeOf β).bsc N ∧
  ¬ ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ Cc * (rangeOf β).Mcal N H U ∧
    ∀ q : ℕ, (q : ℝ) * (rangeOf β).Ksc N H U w ≤ LJ → ∀ k : Fin N, ∀ e : ℝ → Pos,
      ‖e 0‖ ≤ Cc' * H * etaScale β N →
      (∀ s s', ‖e s - e s'‖ ≤ Cc' * etaScale β N * |s - s'|) →
      ((((multNetPartners φ β Z Cc U H a LJ i \ 𝒪).erase k).filter (fun j =>
        multTest φ β N Cc' U H a LJ w l q e (Z i) (Z k) (Z j))).card : ℝ) ≤
        (rangeOf β).Dstar β N H U w l

/-- **The multiplicity at a fixed start, product law** (rev3 L1847-1868; B.5.10): for i.i.d. marks
`Z ∼ μ^{⊗N}` with `μ ≤ (1 + C_g) g_a dz` (`μ = g_a dz` at a local start after `eq:transfer`,
`μ = f_in dz` at time `0`), at a path scale `(U, H, a, L_J)`, the bad event `MultNetBad` has
probability `≤ N^{-(D+2)} e^{-Bℳ}` for `N ≥ N₁`. -/
def MultNetStartStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Δ Cc Cc' D B : ℝ, 0 < Δ → 1 ≤ Cc → 1 ≤ Cc' → 0 < D → 0 < B → ∃ N₁ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₁ ≤ N →
    ∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ∈ Set.Icc (0 : ℝ) T →
    ∀ μ : Measure Phase, IsProbabilityMeasure μ →
      (∀ S : Set Phase, μ S ≤ ENNReal.ofReal (1 + Cg) *
        vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a S) →
      Measure.pi (fun _ : Fin N => μ) {Z | MultNetBad φ β Cc Cc' U H a LJ Z} ≤
        ENNReal.ofReal ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * (rangeOf β).Mcal N H U)))

/-- The possible partners of `PathData` are the mark-level partners of the actual marks at `a`. -/
theorem multNet_partners_eq {N : ℕ} (pd : PathData N) (Z₀ : Config N) (Cc U H a LJ : ℝ)
    (i : Fin N) :
    pd.partners Z₀ Cc U H a LJ i = multNetPartners pd.φ pd.β (pd.Φ a Z₀) Cc U H a LJ i := by
  unfold PathData.partners multNetPartners PathData.IsPossiblePartner
  congr 1

/-- The bad event is monotone in the window: a set `𝒪` good on `[0, L_J']` is good on
`[0, L_J] ⊆ [0, L_J']` (fewer partners, fewer intervals, smaller windows of the test). -/
theorem multNet_bad_mono {φ : ℝ → ℝ → Phase → Phase} {β : ℝ} {N : ℕ} {Z : Config N}
    {Cc Cc' U H a LJ LJ' : ℝ} (hLJ : LJ ≤ LJ') (h : MultNetBad φ β Cc Cc' U H a LJ Z) :
    MultNetBad φ β Cc Cc' U H a LJ' Z := by
  obtain ⟨i, w, l, h1, h2, h3, hno⟩ := h
  refine ⟨i, w, l, h1, h2, h3, fun ⟨𝒪, hc, hg⟩ => hno ⟨𝒪, hc, fun q hq k e he0 hel => ?_⟩⟩
  refine le_trans ?_ (hg q (hq.trans hLJ) k e he0 hel)
  refine Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_)
  simp only [multNetPartners, Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff,
    Finset.mem_univ, true_and] at hj ⊢
  obtain ⟨⟨hjk, ⟨hji, hd1, hd2, s, hs, hs'⟩, hjO⟩, ht1, ht2, s₂, hs₂, hs₂'⟩ := hj
  refine ⟨⟨hjk, ⟨hji, hd1, hd2, s, ⟨hs.1, hs.2.trans hLJ⟩, hs'⟩, hjO⟩, ht1, ht2, s₂,
    ⟨hs₂.1, hs₂.2.trans ?_⟩, hs₂'⟩
  have : min ((rangeOf β).Ksc N H U w) (LJ - q * (rangeOf β).Ksc N H U w) ≤
      min ((rangeOf β).Ksc N H U w) (LJ' - q * (rangeOf β).Ksc N H U w) :=
    min_le_min_left _ (by linarith)
  linarith

/-- The windows of the local scales with a given start `(U, H, a)`, `H ≥ 0`, have a largest
member `min(H, T - a, (q+1)Δ - a)` (the block index `q = ⌊a/Δ⌋` is determined by `a`). -/
theorem multNet_local_max {r : PathRange} {N : ℕ} {T Δ U H a LJ₁ : ℝ} (hΔ : 0 < Δ)
    (hH : 0 ≤ H) (h : IsLocalPathScale r N T Δ U H a LJ₁) :
    ∃ LJ, IsLocalPathScale r N T Δ U H a LJ ∧
      ∀ LJ', IsLocalPathScale r N T Δ U H a LJ' → LJ' ≤ LJ := by
  obtain ⟨hk, hUN, hHd, ⟨q, p, ha, hpH, haq⟩, h0, hLH, haT⟩ := h
  have hm1 := min_le_left (T - a) ((q + 1) * Δ - a)
  have hm2 := min_le_right (T - a) ((q + 1) * Δ - a)
  have hm3 := min_le_right H (min (T - a) ((q + 1) * Δ - a))
  refine ⟨min H (min (T - a) ((q + 1) * Δ - a)),
    ⟨hk, hUN, hHd, ⟨q, p, ha, hpH, by linarith⟩, ?_, min_le_left _ _, by linarith⟩, ?_⟩
  · exact le_min (h0.trans hLH) (le_min (by linarith) (by linarith))
  · rintro LJ' ⟨-, -, -, ⟨q', p', ha', hpH', haq'⟩, -, hLH', haT'⟩
    have hp0 : (0 : ℝ) ≤ p * H := by positivity
    have hp0' : (0 : ℝ) ≤ p' * H := by positivity
    have hqq : q' = q := by
      rcases lt_trichotomy q' q with hlt | heq | hgt
      · exfalso
        have : (q' : ℝ) + 1 ≤ q := by exact_mod_cast hlt
        nlinarith
      · exact heq
      · exfalso
        have : (q : ℝ) + 1 ≤ q' := by exact_mod_cast hgt
        nlinarith
    subst hqq
    exact le_min hLH' (le_min (by linarith) (by linarith))

/-- rev3 L1847-1868 (B.5.10): the transfer of `mult_net` to a fixed start (as
`mult_ext_net_of_start`): local starts through `eq:transfer` (`initialLaw_scale_union`, cost
`e^{Bp}`, `p ≤ 𝒫 ≤ ℳ`) at the largest window of the start (`multNet_local_max`,
`multNet_bad_mono`); global scales directly at time `0` (`f_in ≤ (1 + C_g) g_0`). -/
theorem mult_net_of_start (hst : MultNetStartStatement) : MultNetStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc Cc' D hB hCs hΔ hCc hCc' hD
  have hT := hP.T_pos
  have hCg := hP.moll_const.1
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨N₁, hN₁⟩ := hst ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc Cc' D B hΔ hCc hCc' hD hB
  set Q : ℝ := (⌈T / Δ⌉₊ : ℝ) + 1 with hQ
  set K : ℝ := 1 + 3 * Q * (Δ + 2) with hK
  have hQ0 : 0 ≤ Q := by positivity
  have hK0 : 0 ≤ K := by positivity
  set N₃ : ℕ := max N₁ 2 with hN₃
  refine ⟨K + 1 + (N₃ : ℝ) ^ D, ?_⟩
  intro f φ N Kε hS Φ hΦ
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : (0 : ℝ) < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hN0 _
  have hprobm : IsProbabilityMeasure (initialMeasure fin) := midAux_isProb hP.datum
  have hprob : IsProbabilityMeasure (initialLaw fin N) := by
    unfold initialLaw; infer_instance
  by_cases hsmall : N < N₃
  · refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N : ℝ) ^ D ≤ (N₃ : ℝ) ^ D :=
      Real.rpow_le_rpow hN0.le (by exact_mod_cast hsmall.le) hD.le
    have h2 : (0 : ℝ) < (N : ℝ) ^ D := Real.rpow_pos_of_pos hN0 _
    rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, le_div_iff₀ h2]
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg N₃) D]
  push Not at hsmall
  have hN₁' : N₁ ≤ N := (le_max_left _ _).trans hsmall
  -- local starts
  set S : ℝ → ℝ → ℝ → Set (Config N) := fun U H a =>
    {Z | ∃ LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧
      MultNetBad φ β Cc Cc' U H a LJ Z} with hSdef
  have hglue := initialLaw_scale_union hP hS hΦ B Cs Δ hΔ S
    ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N))) (fun U H a _ ha => by
      by_cases hex : ∃ LJ₀ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ₀
      swap
      · have : S U H a = ∅ := by
          ext Z; simp only [hSdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun ⟨LJ, hl, _⟩ => hex ⟨LJ, hl⟩
        rw [this, measure_empty]; exact zero_le
      obtain ⟨LJ₀, hl₀⟩ := hex
      obtain ⟨hH0, hU0, -⟩ := scale_exponents hr hN2 (Or.inr hl₀ :
        IsPathScale (rangeOf β) N T Δ U H a LJ₀)
      obtain ⟨LJm, hlm, hmax⟩ := multNet_local_max hΔ hH0.le hl₀
      have hμ := vlasovMeasure_ref_isProb hP hS ha
      have hbd := hN₁ f φ N Kε hS hN₁' U H a LJm (Or.inr hlm) ha
        (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a) hμ
        (fun S' => le_mul_of_one_le_left (by positivity)
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)))
      have hsub : S U H a ⊆ {Z | MultNetBad φ β Cc Cc' U H a LJm Z} :=
        fun Z ⟨LJ, hl, hbad⟩ => multNet_bad_mono (hmax LJ hl) hbad
      refine (measure_mono hsub).trans (hbd.trans (ENNReal.ofReal_le_ofReal ?_))
      have hM4 := Pcal_le_Mcal_local (β := β) hN2 hU0 hlm.2.2.1
      have hpP := pLong_le_Pcal hP.β_mem hP.κ_mem hN2
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have : B * pLong β κ N ≤ B * (rangeOf β).Mcal N H U :=
        mul_le_mul_of_nonneg_left (hpP.trans hM4) hB.le
      linarith)
  have hloc : initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
      (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
        B Cs ts Z₀ ∧
      ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ Φ a Z₀ ∈ S U H a} ≤
      ENNReal.ofReal (K * (N : ℝ) ^ (-D)) := by
    refine hglue.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard := scaleFamily_card_le (rangeOf β) N T Δ
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hcard' : ((scaleFamily (rangeOf β) N T Δ).card : ℝ) ≤ K * (N : ℝ) ^ 2 := by
      have h1 : (⌈Δ * N⌉₊ : ℝ) + 1 ≤ (Δ + 2) * N := by
        have := Nat.ceil_lt_add_one (show 0 ≤ Δ * (N : ℝ) by positivity)
        nlinarith
      have h2 : ((scaleFamily (rangeOf β) N T Δ).card : ℝ) ≤
          N + 3 * N * ((⌈T / Δ⌉₊ + 1) * (⌈Δ * N⌉₊ + 1)) := by exact_mod_cast hcard
      refine h2.trans ?_
      have h3 : (N : ℝ) * ((⌈T / Δ⌉₊ + 1) * (⌈Δ * N⌉₊ + 1)) ≤ N * (Q * ((Δ + 2) * N)) := by
        gcongr
      have h4 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      nlinarith [mul_nonneg hN0.le hQ0]
    have hpw : (N : ℝ) ^ (-(D + 2)) = (N : ℝ) ^ (-D) * ((N : ℝ) ^ 2)⁻¹ := by
      rw [show -(D + 2) = -D + -(2 : ℝ) by ring, Real.rpow_add hN0,
        Real.rpow_neg hN0.le (2 : ℝ), Real.rpow_two]
    have hee : Real.exp (B * pLong β κ N) * Real.exp (-(B * pLong β κ N)) = 1 := by
      rw [← Real.exp_add]; simp
    have hNN : (N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹ = 1 := by field_simp
    calc ((scaleFamily (rangeOf β) N T Δ).card : ℝ) * (Real.exp (B * pLong β κ N) *
          ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N))))
        ≤ (K * (N : ℝ) ^ 2) * (Real.exp (B * pLong β κ N) *
          ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N)))) := by gcongr
      _ = K * (N : ℝ) ^ (-D) * ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹) *
          (Real.exp (B * pLong β κ N) * Real.exp (-(B * pLong β κ N))) := by rw [hpw]; ring
      _ = K * (N : ℝ) ^ (-D) := by rw [hNN, hee]; ring
  -- global scales
  set G : ℕ → Set (Config N) := fun k =>
    {Z₀ | lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k ≤ (rangeOf β).Rsc N ∧
      MultNetBad φ β Cc Cc' (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) 1 0 T (Φ 0 Z₀)} with hG
  have hglob : initialLaw fin N (⋃ k ∈ Finset.range N, G k) ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range N, initialLaw fin N (G k) ≤
        ENNReal.ofReal ((N : ℝ) ^ (-(D + 2))) := by
      intro k _
      by_cases hUR : lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k ≤ (rangeOf β).Rsc N
      swap
      · have : G k = ∅ := by
          ext Z; simp only [hG, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hUR h.1
        rw [this, measure_empty]; exact zero_le
      have hsc : IsPathScale (rangeOf β) N T Δ (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) 1 0 T :=
        Or.inl ⟨rfl, rfl, rfl, ⟨k, rfl⟩, hUR⟩
      have hbd := hN₁ f φ N Kε hS hN₁' _ 1 0 T hsc ⟨le_refl _, hT.le⟩ (initialMeasure fin) hprobm
        (fun S' => midAux_initial_le hP.datum hP.moll_const (by omega) hS.char S')
      have hGk : G k ⊆ {Z | MultNetBad φ β Cc Cc' (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k)
          1 0 T Z} := by
        intro Z₀ hZ
        have := hZ.2
        rw [hΦ.zero Z₀] at this
        exact this
      refine (measure_mono hGk).trans ?_
      unfold initialLaw
      refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
      have hM0 : 0 ≤ (rangeOf β).Mcal N 1 (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) := by
        have := global_Mcal_ge (β := β) (T := T) hN2 rfl hUR
        exact le_trans (Real.rpow_nonneg (by have := one_lt_lScale hN2; linarith) _) this
      have h1 : Real.exp (-(B *
          (rangeOf β).Mcal N 1 (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k))) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith)
      have h2 : (0 : ℝ) ≤ (N : ℝ) ^ (-(D + 2)) := by positivity
      nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hN0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show -(D + 2) = -D + -(2 : ℝ) by ring, Real.rpow_add hN0,
      Real.rpow_neg hN0.le (2 : ℝ), Real.rpow_two]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have : (N : ℝ) * ((N : ℝ) ^ (-D) * ((N : ℝ) ^ 2)⁻¹) = (N : ℝ) ^ (-D) * (N : ℝ)⁻¹ := by
      field_simp
    rw [this]
    exact mul_le_of_le_one_right hNr.le (inv_le_one_of_one_le₀ hN1)
  -- the cover
  refine (measure_mono (t := {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
      (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
        B Cs ts Z₀ ∧
      ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ Φ a Z₀ ∈ S U H a} ∪
      ⋃ k ∈ Finset.range N, G k) ?_).trans ((measure_union_le _ _).trans ?_)
  · rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hscale, hats, i, w, l, hVw, hεl, hlb, hnot⟩
    rw [multNet_partners_eq] at hnot
    have hbad : MultNetBad φ β Cc Cc' U H a LJ (Φ a Z₀) := ⟨i, w, l, hVw, hεl, hlb, hnot⟩
    rcases hscale with hg | hl
    · obtain ⟨hH, ha, hLJ, ⟨k, hk⟩, hUR⟩ := hg
      subst hH ha hk hLJ
      right
      exact Set.mem_biUnion (Finset.mem_range.2 (global_index_lt hr hN2 hUR)) ⟨hUR, hbad⟩
    · left
      exact ⟨ts, hts, hbs, U, H, a, LJ, Or.inr hl, hats, LJ, hl, hbad⟩
  · refine (add_le_add hloc hglob).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hNr.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : (0 : ℝ) ≤ (N₃ : ℝ) ^ D * (N : ℝ) ^ (-D) := by positivity
    nlinarith

open Classical in
/-- **The test family at a fixed start** (rev3 L1838-1868; B.5.10): at a fixed start, product
law `μ ≤ (1 + C_g) g_a dz`, for `N ≥ N₁` there are a finite set `𝒯` of dyadic tests `t = (w̄, l̄)`
and for each `t` a finite family `Θ t` of tests `θ = (q, k, ẽ)` (interval of the `K(w̄)`-grid,
centre, representative path) with relations `A t θ` on `(z_i, z_k, z_j)`, a group size `m t ≥ 1`
and a conditional probability `p t ≥ N^{-2}` satisfying the hypotheses of `multNet_delete` with
one `x ∈ [0, 1]`, with `2 N |𝒯| x^{M+1} ≤ N^{-(D+2)} e^{-Bℳ}`, `M = ⌊C_c ℳ⌋`, and such that
every configuration in `MultNetBad` is bad for the deletion argument of some centre `i` and
some `t ∈ 𝒯`. -/
def MultNetFamilyStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Δ Cc Cc' D B : ℝ, 0 < Δ → 1 ≤ Cc → 1 ≤ Cc' → 0 < D → 0 < B → ∃ N₁ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₁ ≤ N →
    ∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ∈ Set.Icc (0 : ℝ) T →
    ∀ μ : Measure Phase, IsProbabilityMeasure μ →
      (∀ S : Set Phase, μ S ≤ ENNReal.ofReal (1 + Cg) *
        vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a S) →
    ∃ 𝒯 : Finset (ℝ × ℝ), ∃ Θ : ℝ × ℝ → Finset (ℕ × Fin N × (ℝ → Pos)),
    ∃ A : ℝ × ℝ → ℕ × Fin N × (ℝ → Pos) → Set (Phase × Phase × Phase),
    ∃ m : ℝ × ℝ → ℕ, ∃ p : ℝ × ℝ → ℝ, ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      2 * (N : ℝ) * 𝒯.card * x ^ (⌊Cc * (rangeOf β).Mcal N H U⌋₊ + 1) ≤
        (N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * (rangeOf β).Mcal N H U)) ∧
      (∀ t ∈ 𝒯, 1 ≤ m t ∧ ((N : ℝ) ^ 2)⁻¹ ≤ p t ∧
        2 * (Θ t).card * (N.choose (m t) : ℝ) * ((N : ℝ) ^ 2 * p t ^ m t) ≤ x ^ m t ∧
        ∀ θ ∈ Θ t, MeasurableSet (A t θ) ∧
          ∀ zi zk : Phase, μ {zj | (zi, zk, zj) ∈ A t θ} ≤ ENNReal.ofReal (p t)) ∧
      ∀ Z : Config N, MultNetBad φ β Cc Cc' U H a LJ Z → ∃ i : Fin N, ∃ t ∈ 𝒯,
        ¬ ∃ 𝒪 : Finset (Fin N), 𝒪.card ≤ ⌊Cc * (rangeOf β).Mcal N H U⌋₊ ∧
          ∀ θ ∈ Θ t, (((Finset.univ.erase i \ 𝒪).erase θ.2.1).filter
            (fun j => (Z i, Z θ.2.1, Z j) ∈ A t θ)).card < m t

/-- rev3 L1854-1868 (B.5.10): the fixed-start multiplicity from the test family: union over the
centres `i` and the dyadic tests `t ∈ 𝒯` of the deletion bound `multNet_delete`. -/
theorem mult_net_start_of_family (hfam : MultNetFamilyStatement) : MultNetStartStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc Cc' D B hΔ hCc hCc' hD hB
  obtain ⟨N₁, hN₁⟩ := hfam ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc Cc' D B hΔ hCc hCc' hD hB
  refine ⟨N₁, fun f φ N Kε hS hN U H a LJ hsc ha μ hμ hμle => ?_⟩
  obtain ⟨𝒯, Θ, A, m, p, x, hx0, hx1, hfin, ht, hcov⟩ :=
    hN₁ f φ N Kε hS hN U H a LJ hsc ha μ hμ hμle
  set M : ℕ := ⌊Cc * (rangeOf β).Mcal N H U⌋₊ with hM
  have hsub : {Z | MultNetBad φ β Cc Cc' U H a LJ Z} ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin N)),
      ⋃ t ∈ 𝒯, {Z | ¬ ∃ 𝒪 : Finset (Fin N), 𝒪.card ≤ M ∧
          ∀ θ ∈ Θ t, (((Finset.univ.erase i \ 𝒪).erase θ.2.1).filter
            (fun j => (Z i, Z θ.2.1, Z j) ∈ A t θ)).card < m t} := by
    intro Z hZ
    obtain ⟨i, t, htT, hno⟩ := hcov Z hZ
    exact Set.mem_biUnion (Finset.mem_univ i) (Set.mem_biUnion htT hno)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Measure.pi (fun _ : Fin N => μ) (⋃ t ∈ 𝒯, {Z | ¬ ∃ 𝒪 : Finset (Fin N), 𝒪.card ≤ M ∧
          ∀ θ ∈ Θ t, (((Finset.univ.erase i \ 𝒪).erase θ.2.1).filter
            (fun j => (Z i, Z θ.2.1, Z j) ∈ A t θ)).card < m t}) ≤
        ENNReal.ofReal (𝒯.card * (2 * x ^ (M + 1))) := by
    intro i _
    refine (measure_biUnion_finset_le _ _).trans ?_
    have h1 : ∀ t ∈ 𝒯, Measure.pi (fun _ : Fin N => μ) {Z | ¬ ∃ 𝒪 : Finset (Fin N),
        𝒪.card ≤ M ∧ ∀ θ ∈ Θ t, (((Finset.univ.erase i \ 𝒪).erase θ.2.1).filter
          (fun j => (Z i, Z θ.2.1, Z j) ∈ A t θ)).card < m t} ≤
        ENNReal.ofReal (2 * x ^ (M + 1)) := by
      intro t htT
      obtain ⟨hm1, hpl, hsm, hθ⟩ := ht t htT
      exact multNet_delete μ i (Θ t) (fun θ => θ.2.1) (A t) (fun _ => m t) (fun _ => p t) x M
        (fun θ hθ' => (hθ θ hθ').1) (fun θ hθ' => (hθ θ hθ').2) (fun _ _ => hpl)
        (fun _ _ => hm1) hx0 hx1 (fun _ _ => hsm)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.card_univ, Fintype.card_fin]
  calc (N : ℝ) * (𝒯.card * (2 * x ^ (M + 1))) = 2 * (N : ℝ) * 𝒯.card * x ^ (M + 1) := by ring
    _ ≤ _ := hfin

/-- rev3 L1838-1868 (B.5.10), leaf (risk H).  Informal proof (steps (i) and (ii) of the paper's
argument; step (iii), the deletion, is `multNet_delete`, applied in
`mult_net_start_of_family`).  Fix the start; `L = N^{1/42}`, `M = ⌊C_c ℳ⌋`.
(i) *Dyadic tests.*  If `D_*(w, l) ≥ N` the count is trivially `≤ D_*`; otherwise
`W = L^{-w} ≤ N L^{-0.005}/(N K (l + Hξ)² min(U³,1))` is polynomially bounded, and `l ∈ [ε, b]`.
Let `𝒯` be the `O(log² N)` pairs `t = (w̄, l̄)` with `W̄ = L^{-w̄} = V 2^a`, `l̄ = ε 2^b`.
For `(w, l)` take `W̄ ∈ [W, 2W]` and `l̄ ∈ (l/2, l]` (so `ε ≤ l̄ ≤ b`, the range of the first
estimate, and the radius `C_c'(l + Hξ) ≤ 2C_c'(l̄ + Hξ)`); then
`K(w̄) ∈ [2^{-3/2} K(w), K(w)]`, so the interval `q` of the `K(w)`-grid meets at most `4`
intervals `q̄` of the `K(w̄)`-grid, and `D_*(w̄, l̄) ≤ 2 D_*(w, l)`.
(ii) *Nets.*  For an interval `q̄`, the admissible paths (`‖e(0)‖ ≤ C_c' Hη`, Lipschitz
`C_c' η`) restricted to it have a net at precision `Hξ` of `exp(C F log N)` members, each itself
admissible (round `e(q̄K̄)` at step `Hξ` in the ball of radius `C_c' η(H + L_J)`:
`(C L^θ)^3` classes; increments by `lip_path_net` with `λ = C_c' η`, length `K̄`,
`(2m'+1)^{3(m'+1)}` classes, `m' = ⌈4 C_c' K̄η/(Hξ)⌉ ≤ 4 C_c' F`); one representative per class.
`Θ t` = the triples `(q̄, k, ẽ)`, `|Θ t| ≤ N (L_J/K̄ + 1) e^{C F log N}`;
`A t θ = {(z_i, z_k, z_j) : j possible partner of i (marks) and multTest with (w̄, l̄, q̄, ẽ),
constant 2C_c' + 1}` (closed: `φ` continuous, compact window), `m t = ⌊D_*(w̄, l̄)/32⌋ + 1`.
If the counts of all `θ ∈ Θ t` are `< m t` then for `(w, l)` the count for `(q, k, e)` is
`≤ 4 (m t - 1) ≤ D_*(w̄, l̄)/8 ≤ D_*(w, l)` (the test with `e` implies the test with the
representative `ẽ` of `e` on `q̄`).  So `MultNetBad` gives a bad `(i, t)`.
(ii') *Probability.*  `μ{z_j : (z_i, z_k, z_j) ∈ A t θ} ≤ (1 + C_g) C K̄ W̄ (l̄ + Hξ)² min(U³,1)`
for all `z_i, z_k` by the first estimate (`first_estimate`, above) with constant `C_c + 2C_c' + 1` and
the window `[q̄K̄, q̄K̄ + min(K̄, L_J - q̄K̄)]`; `p t` is the maximum of this and `N^{-2}`, so
`N p t ≤ C L^{-0.005} D_*(w̄, l̄) + N^{-1}`.
(iii') *Arithmetic.*  With `binom(N, m) ≤ (eN/m)^m` (`choose_le_exp_div`), `m t ≥ D_*/32 ≥
L^{0.005} F/32`: `e N p t/m t ≤ y := C' L^{-0.005}`, and `2 |Θ t| N² ≤ y^{-m t/2}`
(`log |Θ t| ≤ C F log N = 42 C F log L ≪ m t log L`); take `x = y^{1/2}`.  Finally
`2 N |𝒯| x^{M+1} ≤ 2 N |𝒯| y^{ℳ/2} ≤ N^{-(D+2)} e^{-Bℳ}` since `ℳ ≥ L^{θ+1.4} ≥ L`
(`pathcount_net_exp`) and `log(1/y) ≥ 0.004 log L ≥ 2B + 1` for `N ≥ N₁`. -/
theorem mult_net_family : MultNetFamilyStatement := by
  sorry

/-- rev3 L1847-1868 (B.5.10).  Proof: `mult_net_start_of_family mult_net_family`. -/
theorem mult_net_start : MultNetStartStatement :=
  mult_net_start_of_family mult_net_family

/-- rev3 L1847-1868 (B.5.10).  Proof (the paper's, "condition on `z_i` and use the deletion
argument of Lemma `delete` for all centres and intervals at once"): the union over the starts and
`eq:transfer` (`mult_net_of_start`) reduce to a fixed start under a product law
(`MultNetStartStatement`); there the deletion argument (`multNet_delete`: greedy disjoint groups,
conditioning on `z_i` and the centres, union bound) is applied to the finite test family of
`mult_net_family` (dyadic tests, nets of representative paths, the first estimate). -/
theorem mult_net : MultNetStatement :=
  mult_net_of_start mult_net_start

end CoulombCutoff
