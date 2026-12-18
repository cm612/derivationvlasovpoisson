module

public import CoulombCutoff.Long.S5Paths.SlowPartners
public import CoulombCutoff.Long.S5Paths.Exponents
public import CoulombCutoff.Long.S5Paths.SecondEstimateAux
public import CoulombCutoff.Long.S5Paths.MultNetAux
public import CoulombCutoff.Long.S5Paths.MultArithAux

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
* `mult_net_family` (proved from `FirstEstimateStatement`): the finite test family
  (`MultNetFamilyStatement`): dyadic tests `(w̄, l̄)` (`multNet_dyadic`, `multNet_K_ratio`), nets
  of representative paths at precision `Hξ` (`multNet_path_net`), closed tests
  (`multNet_isClosed_test`), the probability of a test by the first estimate, the cover
  (`multNet_window_card`, `multNet_radius`, `multNet_Dstar_le`, `multNet_count_real`); the
  arithmetic of the exponents is `multNet_arith` (`MultNetArithStatement`, proved from the
  elementary inequalities of `MultArithAux.lean`).

Differs from the paper: the net of representatives is internal to `MultNetStatement` (it is stated
for every admissible path, which is implied by the net statement at a doubled radius); the window of
the smaller interval in the test is `[qK, qK + min(K, L_J - qK)]` (the form of
`FirstEstimateStatement`).

The first estimate (`FirstEstimateStatement`, `first_estimate`, rev3 L1833-1853) is stated here
(moved from `ThirdParticle.lean`, orchestrator, DEVLOG 2026-12-18) so that `mult_net_family` can
use it.  It is proved (`first_estimate_of_tube`) from `PathtubeWinStatement` (`pathtube_win`: the
mesh argument of `eq:pathtube` on the window `[s₀, s₀ + L_k]` of the smaller interval, relative
speed `O(W)`, velocity ball of radius `O(U)` about the reference velocity of `i`, bound
`C (l + L_k W) l² min(U³, 1)`, proved as `pathtube_bound`) and `l_add_Hxi_le_KW`.

Main declarations: `FirstEstimateStatement`, `PathtubeWinStatement`, `pathtube_win`,
`first_estimate_of_tube`, `first_estimate`, `multTest`, `MultDetStatement`, `mult_det`,
`MultNetStatement`, `mult_net`, `multNetPartners`, `MultNetBad`, `MultNetStartStatement`, `mult_net_of_start`,
`MultNetFamilyStatement`, `mult_net_start_of_family`, `multNet_norm_le_two`, `multNet_path_net`,
`multNet_isClosed_test`, `multNet_K_ratio`, `multNet_dyadic`, `MultNetArithStatement`,
`multNet_arith`, `multNet_Dstar_le`, `multNet_window_card`, `multNet_radius`,
`multNet_count_real`, `mult_net_family`, `mult_net_start`.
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

/-- **The path tube on a sub-window with a separate velocity ball** (rev3 L1842-1853, the mesh
argument of `eq:pathtube` used for the first estimate; B.5.10): for `Cp ≥ 1` there is `C` such
that for a start `t₀ ∈ [0, T]`, a window `[s₀, s₀ + L_k]` (elapsed time, `t₀ + s₀ + L_k ≤ T`), a
speed `W ≥ η`, `U, l > 0`, marks `z_i, z` and a `Cp η`-Lipschitz path `e`,
`μ_{t₀}{z' : d(z', z_i) ≤ Cp U, d(z', z) ≤ Cp W, min_{s} |x_s(z') - x_s(z) - e(s)| ≤ l}
≤ C (l + L_k W) l² min(U³, 1)`.  Differs from `eq:pathtube`: the window does not start at `0`,
`e(0)` is free, and the velocity ball has radius `O(U)` about the velocity of `z_i` (rev3 L1850-1852:
"the relative speed `O(W)` but the velocity ball of radius `CU` about the reference velocity of
`i`"); the count of mesh points gives `(l + L_k W)` in place of `H W`. -/
def PathtubeWinStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cp : ℝ, 1 ≤ Cp → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε →
    ∀ t₀ ∈ Set.Icc (0 : ℝ) T, ∀ s₀ Lk Wsp U l : ℝ, 0 ≤ s₀ → 0 ≤ Lk → t₀ + s₀ + Lk ≤ T →
      etaScale β N ≤ Wsp → 0 < U → 0 < l →
    ∀ zi z : Phase, ∀ e : ℝ → Pos, (∀ s s', ‖e s - e s'‖ ≤ Cp * etaScale β N * |s - s'|) →
      vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t₀
          {z' | phaseDist z' zi ≤ Cp * U ∧ phaseDist z' z ≤ Cp * Wsp ∧
            ∃ s ∈ Set.Icc s₀ (s₀ + Lk), ‖refPos φ t₀ s z' - refPos φ t₀ s z - e s‖ ≤ l} ≤
        ENNReal.ofReal (C * (l + Lk * Wsp) * l ^ 2 * min (U ^ 3) 1)

/-- rev3 L1842-1853 (B.5.10), as `pathtube_bound`: relative speeds `≤ Lip Cp W` (flow Lipschitz,
`pathAux_relpos_le`), a mesh of step `l/(K W)`, `K = Lip Cp + Cp`, on `[s₀, s₀ + L_k]`
(`≤ L_k K W/l + 2` points); at each mesh point the event lies in a box `|x_s(z') - y| ≤ 2l`,
`|v_s(z') - v_s(z_i)| ≤ Lip Cp U` (`pathAux_relvel_le`), whose `μ_{t₀}`-mass is
`≲ l³ min(U³, 1)` (`pathAux_box_le`, `pathtube_box_const`). -/
theorem pathtube_win : PathtubeWinStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Cp hCp
  obtain ⟨G, R, Lip, hG0, hR0, hLip0, hcon⟩ := pathAux_consts hP
  set c₃ : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hc₃
  set K : ℝ := Lip * Cp + Cp with hK
  set K₁ : ℝ := 8 * c₃ * (c₃ * G * (Lip * Cp) ^ 3 + R) with hK₁
  have hc₃0 : 0 ≤ c₃ := ENNReal.toReal_nonneg
  have hCp0 : 0 < Cp := by linarith
  have hK1 : Cp ≤ K := by nlinarith [mul_nonneg hLip0 hCp0.le]
  have hK0 : 0 < K := by linarith
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨K₁ * (K + 2), ?_⟩
  intro f φ N Kε hS t₀ ht₀ s₀ Lk Wsp U l hs₀ hLk hTJ hη hU hl zi z e heL
  obtain ⟨hGd, hRd, hLipf⟩ := hcon f φ N Kε hS
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hN2 : 2 ≤ N := hS.two_le
  have hη0 : 0 < etaScale β N := by
    rw [etaScale_eq β (by omega)]
    exact Real.rpow_pos_of_pos (by linarith [one_lt_lScale hN2]) _
  have hWpos : 0 < Wsp := lt_of_lt_of_le hη0 hη
  set δ : ℝ := l / (K * Wsp) with hδ
  have hδ0 : 0 < δ := by positivity
  have hKWδ : K * Wsp * δ = l := by rw [hδ]; field_simp
  set m : ℕ := ⌈Lk / δ⌉₊ with hm
  have hTJ' : t₀ + (s₀ + Lk) ≤ T := by linarith
  have hmesh : ∀ k : ℕ, (k : ℝ) * δ ≤ Lk → t₀ + (s₀ + (k : ℝ) * δ) ∈ Set.Icc (0 : ℝ) T :=
    fun k hk => ⟨by have := ht₀.1; have : 0 ≤ (k : ℝ) * δ := by positivity
                    linarith, by linarith⟩
  -- the event is covered by the mesh sets
  set E : Set Phase := {z' | phaseDist z' zi ≤ Cp * U ∧ phaseDist z' z ≤ Cp * Wsp ∧
    ∃ s ∈ Set.Icc s₀ (s₀ + Lk), ‖refPos φ t₀ s z' - refPos φ t₀ s z - e s‖ ≤ l} with hE
  set Ek : ℕ → Set Phase := fun k => {z' | (k : ℝ) * δ ≤ Lk ∧
      ‖refPos φ t₀ (s₀ + k * δ) z' - (refPos φ t₀ (s₀ + k * δ) z + e (s₀ + k * δ))‖ ≤ 2 * l ∧
      ‖refVel φ t₀ (s₀ + k * δ) z' - refVel φ t₀ (s₀ + k * δ) zi‖ ≤ Lip * Cp * U} with hEk
  have hcover : E ⊆ ⋃ k ∈ Finset.range (m + 1), Ek k := by
    rintro z' ⟨hdi, hd, s, hs, hz'⟩
    have hss0 : 0 ≤ s - s₀ := by linarith [hs.1]
    set k : ℕ := ⌊(s - s₀) / δ⌋₊ with hk
    have hk1 : (k : ℝ) * δ ≤ s - s₀ := by
      have := Nat.floor_le (div_nonneg hss0 hδ0.le)
      rw [le_div_iff₀ hδ0] at this; exact this
    have hk2 : s - s₀ - (k : ℝ) * δ ≤ δ := by
      have := Nat.lt_floor_add_one ((s - s₀) / δ)
      rw [div_lt_iff₀ hδ0] at this; nlinarith
    have hkm : k ≤ m :=
      (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hs.2] : s - s₀ ≤ Lk)
        hδ0.le)).trans (Nat.floor_le_ceil _)
    have hkLk : (k : ℝ) * δ ≤ Lk := by linarith [hs.2]
    have hk0 : 0 ≤ (k : ℝ) * δ := by positivity
    have hk01 : s₀ + (k : ℝ) * δ ∈ Set.Icc (0 : ℝ) (s₀ + Lk) := ⟨by linarith, by linarith⟩
    have hs01 : s ∈ Set.Icc (0 : ℝ) (s₀ + Lk) := ⟨by linarith [hs.1], hs.2⟩
    have hd' : phaseDist z z' ≤ Cp * Wsp := by rw [multAux_dist_comm]; exact hd
    have hdi' : phaseDist zi z' ≤ Cp * U := by rw [multAux_dist_comm]; exact hdi
    have hrel := pathAux_relpos_le hS.char ht₀.1 hTJ' hLipf hd' hk01 hs01 hLip0
    have hv := pathAux_relvel_le (φ := φ) ht₀.1 hTJ' hLipf hdi' hk01 hLip0
    have hss : ‖s - (s₀ + (k : ℝ) * δ)‖ ≤ δ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    have hee : ‖e s - e (s₀ + (k : ℝ) * δ)‖ ≤ Cp * Wsp * δ := by
      refine (heL s (s₀ + (k : ℝ) * δ)).trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left hη hCp0.le)
        (by rwa [Real.norm_eq_abs] at hss) (abs_nonneg _) (by positivity)
    have hsum : Lip * (Cp * Wsp) * δ + Cp * Wsp * δ = l := by rw [← hKWδ, hK]; ring
    rw [Set.mem_iUnion₂]
    refine ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hkm), hkLk, ?_, ?_⟩
    · have hrel' : ‖(refPos φ t₀ s z' - refPos φ t₀ s z) -
          (refPos φ t₀ (s₀ + (k : ℝ) * δ) z' - refPos φ t₀ (s₀ + (k : ℝ) * δ) z)‖ ≤
          Lip * (Cp * Wsp) * δ := hrel.trans (mul_le_mul_of_nonneg_left hss (by positivity))
      have hid : refPos φ t₀ (s₀ + (k : ℝ) * δ) z' -
          (refPos φ t₀ (s₀ + (k : ℝ) * δ) z + e (s₀ + (k : ℝ) * δ)) =
          (refPos φ t₀ s z' - refPos φ t₀ s z - e s) -
            ((refPos φ t₀ s z' - refPos φ t₀ s z) -
              (refPos φ t₀ (s₀ + (k : ℝ) * δ) z' - refPos φ t₀ (s₀ + (k : ℝ) * δ) z)) +
            (e s - e (s₀ + (k : ℝ) * δ)) := by abel
      show ‖refPos φ t₀ (s₀ + (k : ℝ) * δ) z' -
          (refPos φ t₀ (s₀ + (k : ℝ) * δ) z + e (s₀ + (k : ℝ) * δ))‖ ≤ 2 * l
      rw [hid]
      refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) hee).trans ?_)
      linarith
    · show ‖refVel φ t₀ (s₀ + (k : ℝ) * δ) z' - refVel φ t₀ (s₀ + (k : ℝ) * δ) zi‖ ≤ Lip * Cp * U
      rw [mul_assoc]; exact hv
  have hterm : ∀ k ∈ Finset.range (m + 1),
      vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t₀ (Ek k) ≤
        ENNReal.ofReal (K₁ * l ^ 3 * min (U ^ 3) 1) := by
    intro k _
    by_cases hk : (k : ℝ) * δ ≤ Lk
    · have hbox := pathAux_box_le (ι := initialReference ϕ Cg W fin N) hω' hS.sol hS.char
        (g := referenceDensity ϕ Cg W fin φ N) (fun t z => rfl) hGd hRd (t₀ := t₀)
        (s := s₀ + (k : ℝ) * δ) (hmesh k hk)
        (refPos φ t₀ (s₀ + (k : ℝ) * δ) z + e (s₀ + (k : ℝ) * δ))
        (refVel φ t₀ (s₀ + (k : ℝ) * δ) zi) (r := 2 * l) (ρ := Lip * Cp * U) (by positivity)
        (by positivity)
      refine (measure_mono ?_).trans (hbox.trans (pathtube_box_const hG0 hR0 hLip0 hCp hU hl))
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
  have hm1 : (m : ℝ) < Lk / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hLk hδ0.le)
  have hm2 : (m : ℝ) * δ < Lk + δ := by
    have := mul_lt_mul_of_pos_right hm1 hδ0
    rwa [add_mul, div_mul_cancel₀ _ hδ0.ne', one_mul] at this
  have hm3 : ((m : ℝ) + 1) * l ≤ (K + 2) * (l + Lk * Wsp) := by
    have h4 := mul_lt_mul_of_pos_right hm2 (mul_pos hK0 hWpos)
    have e1 : (m : ℝ) * δ * (K * Wsp) = m * l := by rw [← hKWδ]; ring
    have e2 : (Lk + δ) * (K * Wsp) = Lk * (K * Wsp) + l := by rw [← hKWδ]; ring
    rw [e1, e2] at h4
    have h5 := mul_nonneg hK0.le hl.le
    have h6 := mul_nonneg hLk hWpos.le
    nlinarith
  have hM0 : 0 ≤ min (U ^ 3) 1 := le_min (by positivity) zero_le_one
  calc ((m : ℝ) + 1) * (K₁ * l ^ 3 * min (U ^ 3) 1)
      = K₁ * min (U ^ 3) 1 * l ^ 2 * (((m : ℝ) + 1) * l) := by ring
    _ ≤ K₁ * min (U ^ 3) 1 * l ^ 2 * ((K + 2) * (l + Lk * Wsp)) :=
        mul_le_mul_of_nonneg_left hm3 (by positivity)
    _ = _ := by ring

/-- rev3 L1833-1853 (B.5.10): the first estimate from the path tube on the window of the smaller
interval (`pathtube_win` with `Cp = C_c`, `W = L^{-w} ≥ η`, radius `l' = C_c(l + Hξ)`):
`(l' + L_k W) l'² ≤ (2C_c + 1) C_c² K W (l + Hξ)²` by `l + Hξ ≤ 2KW` (`l_add_Hxi_le_KW`) and
`L_k ≤ K`. -/
theorem first_estimate_of_tube (htube : PathtubeWinStatement) : FirstEstimateStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc hΔ hCc
  obtain ⟨Ct, hCt⟩ := htube ω T β c C₀ κ χ W n fin ϕ Cg hP Cc hCc
  have hT := hP.T_pos
  refine ⟨max Ct 0 * Cc ^ 2 * (2 * Cc + 1), ?_⟩
  intro f φ N Kε hS U H a LJ hsc _ w l hVw hεl hlb zi zk ee _ heeL s₀ Lk hs₀ hLk hLkK hs₀L
  have hN2 : 2 ≤ N := hS.two_le
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, hU0, -⟩ := scale_exponents hr hN2 hsc
  obtain ⟨ha0, haLJ⟩ := secAux_scale_basic hsc hH0 hΔ hT
  obtain ⟨-, hηW, hξ0, -⟩ := multAux_scales hP.β_mem hN2 hsc hVw
  obtain ⟨hK0, -, -⟩ := secAux_scale_KW hP.β_mem hN2 hsc hVw
  have hlK := l_add_Hxi_le_KW (w := w) hP.β_mem hN2 hsc hlb
  have hL0 : 0 < lScale N := by linarith [one_lt_lScale hN2]
  have hW0 : 0 < lScale N ^ (-w) := Real.rpow_pos_of_pos hL0 _
  have hε0 : 0 < cutoffScale β N := by
    unfold cutoffScale
    exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hl0 : 0 < l := lt_of_lt_of_le hε0 hεl
  have hHξ : 0 < H * (rangeOf β).xi β N H U := mul_pos hH0 hξ0
  have hl' : 0 < Cc * (l + H * (rangeOf β).xi β N H U) := mul_pos (by linarith) (by linarith)
  have hbd := hCt f φ N Kε hS a ⟨ha0, by linarith⟩ s₀ Lk (lScale N ^ (-w)) U
    (Cc * (l + H * (rangeOf β).xi β N H U)) hs₀ hLk (by linarith) hηW hU0 hl' zi zk ee heeL
  refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
  show Ct * (Cc * (l + H * (rangeOf β).xi β N H U) + Lk * lScale N ^ (-w)) *
      (Cc * (l + H * (rangeOf β).xi β N H U)) ^ 2 * min (U ^ 3) 1 ≤
    max Ct 0 * Cc ^ 2 * (2 * Cc + 1) * (rangeOf β).Ksc N H U w * lScale N ^ (-w) *
      (l + H * (rangeOf β).xi β N H U) ^ 2 * min (U ^ 3) 1
  have hM0 : 0 ≤ min (U ^ 3) 1 := le_min (by positivity) zero_le_one
  have hX0 : 0 ≤ Cc * (l + H * (rangeOf β).xi β N H U) + Lk * lScale N ^ (-w) :=
    add_nonneg hl'.le (mul_nonneg hLk hW0.le)
  have hsum : Cc * (l + H * (rangeOf β).xi β N H U) + Lk * lScale N ^ (-w) ≤
      (2 * Cc + 1) * ((rangeOf β).Ksc N H U w * lScale N ^ (-w)) := by
    have h1 := mul_le_mul_of_nonneg_left hlK (by linarith : (0 : ℝ) ≤ Cc)
    have h2 := mul_le_mul_of_nonneg_right hLkK hW0.le
    linarith
  have hY0 : 0 ≤ (Cc * (l + H * (rangeOf β).xi β N H U)) ^ 2 * min (U ^ 3) 1 :=
    mul_nonneg (sq_nonneg _) hM0
  calc Ct * (Cc * (l + H * (rangeOf β).xi β N H U) + Lk * lScale N ^ (-w)) *
        (Cc * (l + H * (rangeOf β).xi β N H U)) ^ 2 * min (U ^ 3) 1
      = Ct * ((Cc * (l + H * (rangeOf β).xi β N H U) + Lk * lScale N ^ (-w)) *
        ((Cc * (l + H * (rangeOf β).xi β N H U)) ^ 2 * min (U ^ 3) 1)) := by ring
    _ ≤ max Ct 0 * ((Cc * (l + H * (rangeOf β).xi β N H U) + Lk * lScale N ^ (-w)) *
        ((Cc * (l + H * (rangeOf β).xi β N H U)) ^ 2 * min (U ^ 3) 1)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hX0 hY0)
    _ ≤ max Ct 0 * ((2 * Cc + 1) * ((rangeOf β).Ksc N H U w * lScale N ^ (-w)) *
        ((Cc * (l + H * (rangeOf β).xi β N H U)) ^ 2 * min (U ^ 3) 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum hY0) (le_max_right _ _)
    _ = _ := by ring

/-- rev3 L1833-1853 (B.5.10).  Proof: `first_estimate_of_tube pathtube_win` (the mesh argument of
`eq:pathtube` with relative speed `O(W)` and the velocity ball of radius `O(U)` about the reference
velocity of `i`; `l + Hξ ≲ KW` is `l_add_Hxi_le_KW`). -/
theorem first_estimate : FirstEstimateStatement :=
  first_estimate_of_tube pathtube_win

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

/-! ### Ingredients of the test family: nets of paths, closed tests, dyadic grids -/

/-- Coordinates within `g` give norm `≤ 2g` in `ℝ³` (copy of `norm_le_two_of_coord`,
`PathcountAux.lean`, which is downstream of this file). -/
theorem multNet_norm_le_two {v : Pos} {g : ℝ} (hg : 0 ≤ g) (hv : ∀ c : Fin 3, |v c| ≤ g) :
    ‖v‖ ≤ 2 * g := by
  rw [EuclideanSpace.norm_eq]
  have hs : ∑ c : Fin 3, ‖v.ofLp c‖ ^ 2 ≤ (2 * g) ^ 2 := by
    have hc : ∀ c : Fin 3, ‖v.ofLp c‖ ^ 2 ≤ g ^ 2 := fun c => by
      rw [Real.norm_eq_abs, sq_abs]
      have := hv c
      nlinarith [abs_nonneg (v c), sq_abs (v c)]
    calc ∑ c : Fin 3, ‖v.ofLp c‖ ^ 2 ≤ ∑ _c : Fin 3, g ^ 2 := Finset.sum_le_sum fun c _ => hc c
      _ = 3 * g ^ 2 := by simp
      _ ≤ (2 * g) ^ 2 := by nlinarith [sq_nonneg g]
  calc √(∑ c : Fin 3, ‖v.ofLp c‖ ^ 2) ≤ √((2 * g) ^ 2) := Real.sqrt_le_sqrt hs
    _ = 2 * g := Real.sqrt_sq (by linarith)

/-- **A net of paths on a window** (rev3 L1847-1852, as `lip_path_net`): the paths of a class
`P` that are `λ`-Lipschitz and bounded by `R` on `[s₀, s₀ + L_k]` have a net at precision `4g` on
the window with at most `(2⌈R/g⌉ + 1)^{3(⌈λ L_k/g⌉ + 1)}` members, all in the class (sample at
step `g/λ`, round each coordinate at scale `g`, one member of `P` per class). -/
theorem multNet_path_net {lam g R s₀ Lk : ℝ} (hlam : 0 < lam) (hg : 0 < g) (hLk : 0 ≤ Lk)
    (P : (ℝ → Pos) → Prop)
    (hP : ∀ e, P e → (∀ s s', ‖e s - e s'‖ ≤ lam * |s - s'|) ∧
      ∀ s ∈ Set.Icc s₀ (s₀ + Lk), ‖e s‖ ≤ R) :
    ∃ F : Finset (ℝ → Pos),
      (F.card : ℝ) ≤ (2 * (⌈R / g⌉₊ : ℝ) + 1) ^ (3 * (⌈lam * Lk / g⌉₊ + 1)) ∧
      (∀ e' ∈ F, P e') ∧
      ∀ e, P e → ∃ e' ∈ F, ∀ s ∈ Set.Icc s₀ (s₀ + Lk), ‖e s - e' s‖ ≤ 4 * g := by
  set m : ℕ := ⌈lam * Lk / g⌉₊ with hm
  set M : ℕ := ⌈R / g⌉₊ with hM
  set τ : ℝ := g / lam with hτ
  have hτ0 : 0 < τ := div_pos hg hlam
  have hlτ : lam * τ = g := by rw [hτ]; field_simp
  set smp : Fin (m + 1) → ℝ := fun k => s₀ + min ((k : ℕ) * τ) Lk with hsmp
  set rnd : (ℝ → Pos) → (Fin (m + 1) → Fin 3 → ℤ) := fun e k c => ⌊(e (smp k)) c / g⌋ with hrnd
  set S : Finset (Fin (m + 1) → Fin 3 → ℤ) :=
    Fintype.piFinset (fun _ => Fintype.piFinset (fun _ => Finset.Icc (-(M : ℤ)) M)) with hS
  set S' := S.filter (fun d => ∃ e, P e ∧ rnd e = d) with hS'
  set pick : (Fin (m + 1) → Fin 3 → ℤ) → (ℝ → Pos) := fun d =>
    if h : ∃ e, P e ∧ rnd e = d then Classical.choose h else fun _ => 0 with hpick
  refine ⟨S'.image pick, ?_, fun e' he' => ?_, ?_⟩
  · have hS : S.card = (2 * M + 1) ^ (3 * (m + 1)) := by
      rw [hS, Fintype.card_piFinset]
      simp only [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
      rw [this, ← pow_mul]
    have h1 : ((S'.image pick).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
    rw [hS] at h1; push_cast at h1; exact h1
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he'
    have h := (Finset.mem_filter.1 hd).2
    simp only [hpick, h, dite_true]
    exact (Classical.choose_spec h).1
  · intro e hPe
    obtain ⟨hel, hbd⟩ := hP e hPe
    have hsmp0 : ∀ k, smp k ∈ Set.Icc s₀ (s₀ + Lk) := fun k =>
      ⟨le_add_of_nonneg_right (le_min (by positivity) hLk), by
        have := min_le_right ((k : ℕ) * τ) Lk; simp only [hsmp]; linarith⟩
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hbd _ (hsmp0 0))
    have hmem : rnd e ∈ S := by
      rw [hS, Fintype.mem_piFinset]
      intro k
      rw [Fintype.mem_piFinset]
      intro c
      rw [Finset.mem_Icc]
      have hb : |(e (smp k)) c| ≤ M * g := by
        have h1 : |(e (smp k)) c| ≤ ‖e (smp k)‖ := by
          have := PiLp.norm_apply_le (e (smp k)) c
          rwa [Real.norm_eq_abs] at this
        have h3 : R ≤ M * g := by
          have := Nat.le_ceil (R / g)
          rw [div_le_iff₀ hg] at this; rw [hM]; linarith
        linarith [hbd _ (hsmp0 k)]
      have hb' : |(e (smp k)) c / g| ≤ M := by
        rw [abs_div, abs_of_pos hg, div_le_iff₀ hg]; exact hb
      constructor
      · show -(M : ℤ) ≤ ⌊(e (smp k)) c / g⌋
        exact Int.le_floor.2 (by push_cast; linarith [neg_abs_le ((e (smp k)) c / g)])
      · show ⌊(e (smp k)) c / g⌋ ≤ (M : ℤ)
        have := Int.floor_mono ((le_abs_self ((e (smp k)) c / g)).trans hb')
        rwa [Int.floor_natCast] at this
    have hex : ∃ e', P e' ∧ rnd e' = rnd e := ⟨e, hPe, rfl⟩
    refine ⟨pick (rnd e), Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem, hex⟩), ?_⟩
    have hpe : pick (rnd e) = Classical.choose hex := by simp only [hpick, hex, dite_true]
    obtain ⟨hPe', hrr⟩ := Classical.choose_spec hex
    have hel' := (hP _ hPe').1
    rw [hpe]
    set e' := Classical.choose hex with he'
    intro s hs
    have hs0 : 0 ≤ s - s₀ := by linarith [hs.1]
    set k : ℕ := ⌊(s - s₀) / τ⌋₊ with hk
    have hk1 : (k : ℝ) * τ ≤ s - s₀ := by
      have := Nat.floor_le (div_nonneg hs0 hτ0.le)
      rw [le_div_iff₀ hτ0] at this; exact this
    have hk2 : s - s₀ - (k : ℝ) * τ < τ := by
      have := Nat.lt_floor_add_one ((s - s₀) / τ)
      rw [div_lt_iff₀ hτ0] at this; nlinarith
    have hkm : k ≤ m := by
      have h1 : (s - s₀) / τ ≤ lam * Lk / g := by
        rw [hτ, div_div_eq_mul_div, div_le_div_iff_of_pos_right hg]
        have : s - s₀ ≤ Lk := by linarith [hs.2]
        exact (mul_le_mul_of_nonneg_right this hlam.le).trans_eq (mul_comm _ _)
      exact (Nat.floor_mono h1).trans (Nat.floor_le_ceil _)
    set kk : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hkm⟩ with hkk
    have hsk : smp kk = s₀ + (k : ℝ) * τ := by
      simp only [hsmp, hkk]
      rw [min_eq_left (hk1.trans (by linarith [hs.2]))]
    have hd1 : ‖e s - e (smp kk)‖ ≤ g := by
      refine (hel _ _).trans ?_
      rw [hsk, abs_of_nonneg (by linarith), ← hlτ]
      exact mul_le_mul_of_nonneg_left (by linarith) hlam.le
    have hd2 : ‖e' (smp kk) - e' s‖ ≤ g := by
      refine (hel' _ _).trans ?_
      rw [hsk, abs_sub_comm, abs_of_nonneg (by linarith), ← hlτ]
      exact mul_le_mul_of_nonneg_left (by linarith) hlam.le
    have hd3 : ‖e (smp kk) - e' (smp kk)‖ ≤ 2 * g := by
      refine multNet_norm_le_two hg.le fun c => ?_
      have hfl : ⌊(e' (smp kk)) c / g⌋ = ⌊(e (smp kk)) c / g⌋ := congrFun (congrFun hrr kk) c
      have := Int.abs_sub_lt_one_of_floor_eq_floor hfl.symm
      rw [← sub_div, abs_div, abs_of_pos hg, div_lt_one hg] at this
      rw [PiLp.sub_apply]; exact this.le
    calc ‖e s - e' s‖ = ‖(e s - e (smp kk)) + (e (smp kk) - e' (smp kk)) + (e' (smp kk) - e' s)‖ := by
          congr 1; abel
      _ ≤ ‖e s - e (smp kk)‖ + ‖e (smp kk) - e' (smp kk)‖ + ‖e' (smp kk) - e' s‖ :=
          norm_add₃_le
      _ ≤ g + 2 * g + g := by linarith
      _ = 4 * g := by ring

/-- The reference test `multTest` is a closed relation of `(z_i, z_k, z_j)` for a continuous path
`e` (continuity of the flow, compactness of the window). -/
theorem multNet_isClosed_test {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hω : ω = 1 ∨ ω = -1) (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    (β : ℝ) (N : ℕ) (Cc U H a LJ w l : ℝ) (q : ℕ) {e : ℝ → Pos} (he : Continuous e) :
    IsClosed {z : Phase × Phase × Phase |
      multTest φ β N Cc U H a LJ w l q e z.1 z.2.1 z.2.2} := by
  have hc := IsVlasovCharacteristic.continuous hω hf hφ
  set s₁ : ℝ := (q : ℝ) * (rangeOf β).Ksc N H U w with hs₁
  set s₂ : ℝ := (q : ℝ) * (rangeOf β).Ksc N H U w +
    min ((rangeOf β).Ksc N H U w) (LJ - q * (rangeOf β).Ksc N H U w) with hs₂
  have hcont : Continuous (fun p : Set.Icc s₁ s₂ × (Phase × Phase × Phase) =>
      ‖refPos φ a p.1 p.2.2.2 - refPos φ a p.1 p.2.2.1 - e p.1‖) := by
    unfold refPos
    have h1 : Continuous (fun p : Set.Icc s₁ s₂ × (Phase × Phase × Phase) =>
        φ (a + (p.1 : ℝ)) a p.2.2.2) :=
      hc.comp (by fun_prop : Continuous fun p : Set.Icc s₁ s₂ × (Phase × Phase × Phase) =>
        (a + (p.1 : ℝ), a, p.2.2.2))
    have h2 : Continuous (fun p : Set.Icc s₁ s₂ × (Phase × Phase × Phase) =>
        φ (a + (p.1 : ℝ)) a p.2.2.1) :=
      hc.comp (by fun_prop : Continuous fun p : Set.Icc s₁ s₂ × (Phase × Phase × Phase) =>
        (a + (p.1 : ℝ), a, p.2.2.1))
    have h3 : Continuous (fun p : Set.Icc s₁ s₂ × (Phase × Phase × Phase) => e p.1) :=
      he.comp (continuous_subtypeVal.comp continuous_fst)
    exact (((continuous_fst.comp h1).sub (continuous_fst.comp h2)).sub h3).norm
  have hcl : IsClosed {p : Set.Icc s₁ s₂ × (Phase × Phase × Phase) |
      ‖refPos φ a p.1 p.2.2.2 - refPos φ a p.1 p.2.2.1 - e p.1‖ ≤
        Cc * (l + H * (rangeOf β).xi β N H U)} :=
    isClosed_le hcont continuous_const
  have hex : IsClosed {z : Phase × Phase × Phase | ∃ s ∈ Set.Icc s₁ s₂,
      ‖refPos φ a s z.2.2 - refPos φ a s z.2.1 - e s‖ ≤
        Cc * (l + H * (rangeOf β).xi β N H U)} := by
    have := (isClosedMap_snd_of_compactSpace (X := Set.Icc s₁ s₂)
      (Y := Phase × Phase × Phase)) _ hcl
    convert this using 1
    ext z
    constructor
    · rintro ⟨s, hs, h⟩
      exact ⟨(⟨s, hs⟩, z), h, rfl⟩
    · rintro ⟨⟨⟨s, hs⟩, z'⟩, h, rfl⟩
      exact ⟨s, hs, h⟩
  have hd1 : Continuous (fun z : Phase × Phase × Phase => phaseDist z.2.2 z.1) := by
    unfold phaseDist; fun_prop
  have hd2 : Continuous (fun z : Phase × Phase × Phase => phaseDist z.2.2 z.2.1) := by
    unfold phaseDist; fun_prop
  have : {z : Phase × Phase × Phase | multTest φ β N Cc U H a LJ w l q e z.1 z.2.1 z.2.2} =
      {z | phaseDist z.2.2 z.1 ≤ Cc * U} ∩ ({z | phaseDist z.2.2 z.2.1 ≤ Cc * lScale N ^ (-w)} ∩
        {z : Phase × Phase × Phase | ∃ s ∈ Set.Icc s₁ s₂,
          ‖refPos φ a s z.2.2 - refPos φ a s z.2.1 - e s‖ ≤
            Cc * (l + H * (rangeOf β).xi β N H U)}) := by
    ext z; simp only [multTest, Set.mem_ofPred_eq, Set.mem_inter_iff, hs₁, hs₂]
  rw [this]
  exact (isClosed_le hd1 continuous_const).inter ((isClosed_le hd2 continuous_const).inter hex)

/-- **The grid speeds** (rev3 L1814-1832): if `W̄ = L^{-w̄} ∈ [W, 2W]`, `W = L^{-w}`, then
`K(w̄) ≤ K(w) ≤ 3 K(w̄)` (`γ_1` changes by `3(max(w,0) - max(w̄,0))/2 ∈ [0, (3/2) log_L 2]`). -/
theorem multNet_K_ratio {r : PathRange} {N : ℕ} (hN : 2 ≤ N) {H U w w' : ℝ}
    (h1 : lScale N ^ (-w) ≤ lScale N ^ (-w')) (h2 : lScale N ^ (-w') ≤ 2 * lScale N ^ (-w)) :
    r.Ksc N H U w' ≤ r.Ksc N H U w ∧ r.Ksc N H U w ≤ 3 * r.Ksc N H U w' := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hww : w' ≤ w := by
    have := (Real.rpow_le_rpow_left_iff hL).1 h1; linarith
  have hd : lScale N ^ (w - w') ≤ 2 := by
    have : lScale N ^ (w - w') = lScale N ^ (-w') / lScale N ^ (-w) := by
      rw [← Real.rpow_sub hL0]; ring_nf
    rw [this, div_le_iff₀ (Real.rpow_pos_of_pos hL0 _)]; exact h2
  have hm1 : max w' 0 ≤ max w 0 := max_le_max hww le_rfl
  have hm2 : max w 0 - max w' 0 ≤ w - w' := by
    rcases le_total w 0 with h | h
    · rw [max_eq_right h, max_eq_right (hww.trans h)]; linarith
    · rw [max_eq_left h]
      rcases le_total w' 0 with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']
  unfold PathRange.Ksc PathRange.gamma1
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
  · have hsplit : lScale N ^ (-((r.eV + r.theta N H U - hExpo N H - 3 * max w 0) / 2)) =
        lScale N ^ ((3 / 2) * (max w 0 - max w' 0)) *
          lScale N ^ (-((r.eV + r.theta N H U - hExpo N H - 3 * max w' 0) / 2)) := by
      rw [← Real.rpow_add hL0]; ring_nf
    rw [hsplit]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hL0 _).le
    calc lScale N ^ ((3 / 2) * (max w 0 - max w' 0)) ≤ lScale N ^ ((3 / 2) * (w - w')) :=
          Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
      _ = (lScale N ^ (w - w')) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_mul hL0.le]; ring_nf
      _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_pos_of_pos hL0 _).le hd (by norm_num)
      _ ≤ 3 := by
          have h8 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = 8 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          have hpos : 0 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
          nlinarith [h8, hpos]

/-- Dyadic multiple: for `0 < V ≤ W` there is `a` with `W ≤ V 2^a ≤ 2W`. -/
theorem multNet_dyadic {V W : ℝ} (hV : 0 < V) (hVW : V ≤ W) :
    ∃ a : ℕ, W ≤ V * 2 ^ a ∧ V * 2 ^ a ≤ 2 * W := by
  have h1 : 1 ≤ W / V := by rw [le_div_iff₀ hV]; linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, ?_, ?_⟩
  · rw [div_lt_iff₀ hV] at hn2; linarith
  · rw [le_div_iff₀ hV] at hn1; rw [pow_succ]; linarith

/-- **The exponents of the test family** (rev3 L1814-1868; B.5.12): for `β ∈ [1/2, 14/25]` and
the constants, for `N` large and every path scale, with `x = L^{-1/500}`, `M = ⌊C_c ℳ⌋`:
(1) `2 N · N² · x^{M+1} ≤ N^{-(D+2)} e^{-Bℳ}`;
(2) `b < ε 2^N` (the dyadic radii `ε 2^b ≤ b` have `b < N`);
(3) if `W = L^{-w} ≥ V`, `l ≥ ε` and `D_*(w, l) < N` then `2W < V 2^N` (the dyadic speeds
`V 2^a ≤ 2W` have `a < N`);
(4) for every grid test `(w̄, l̄)` (`W̄ ≥ V`, `ε ≤ l̄ ≤ b`), with `K̄ = K(w̄)`,
`m = ⌊D_*(w̄, l̄)/64⌋ + 1`, `p = max(C_p K̄ W̄ (l̄ + Hξ)² min(U³,1), N^{-2})` and the test count
`Θ = (L_J/K̄ + 1) N (2⌈R/g⌉ + 1)^{3(⌈C_c' η K̄/g⌉ + 1)}` (`R = C_c' η (H + L_J)`, `g = Hξ/4`):
`2 Θ binom(N, m) N² p^m ≤ x^m`. -/
def MultNetArithStatement : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25) → ∀ T Cc Cc' D B Cp : ℝ, 0 < T → 1 ≤ Cc →
  1 ≤ Cc' → 0 < D → 0 < B → 0 ≤ Cp → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
  ∀ Δ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ →
    2 * (N : ℝ) * (N : ℝ) ^ 2 * (lScale N ^ (-(1 / 500 : ℝ))) ^
        (⌊Cc * (rangeOf β).Mcal N H U⌋₊ + 1) ≤
      (N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * (rangeOf β).Mcal N H U)) ∧
    (rangeOf β).bsc N < cutoffScale β N * 2 ^ N ∧
    (∀ w l : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) → cutoffScale β N ≤ l →
      (rangeOf β).Dstar β N H U w l < N → 2 * lScale N ^ (-w) < (rangeOf β).Vcut N H U * 2 ^ N) ∧
    ∀ w l : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) → cutoffScale β N ≤ l →
      l ≤ (rangeOf β).bsc N →
      2 * ((LJ / (rangeOf β).Ksc N H U w + 1) * N *
          (2 * (⌈Cc' * etaScale β N * (H + LJ) / (H * (rangeOf β).xi β N H U / 4)⌉₊ : ℝ) + 1) ^
            (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U w /
              (H * (rangeOf β).xi β N H U / 4)⌉₊ + 1))) *
        (N.choose (⌊(rangeOf β).Dstar β N H U w l / 64⌋₊ + 1) : ℝ) *
        ((N : ℝ) ^ 2 * (max (Cp * (rangeOf β).Ksc N H U w * lScale N ^ (-w) *
            (l + H * (rangeOf β).xi β N H U) ^ 2 * min (U ^ 3) 1) ((N : ℝ) ^ 2)⁻¹) ^
          (⌊(rangeOf β).Dstar β N H U w l / 64⌋₊ + 1)) ≤
        (lScale N ^ (-(1 / 500 : ℝ))) ^ (⌊(rangeOf β).Dstar β N H U w l / 64⌋₊ + 1)

/-- rev3 L1814-1868 (B.5.12): the exponent arithmetic of the test family.  Lean proof: the scale
bounds `multArith_scale`, the largeness conditions `multArith_large` (one constant `C₁ ≤ L^{0.001}`,
`2N² ≤ 2^N`), and `multArith_one_aux`, `multArith_W_lt` (with `K ε² min(U³,1) ≥ L^{-75}`, so
`W < L^{75}`), `multArith_theta`, `multArith_final` (`MultArithAux.lean`).
Informal proof (`L = N^{1/42}`, all constants fixed before `N`; on a path scale `0 ≤ h ≤ z_off`,
`0 ≤ z_* ≤ e_slow - z_off` (`scale_exponents`), so `0 ≤ θ ≤ 3.6`, `η/ξ = L^θ`, `H ≤ 1`,
`L_J ≤ max(T,1) H`, `K(w) ≤ H` for `W ≥ V` (`γ_1 ≥ h`), `K(w) ≥ L^{-9}`, `V ≥ L^{-6}`,
`ε = N^{-β} ≥ N^{-1}`, `U ≥ L^{-e_slow}`, `ℳ ≥ L^4` (`global_Mcal_ge`, `Pcal_le_Mcal_local`)):
(1) `x^{M+1} ≤ L^{-ℳ/500}` and `ℳ log L/500 ≥ Bℳ + (D + 5) log N + log 2` for `log L ≥ 1000 B`,
`ℳ ≥ L^4 ≥ 10^5 (D + 5)`.
(2) `b ≤ 1` and `1/ε = N^β ≤ N < 2^N`.
(3) for `w > 0`, `W < 1`; for `w ≤ 0`, `D_* < N` gives `W < 1/(K ε² min(U³,1)) ≤ L^{9} N^{2β} L^{3e_slow}
≤ L^{71}`; and `V 2^N ≥ L^{-6} 2^N`.
(4) `binom(N, m) ≤ (eN/m)^m` (`multArith_choose_le`); `N K̄ W̄ (l̄ + Hξ)² min(U³,1) ≤ L^{-0.005} D_*`
and `m ≥ D_*/64 ≥ L^{0.005}/64` give `e N p/m ≤ y := 64 e (C_p + 1) L^{-0.005}`; then
`2 Θ N² y^m ≤ x^m` since `log Θ ≤ log(2 max(T,1) L^{10} + 1) + log N +
3(4 C_c' F̄ + 2) log(8 C_c'(1 + max(T,1)) L^4 + 3) ≤ C F̄ log L` with `F̄ = F(w̄) ≤ 64 L^{-0.005} m`,
and `m (0.003 log L - log(64 e (C_p + 1))) ≥ 0.002 m log L ≥ C F̄ log L + 2 log N + 1` for `N` large. -/
theorem multNet_arith : MultNetArithStatement := by
  intro β hβ T Cc Cc' D B Cp hT hCc hCc' hD hB hCp
  set C₁ : ℝ := 64 * Real.exp 1 * (Cp + 1) + 960000 * (4 * Cc' + 2) + 11456000 +
    (max T 1 + 1) + (8 * Cc' * (1 + max T 1) + 3) + Real.exp (1000 * B) + Real.exp 1 +
    1000 * (127 + 42 * (D + 2)) with hC₁
  obtain ⟨N₁, hN₁⟩ := multArith_large C₁
  refine ⟨N₁, fun N hN Δ U H a LJ hsc => ?_⟩
  obtain ⟨hN2, hlam, h2N⟩ := hN₁ N hN
  obtain ⟨hNL, hH0, hH1, hK9, hV6, hε48, hm18, hM4, hη0, hξ0, hηξ, hb1⟩ :=
    multArith_scale hβ hN2 hsc
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- the largeness conditions
  have he1 := Real.exp_pos 1
  have heB := Real.exp_pos (1000 * B)
  have hT1 : 1 ≤ max T 1 := le_max_right _ _
  have hc1 : 0 ≤ 64 * Real.exp 1 * (Cp + 1) := by positivity
  have hc2 : 0 ≤ 960000 * (4 * Cc' + 2) := by nlinarith
  have hc3 : 0 ≤ 8 * Cc' * (1 + max T 1) + 3 := by nlinarith
  have hc4 : 0 ≤ 1000 * (127 + 42 * (D + 2)) := by nlinarith
  have hlam5 : lScale N ^ (0.001 : ℝ) ≤ lScale N ^ (0.005 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  have hlam1 : lScale N ^ (0.001 : ℝ) ≤ lScale N := by
    have := Real.rpow_le_rpow_of_exponent_le hL.le (show (0.001 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hlam14 : lScale N ^ (0.001 : ℝ) ≤ lScale N ^ (1.4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  have hlam4 : lScale N ^ (0.001 : ℝ) ≤ lScale N ^ (4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  have hlogB : 1000 * B ≤ Real.log (lScale N) := (Real.le_log_iff_exp_le hL0).2 (by linarith)
  have hlog1 : 1 ≤ Real.log (lScale N) := (Real.le_log_iff_exp_le hL0).2 (by linarith)
  have hLJ0 : 0 ≤ LJ := by
    rcases hsc with ⟨-, -, hLJ, -⟩ | ⟨-, -, -, -, h0, -⟩
    · rw [hLJ]; exact hT.le
    · exact h0
  have hLJ := multAux_LJ_le hsc hH0
  have hKp : ∀ w, 0 < (rangeOf β).Ksc N H U w := fun w => Real.rpow_pos_of_pos hL0 _
  have hm0 : 0 ≤ min (U ^ 3) 1 := le_trans (Real.rpow_pos_of_pos hL0 _).le hm18
  have hε0 : 0 < cutoffScale β N := by unfold cutoffScale; exact Real.rpow_pos_of_pos hN0 _
  have hF1 : ∀ w, 1 ≤ (rangeOf β).Fnet β N H U w := fun w => by
    unfold PathRange.Fnet
    have := div_nonneg (mul_nonneg (hKp w).le hη0.le) (mul_pos hH0 hξ0).le
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1)
    have hM0 : 0 ≤ (rangeOf β).Mcal N H U := le_trans (Real.rpow_pos_of_pos hL0 _).le hM4
    have hn : (rangeOf β).Mcal N H U ≤ ((⌊Cc * (rangeOf β).Mcal N H U⌋₊ + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (Cc * (rangeOf β).Mcal N H U)
      push_cast
      nlinarith
    rw [hNL]
    exact multArith_one_aux hL hlog1 hlogB hM0 (by linarith) hn
  · -- (2)
    have hεN : (N : ℝ)⁻¹ ≤ cutoffScale β N := by
      unfold cutoffScale
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
        (by linarith [hβ.2])
    have h2 : (N : ℝ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : 1 < (N : ℝ)⁻¹ * 2 ^ N := by
      rw [inv_mul_eq_div, one_lt_div hN0]; exact h2
    have h4 : (N : ℝ)⁻¹ * 2 ^ N ≤ cutoffScale β N * 2 ^ N :=
      mul_le_mul_of_nonneg_right hεN (by positivity)
    linarith
  · -- (3)
    intro w l hVw hεl hDs
    have hWl : lScale N ^ (-w) < 1 / lScale N ^ (-75 : ℝ) := by
      have hlow : lScale N ^ (-75 : ℝ) ≤ (rangeOf β).Ksc N H U w * cutoffScale β N ^ 2 * min (U ^ 3) 1 := by
        have e : lScale N ^ (-75 : ℝ) = lScale N ^ (-9 : ℝ) * lScale N ^ (-48 : ℝ) * lScale N ^ (-18 : ℝ) := by
          rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; norm_num
        rw [e]
        exact mul_le_mul (mul_le_mul (hK9 w) hε48 (Real.rpow_pos_of_pos hL0 _).le (hKp w).le) hm18
          (Real.rpow_pos_of_pos hL0 _).le (mul_nonneg (hKp w).le (sq_nonneg _))
      have hD' := hDs
      unfold PathRange.Dstar at hD'
      exact multArith_W_lt hN0 (Real.rpow_pos_of_pos hL0 _).le hε0.le hεl
        (mul_pos hH0 hξ0).le (le_trans zero_le_one (hF1 w)) (hKp w).le hm0
        (Real.one_le_rpow hL.le (by norm_num)) (Real.rpow_pos_of_pos hL0 _) hlow hD'
    have e75 : 1 / lScale N ^ (-75 : ℝ) = lScale N ^ (75 : ℝ) := by
      rw [Real.rpow_neg hL0.le, one_div, inv_inv]
    rw [e75] at hWl
    have h81 : 2 * lScale N ^ (75 : ℝ) ≤ lScale N ^ (-6 : ℝ) * 2 ^ N := by
      have e : lScale N ^ (75 : ℝ) = lScale N ^ (-6 : ℝ) * lScale N ^ (81 : ℝ) := by
        rw [← Real.rpow_add hL0]; norm_num
      have h84 : lScale N ^ (81 : ℝ) ≤ (N : ℝ) ^ 2 := by
        rw [hNL, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        exact Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
      rw [e]
      have hp := Real.rpow_pos_of_pos hL0 (-6 : ℝ)
      have h5 : 2 * lScale N ^ (81 : ℝ) ≤ 2 ^ N := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hp.le
      linarith
    have h2 : (0 : ℝ) < 2 ^ N := by positivity
    have h3 : lScale N ^ (-6 : ℝ) * 2 ^ N ≤ (rangeOf β).Vcut N H U * 2 ^ N :=
      mul_le_mul_of_nonneg_right hV6 h2.le
    linarith
  · -- (4)
    intro w l hVw hεl hlb
    have hΘ := multArith_theta (L := lScale N) (LJ := LJ) (N := (N : ℝ)) (Cc' := Cc') (T := T)
      hL (hKp w) (hK9 w) hLJ0 hLJ hH0 hH1 hη0 hξ0 hηξ hN0.le hCc' (by linarith) (by linarith)
    have e1 : (rangeOf β).Dstar β N H U w l = lScale N ^ (0.005 : ℝ) *
        ((rangeOf β).Fnet β N H U w + N * ((rangeOf β).Ksc N H U w * lScale N ^ (-w) *
          (l + H * (rangeOf β).xi β N H U) ^ 2 * min (U ^ 3) 1)) := by
      unfold PathRange.Dstar; ring
    have e2 : Cp * (rangeOf β).Ksc N H U w * lScale N ^ (-w) *
        (l + H * (rangeOf β).xi β N H U) ^ 2 * min (U ^ 3) 1 =
        Cp * ((rangeOf β).Ksc N H U w * lScale N ^ (-w) *
          (l + H * (rangeOf β).xi β N H U) ^ 2 * min (U ^ 3) 1) := by ring
    rw [e1, e2]
    have hP0 : 0 ≤ (rangeOf β).Ksc N H U w * lScale N ^ (-w) *
        (l + H * (rangeOf β).xi β N H U) ^ 2 * min (U ^ 3) 1 :=
      mul_nonneg (mul_nonneg (mul_nonneg (hKp w).le (Real.rpow_pos_of_pos hL0 _).le)
        (sq_nonneg _)) hm0
    have hΘ0 : 0 ≤ (LJ / (rangeOf β).Ksc N H U w + 1) * N *
        (2 * (⌈Cc' * etaScale β N * (H + LJ) / (H * (rangeOf β).xi β N H U / 4)⌉₊ : ℝ) + 1) ^
          (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U w /
            (H * (rangeOf β).xi β N H U / 4)⌉₊ + 1)) :=
      mul_nonneg (mul_nonneg (add_nonneg (div_nonneg hLJ0 (hKp w).le) zero_le_one) hN0.le)
        (pow_nonneg (by positivity) _)
    have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith [(by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N)]
    have hΘ' := hΘ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNN
      (Real.rpow_pos_of_pos hL0 _).le) (Real.rpow_pos_of_pos hL0 _).le)
    exact multArith_final hL hNL hΘ0 hΘ' (hF1 w) hP0 hCp hCc' (by linarith) (by linarith)
      (by linarith)

/-- `D_*` at a finer grid test (rev3 L1863-1868): if `K(w') ≤ K(w)`, `W' ≤ 2W` and
`0 ≤ l' ≤ l` then `0 ≤ D_*(w', l') ≤ 2 D_*(w, l)`. -/
theorem multNet_Dstar_le {r : PathRange} {β : ℝ} {N : ℕ} {H U w w' l l' : ℝ}
    (hL : 0 < lScale N) (hHξ : 0 < H * r.xi β N H U) (hη : 0 < etaScale β N)
    (hm : 0 ≤ min (U ^ 3) 1) (hK : r.Ksc N H U w' ≤ r.Ksc N H U w)
    (hK0 : 0 < r.Ksc N H U w') (hW : lScale N ^ (-w') ≤ 2 * lScale N ^ (-w)) (hl0 : 0 ≤ l')
    (hl : l' ≤ l) :
    0 ≤ r.Dstar β N H U w' l' ∧ r.Dstar β N H U w' l' ≤ 2 * r.Dstar β N H U w l := by
  unfold PathRange.Dstar PathRange.Fnet
  have hLp : 0 < lScale N ^ (0.005 : ℝ) := Real.rpow_pos_of_pos hL _
  have hW0 : 0 ≤ lScale N ^ (-w') := (Real.rpow_pos_of_pos hL _).le
  have hW1 : 0 ≤ lScale N ^ (-w) := (Real.rpow_pos_of_pos hL _).le
  have hKw : 0 ≤ r.Ksc N H U w := hK0.le.trans hK
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hF : r.Ksc N H U w' * etaScale β N / (H * r.xi β N H U) ≤
      r.Ksc N H U w * etaScale β N / (H * r.xi β N H U) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK hη.le) hHξ.le
  have hF0 : 0 ≤ r.Ksc N H U w' * etaScale β N / (H * r.xi β N H U) :=
    div_nonneg (mul_nonneg hK0.le hη.le) hHξ.le
  have ha : (l' + H * r.xi β N H U) ^ 2 * min (U ^ 3) 1 ≤
      (l + H * r.xi β N H U) ^ 2 * min (U ^ 3) 1 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) hm
  have ha0 : 0 ≤ (l' + H * r.xi β N H U) ^ 2 * min (U ^ 3) 1 := mul_nonneg (sq_nonneg _) hm
  have hKW : r.Ksc N H U w' * lScale N ^ (-w') ≤ r.Ksc N H U w * (2 * lScale N ^ (-w)) :=
    mul_le_mul hK hW hW0 hKw
  have hS0' : 0 ≤ (N : ℝ) * r.Ksc N H U w' * lScale N ^ (-w') *
      (l' + H * r.xi β N H U) ^ 2 * min (U ^ 3) 1 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg hN hK0.le) hW0) ha0
    calc (0 : ℝ) ≤ _ := this
      _ = _ := by ring
  have hS0 : 0 ≤ (N : ℝ) * r.Ksc N H U w * lScale N ^ (-w) *
      (l + H * r.xi β N H U) ^ 2 * min (U ^ 3) 1 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg hN hKw) hW1) (mul_nonneg (sq_nonneg
      (l + H * r.xi β N H U)) hm)
    calc (0 : ℝ) ≤ _ := this
      _ = _ := by ring
  have hS : (N : ℝ) * r.Ksc N H U w' * lScale N ^ (-w') * (l' + H * r.xi β N H U) ^ 2 *
      min (U ^ 3) 1 ≤ 2 * ((N : ℝ) * r.Ksc N H U w * lScale N ^ (-w) *
        (l + H * r.xi β N H U) ^ 2 * min (U ^ 3) 1) := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hKW ha ha0
      (mul_nonneg hKw (by linarith))) hN
    calc _ = (N : ℝ) * ((r.Ksc N H U w' * lScale N ^ (-w')) *
          ((l' + H * r.xi β N H U) ^ 2 * min (U ^ 3) 1)) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  refine ⟨mul_nonneg hLp.le (by linarith), ?_⟩
  rw [show ∀ X : ℝ, 2 * (lScale N ^ (0.005 : ℝ) * X) = lScale N ^ (0.005 : ℝ) * (2 * X) from
    fun X => by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) hLp.le

/-- A window of length `K ≤ 3K̄` meets at most `4` windows of the grid of step `K̄`. -/
theorem multNet_window_card {K Kb y : ℝ} (hK : 0 ≤ K) (hKb : 0 < Kb) (h3 : K ≤ 3 * Kb)
    (hy : 0 ≤ y) : (Finset.Icc ⌊y / Kb⌋₊ ⌊(y + K) / Kb⌋₊).card ≤ 4 := by
  rw [Nat.card_Icc]
  have hKK : K / Kb ≤ 3 := by rw [div_le_iff₀ hKb]; linarith
  have h1 : (y + K) / Kb ≤ y / Kb + 3 := by rw [add_div]; linarith
  have h2 := Nat.floor_le (div_nonneg (add_nonneg hy hK) hKb.le)
  have h3' := Nat.lt_floor_add_one (y / Kb)
  have h4 : (⌊(y + K) / Kb⌋₊ : ℝ) < ⌊y / Kb⌋₊ + 4 := by linarith
  have h5 : ⌊(y + K) / Kb⌋₊ < ⌊y / Kb⌋₊ + 4 := by exact_mod_cast h4
  omega

/-- The radius of a representative test (rev3 L1863-1868): for `l ≤ 2 l̄`,
`C_c'(l + h) + h ≤ (C_c + 2C_c' + 2)(l̄ + h)`. -/
theorem multNet_radius {Cc Cc' l lb h : ℝ} (hCc : 1 ≤ Cc) (hCc' : 1 ≤ Cc') (hlb : 0 ≤ lb)
    (hh : 0 ≤ h) (hl : l ≤ 2 * lb) : Cc' * (l + h) + h ≤ (Cc + 2 * Cc' + 2) * (lb + h) := by
  have h1 := mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ Cc')
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Cc) hlb, mul_nonneg (by linarith : (0 : ℝ) ≤ Cc) hh,
    mul_nonneg (by linarith : (0 : ℝ) ≤ Cc') hh, mul_nonneg (by linarith : (0 : ℝ) ≤ Cc') hlb]

/-- The final count: `n ≤ 4⌊D/64⌋` and `0 ≤ D ≤ 2D'` give `n ≤ D'`. -/
theorem multNet_count_real {n : ℕ} {D D' : ℝ} (hD : 0 ≤ D) (h : D ≤ 2 * D')
    (hn : n ≤ 4 * ⌊D / 64⌋₊) : (n : ℝ) ≤ D' := by
  have h1 : (n : ℝ) ≤ 4 * (⌊D / 64⌋₊ : ℝ) := by exact_mod_cast hn
  have h2 := Nat.floor_le (div_nonneg hD (by norm_num : (0 : ℝ) ≤ 64))
  linarith

/-- rev3 L1838-1868 (B.5.10): the test family from the first estimate.  Construction: `𝒯` = the
grid tests `(w̄, l̄)`, `W̄ = L^{-w̄} = V 2^a`, `l̄ = ε 2^b ≤ b`, `a, b < N`; `Θ (w̄, l̄)` = the
triples `(q̄, k, ẽ)`, `q̄K̄ ≤ L_J`, `ẽ` in a net at precision `Hξ` of the admissible paths on the
window of `q̄` (`multNet_path_net`); `A = multTest` with `(w̄, l̄, q̄, ẽ)` and the constant
`C_fe = C_c + 2C_c' + 2` (closed, `multNet_isClosed_test`); `m = ⌊D_*(w̄, l̄)/64⌋ + 1`;
`p = max((1 + C_g) C K̄ W̄ (l̄ + Hξ)² min(U³,1), N^{-2})` (`hfe` with `C_fe`, `μ ≤ (1 + C_g) g_a`);
`x = L^{-1/500}`; the exponents are `multNet_arith`.  Cover: a bad `(i, w, l)` has
`D_*(w, l) < N` (else `𝒪 = ∅` is good); take `W ≤ W̄ ≤ 2W` (`multNet_dyadic`) and
`l/2 < l̄ ≤ l`; then `K̄ ≤ K ≤ 3K̄` (`multNet_K_ratio`), the window of `q` meets at most `4`
windows `q̄`, a pass of `(q, k, e)` is a pass of `(q̄, k, ẽ_{q̄})` (radius
`C_c'(l + Hξ) + Hξ ≤ C_fe(l̄ + Hξ)`), and `4(m - 1) ≤ D_*(w̄, l̄)/16 ≤ D_*(w, l)`. -/
theorem mult_net_family (hfe : FirstEstimateStatement) : MultNetFamilyStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc Cc' D B hΔ hCc hCc' hD hB
  have hT := hP.T_pos
  have hCg : 0 < Cg := hP.moll_const.1
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  set Cfe : ℝ := Cc + 2 * Cc' + 2 with hCfe
  have hCfe1 : 1 ≤ Cfe := by linarith
  obtain ⟨Cf, hCf⟩ := hfe ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cfe hΔ hCfe1
  set Cp : ℝ := (1 + Cg) * max Cf 0 with hCp
  have hCp0 : 0 ≤ Cp := mul_nonneg (by linarith) (le_max_right _ _)
  obtain ⟨N₁, hN₁⟩ := multNet_arith β hP.β_mem T Cc Cc' D B Cp hT hCc hCc' hD hB hCp0
  refine ⟨N₁, ?_⟩
  intro f φ N Kε hS hN U H a LJ hsc ha μ hμ hμle
  have hN2 : 2 ≤ N := hS.two_le
  obtain ⟨har1, har2, har3, har4⟩ := hN₁ N hN Δ U H a LJ hsc
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, hU0, -⟩ := scale_exponents hr hN2 hsc
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hη0 : 0 < etaScale β N := by
    rw [etaScale_eq β (by omega : 0 < N)]; exact Real.rpow_pos_of_pos hL0 _
  have hξ0 : 0 < (rangeOf β).xi β N H U := by
    unfold PathRange.xi; exact mul_pos hη0 (Real.rpow_pos_of_pos hL0 _)
  have hHξ : 0 < H * (rangeOf β).xi β N H U := mul_pos hH0 hξ0
  have hV0 : 0 < (rangeOf β).Vcut N H U := by
    unfold PathRange.Vcut; exact mul_pos (inv_pos.2 hH0) (Real.rpow_pos_of_pos hL0 _)
  have hε0 : 0 < cutoffScale β N := by unfold cutoffScale; exact Real.rpow_pos_of_pos hN0 _
  have hKp : ∀ w, 0 < (rangeOf β).Ksc N H U w := fun w => Real.rpow_pos_of_pos hL0 _
  have hM0 : 0 ≤ (rangeOf β).Mcal N H U := by
    unfold PathRange.Mcal PathRange.Pcal
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hL0 _).le (Real.rpow_pos_of_pos hL0 _).le)
      (le_trans zero_le_one (le_max_right _ _))
  have hLJ0 : 0 ≤ LJ := by
    rcases hsc with ⟨-, -, rfl, -⟩ | ⟨-, -, -, -, h0, -⟩
    · exact hT.le
    · exact h0
  have hmn0 : 0 ≤ min (U ^ 3) 1 := le_min (by positivity) zero_le_one
  -- the grid
  set wbar : ℕ → ℝ := fun k => -Real.logb (lScale N) ((rangeOf β).Vcut N H U * 2 ^ k) with hwbar
  have hW : ∀ k, lScale N ^ (-(wbar k)) = (rangeOf β).Vcut N H U * 2 ^ k := by
    intro k
    simp only [hwbar, neg_neg]
    exact Real.rpow_logb hL0 hL.ne' (by positivity)
  set lbar : ℕ → ℝ := fun k => cutoffScale β N * 2 ^ k with hlbar
  set 𝒯 : Finset (ℝ × ℝ) := (((Finset.range N) ×ˢ (Finset.range N)).filter
    (fun x => lbar x.2 ≤ (rangeOf β).bsc N)).image (fun x => (wbar x.1, lbar x.2)) with h𝒯
  have h𝒯mem : ∀ t ∈ 𝒯, (rangeOf β).Vcut N H U ≤ lScale N ^ (-t.1) ∧
      cutoffScale β N ≤ t.2 ∧ t.2 ≤ (rangeOf β).bsc N := by
    intro t ht
    obtain ⟨⟨k₁, k₂⟩, hk, rfl⟩ := Finset.mem_image.1 ht
    have hk' := (Finset.mem_filter.1 hk).2
    refine ⟨?_, ?_, hk'⟩
    · show (rangeOf β).Vcut N H U ≤ lScale N ^ (-(wbar k₁))
      rw [hW]; exact le_mul_of_one_le_right hV0.le (one_le_pow₀ (by norm_num))
    · show cutoffScale β N ≤ cutoffScale β N * 2 ^ k₂
      exact le_mul_of_one_le_right hε0.le (one_le_pow₀ (by norm_num))
  -- admissible paths and their nets
  set Padm : (ℝ → Pos) → Prop := fun e => ‖e 0‖ ≤ Cc' * H * etaScale β N ∧
    ∀ s s', ‖e s - e s'‖ ≤ Cc' * etaScale β N * |s - s'| with hPadm
  set Rn : ℝ := Cc' * etaScale β N * (H + LJ) with hRn
  set gn : ℝ := H * (rangeOf β).xi β N H U / 4 with hgn
  have hgn0 : 0 < gn := by rw [hgn]; positivity
  set win : (ℝ × ℝ) → ℕ → Set ℝ := fun t q => Set.Icc ((q : ℝ) * (rangeOf β).Ksc N H U t.1)
    ((q : ℝ) * (rangeOf β).Ksc N H U t.1 +
      min ((rangeOf β).Ksc N H U t.1) (LJ - q * (rangeOf β).Ksc N H U t.1)) with hwin
  have hnet : ∀ (t : ℝ × ℝ) (q : ℕ), ∃ F : Finset (ℝ → Pos),
      (F.card : ℝ) ≤ (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
        (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t.1 / gn⌉₊ + 1)) ∧
      (∀ e' ∈ F, Padm e') ∧
      ((q : ℝ) * (rangeOf β).Ksc N H U t.1 ≤ LJ → ∀ e, Padm e → ∃ e' ∈ F, ∀ s ∈ win t q,
        ‖e s - e' s‖ ≤ H * (rangeOf β).xi β N H U) := by
    intro t q
    by_cases hq : (q : ℝ) * (rangeOf β).Ksc N H U t.1 ≤ LJ
    swap
    · refine ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
        fun e' he' => absurd he' (Finset.notMem_empty _), fun h => absurd h hq⟩
    have hq0 : 0 ≤ (q : ℝ) * (rangeOf β).Ksc N H U t.1 := mul_nonneg (Nat.cast_nonneg _) (hKp _).le
    have hLk : 0 ≤ min ((rangeOf β).Ksc N H U t.1) (LJ - q * (rangeOf β).Ksc N H U t.1) :=
      le_min (hKp _).le (by linarith)
    obtain ⟨F, hFc, hFP, hFn⟩ := multNet_path_net (lam := Cc' * etaScale β N) (g := gn)
      (R := Rn) (s₀ := (q : ℝ) * (rangeOf β).Ksc N H U t.1)
      (Lk := min ((rangeOf β).Ksc N H U t.1) (LJ - q * (rangeOf β).Ksc N H U t.1))
      (by positivity) hgn0 hLk Padm (fun e he => ⟨he.2, fun s hs => by
        have h1 := he.2 s 0
        have hs0 : 0 ≤ s := hq0.trans hs.1
        have hsL : s ≤ LJ := by have := min_le_right ((rangeOf β).Ksc N H U t.1)
                                  (LJ - q * (rangeOf β).Ksc N H U t.1); linarith [hs.2]
        rw [sub_zero, abs_of_nonneg hs0] at h1
        have h2 : ‖e s‖ ≤ ‖e 0‖ + ‖e s - e 0‖ := by
          have := norm_add_le (e 0) (e s - e 0); simpa using this
        have h3 : Cc' * etaScale β N * s ≤ Cc' * etaScale β N * LJ :=
          mul_le_mul_of_nonneg_left hsL (by positivity)
        rw [hRn]; nlinarith [he.1]⟩)
    refine ⟨F, hFc.trans ?_, hFP, fun _ e he => ?_⟩
    · refine pow_le_pow_right₀ (by have : (0 : ℝ) ≤ ⌈Rn / gn⌉₊ := Nat.cast_nonneg _; linarith) ?_
      have : ⌈Cc' * etaScale β N * min ((rangeOf β).Ksc N H U t.1)
          (LJ - q * (rangeOf β).Ksc N H U t.1) / gn⌉₊ ≤
          ⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t.1 / gn⌉₊ :=
        Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _)
          (by positivity)) hgn0.le)
      omega
    · obtain ⟨e', he', hc⟩ := hFn e he
      exact ⟨e', he', fun s hs => (hc s hs).trans (by rw [hgn]; linarith)⟩
  choose net hnetc hnetP hnetn using hnet
  -- the tests
  set Qs : (ℝ × ℝ) → Finset ℕ := fun t =>
    (Finset.range (⌊LJ / (rangeOf β).Ksc N H U t.1⌋₊ + 1)).filter
      (fun q => (q : ℝ) * (rangeOf β).Ksc N H U t.1 ≤ LJ) with hQs
  set Θ : (ℝ × ℝ) → Finset (ℕ × Fin N × (ℝ → Pos)) := fun t =>
    (Qs t).biUnion (fun q => ((Finset.univ : Finset (Fin N)) ×ˢ net t q).image
      (fun x => (q, x.1, x.2))) with hΘ
  set A : (ℝ × ℝ) → ℕ × Fin N × (ℝ → Pos) → Set (Phase × Phase × Phase) := fun t θ =>
    {z | multTest φ β N Cfe U H a LJ t.1 t.2 θ.1 θ.2.2 z.1 z.2.1 z.2.2} with hA
  set m : (ℝ × ℝ) → ℕ := fun t => ⌊(rangeOf β).Dstar β N H U t.1 t.2 / 64⌋₊ + 1 with hm
  set p : (ℝ × ℝ) → ℝ := fun t => max (Cp * (rangeOf β).Ksc N H U t.1 * lScale N ^ (-t.1) *
    (t.2 + H * (rangeOf β).xi β N H U) ^ 2 * min (U ^ 3) 1) ((N : ℝ) ^ 2)⁻¹ with hp
  set x : ℝ := lScale N ^ (-(1 / 500 : ℝ)) with hx
  have hx0 : 0 ≤ x := (Real.rpow_pos_of_pos hL0 _).le
  have hx1 : x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL.le (by norm_num)
  have hQmem : ∀ t (q : ℕ), (q : ℝ) * (rangeOf β).Ksc N H U t.1 ≤ LJ → q ∈ Qs t := by
    intro t q hq
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), hq⟩
    rw [le_div_iff₀ (hKp _)]; exact hq
  refine ⟨𝒯, Θ, A, m, p, x, hx0, hx1, ?_, ?_, ?_⟩
  · -- (1) the final bound
    have hcard : ((𝒯.card : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : 𝒯.card ≤ N * N := by
        refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
        simp
      calc ((𝒯.card : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast this
        _ = (N : ℝ) ^ 2 := by push_cast; ring
    refine le_trans ?_ har1
    have : 0 ≤ x ^ (⌊Cc * (rangeOf β).Mcal N H U⌋₊ + 1) := pow_nonneg hx0 _
    have h2N : (0 : ℝ) ≤ 2 * N := by positivity
    calc 2 * (N : ℝ) * 𝒯.card * x ^ (⌊Cc * (rangeOf β).Mcal N H U⌋₊ + 1)
        ≤ 2 * (N : ℝ) * (N : ℝ) ^ 2 * x ^ (⌊Cc * (rangeOf β).Mcal N H U⌋₊ + 1) := by
          gcongr
      _ = _ := rfl
  · -- (2) the hypotheses of the deletion argument
    intro t ht
    obtain ⟨hVt, hεt, hbt⟩ := h𝒯mem t ht
    refine ⟨Nat.succ_le_succ (Nat.zero_le _), le_max_right _ _, ?_, ?_⟩
    · have hΘc : ((Θ t).card : ℝ) ≤ (LJ / (rangeOf β).Ksc N H U t.1 + 1) * N *
          (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
            (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t.1 / gn⌉₊ + 1)) := by
        have h1 : ((Θ t).card : ℝ) ≤ ∑ q ∈ Qs t, ((((Finset.univ : Finset (Fin N)) ×ˢ net t q).image
            (fun x => (q, x.1, x.2))).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        refine h1.trans ?_
        have h2 : ∀ q ∈ Qs t, ((((Finset.univ : Finset (Fin N)) ×ˢ net t q).image
            (fun x => (q, x.1, x.2))).card : ℝ) ≤ N * (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
              (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t.1 / gn⌉₊ + 1)) := by
          intro q _
          have h3 : (((Finset.univ : Finset (Fin N)) ×ˢ net t q).image
              (fun x => (q, x.1, x.2))).card ≤ N * (net t q).card := by
            refine Finset.card_image_le.trans ?_
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
          calc ((((Finset.univ : Finset (Fin N)) ×ˢ net t q).image
                (fun x => (q, x.1, x.2))).card : ℝ) ≤ ((N * (net t q).card : ℕ) : ℝ) := by
                exact_mod_cast h3
            _ = N * ((net t q).card : ℝ) := by push_cast; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (hnetc t q) hN0.le
        refine (Finset.sum_le_sum h2).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hQc : ((Qs t).card : ℝ) ≤ LJ / (rangeOf β).Ksc N H U t.1 + 1 := by
          have : (Qs t).card ≤ ⌊LJ / (rangeOf β).Ksc N H U t.1⌋₊ + 1 :=
            (Finset.card_filter_le _ _).trans (by simp)
          calc ((Qs t).card : ℝ) ≤ ((⌊LJ / (rangeOf β).Ksc N H U t.1⌋₊ + 1 : ℕ) : ℝ) := by
                exact_mod_cast this
            _ ≤ _ := by
                push_cast
                linarith [Nat.floor_le (div_nonneg hLJ0 (hKp t.1).le)]
        have hpos : (0 : ℝ) ≤ N * (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
            (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t.1 / gn⌉₊ + 1)) := by positivity
        calc ((Qs t).card : ℝ) * (N * (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
              (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t.1 / gn⌉₊ + 1)))
            ≤ (LJ / (rangeOf β).Ksc N H U t.1 + 1) * (N * (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
              (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t.1 / gn⌉₊ + 1))) :=
              mul_le_mul_of_nonneg_right hQc hpos
          _ = _ := by ring
      have h4 := har4 t.1 t.2 hVt hεt hbt
      have hp0 : 0 ≤ p t := le_trans (by positivity) (le_max_right _ _)
      have hrest : (0 : ℝ) ≤ (N.choose (m t) : ℝ) * ((N : ℝ) ^ 2 * p t ^ m t) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg hp0 _))
      calc 2 * ((Θ t).card : ℝ) * (N.choose (m t) : ℝ) * ((N : ℝ) ^ 2 * p t ^ m t)
          = 2 * ((Θ t).card : ℝ) * ((N.choose (m t) : ℝ) * ((N : ℝ) ^ 2 * p t ^ m t)) := by ring
        _ ≤ 2 * ((LJ / (rangeOf β).Ksc N H U t.1 + 1) * N *
            (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
              (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t.1 / gn⌉₊ + 1))) *
            ((N.choose (m t) : ℝ) * ((N : ℝ) ^ 2 * p t ^ m t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΘc (by norm_num)) hrest
        _ = 2 * ((LJ / (rangeOf β).Ksc N H U t.1 + 1) * N *
            (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
              (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t.1 / gn⌉₊ + 1))) *
            (N.choose (m t) : ℝ) * ((N : ℝ) ^ 2 * p t ^ m t) := by ring
        _ ≤ x ^ m t := h4
    · intro θ hθ
      obtain ⟨q, hq, hθ'⟩ := Finset.mem_biUnion.1 hθ
      obtain ⟨⟨k, e'⟩, hke, rfl⟩ := Finset.mem_image.1 hθ'
      have he' : e' ∈ net t q := (Finset.mem_product.1 hke).2
      have hq' : (q : ℝ) * (rangeOf β).Ksc N H U t.1 ≤ LJ := (Finset.mem_filter.1 hq).2
      obtain ⟨he0, hel⟩ := hnetP t q e' he'
      have hcont : Continuous e' := by
        refine (LipschitzWith.of_dist_le_mul (K := ⟨Cc' * etaScale β N, by positivity⟩)
          fun s s' => ?_).continuous
        rw [dist_eq_norm, Real.dist_eq]
        exact hel s s'
      refine ⟨(multNet_isClosed_test hω hS.sol hS.char β N Cfe U H a LJ t.1 t.2 q
        hcont).measurableSet, fun zi zk => ?_⟩
      have hq0 : 0 ≤ (q : ℝ) * (rangeOf β).Ksc N H U t.1 :=
        mul_nonneg (Nat.cast_nonneg _) (hKp _).le
      have hfe' := hCf f φ N Kε hS U H a LJ hsc t.1 t.2 hVt hεt hbt zi zk e'
        (he0.trans (by gcongr; linarith))
        (fun s s' => (hel s s').trans (by gcongr; linarith))
        ((q : ℝ) * (rangeOf β).Ksc N H U t.1)
        (min ((rangeOf β).Ksc N H U t.1) (LJ - q * (rangeOf β).Ksc N H U t.1)) hq0
        (le_min (hKp _).le (by linarith)) (min_le_left _ _)
        (by have := min_le_right ((rangeOf β).Ksc N H U t.1) (LJ - q * (rangeOf β).Ksc N H U t.1)
            linarith)
      refine (hμle _).trans ((mul_le_mul_of_nonneg_left hfe' zero_le).trans ?_)
      rw [← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 1 + Cg)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_max_left _ _))
      have hX : 0 ≤ (rangeOf β).Ksc N H U t.1 * lScale N ^ (-t.1) *
          (t.2 + H * (rangeOf β).xi β N H U) ^ 2 * min (U ^ 3) 1 := by
        have := (hKp t.1).le; positivity
      have hmax := le_max_left Cf 0
      calc (1 + Cg) * (Cf * (rangeOf β).Ksc N H U t.1 * lScale N ^ (-t.1) *
            (t.2 + H * (rangeOf β).xi β N H U) ^ 2 * min (U ^ 3) 1)
          = (1 + Cg) * Cf * ((rangeOf β).Ksc N H U t.1 * lScale N ^ (-t.1) *
            (t.2 + H * (rangeOf β).xi β N H U) ^ 2 * min (U ^ 3) 1) := by ring
        _ ≤ (1 + Cg) * max Cf 0 * ((rangeOf β).Ksc N H U t.1 * lScale N ^ (-t.1) *
            (t.2 + H * (rangeOf β).xi β N H U) ^ 2 * min (U ^ 3) 1) := by gcongr
        _ = _ := by rw [hCp]; ring
  · -- (3) the cover
    rintro Z ⟨i, w, l, hVw, hεl, hlb, hno⟩
    refine ⟨i, ?_⟩
    by_cases hDN : (N : ℝ) ≤ (rangeOf β).Dstar β N H U w l
    · exfalso
      refine hno ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
        fun q _ k e _ _ => ?_⟩
      refine le_trans ?_ hDN
      have : (((multNetPartners φ β Z Cc U H a LJ i \ ∅).erase k).filter (fun j =>
          multTest φ β N Cc' U H a LJ w l q e (Z i) (Z k) (Z j))).card ≤ N :=
        (Finset.card_le_univ _).trans (by simp)
      exact_mod_cast this
    push Not at hDN
    have hW2 := har3 w l hVw hεl hDN
    obtain ⟨a', ha1, ha2⟩ := multNet_dyadic hV0 hVw
    have ha'N : a' < N := by
      have : (2 : ℝ) ^ a' < 2 ^ N := by
        have h := lt_of_le_of_lt ha2 hW2
        exact lt_of_mul_lt_mul_left h hV0.le
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    have hl1 : 1 ≤ l / cutoffScale β N := by rw [le_div_iff₀ hε0]; linarith
    obtain ⟨b', hb1, hb2⟩ := exists_nat_pow_near hl1 (by norm_num : (1 : ℝ) < 2)
    rw [le_div_iff₀ hε0] at hb1
    rw [div_lt_iff₀ hε0] at hb2
    have hlb' : lbar b' ≤ l := by show cutoffScale β N * 2 ^ b' ≤ l; linarith
    have hl2 : l ≤ 2 * lbar b' := by
      show l ≤ 2 * (cutoffScale β N * 2 ^ b')
      rw [pow_succ] at hb2; linarith
    have hb'N : b' < N := by
      have : cutoffScale β N * 2 ^ b' < cutoffScale β N * 2 ^ N := by linarith
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
        (lt_of_mul_lt_mul_left this hε0.le)
    set t : ℝ × ℝ := (wbar a', lbar b') with ht
    have ht𝒯 : t ∈ 𝒯 := Finset.mem_image.2 ⟨(a', b'), Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 ha'N, Finset.mem_range.2 hb'N⟩,
        hlb'.trans hlb⟩, rfl⟩
    refine ⟨t, ht𝒯, fun ⟨𝒪, h𝒪M, hcnt⟩ => hno ⟨𝒪, ?_, fun q hq k e he0 hel => ?_⟩⟩
    · exact (Nat.cast_le.2 h𝒪M).trans (Nat.floor_le (by positivity))
    -- the speeds and intervals
    have hWt : lScale N ^ (-t.1) = (rangeOf β).Vcut N H U * 2 ^ a' := hW a'
    obtain ⟨hKle, hK3⟩ := multNet_K_ratio (r := rangeOf β) (H := H) (U := U) hN2
      (w := w) (w' := t.1) (by rw [hWt]; exact ha1) (by rw [hWt]; exact ha2)
    set K := (rangeOf β).Ksc N H U w with hK
    set Kb := (rangeOf β).Ksc N H U t.1 with hKb
    have hKb0 : 0 < Kb := hKp _
    have hK0 : 0 < K := hKp _
    have hrep : ∀ qb : ℕ, ∃ e' : ℝ → Pos, ((qb : ℝ) * Kb ≤ LJ → e' ∈ net t qb ∧
        ∀ s ∈ win t qb, ‖e s - e' s‖ ≤ H * (rangeOf β).xi β N H U) := by
      intro qb
      by_cases h : (qb : ℝ) * Kb ≤ LJ
      · obtain ⟨e', he', hc⟩ := hnetn t qb h e ⟨he0, hel⟩
        exact ⟨e', fun _ => ⟨he', hc⟩⟩
      · exact ⟨e, fun h' => absurd h' h⟩
    choose et het using hrep
    set Qset : Finset ℕ := (Finset.Icc ⌊(q : ℝ) * K / Kb⌋₊ ⌊((q : ℝ) * K + K) / Kb⌋₊).filter
      (fun qb => (qb : ℝ) * Kb ≤ LJ) with hQset
    set G : ℕ → Finset (Fin N) := fun qb =>
      ((Finset.univ.erase i \ 𝒪).erase k).filter
        (fun j => (Z i, Z k, Z j) ∈ A t (qb, k, et qb)) with hG
    have hsub : ((multNetPartners φ β Z Cc U H a LJ i \ 𝒪).erase k).filter (fun j =>
        multTest φ β N Cc' U H a LJ w l q e (Z i) (Z k) (Z j)) ⊆ Qset.biUnion G := by
      intro j hj
      obtain ⟨hj1, hd1, hd2, s, hs, hs'⟩ := Finset.mem_filter.1 hj
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj1
      have hj2 := Finset.mem_of_mem_erase hj1
      obtain ⟨hjP, hjO⟩ := Finset.mem_sdiff.1 hj2
      have hji : j ≠ i := by
        simp only [multNetPartners, Finset.mem_filter] at hjP
        exact hjP.2.1
      have hqK0 : 0 ≤ (q : ℝ) * K := mul_nonneg (Nat.cast_nonneg _) hK0.le
      have hs0 : 0 ≤ s := hqK0.trans hs.1
      have hsK : s ≤ (q : ℝ) * K + K := by
        have := min_le_left K (LJ - q * K); linarith [hs.2]
      have hsL : s ≤ LJ := by
        have := min_le_right K (LJ - q * K); linarith [hs.2]
      set qb : ℕ := ⌊s / Kb⌋₊ with hqb
      have hqb1 : (qb : ℝ) * Kb ≤ s := by
        have := Nat.floor_le (div_nonneg hs0 hKb0.le)
        rw [le_div_iff₀ hKb0] at this; exact this
      have hqb2 : s < ((qb : ℝ) + 1) * Kb := by
        have := Nat.lt_floor_add_one (s / Kb)
        rw [div_lt_iff₀ hKb0] at this; linarith
      have hqbL : (qb : ℝ) * Kb ≤ LJ := hqb1.trans hsL
      have hqbQ : qb ∈ Qset := by
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.floor_le_floor
          (div_le_div_of_nonneg_right hs.1 hKb0.le), Nat.floor_le_floor
          (div_le_div_of_nonneg_right hsK hKb0.le)⟩, hqbL⟩
      refine Finset.mem_biUnion.2 ⟨qb, hqbQ, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
      · exact Finset.mem_erase.2 ⟨hjk, Finset.mem_sdiff.2
          ⟨Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩, hjO⟩⟩
      · obtain ⟨-, hclose⟩ := het qb hqbL
        have hswin : s ∈ win t qb := by
          have h1 : s - (qb : ℝ) * Kb ≤ min Kb (LJ - qb * Kb) := le_min (by linarith) (by linarith)
          show s ∈ Set.Icc _ _
          exact ⟨hqb1, by linarith⟩
        refine ⟨hd1.trans (by gcongr; linarith), hd2.trans ?_, s, hswin, ?_⟩
        · rw [hWt]; exact mul_le_mul (by linarith) ha1 (by positivity) (by linarith)
        · have hcl := hclose s hswin
          calc ‖refPos φ a s (Z j) - refPos φ a s (Z k) - et qb s‖
              = ‖(refPos φ a s (Z j) - refPos φ a s (Z k) - e s) + (e s - et qb s)‖ := by
                congr 1; abel
            _ ≤ ‖refPos φ a s (Z j) - refPos φ a s (Z k) - e s‖ + ‖e s - et qb s‖ :=
                norm_add_le _ _
            _ ≤ Cc' * (l + H * (rangeOf β).xi β N H U) + H * (rangeOf β).xi β N H U :=
                add_le_add hs' hcl
            _ ≤ Cfe * (t.2 + H * (rangeOf β).xi β N H U) := by
                have hl0 : 0 ≤ lbar b' := by show 0 ≤ cutoffScale β N * 2 ^ b'; positivity
                show _ ≤ (Cc + 2 * Cc' + 2) * (lbar b' + H * (rangeOf β).xi β N H U)
                exact multNet_radius hCc hCc' hl0 hHξ.le hl2
    have hGc : ∀ qb ∈ Qset, (G qb).card ≤ m t - 1 := by
      intro qb hqb
      have hqbL : (qb : ℝ) * Kb ≤ LJ := (Finset.mem_filter.1 hqb).2
      have hθ : (qb, k, et qb) ∈ Θ t := Finset.mem_biUnion.2 ⟨qb, hQmem t qb hqbL,
        Finset.mem_image.2 ⟨(k, et qb), Finset.mem_product.2 ⟨Finset.mem_univ _,
          (het qb hqbL).1⟩, rfl⟩⟩
      exact Nat.le_sub_one_of_lt (hcnt _ hθ)
    have hQc : Qset.card ≤ 4 := (Finset.card_filter_le _ _).trans (multNet_window_card hK0.le hKb0
      (by linarith) (mul_nonneg (Nat.cast_nonneg _) hK0.le))
    -- the count
    have hl0 : 0 ≤ t.2 := by show 0 ≤ cutoffScale β N * 2 ^ b'; positivity
    obtain ⟨hD0, hDt⟩ := multNet_Dstar_le (r := rangeOf β) (β := β) (N := N) (H := H) (U := U)
      (w := w) (w' := t.1) (l := l) (l' := t.2) hL0 hHξ hη0 hmn0 hKle hKb0
      (by rw [hWt]; exact ha2) hl0 hlb'
    have hn : (((multNetPartners φ β Z Cc U H a LJ i \ 𝒪).erase k).filter (fun j =>
        multTest φ β N Cc' U H a LJ w l q e (Z i) (Z k) (Z j))).card ≤
        4 * ⌊(rangeOf β).Dstar β N H U t.1 t.2 / 64⌋₊ := by
      have h1 := Finset.card_le_card hsub
      have h2 : (Qset.biUnion G).card ≤ Qset.card * (m t - 1) := by
        have := Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ _ hGc)
        rwa [smul_eq_mul] at this
      have h3 : m t - 1 = ⌊(rangeOf β).Dstar β N H U t.1 t.2 / 64⌋₊ := Nat.add_sub_cancel _ _
      have h4 := Nat.mul_le_mul_right (m t - 1) hQc
      rw [h3] at h2 h4
      omega
    exact multNet_count_real hD0 hDt hn

/-- rev3 L1847-1868 (B.5.10).  Proof: `mult_net_start_of_family (mult_net_family first_estimate)`. -/
theorem mult_net_start : MultNetStartStatement :=
  mult_net_start_of_family (mult_net_family first_estimate)

/-- rev3 L1847-1868 (B.5.10).  Proof (the paper's, "condition on `z_i` and use the deletion
argument of Lemma `delete` for all centres and intervals at once"): the union over the starts and
`eq:transfer` (`mult_net_of_start`) reduce to a fixed start under a product law
(`MultNetStartStatement`); there the deletion argument (`multNet_delete`: greedy disjoint groups,
conditioning on `z_i` and the centres, union bound) is applied to the finite test family of
`mult_net_family` (dyadic tests, nets of representative paths, the first estimate). -/
theorem mult_net : MultNetStatement :=
  mult_net_of_start mult_net_start

end CoulombCutoff
