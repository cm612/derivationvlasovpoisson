module

public import CoulombCutoff.Long.S5Paths.ThirdParticle

/-!
# rev3 §5.7: decomposition of the extended-range multiplicity (node B.5.11)

Auxiliary file for `multiplicity_ext_of_visit` (`ProofPaths.lean`, rev3 L2006-2016), in the pattern
of `MultiplicityAux.lean` (`mult_det`, `mult_net`):

* `MultExtDetStatement` (deterministic, proved: `mult_ext_det`): up to the stops, an encounter of
  a possible partner `j` with a centre `k` within `l < Hξ` at relative speed in `[W, 2W]` on the
  smaller interval `q`, before the individual stop of `j`, gives the two reference visits of
  `visitTest`: `d(z_j, z_i) ≲ U`, `min_{[0, L_J]} |x_s(z_j) - x_s(z_i)| ≲ ρ = Hη` (`j` is a possible
  partner of `i`) and `|x_s(z_j) - x_s(z_k) - e(s)| ≲ ρ' = Hξ` at some `s` of the interval, for the
  path `e = e_k` (initial value `0`, Lipschitz `O(η)`, `|e| ≲ Hη` on `[0, L_J]` up to the stops);
* `MultExtNetStatement` (probabilistic, `mult_ext_net`, proved from `hv`): outside probability
  `O(N^{-D})`, for every extended-range scale with `h < 3`, centre `i` and test `(w, l)`,
  `l < Hξ`, one omitted set `𝒪` of `≤ C_c ℳ` labels such that for every interval `q`, every centre
  `k` with `D_1 = d(z_i, z_k) ≥ L^{-6.35}` and every admissible path `e`, at most
  `L^{0.005}(F + N ρ (ρ')² U³ max(1, U/D_1))` remaining partners pass `visitTest`: the deletion
  argument of Lemma `delete` with the joint visit probability `VisitTwiceStatement`.  Proved from
  `MultExtStartStatement` (`mult_ext_start`: the same bad event `MultExtBad` for the marks at a
  fixed start under the product law `μ^{⊗N}`, `μ ≤ (1 + C_g) g_a dz`, at a path scale
  `(U, H, a, L_J)` with `h < 3` and on its window `[0, L_J]`, with probability
  `≤ N^{-(D+2)} e^{-Bℳ}`) by the union over the starts and `eq:transfer`
  (`mult_ext_net_of_start`: local starts at the largest window `multNet_local_max`, the bad event
  is monotone in the window `multExt_bad_mono`; global scales at time `0`).
  `mult_ext_start` is proved from the test family `MultExtFamilyStatement` (`mult_ext_family`,
  proved from `hv`: grid speeds, dyadic classes `multExtLow` of `D_1`, nets of paths, the joint
  visit probability, the arithmetic `multExt_arith`) by the generic deletion argument
  `multNet_delete` (`MultNetAux.lean`) in `mult_ext_start_of_family`.

Differs from the paper: as in `MultiplicityAux.lean`, the net of representatives is internal to the
probabilistic statement (stated for every admissible path); the visit of `k` is tested on the
smaller interval `q` (the window of `multTest`), the visit of `i` on `[0, L_J]`.  The retained
test `d(z_j, z_k) ≍ W` (L1984) is not part of `visitTest`.  In the test family the group size
`m` and the probability `p` depend on the test `θ` (through the dyadic class of `D_1`, the
paper's `m_k`); the classes are taken from below (`L^{-6.35} 2^b ≤ D_1`, the top class `b = N - 1`
absorbing `D_1 ≥ U`); a representative test has the constant `C_c' + 1`.

Main declarations: `visitTest`, `MultExtDetStatement`, `mult_ext_det`, `MultExtNetStatement`,
`mult_ext_net`, `multExtPartners`, `MultExtBad`, `MultExtStartStatement`, `mult_ext_start`,
`mult_ext_net_of_start`, `MultExtFamilyStatement`, `mult_ext_start_of_family`, `mult_ext_family`,
`multExtLow`, `multExtP`, `multExt_arith`, `multExt_bad_mono`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- The two reference visits of the joint visit estimate (rev3 L1982-2004) with comparison
constant `C_c'`, for the marks `z_i, z_k, z_j` at the start `a`, the smaller interval
`[qK, qK + min(K, L_J - qK)]` (elapsed time) and the path `e`: `d(z_j, z_i) ≤ C_c' U`,
`|x_s(z_j) - x_s(z_i)| ≤ C_c' Hη` at some `s ∈ [0, L_J]` and
`|x_s(z_j) - x_s(z_k) - e(s)| ≤ C_c' Hξ` at some `s` of the interval. -/
def visitTest (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (Cc U H a LJ w : ℝ) (q : ℕ)
    (e : ℝ → Pos) (zi zk zj : Phase) : Prop :=
  phaseDist zj zi ≤ Cc * U ∧
  (∃ s ∈ Set.Icc (0 : ℝ) LJ, ‖refPos φ a s zj - refPos φ a s zi‖ ≤ Cc * (H * etaScale β N)) ∧
  ∃ s ∈ Set.Icc ((q : ℝ) * (rangeOf β).Ksc N H U w)
      ((q : ℝ) * (rangeOf β).Ksc N H U w +
        min ((rangeOf β).Ksc N H U w) (LJ - q * (rangeOf β).Ksc N H U w)),
    ‖refPos φ a s zj - refPos φ a s zk - e s‖ ≤ Cc * (H * (rangeOf β).xi β N H U)

/-- **The deterministic part of the extended-range multiplicity** (rev3 L2006-2010, with
L1833-1846; B.5.11): for the datum and `B, C_s, Δ, C_c` there is `C_c' ≥ 1` such that, up to the
stops, for every scale, centre `i`, test `(w, l)` with `l < Hξ`, smaller interval `q` and centre
`k` there is a path `e` with `|e| ≤ C_c' Hη` on `[0, L_J]`, Lipschitz `C_c' η`, such that every
possible partner `j ≠ k` of `i` meeting `k` on the interval `q` before its individual stop passes
`visitTest` with `e`. -/
def MultExtDetStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc →
  ∃ Cc' : ℝ, 1 ≤ Cc' ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N,
    IsParticleFlow Kε Φ → ∀ Z₀ : Config N, ∀ ts ∈ Set.Icc (0 : ℝ) T,
    (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
      B Cs ts Z₀ →
    ∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ i : Fin N, ∀ w l : ℝ,
      cutoffScale β N ≤ l → l < H * (rangeOf β).xi β N H U →
    ∀ q : ℕ, (q : ℝ) * (rangeOf β).Ksc N H U w ≤ LJ → ∀ k : Fin N,
    ∃ e : ℝ → Pos, (∀ s ∈ Set.Icc (0 : ℝ) LJ, ‖e s‖ ≤ Cc' * (H * etaScale β N)) ∧
      (∀ s s', ‖e s - e s'‖ ≤ Cc' * etaScale β N * |s - s'|) ∧
      ∀ j ∈ (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).partners
          Z₀ Cc U H a LJ i, j ≠ k →
        (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).MeetsBeforeStop
          Z₀ a ((rangeOf β).xi β N H U) j k (q * (rangeOf β).Ksc N H U w)
          (min ((q + 1) * (rangeOf β).Ksc N H U w) (min LJ (ts - a))) l (lScale N ^ (-w)) →
        visitTest φ β N Cc' U H a LJ w q e (Φ a Z₀ i) (Φ a Z₀ k) (Φ a Z₀ j)

/-- rev3 L2006-2010 (B.5.11).  Proof (as `mult_det`): `e` is the actual error `e_k` clamped to
`[0, ts - a]`; it vanishes at `0` and is `C_st η`-Lipschitz (`multAux_stab`, `multAux_errPos_lip`,
`C_st = (1 + 2 L_p) C_s`), so `|e| ≤ C_st η L_J ≤ C_st max(T,1) Hη` on `[0, L_J]`.  The visit of
`i` is the possible-partner condition.  At an encounter time `s`,
`x_s(z_j) - x_s(z_k) - e_k(s) = (X_j - X_k) - e_j(s)` with `|e_j(s)| ≤ ξ s ≤ max(T,1) Hξ`
(`multAux_errPos_indiv`) and `|X_j - X_k| ≤ l < Hξ`. -/
theorem mult_ext_det : MultExtDetStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc hB hCs hΔ hCc
  obtain ⟨G, R, Lip, -, -, hLip0, hcon⟩ := pathAux_consts hP
  have hT := hP.T_pos
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℝ, Lp = max Lip 1 := ⟨_, rfl⟩
  have hLp1 : 1 ≤ Lp := by rw [hLp]; exact le_max_right _ _
  have hLipLp : Lip ≤ Lp := by rw [hLp]; exact le_max_left _ _
  have hLp0 : 0 ≤ Lp := by linarith
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = (1 + 2 * Lp) * Cs := ⟨_, rfl⟩
  have hCst0 : 0 ≤ Cst := by rw [hCst]; exact mul_nonneg (by linarith) hCs.le
  have hT1 : 1 ≤ max T 1 := le_max_right _ _
  obtain ⟨Cc', hCc'⟩ : ∃ Cc' : ℝ,
      Cc' = max (max Cc (2 * max T 1)) (max Cst (Cst * max T 1)) := ⟨_, rfl⟩
  have hc1 : Cc ≤ Cc' := by rw [hCc']; exact (le_max_left _ _).trans (le_max_left _ _)
  have hc2 : 2 * max T 1 ≤ Cc' := by rw [hCc']; exact (le_max_right _ _).trans (le_max_left _ _)
  have hc3 : Cst ≤ Cc' := by rw [hCc']; exact (le_max_left _ _).trans (le_max_right _ _)
  have hc4 : Cst * max T 1 ≤ Cc' := by
    rw [hCc']; exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Cc', le_trans hCc hc1, ?_⟩
  intro f φ N Kε hS Φ hΦ Z₀ ts hts hbs U H a LJ hsc hat i w l hεl hlξ q hqK k
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
    with hpd
  have hN2 : 2 ≤ N := hS.two_le
  obtain ⟨-, -, hLipφ⟩ := hcon f φ N Kε hS
  have hLipφ' : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lp * ‖z - z'‖ := fun s hs t ht z z' =>
    (hLipφ s hs t ht z z').trans (mul_le_mul_of_nonneg_right hLipLp (norm_nonneg _))
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hcomp : ∀ s t r z, φ s t (φ t r z) = φ s r z :=
    IsVlasovCharacteristic.comp hω hS.sol hS.char
  have hself : ∀ t z, φ t t z = z := hS.char.self
  have hrr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, hU0, -, -, -, -, -, -⟩ := scale_exponents hrr hN2 hsc
  obtain ⟨ha0, haLJ⟩ := secAux_scale_basic hsc hH0 hΔ hT
  have hLJH := multAux_LJ_le hsc hH0
  set η := etaScale β N with hη
  set ξ := (rangeOf β).xi β N H U with hξ
  set K := (rangeOf β).Ksc N H U w with hK
  have hη0 : 0 ≤ η := by
    rw [hη, etaScale_eq β (by omega : 0 < N)]
    exact (Real.rpow_pos_of_pos (by linarith [one_lt_lScale hN2]) _).le
  have hξ0 : 0 ≤ ξ := by
    rw [hξ]; unfold PathRange.xi
    exact mul_nonneg hη0 (Real.rpow_pos_of_pos (by linarith [one_lt_lScale hN2]) _).le
  set σ := ts - a with hσ
  have hσ0 : 0 ≤ σ := by rw [hσ]; linarith
  have htsT : ts ≤ T := hts.2
  have hLJ0 : 0 ≤ LJ := by
    rcases hsc with ⟨-, -, hLJ, -, -⟩ | ⟨-, -, -, -, h0, -, -⟩
    · rw [hLJ]; exact hT.le
    · exact h0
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
  have h0k : pd.errPos Z₀ a 0 k = 0 := by
    simp only [hpd, PathData.errPos, refPos, add_zero, hself, sub_self]
  refine ⟨fun s => pd.errPos Z₀ a (max 0 (min s σ)) k, ?_, ?_, ?_⟩
  · intro s hs
    have h1 := hlipk _ (hclamp s) 0 ⟨le_rfl, hσ0⟩
    rw [h0k, sub_zero, sub_zero] at h1
    have hc0 : 0 ≤ max 0 (min s σ) := le_max_left _ _
    have hcs : max 0 (min s σ) ≤ LJ :=
      max_le hLJ0 ((min_le_left _ _).trans hs.2)
    rw [abs_of_nonneg hc0] at h1
    calc ‖pd.errPos Z₀ a (max 0 (min s σ)) k‖ ≤ Cst * η * max 0 (min s σ) := h1
      _ ≤ Cst * η * (max T 1 * H) :=
          mul_le_mul_of_nonneg_left (hcs.trans hLJH) (mul_nonneg hCst0 hη0)
      _ = (Cst * max T 1) * (H * η) := by ring
      _ ≤ Cc' * (H * η) := mul_le_mul_of_nonneg_right hc4 (mul_nonneg hH0.le hη0)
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
    obtain ⟨s, hs, hind, hxl, -⟩ := hmeet
    have hj' := (Finset.mem_filter.1 hj).2
    obtain ⟨-, -, hdij, s₁, hs₁, hvis⟩ := hj'
    have hK0 : 0 ≤ K := by
      rw [hK]; exact (Real.rpow_pos_of_pos (by linarith [one_lt_lScale hN2]) _).le
    have hs0 : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg _) hK0) hs.1
    have hsK : s ≤ ((q : ℝ) + 1) * K := hs.2.trans (min_le_left _ _)
    have hsLJ : s ≤ LJ := hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsσ : s ≤ σ := hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨?_, ⟨s₁, hs₁, ?_⟩, s, ⟨hs.1, ?_⟩, ?_⟩
    · rw [multAux_dist_comm]
      exact hdij.trans (mul_le_mul_of_nonneg_right hc1 hU0.le)
    · rw [norm_sub_rev]
      calc ‖refPos φ a s₁ (Φ a Z₀ i) - refPos φ a s₁ (Φ a Z₀ j)‖ ≤ Cc * H * η := hvis
        _ = Cc * (H * η) := by ring
        _ ≤ Cc' * (H * η) := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hH0.le hη0)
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
        calc ξ * s ≤ ξ * (max T 1 * H) := mul_le_mul_of_nonneg_left (hsLJ.trans hLJH) hξ0
          _ = max T 1 * (H * ξ) := by ring
      have hHξ0 : 0 ≤ H * ξ := mul_nonneg hH0.le hξ0
      calc ‖((Φ (a + s) Z₀ j).1 - (Φ (a + s) Z₀ k).1) - pd.errPos Z₀ a s j‖
          ≤ ‖(Φ (a + s) Z₀ j).1 - (Φ (a + s) Z₀ k).1‖ + ‖pd.errPos Z₀ a s j‖ := norm_sub_le _ _
        _ ≤ H * ξ + max T 1 * (H * ξ) := by linarith
        _ ≤ (2 * max T 1) * (H * ξ) := by nlinarith
        _ ≤ Cc' * (H * ξ) := mul_le_mul_of_nonneg_right hc2 hHξ0

/-- **The probabilistic part of the extended-range multiplicity** (rev3 L2006-2016; B.5.11): for
the datum, `B, C_s, Δ, C_c, C_c', D` there is `C` such that, up to the stops, outside
`initialLaw`-probability `C N^{-D}`, for `67/120 < β`, every scale with `h < 3`, centre `i` and
test `(w, l)` with `l < Hξ`, there is one set `𝒪` of `≤ C_c ℳ` labels such that for every smaller
interval `q`, centre `k` with `D_1 = d(z_i, z_k) ≥ L^{-6.35}` and admissible path `e`
(`|e| ≤ C_c' Hη` on `[0, L_J]`, Lipschitz `C_c' η`) at most
`L^{0.005}(F + N ρ (ρ')² U³ max(1, U/D_1))` possible partners `j ≠ k` outside `𝒪` pass
`visitTest` (constant `C_c'`). -/
def MultExtNetStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc Cc' D : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc → 1 ≤ Cc' → 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
          (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
            B Cs ts Z₀ ∧ 67 / 120 < β ∧
          ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ hExpo N H < 3 ∧
          ∃ i : Fin N, ∃ w l : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) ∧
            cutoffScale β N ≤ l ∧ l ≤ (rangeOf β).bsc N ∧ l < H * (rangeOf β).xi β N H U ∧
          ¬ ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ Cc * (rangeOf β).Mcal N H U ∧
            ∀ q : ℕ, (q : ℝ) * (rangeOf β).Ksc N H U w ≤ LJ → ∀ k : Fin N,
              lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist (Φ a Z₀ i) (Φ a Z₀ k) → ∀ e : ℝ → Pos,
              (∀ s ∈ Set.Icc (0 : ℝ) LJ, ‖e s‖ ≤ Cc' * (H * etaScale β N)) →
              (∀ s s', ‖e s - e s'‖ ≤ Cc' * etaScale β N * |s - s'|) →
              (((((⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).partners
                  Z₀ Cc U H a LJ i \ 𝒪).erase k).filter (fun j =>
                visitTest φ β N Cc' U H a LJ w q e (Φ a Z₀ i) (Φ a Z₀ k) (Φ a Z₀ j))).card : ℝ) ≤
                lScale N ^ (0.005 : ℝ) * ((rangeOf β).Fnet β N H U w +
                  N * (H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 *
                    max 1 (U / phaseDist (Φ a Z₀ i) (Φ a Z₀ k)))} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- The possible partners of `i` for the marks `Z` at the start `a` (the mark-level form of
`PathData.partners`, rev3 L1693-1700). -/
noncomputable def multExtPartners (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) {N : ℕ} (Z : Config N)
    (Cc U H a LJ : ℝ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => j ≠ i ∧ U / Cc ≤ phaseDist (Z i) (Z j) ∧
    phaseDist (Z i) (Z j) ≤ Cc * U ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
      ‖refPos φ a s (Z i) - refPos φ a s (Z j)‖ ≤ Cc * H * etaScale β N)

/-- The bad event of `mult_ext_net` for the marks `Z` at the start `(U, H, a)` on the window
`[0, L_J]` (rev3 L2006-2016): some centre `i` and test `(w, l)`, `l < Hξ`, for which no set `𝒪`
of `≤ C_c ℳ` labels leaves at most `L^{0.005}(F + N ρ (ρ')² U³ max(1, U/D_1))` remaining
possible partners passing `visitTest` for every smaller interval `q`, centre `k` with
`D_1 ≥ L^{-6.35}` and admissible path `e`. -/
def MultExtBad (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) {N : ℕ} (Cc Cc' U H a LJ : ℝ)
    (Z : Config N) : Prop :=
  ∃ i : Fin N, ∃ w l : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) ∧
    cutoffScale β N ≤ l ∧ l ≤ (rangeOf β).bsc N ∧ l < H * (rangeOf β).xi β N H U ∧
  ¬ ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ Cc * (rangeOf β).Mcal N H U ∧
    ∀ q : ℕ, (q : ℝ) * (rangeOf β).Ksc N H U w ≤ LJ → ∀ k : Fin N,
      lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist (Z i) (Z k) → ∀ e : ℝ → Pos,
      (∀ s ∈ Set.Icc (0 : ℝ) LJ, ‖e s‖ ≤ Cc' * (H * etaScale β N)) →
      (∀ s s', ‖e s - e s'‖ ≤ Cc' * etaScale β N * |s - s'|) →
      ((((multExtPartners φ β Z Cc U H a LJ i \ 𝒪).erase k).filter (fun j =>
        visitTest φ β N Cc' U H a LJ w q e (Z i) (Z k) (Z j))).card : ℝ) ≤
        lScale N ^ (0.005 : ℝ) * ((rangeOf β).Fnet β N H U w +
          N * (H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 *
            max 1 (U / phaseDist (Z i) (Z k)))

/-- **The extended-range multiplicity at a fixed start, product law** (rev3 L2006-2016; B.5.11):
for i.i.d. marks `Z ∼ μ^{⊗N}` with `μ ≤ (1 + C_g) g_a dz`, in the extended range, at a path scale
`(U, H, a, L_J)` with `h < 3`, the bad event `MultExtBad` (on the window `[0, L_J]` of the scale)
has probability `≤ N^{-(D+2)} e^{-Bℳ}` for `N ≥ N₁`. -/
def MultExtStartStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Δ Cc Cc' D B : ℝ, 0 < Δ → 1 ≤ Cc → 1 ≤ Cc' → 0 < D → 0 < B → ∃ N₁ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₁ ≤ N → 67 / 120 < β →
    ∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → hExpo N H < 3 →
    a ∈ Set.Icc (0 : ℝ) T →
    ∀ μ : Measure Phase, IsProbabilityMeasure μ →
      (∀ S : Set Phase, μ S ≤ ENNReal.ofReal (1 + Cg) *
        vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a S) →
      Measure.pi (fun _ : Fin N => μ) {Z | MultExtBad φ β Cc Cc' U H a LJ Z} ≤
        ENNReal.ofReal ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * (rangeOf β).Mcal N H U)))

open Classical in
/-- **The extended-range test family at a fixed start** (rev3 L1982-2016; B.5.11): under the
hypotheses of `MultExtStartStatement`, for `N ≥ N₁` there are a finite set `𝒯` of grid speeds
`w̄` and for each `t ∈ 𝒯` a finite family `Θ t` of tests `θ = ((q, b), k, ẽ)` (interval of the
`K(w̄)`-grid, dyadic class `b` of `D_1 = d(z_i, z_k)`, centre, representative path) with relations
`A t θ` on `(z_i, z_k, z_j)`, group sizes `m t θ ≥ 1` and conditional probabilities
`p t θ ≥ N^{-2}` satisfying the hypotheses of `multNet_delete` with one `x ∈ [0, 1]`, with
`2 N |𝒯| x^{M+1} ≤ N^{-(D+2)} e^{-Bℳ}`, `M = ⌊C_c ℳ⌋`, and such that every configuration in
`MultExtBad` is bad for the deletion argument of some centre `i` and some `t ∈ 𝒯`.  (The group
size depends on the class of `D_1`, hence on `θ`.) -/
def MultExtFamilyStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Δ Cc Cc' D B : ℝ, 0 < Δ → 1 ≤ Cc → 1 ≤ Cc' → 0 < D → 0 < B → ∃ N₁ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₁ ≤ N → 67 / 120 < β →
    ∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → hExpo N H < 3 →
    a ∈ Set.Icc (0 : ℝ) T →
    ∀ μ : Measure Phase, IsProbabilityMeasure μ →
      (∀ S : Set Phase, μ S ≤ ENNReal.ofReal (1 + Cg) *
        vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a S) →
    ∃ 𝒯 : Finset ℝ, ∃ Θ : ℝ → Finset ((ℕ × ℕ) × Fin N × (ℝ → Pos)),
    ∃ A : ℝ → (ℕ × ℕ) × Fin N × (ℝ → Pos) → Set (Phase × Phase × Phase),
    ∃ m : ℝ → (ℕ × ℕ) × Fin N × (ℝ → Pos) → ℕ, ∃ p : ℝ → (ℕ × ℕ) × Fin N × (ℝ → Pos) → ℝ,
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      2 * (N : ℝ) * 𝒯.card * x ^ (⌊Cc * (rangeOf β).Mcal N H U⌋₊ + 1) ≤
        (N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * (rangeOf β).Mcal N H U)) ∧
      (∀ t ∈ 𝒯, ∀ θ ∈ Θ t, 1 ≤ m t θ ∧ ((N : ℝ) ^ 2)⁻¹ ≤ p t θ ∧
        2 * (Θ t).card * (N.choose (m t θ) : ℝ) * ((N : ℝ) ^ 2 * p t θ ^ m t θ) ≤ x ^ m t θ ∧
        MeasurableSet (A t θ) ∧
          ∀ zi zk : Phase, μ {zj | (zi, zk, zj) ∈ A t θ} ≤ ENNReal.ofReal (p t θ)) ∧
      ∀ Z : Config N, MultExtBad φ β Cc Cc' U H a LJ Z → ∃ i : Fin N, ∃ t ∈ 𝒯,
        ¬ ∃ 𝒪 : Finset (Fin N), 𝒪.card ≤ ⌊Cc * (rangeOf β).Mcal N H U⌋₊ ∧
          ∀ θ ∈ Θ t, (((Finset.univ.erase i \ 𝒪).erase θ.2.1).filter
            (fun j => (Z i, Z θ.2.1, Z j) ∈ A t θ)).card < m t θ

/-- rev3 L2006-2016 (B.5.11): the extended-range multiplicity at a fixed start from the test
family: union over the centres `i` and the grid speeds `t ∈ 𝒯` of the deletion bound
`multNet_delete` (as `mult_net_start_of_family`, with group sizes depending on the test). -/
theorem mult_ext_start_of_family (hfam : MultExtFamilyStatement) : MultExtStartStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc Cc' D B hΔ hCc hCc' hD hB
  obtain ⟨N₁, hN₁⟩ := hfam ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc Cc' D B hΔ hCc hCc' hD hB
  refine ⟨N₁, fun f φ N Kε hS hN hβ U H a LJ hsc h3 ha μ hμ hμle => ?_⟩
  obtain ⟨𝒯, Θ, A, m, p, x, hx0, hx1, hfin, ht, hcov⟩ :=
    hN₁ f φ N Kε hS hN hβ U H a LJ hsc h3 ha μ hμ hμle
  set M : ℕ := ⌊Cc * (rangeOf β).Mcal N H U⌋₊ with hM
  have hsub : {Z | MultExtBad φ β Cc Cc' U H a LJ Z} ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin N)),
      ⋃ t ∈ 𝒯, {Z | ¬ ∃ 𝒪 : Finset (Fin N), 𝒪.card ≤ M ∧
          ∀ θ ∈ Θ t, (((Finset.univ.erase i \ 𝒪).erase θ.2.1).filter
            (fun j => (Z i, Z θ.2.1, Z j) ∈ A t θ)).card < m t θ} := by
    intro Z hZ
    obtain ⟨i, t, htT, hno⟩ := hcov Z hZ
    exact Set.mem_biUnion (Finset.mem_univ i) (Set.mem_biUnion htT hno)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Measure.pi (fun _ : Fin N => μ) (⋃ t ∈ 𝒯, {Z | ¬ ∃ 𝒪 : Finset (Fin N), 𝒪.card ≤ M ∧
          ∀ θ ∈ Θ t, (((Finset.univ.erase i \ 𝒪).erase θ.2.1).filter
            (fun j => (Z i, Z θ.2.1, Z j) ∈ A t θ)).card < m t θ}) ≤
        ENNReal.ofReal (𝒯.card * (2 * x ^ (M + 1))) := by
    intro i _
    refine (measure_biUnion_finset_le _ _).trans ?_
    have h1 : ∀ t ∈ 𝒯, Measure.pi (fun _ : Fin N => μ) {Z | ¬ ∃ 𝒪 : Finset (Fin N),
        𝒪.card ≤ M ∧ ∀ θ ∈ Θ t, (((Finset.univ.erase i \ 𝒪).erase θ.2.1).filter
          (fun j => (Z i, Z θ.2.1, Z j) ∈ A t θ)).card < m t θ} ≤
        ENNReal.ofReal (2 * x ^ (M + 1)) := by
      intro t htT
      exact multNet_delete μ i (Θ t) (fun θ => θ.2.1) (A t) (m t) (p t) x M
        (fun θ hθ' => (ht t htT θ hθ').2.2.2.1) (fun θ hθ' => (ht t htT θ hθ').2.2.2.2)
        (fun θ hθ' => (ht t htT θ hθ').2.1) (fun θ hθ' => (ht t htT θ hθ').1) hx0 hx1
        (fun θ hθ' => (ht t htT θ hθ').2.2.1)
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

/-! ### Ingredients of the extended test family -/

/-- The lower end `L^{-6.35} 2^b` of the `b`-th dyadic class of `D_1 = d(z_i, z_k)`. -/
noncomputable def multExtLow (N : ℕ) (b : ℕ) : ℝ := lScale N ^ (-(6.35 : ℝ)) * 2 ^ b

/-- `ρ (ρ')² U³ max(1, U/D̲_b)`, `ρ = Hη`, `ρ' = Hξ`: the joint visit probability of the class
`b` divided by its constant. -/
noncomputable def multExtP (β : ℝ) (N : ℕ) (H U : ℝ) (b : ℕ) : ℝ :=
  (H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 * max 1 (U / multExtLow N b)

/-- A set `{z | ∃ s ∈ [s₁, s₂], g(s, z) ≤ c}` is closed for jointly continuous `g`
(compactness of `[s₁, s₂]`). -/
theorem multExt_isClosed_exists {X : Type*} [TopologicalSpace X] {s₁ s₂ c : ℝ} {g : ℝ → X → ℝ}
    (hg : Continuous (fun p : ℝ × X => g p.1 p.2)) :
    IsClosed {z : X | ∃ s ∈ Set.Icc s₁ s₂, g s z ≤ c} := by
  have hcont : Continuous (fun p : Set.Icc s₁ s₂ × X => g p.1 p.2) :=
    hg.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  have hcl : IsClosed {p : Set.Icc s₁ s₂ × X | g p.1 p.2 ≤ c} :=
    isClosed_le hcont continuous_const
  have := isClosedMap_snd_of_compactSpace (X := Set.Icc s₁ s₂) (Y := X) _ hcl
  convert this using 1
  ext z
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨(⟨s, hs⟩, z), h, rfl⟩
  · rintro ⟨⟨⟨s, hs⟩, z'⟩, h, rfl⟩
    exact ⟨s, hs, h⟩

/-- The relation of the extended test family is closed: `D̲ ≤ d(z_i, z_k)` and `visitTest` with
a continuous path `e`. -/
theorem multExt_isClosed_test {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hω : ω = 1 ∨ ω = -1) (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    (β : ℝ) (N : ℕ) (Cc U H a LJ w lo : ℝ) (q : ℕ) {e : ℝ → Pos} (he : Continuous e) :
    IsClosed {z : Phase × Phase × Phase | lo ≤ phaseDist z.1 z.2.1 ∧
      visitTest φ β N Cc U H a LJ w q e z.1 z.2.1 z.2.2} := by
  have hc := IsVlasovCharacteristic.continuous hω hf hφ
  have hx1 : Continuous (fun p : ℝ × (Phase × Phase × Phase) => refPos φ a p.1 p.2.1) := by
    unfold refPos
    exact continuous_fst.comp (hc.comp (by fun_prop :
      Continuous fun p : ℝ × (Phase × Phase × Phase) => (a + p.1, a, p.2.1)))
  have hx2 : Continuous (fun p : ℝ × (Phase × Phase × Phase) => refPos φ a p.1 p.2.2.1) := by
    unfold refPos
    exact continuous_fst.comp (hc.comp (by fun_prop :
      Continuous fun p : ℝ × (Phase × Phase × Phase) => (a + p.1, a, p.2.2.1)))
  have hx3 : Continuous (fun p : ℝ × (Phase × Phase × Phase) => refPos φ a p.1 p.2.2.2) := by
    unfold refPos
    exact continuous_fst.comp (hc.comp (by fun_prop :
      Continuous fun p : ℝ × (Phase × Phase × Phase) => (a + p.1, a, p.2.2.2)))
  have hv1 := multExt_isClosed_exists (s₁ := 0) (s₂ := LJ) (c := Cc * (H * etaScale β N))
    (g := fun s (z : Phase × Phase × Phase) => ‖refPos φ a s z.2.2 - refPos φ a s z.1‖)
    ((hx3.sub hx1).norm)
  have hv2 := multExt_isClosed_exists (s₁ := (q : ℝ) * (rangeOf β).Ksc N H U w)
    (s₂ := (q : ℝ) * (rangeOf β).Ksc N H U w +
      min ((rangeOf β).Ksc N H U w) (LJ - q * (rangeOf β).Ksc N H U w))
    (c := Cc * (H * (rangeOf β).xi β N H U))
    (g := fun s (z : Phase × Phase × Phase) => ‖refPos φ a s z.2.2 - refPos φ a s z.2.1 - e s‖)
    (((hx3.sub hx2).sub (he.comp continuous_fst)).norm)
  have hd1 : Continuous (fun z : Phase × Phase × Phase => phaseDist z.1 z.2.1) := by
    unfold phaseDist; fun_prop
  have hd2 : Continuous (fun z : Phase × Phase × Phase => phaseDist z.2.2 z.1) := by
    unfold phaseDist; fun_prop
  have : {z : Phase × Phase × Phase | lo ≤ phaseDist z.1 z.2.1 ∧
      visitTest φ β N Cc U H a LJ w q e z.1 z.2.1 z.2.2} =
      {z | lo ≤ phaseDist z.1 z.2.1} ∩ ({z | phaseDist z.2.2 z.1 ≤ Cc * U} ∩
        ({z : Phase × Phase × Phase | ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos φ a s z.2.2 - refPos φ a s z.1‖ ≤ Cc * (H * etaScale β N)} ∩
          {z : Phase × Phase × Phase | ∃ s ∈ Set.Icc ((q : ℝ) * (rangeOf β).Ksc N H U w)
            ((q : ℝ) * (rangeOf β).Ksc N H U w +
              min ((rangeOf β).Ksc N H U w) (LJ - q * (rangeOf β).Ksc N H U w)),
            ‖refPos φ a s z.2.2 - refPos φ a s z.2.1 - e s‖ ≤
              Cc * (H * (rangeOf β).xi β N H U)})) := by
    ext z; simp only [visitTest, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [this]
  exact (isClosed_le continuous_const hd1).inter ((isClosed_le hd2 continuous_const).inter
    (hv1.inter hv2))

/-- The class comparison: for `0 < D̲ ≤ d` with `d < 2D̲` or `U ≤ D̲`,
`max(1, U/D̲) ≤ 2 max(1, U/d)`. -/
theorem multExt_max_le {U d Dl : ℝ} (hU : 0 < U) (hDl : 0 < Dl) (hd : Dl ≤ d)
    (h : d < 2 * Dl ∨ U ≤ Dl) : max 1 (U / Dl) ≤ 2 * max 1 (U / d) := by
  have h1 := le_max_left 1 (U / d)
  have h2 := le_max_right 1 (U / d)
  refine max_le (by linarith) ?_
  rcases h with h | h
  · have hd0 : 0 < d := lt_of_lt_of_le hDl hd
    have : U / Dl ≤ 2 * (U / d) := by
      rw [div_le_iff₀ hDl, show 2 * (U / d) * Dl = U * (2 * Dl / d) by ring]
      have : 1 ≤ 2 * Dl / d := by rw [le_div_iff₀ hd0]; linarith
      nlinarith
    linarith
  · have : U / Dl ≤ 1 := by rw [div_le_one hDl]; exact h
    linarith

/-- **The exponents of the extended test family** (rev3 L2006-2016; B.5.11/B.5.12): for
`β ∈ [1/2, 14/25]`, `C_c' ≥ 1`, `C_p ≥ 0`, for `N` large and every path scale: `V ≤ 1`,
`2 < V 2^N` (the grid speeds `V 2^a ≤ 2` have `a < N`), `U ≤ D̲_{N-1}` (top class), and for every
`w` and class `b`, with `D_ext = L^{0.005}(F(w) + N ρ(ρ')²U³ max(1, U/D̲_b))`,
`m = ⌊D_ext/64⌋ + 1`, `p = max(C_p ρ(ρ')²U³ max(1, U/D̲_b), N^{-2})` and the test count
`Θ = (L_J/K + 1) N N (2⌈R/g⌉ + 1)^{3(⌈C_c' η K/g⌉ + 1)}` (`R = C_c' η (H + L_J)`, `g = Hξ/4`):
`2 Θ binom(N, m) N² p^m ≤ x^m`, `x = L^{-1/500}`.  Proof: `multArith_scale`,
`multArith_large(3)`, `multArith_theta`, `multArith_final` (with `Θ ≤ L^{10} N² L^{15(4C_c'+2)F}`). -/
theorem multExt_arith {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {T Cc' Cp : ℝ}
    (hT : 0 < T) (hCc' : 1 ≤ Cc') (hCp : 0 ≤ Cp) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
    ∀ Δ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ →
    (rangeOf β).Vcut N H U ≤ 1 ∧ 2 < (rangeOf β).Vcut N H U * 2 ^ N ∧
    U ≤ multExtLow N (N - 1) ∧
    ∀ w : ℝ, ∀ b : ℕ,
      2 * ((LJ / (rangeOf β).Ksc N H U w + 1) * N * N *
          (2 * (⌈Cc' * etaScale β N * (H + LJ) / (H * (rangeOf β).xi β N H U / 4)⌉₊ : ℝ) + 1) ^
            (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U w /
              (H * (rangeOf β).xi β N H U / 4)⌉₊ + 1))) *
        (N.choose (⌊lScale N ^ (0.005 : ℝ) * ((rangeOf β).Fnet β N H U w +
            N * multExtP β N H U b) / 64⌋₊ + 1) : ℝ) *
        ((N : ℝ) ^ 2 * (max (Cp * multExtP β N H U b) ((N : ℝ) ^ 2)⁻¹) ^
          (⌊lScale N ^ (0.005 : ℝ) * ((rangeOf β).Fnet β N H U w +
            N * multExtP β N H U b) / 64⌋₊ + 1)) ≤
        (lScale N ^ (-(1 / 500 : ℝ))) ^ (⌊lScale N ^ (0.005 : ℝ) * ((rangeOf β).Fnet β N H U w +
            N * multExtP β N H U b) / 64⌋₊ + 1) := by
  set C₁ : ℝ := 64 * Real.exp 1 * (Cp + 1) + 960000 * (4 * Cc' + 2) + 11456000 +
    (max T 1 + 1) + (8 * Cc' * (1 + max T 1) + 3) with hC₁
  obtain ⟨N₁, hN₁⟩ := multArith_large C₁
  obtain ⟨N₂, hN₂⟩ := multArith_large3
  refine ⟨max N₁ N₂, fun N hN Δ U H a LJ hsc => ?_⟩
  obtain ⟨hN2, hlam, h2N⟩ := hN₁ N (le_of_max_le_left hN)
  have h4N := hN₂ N (le_of_max_le_right hN)
  obtain ⟨hNL, hH0, hH1, hK9, hV6, -, -, -, hη0, hξ0, hηξ, -⟩ := multArith_scale hβ hN2 hsc
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨-, hU0, h0, h1, z0, z1, -, -⟩ := scale_exponents hr hN2 hsc
  obtain ⟨heV, -, heT, -, hzO, hzS, -, -⟩ := secAux_range_consts (β := β)
  have he1 := Real.exp_pos 1
  have hT1 : 1 ≤ max T 1 := le_max_right _ _
  have hc1 : 0 ≤ 64 * Real.exp 1 * (Cp + 1) := by positivity
  have hc2 : 0 ≤ 960000 * (4 * Cc' + 2) := by nlinarith
  have hc3 : 0 ≤ 8 * Cc' * (1 + max T 1) + 3 := by nlinarith
  have hlam5 : lScale N ^ (0.001 : ℝ) ≤ lScale N ^ (0.005 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  have hlam1 : lScale N ^ (0.001 : ℝ) ≤ lScale N := by
    have := Real.rpow_le_rpow_of_exponent_le hL.le (show (0.001 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hlam14 : lScale N ^ (0.001 : ℝ) ≤ lScale N ^ (1.4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  have hLJ0 : 0 ≤ LJ := by
    rcases hsc with ⟨-, -, hLJ, -⟩ | ⟨-, -, -, -, h0, -⟩
    · rw [hLJ]; exact hT.le
    · exact h0
  have hLJ := multAux_LJ_le hsc hH0
  have hKp : ∀ w, 0 < (rangeOf β).Ksc N H U w := fun w => Real.rpow_pos_of_pos hL0 _
  have hUN : U ≤ (N : ℝ) ^ 2 := by
    rcases hsc with ⟨-, -, -, -, hUR⟩ | ⟨-, hUN, -⟩
    · have hR1 : (rangeOf β).Rsc N ≤ 1 := by
        unfold PathRange.Rsc
        refine Real.rpow_le_one_of_one_le_of_nonpos hL.le ?_
        rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange]
      have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith
    · exact hUN
  refine ⟨?_, ?_, ?_, fun w b => ?_⟩
  · have hHinv : H⁻¹ = lScale N ^ hExpo N H := by
      rw [show hExpo N H = -Real.logb (lScale N) H from rfl, Real.rpow_neg hL0.le,
        Real.rpow_logb hL0 hL.ne' hH0]
    unfold PathRange.Vcut
    rw [hHinv, ← Real.rpow_add hL0]
    refine Real.rpow_le_one_of_one_le_of_nonpos hL.le ?_
    have hθ : (rangeOf β).theta N H U =
        (rangeOf β).eTheta + hExpo N H / 2 - 3 * (rangeOf β).zStar N H U / 2 := rfl
    rw [hθ]; linarith
  · have h78 : 1 < lScale N ^ (-6 : ℝ) * (N : ℝ) ^ 2 := by
      rw [hNL, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
      exact Real.one_lt_rpow hL (by norm_num)
    have h2 : 2 * (lScale N ^ (-6 : ℝ) * (N : ℝ) ^ 2) ≤ lScale N ^ (-6 : ℝ) * 2 ^ N := by
      have := mul_le_mul_of_nonneg_left h2N (Real.rpow_pos_of_pos hL0 (-6 : ℝ)).le
      linarith
    have h3 := mul_le_mul_of_nonneg_right hV6 (by positivity : (0 : ℝ) ≤ 2 ^ N)
    linarith
  · have h2N1 : (2 : ℝ) ^ N = 2 * 2 ^ (N - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hL635 : lScale N ^ (6.35 : ℝ) ≤ N := by
      rw [hNL]; exact Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
    have hinv : lScale N ^ (-(6.35 : ℝ)) * lScale N ^ (6.35 : ℝ) = 1 := by
      rw [← Real.rpow_add hL0]; norm_num
    have h1 : U * lScale N ^ (6.35 : ℝ) ≤ 2 ^ (N - 1) := by
      have h5 : U * lScale N ^ (6.35 : ℝ) ≤ (N : ℝ) ^ 2 * N :=
        mul_le_mul hUN hL635 (Real.rpow_pos_of_pos hL0 _).le (by positivity)
      have h6 : (N : ℝ) ^ 2 * N = (N : ℝ) ^ 3 := by ring
      rw [h2N1] at h4N
      have h7 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
      linarith
    unfold multExtLow
    calc U = lScale N ^ (-(6.35 : ℝ)) * (U * lScale N ^ (6.35 : ℝ)) := by
          rw [mul_left_comm, hinv, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hL0 _).le
  · have hΘ := multArith_theta (L := lScale N) (LJ := LJ) (N := (N : ℝ)) (Cc' := Cc') (T := T)
      hL (hKp w) (hK9 w) hLJ0 hLJ hH0 hH1 hη0 hξ0 hηξ hN0.le hCc' (by linarith) (by linarith)
    have hP0 : 0 ≤ multExtP β N H U b := by
      unfold multExtP
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_pos hH0 hη0).le (sq_nonneg _))
        (pow_pos hU0 3).le) (le_trans zero_le_one (le_max_left _ _))
    have hF1 : 1 ≤ (rangeOf β).Fnet β N H U w := by
      unfold PathRange.Fnet
      have := div_nonneg (mul_nonneg (hKp w).le hη0.le) (mul_pos hH0 hξ0).le
      linarith
    set Bb : ℝ := 2 * (⌈Cc' * etaScale β N * (H + LJ) / (H * (rangeOf β).xi β N H U / 4)⌉₊ : ℝ) + 1
      with hBb
    set E : ℕ := 3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U w /
      (H * (rangeOf β).xi β N H U / 4)⌉₊ + 1) with hE
    have hB0 : 0 ≤ Bb := by positivity
    have hX0 : 0 ≤ (LJ / (rangeOf β).Ksc N H U w + 1) * N * Bb ^ E :=
      mul_nonneg (mul_nonneg (add_nonneg (div_nonneg hLJ0 (hKp w).le) zero_le_one) hN0.le)
        (pow_nonneg hB0 _)
    have hΘ' : (LJ / (rangeOf β).Ksc N H U w + 1) * N * N * Bb ^ E ≤
        lScale N ^ (10 : ℝ) * (N : ℝ) ^ 2 * lScale N ^ (15 * (4 * Cc' + 2) *
          (1 + (rangeOf β).Ksc N H U w * etaScale β N / (H * (rangeOf β).xi β N H U))) := by
      calc (LJ / (rangeOf β).Ksc N H U w + 1) * N * N * Bb ^ E
          = (N : ℝ) * ((LJ / (rangeOf β).Ksc N H U w + 1) * N * Bb ^ E) := by ring
        _ ≤ (N : ℝ) * (lScale N ^ (10 : ℝ) * N * lScale N ^ (15 * (4 * Cc' + 2) *
            (1 + (rangeOf β).Ksc N H U w * etaScale β N / (H * (rangeOf β).xi β N H U)))) :=
          mul_le_mul_of_nonneg_left hΘ hN0.le
        _ = _ := by ring
    have hΘ0 : 0 ≤ (LJ / (rangeOf β).Ksc N H U w + 1) * N * N * Bb ^ E := by
      have := mul_nonneg hX0 hN0.le
      calc (0 : ℝ) ≤ _ := this
        _ = _ := by ring
    exact multArith_final hL hNL hΘ0 hΘ' hF1 hP0 hCp hCc' (by linarith) (by linarith)
      (by linarith)

/-- rev3 L1982-2016 (B.5.11).  The hypothesis `hv` is `VisitTwiceStatement` (`ProofPaths.lean`,
downstream of this file) written out, as for `mult_ext_start`.  Construction (steps (i), (ii) of
`mult_ext_start`; step (iii), the deletion, is `multNet_delete` in `mult_ext_start_of_family`):
`𝒯` = the grid speeds `w̄`, `W̄ = L^{-w̄} = V 2^a`, `a < N`; `Θ w̄` = the tests
`((q̄, b), k, ẽ)`, `q̄ K̄ ≤ L_J`, `b < N` the dyadic class `D̲_b = L^{-6.35} 2^b` of
`D_1 = d(z_i, z_k)`, `ẽ` in a net at precision `Hξ` of the admissible paths on the window of `q̄`
(`multNet_path_net`); `A = {D̲_b ≤ d(z_i, z_k)} ∩ visitTest` with `(w̄, q̄, ẽ)` and the constant
`C_c' + 1` (closed, `multExt_isClosed_test`); `m = ⌊D_ext(w̄, b)/64⌋ + 1`,
`D_ext(w̄, b) = L^{0.005}(F(w̄) + N ρ (ρ')² U³ max(1, U/D̲_b))`;
`p = max((1 + C_g) C ρ (ρ')² U³ max(1, U/D̲_b), N^{-2})` (`hv` with `C_c' + 1`,
`μ ≤ (1 + C_g) g_a`, the window of `q̄` lies in `[0, L_J]`); `x = L^{-1/500}`; the exponents are
`multNet_arith` (1) and `multExt_arith`.  Cover: for a bad `(i, w, l)` take
`W₀ = L^{-max(w,0)} ∈ [V, 1]` (`K(max(w,0)) = K(w)`), `W₀ ≤ W̄ ≤ 2W₀` (`multNet_dyadic`,
`a < N` since `2 < V 2^N`); then `K̄ ≤ K ≤ 3K̄`, `F(w̄) ≤ F(w)` (`multNet_K_ratio`), the window
of `q` meets at most `4` windows `q̄`; for `k` with `D_1 ≥ L^{-6.35}` take `b < N` with
`D̲_b ≤ D_1 < 2D̲_b`, or `b = N - 1` if `D_1 ≥ D̲_{N-1} ≥ U`, so
`max(1, U/D̲_b) ≤ 2 max(1, U/D_1)` (`multExt_max_le`); a pass of `(q, k, e)` is a pass of
`((q̄, b), k, ẽ_{q̄})`, and `4(m - 1) ≤ D_ext(w̄, b)/16 ≤ D_ext(w, D_1)`.
Differs from the paper: the group size depends on the class `b` of `D_1`, hence on the test `θ`
(the paper's `m_k`); the dyadic classes of `D_1` are taken from below (`D̲_b ≤ D_1`). -/
theorem mult_ext_family
    (hv : PathDet fun N _ _ Cc C e U H a LJ =>
      e.β ∈ Set.Ioc (67 / 120 : ℝ) (14 / 25) →
      let r := rangeOf e.β
      ∀ zi zk : Phase, lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist zi zk →
      ∀ ep : ℝ → Pos, (∀ s ∈ Set.Icc (0 : ℝ) LJ, ‖ep s‖ ≤ Cc * (H * etaScale e.β N)) →
        (∀ s s', ‖ep s - ep s'‖ ≤ Cc * etaScale e.β N * |s - s'|) →
        vlasovMeasure e.g a {zj | phaseDist zj zi ≤ Cc * U ∧
          (∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos e.φ a s zj - refPos e.φ a s zi‖ ≤ Cc * (H * etaScale e.β N)) ∧
          ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos e.φ a s zj - refPos e.φ a s zk - ep s‖ ≤ Cc * (H * r.xi e.β N H U)} ≤
          ENNReal.ofReal (C * (H * etaScale e.β N) * (H * r.xi e.β N H U) ^ 2 * U ^ 3 *
            max 1 (U / phaseDist zi zk))) :
    MultExtFamilyStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc Cc' D B hΔ hCc hCc' hD hB
  have hT := hP.T_pos
  have hCg : 0 < Cg := hP.moll_const.1
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  set Cv : ℝ := Cc' + 1 with hCv
  have hCv1 : 1 ≤ Cv := by linarith
  obtain ⟨Cf, hCf⟩ := hv ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cv hΔ hCv1
  set Cp : ℝ := (1 + Cg) * max Cf 0 with hCp
  have hCp0 : 0 ≤ Cp := mul_nonneg (by linarith) (le_max_right _ _)
  obtain ⟨N₁, hN₁⟩ := multNet_arith β hP.β_mem T Cc Cc' D B Cp hT hCc hCc' hD hB hCp0
  obtain ⟨N₂, hN₂⟩ := multExt_arith hP.β_mem hT hCc' hCp0
  refine ⟨max N₁ N₂, ?_⟩
  intro f φ N Kε hS hN hβ U H a LJ hsc h3 ha μ hμ hμle
  have hN2 : 2 ≤ N := hS.two_le
  obtain ⟨har1, -, -, -⟩ := hN₁ N (le_of_max_le_left hN) Δ U H a LJ hsc
  obtain ⟨hV1, hV2N, hUtop, har4⟩ := hN₂ N (le_of_max_le_right hN) Δ U H a LJ hsc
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
  have hKp : ∀ w, 0 < (rangeOf β).Ksc N H U w := fun w => Real.rpow_pos_of_pos hL0 _
  have hM0 : 0 ≤ (rangeOf β).Mcal N H U := by
    unfold PathRange.Mcal PathRange.Pcal
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hL0 _).le (Real.rpow_pos_of_pos hL0 _).le)
      (le_trans zero_le_one (le_max_right _ _))
  have hLJ0 : 0 ≤ LJ := by
    rcases hsc with ⟨-, -, rfl, -⟩ | ⟨-, -, -, -, h0, -⟩
    · exact hT.le
    · exact h0
  have hFnet1 : ∀ w, 1 ≤ (rangeOf β).Fnet β N H U w := by
    intro w
    unfold PathRange.Fnet
    have := div_nonneg (mul_nonneg (hKp w).le hη0.le) hHξ.le
    linarith
  have hP0 : ∀ b, 0 ≤ multExtP β N H U b := by
    intro b
    unfold multExtP
    exact mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _))
  -- the grid
  set wbar : ℕ → ℝ := fun k => -Real.logb (lScale N) ((rangeOf β).Vcut N H U * 2 ^ k) with hwbar
  have hW : ∀ k, lScale N ^ (-(wbar k)) = (rangeOf β).Vcut N H U * 2 ^ k := by
    intro k
    simp only [hwbar, neg_neg]
    exact Real.rpow_logb hL0 hL.ne' (by positivity)
  set 𝒯 : Finset ℝ := (Finset.range N).image wbar with h𝒯
  -- admissible paths and their nets
  set Padm : (ℝ → Pos) → Prop := fun e =>
    (∀ s ∈ Set.Icc (0 : ℝ) LJ, ‖e s‖ ≤ Cc' * (H * etaScale β N)) ∧
    ∀ s s', ‖e s - e s'‖ ≤ Cc' * etaScale β N * |s - s'| with hPadm
  set Rn : ℝ := Cc' * etaScale β N * (H + LJ) with hRn
  set gn : ℝ := H * (rangeOf β).xi β N H U / 4 with hgn
  have hgn0 : 0 < gn := by rw [hgn]; positivity
  set win : ℝ → ℕ → Set ℝ := fun t q => Set.Icc ((q : ℝ) * (rangeOf β).Ksc N H U t)
    ((q : ℝ) * (rangeOf β).Ksc N H U t +
      min ((rangeOf β).Ksc N H U t) (LJ - q * (rangeOf β).Ksc N H U t)) with hwin
  have hnet : ∀ (t : ℝ) (q : ℕ), ∃ F : Finset (ℝ → Pos),
      (F.card : ℝ) ≤ (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
        (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t / gn⌉₊ + 1)) ∧
      (∀ e' ∈ F, Padm e') ∧
      ((q : ℝ) * (rangeOf β).Ksc N H U t ≤ LJ → ∀ e, Padm e → ∃ e' ∈ F, ∀ s ∈ win t q,
        ‖e s - e' s‖ ≤ H * (rangeOf β).xi β N H U) := by
    intro t q
    by_cases hq : (q : ℝ) * (rangeOf β).Ksc N H U t ≤ LJ
    swap
    · refine ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
        fun e' he' => absurd he' (Finset.notMem_empty _), fun h => absurd h hq⟩
    have hq0 : 0 ≤ (q : ℝ) * (rangeOf β).Ksc N H U t := mul_nonneg (Nat.cast_nonneg _) (hKp _).le
    have hLk : 0 ≤ min ((rangeOf β).Ksc N H U t) (LJ - q * (rangeOf β).Ksc N H U t) :=
      le_min (hKp _).le (by linarith)
    have hRle : Cc' * (H * etaScale β N) ≤ Rn := by
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Cc') hη0.le) hLJ0
      rw [hRn]; nlinarith
    obtain ⟨F, hFc, hFP, hFn⟩ := multNet_path_net (lam := Cc' * etaScale β N) (g := gn)
      (R := Rn) (s₀ := (q : ℝ) * (rangeOf β).Ksc N H U t)
      (Lk := min ((rangeOf β).Ksc N H U t) (LJ - q * (rangeOf β).Ksc N H U t))
      (by positivity) hgn0 hLk Padm (fun e he => ⟨he.2, fun s hs => by
        have hs0 : 0 ≤ s := hq0.trans hs.1
        have hsL : s ≤ LJ := by
          have := min_le_right ((rangeOf β).Ksc N H U t) (LJ - q * (rangeOf β).Ksc N H U t)
          linarith [hs.2]
        exact (he.1 s ⟨hs0, hsL⟩).trans hRle⟩)
    refine ⟨F, hFc.trans ?_, hFP, fun _ e he => ?_⟩
    · refine pow_le_pow_right₀ (by have : (0 : ℝ) ≤ ⌈Rn / gn⌉₊ := Nat.cast_nonneg _; linarith) ?_
      have : ⌈Cc' * etaScale β N * min ((rangeOf β).Ksc N H U t)
          (LJ - q * (rangeOf β).Ksc N H U t) / gn⌉₊ ≤
          ⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t / gn⌉₊ :=
        Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _)
          (by positivity)) hgn0.le)
      omega
    · obtain ⟨e', he', hc⟩ := hFn e he
      exact ⟨e', he', fun s hs => (hc s hs).trans (by rw [hgn]; linarith)⟩
  choose net hnetc hnetP hnetn using hnet
  -- the tests
  set Qs : ℝ → Finset ℕ := fun t =>
    (Finset.range (⌊LJ / (rangeOf β).Ksc N H U t⌋₊ + 1)).filter
      (fun q => (q : ℝ) * (rangeOf β).Ksc N H U t ≤ LJ) with hQs
  set Θ : ℝ → Finset ((ℕ × ℕ) × Fin N × (ℝ → Pos)) := fun t =>
    (Qs t).biUnion (fun q =>
      ((Finset.range N ×ˢ (Finset.univ : Finset (Fin N))) ×ˢ net t q).image
        (fun y => ((q, y.1.1), y.1.2, y.2))) with hΘ
  set A : ℝ → (ℕ × ℕ) × Fin N × (ℝ → Pos) → Set (Phase × Phase × Phase) := fun t θ =>
    {z | multExtLow N θ.1.2 ≤ phaseDist z.1 z.2.1 ∧
      visitTest φ β N Cv U H a LJ t θ.1.1 θ.2.2 z.1 z.2.1 z.2.2} with hA
  set m : ℝ → (ℕ × ℕ) × Fin N × (ℝ → Pos) → ℕ := fun t θ =>
    ⌊lScale N ^ (0.005 : ℝ) * ((rangeOf β).Fnet β N H U t +
      N * multExtP β N H U θ.1.2) / 64⌋₊ + 1 with hm
  set p : ℝ → (ℕ × ℕ) × Fin N × (ℝ → Pos) → ℝ := fun _ θ =>
    max (Cp * multExtP β N H U θ.1.2) ((N : ℝ) ^ 2)⁻¹ with hp
  set x : ℝ := lScale N ^ (-(1 / 500 : ℝ)) with hx
  have hx0 : 0 ≤ x := (Real.rpow_pos_of_pos hL0 _).le
  have hx1 : x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL.le (by norm_num)
  have hQmem : ∀ t (q : ℕ), (q : ℝ) * (rangeOf β).Ksc N H U t ≤ LJ → q ∈ Qs t := by
    intro t q hq
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), hq⟩
    rw [le_div_iff₀ (hKp _)]; exact hq
  refine ⟨𝒯, Θ, A, m, p, x, hx0, hx1, ?_, ?_, ?_⟩
  · -- (1) the final bound
    have hcard : ((𝒯.card : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h1 : 𝒯.card ≤ N := Finset.card_image_le.trans (by simp)
      have h2 : ((𝒯.card : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
      have h3 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
        nlinarith
      linarith
    refine le_trans ?_ har1
    have : 0 ≤ x ^ (⌊Cc * (rangeOf β).Mcal N H U⌋₊ + 1) := pow_nonneg hx0 _
    calc 2 * (N : ℝ) * 𝒯.card * x ^ (⌊Cc * (rangeOf β).Mcal N H U⌋₊ + 1)
        ≤ 2 * (N : ℝ) * (N : ℝ) ^ 2 * x ^ (⌊Cc * (rangeOf β).Mcal N H U⌋₊ + 1) := by
          gcongr
      _ = _ := rfl
  · -- (2) the hypotheses of the deletion argument
    intro t _ θ hθ
    have hp0 : 0 ≤ p t θ := le_trans (by positivity) (le_max_right _ _)
    refine ⟨Nat.succ_le_succ (Nat.zero_le _), le_max_right _ _, ?_, ?_⟩
    · have hΘc : ((Θ t).card : ℝ) ≤ (LJ / (rangeOf β).Ksc N H U t + 1) * N * N *
          (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
            (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t / gn⌉₊ + 1)) := by
        have h1 : ((Θ t).card : ℝ) ≤ ∑ q ∈ Qs t,
            ((((Finset.range N ×ˢ (Finset.univ : Finset (Fin N))) ×ˢ net t q).image
              (fun y => ((q, y.1.1), y.1.2, y.2))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        refine h1.trans ?_
        have h2 : ∀ q ∈ Qs t,
            ((((Finset.range N ×ˢ (Finset.univ : Finset (Fin N))) ×ˢ net t q).image
              (fun y => ((q, y.1.1), y.1.2, y.2))).card : ℝ) ≤
            N * N * (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
              (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t / gn⌉₊ + 1)) := by
          intro q _
          have h3 : (((Finset.range N ×ˢ (Finset.univ : Finset (Fin N))) ×ˢ net t q).image
              (fun y => ((q, y.1.1), y.1.2, y.2))).card ≤ N * N * (net t q).card := by
            refine Finset.card_image_le.trans ?_
            rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_univ,
              Fintype.card_fin]
          calc ((((Finset.range N ×ˢ (Finset.univ : Finset (Fin N))) ×ˢ net t q).image
                (fun y => ((q, y.1.1), y.1.2, y.2))).card : ℝ)
              ≤ ((N * N * (net t q).card : ℕ) : ℝ) := by exact_mod_cast h3
            _ = N * N * ((net t q).card : ℝ) := by push_cast; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (hnetc t q) (by positivity)
        refine (Finset.sum_le_sum h2).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hQc : ((Qs t).card : ℝ) ≤ LJ / (rangeOf β).Ksc N H U t + 1 := by
          have : (Qs t).card ≤ ⌊LJ / (rangeOf β).Ksc N H U t⌋₊ + 1 :=
            (Finset.card_filter_le _ _).trans (by simp)
          calc ((Qs t).card : ℝ) ≤ ((⌊LJ / (rangeOf β).Ksc N H U t⌋₊ + 1 : ℕ) : ℝ) := by
                exact_mod_cast this
            _ ≤ _ := by
                push_cast
                linarith [Nat.floor_le (div_nonneg hLJ0 (hKp t).le)]
        have hpos : (0 : ℝ) ≤ N * N * (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
            (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t / gn⌉₊ + 1)) := by positivity
        calc ((Qs t).card : ℝ) * (N * N * (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
              (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t / gn⌉₊ + 1)))
            ≤ (LJ / (rangeOf β).Ksc N H U t + 1) * (N * N * (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
              (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t / gn⌉₊ + 1))) :=
              mul_le_mul_of_nonneg_right hQc hpos
          _ = _ := by ring
      have h4 := har4 t θ.1.2
      have hrest : (0 : ℝ) ≤ (N.choose (m t θ) : ℝ) * ((N : ℝ) ^ 2 * p t θ ^ m t θ) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg hp0 _))
      calc 2 * ((Θ t).card : ℝ) * (N.choose (m t θ) : ℝ) * ((N : ℝ) ^ 2 * p t θ ^ m t θ)
          = 2 * ((Θ t).card : ℝ) * ((N.choose (m t θ) : ℝ) * ((N : ℝ) ^ 2 * p t θ ^ m t θ)) := by
            ring
        _ ≤ 2 * ((LJ / (rangeOf β).Ksc N H U t + 1) * N * N *
            (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
              (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t / gn⌉₊ + 1))) *
            ((N.choose (m t θ) : ℝ) * ((N : ℝ) ^ 2 * p t θ ^ m t θ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΘc (by norm_num)) hrest
        _ = 2 * ((LJ / (rangeOf β).Ksc N H U t + 1) * N * N *
            (2 * (⌈Rn / gn⌉₊ : ℝ) + 1) ^
              (3 * (⌈Cc' * etaScale β N * (rangeOf β).Ksc N H U t / gn⌉₊ + 1))) *
            (N.choose (m t θ) : ℝ) * ((N : ℝ) ^ 2 * p t θ ^ m t θ) := by ring
        _ ≤ x ^ m t θ := h4
    · obtain ⟨q, hq, hθ'⟩ := Finset.mem_biUnion.1 hθ
      obtain ⟨⟨⟨b, k⟩, e'⟩, hbke, rfl⟩ := Finset.mem_image.1 hθ'
      have he' : e' ∈ net t q := (Finset.mem_product.1 hbke).2
      obtain ⟨he0, hel⟩ := hnetP t q e' he'
      have hcont : Continuous e' := by
        refine (LipschitzWith.of_dist_le_mul (K := ⟨Cc' * etaScale β N, by positivity⟩)
          fun s s' => ?_).continuous
        rw [dist_eq_norm, Real.dist_eq]
        exact hel s s'
      refine ⟨(multExt_isClosed_test hω hS.sol hS.char β N Cv U H a LJ t (multExtLow N b) q
        hcont).measurableSet, fun zi zk => ?_⟩
      by_cases hd : multExtLow N b ≤ phaseDist zi zk
      swap
      · have : {zj | (zi, zk, zj) ∈ A t ((q, b), k, e')} = ∅ := by
          ext zj
          simp only [hA, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hd h.1
        rw [this, measure_empty]; exact zero_le
      have hd0 : 0 < multExtLow N b := by unfold multExtLow; positivity
      have hlow : lScale N ^ (-(6.35 : ℝ)) ≤ multExtLow N b := by
        unfold multExtLow
        exact le_mul_of_one_le_right (Real.rpow_pos_of_pos hL0 _).le (one_le_pow₀ (by norm_num))
      have hβ' : β ∈ Set.Ioc (67 / 120 : ℝ) (14 / 25) := ⟨hβ, hP.β_mem.2⟩
      have hvb := hCf f φ N Kε hS U H a LJ hsc hβ' zi zk (hlow.trans hd) e'
        (fun s hs => (he0 s hs).trans (mul_le_mul_of_nonneg_right (by linarith)
          (mul_pos hH0 hη0).le))
        (fun s s' => (hel s s').trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hη0.le) (abs_nonneg _)))
      have hsub : {zj | (zi, zk, zj) ∈ A t ((q, b), k, e')} ⊆ {zj | phaseDist zj zi ≤ Cv * U ∧
          (∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos φ a s zj - refPos φ a s zi‖ ≤ Cv * (H * etaScale β N)) ∧
          ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos φ a s zj - refPos φ a s zk - e' s‖ ≤ Cv * (H * (rangeOf β).xi β N H U)} := by
        rintro zj ⟨-, h1, h2, s, hs, h3⟩
        have hq0 : 0 ≤ (q : ℝ) * (rangeOf β).Ksc N H U t :=
          mul_nonneg (Nat.cast_nonneg _) (hKp _).le
        refine ⟨h1, h2, s, ⟨hq0.trans hs.1, ?_⟩, h3⟩
        have := min_le_right ((rangeOf β).Ksc N H U t) (LJ - q * (rangeOf β).Ksc N H U t)
        linarith [hs.2]
      refine (hμle _).trans ((mul_le_mul_of_nonneg_left ((measure_mono hsub).trans hvb)
        zero_le).trans ?_)
      rw [← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 1 + Cg)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_max_left _ _))
      show (1 + Cg) * (Cf * (H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 *
          max 1 (U / phaseDist zi zk)) ≤ Cp * multExtP β N H U b
      have hX : 0 ≤ (H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 := by
        positivity
      have hMd : max 1 (U / phaseDist zi zk) ≤ max 1 (U / multExtLow N b) :=
        max_le_max le_rfl (div_le_div_of_nonneg_left hU0.le hd0 hd)
      have hM1 : 0 ≤ max 1 (U / phaseDist zi zk) := le_trans zero_le_one (le_max_left _ _)
      have hCfm := le_max_left Cf 0
      have hCm0 := le_max_right Cf 0
      have hY : Cf * ((H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 *
            max 1 (U / phaseDist zi zk)) ≤
          max Cf 0 * ((H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 *
            max 1 (U / multExtLow N b)) :=
        mul_le_mul hCfm (mul_le_mul_of_nonneg_left hMd hX) (mul_nonneg hX hM1) hCm0
      calc (1 + Cg) * (Cf * (H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 *
            max 1 (U / phaseDist zi zk))
          = (1 + Cg) * (Cf * ((H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 *
            max 1 (U / phaseDist zi zk))) := by ring
        _ ≤ (1 + Cg) * (max Cf 0 * ((H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 *
            U ^ 3 * max 1 (U / multExtLow N b))) :=
          mul_le_mul_of_nonneg_left hY (by linarith)
        _ = Cp * multExtP β N H U b := by rw [hCp]; unfold multExtP; ring
  · -- (3) the cover
    rintro Z ⟨i, w, l, hVw, -, -, -, hno⟩
    refine ⟨i, ?_⟩
    have hVw₀ : (rangeOf β).Vcut N H U ≤ lScale N ^ (-(max w 0)) := by
      rcases le_total w 0 with h | h
      · rw [max_eq_right h, neg_zero, Real.rpow_zero]; exact hV1
      · rw [max_eq_left h]; exact hVw
    have hKw₀ : (rangeOf β).Ksc N H U (max w 0) = (rangeOf β).Ksc N H U w := by
      unfold PathRange.Ksc PathRange.gamma1; rw [max_eq_left (le_max_right w 0)]
    have hW1 : lScale N ^ (-(max w 0)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL.le (by linarith [le_max_right w 0])
    obtain ⟨a', ha1, ha2⟩ := multNet_dyadic hV0 hVw₀
    have ha'N : a' < N := by
      have : (2 : ℝ) ^ a' < 2 ^ N := by
        have h := lt_of_le_of_lt (ha2.trans (by linarith : 2 * lScale N ^ (-(max w 0)) ≤ 2))
          hV2N
        exact lt_of_mul_lt_mul_left h hV0.le
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    set t : ℝ := wbar a' with ht
    have ht𝒯 : t ∈ 𝒯 := Finset.mem_image.2 ⟨a', Finset.mem_range.2 ha'N, rfl⟩
    refine ⟨t, ht𝒯, fun ⟨𝒪, h𝒪M, hcnt⟩ => hno ⟨𝒪, ?_, fun q hq k hk e he hel => ?_⟩⟩
    · exact (Nat.cast_le.2 h𝒪M).trans (Nat.floor_le (by positivity))
    -- the class of `D_1`
    have hL635 : 0 < lScale N ^ (-(6.35 : ℝ)) := Real.rpow_pos_of_pos hL0 _
    obtain ⟨b, hbN, hbd, hbcl⟩ : ∃ b : ℕ, b < N ∧ multExtLow N b ≤ phaseDist (Z i) (Z k) ∧
        (phaseDist (Z i) (Z k) < 2 * multExtLow N b ∨ U ≤ multExtLow N b) := by
      have h1 : 1 ≤ phaseDist (Z i) (Z k) / lScale N ^ (-(6.35 : ℝ)) := by
        rw [le_div_iff₀ hL635]; linarith
      obtain ⟨n0, hn1, hn2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
      rw [le_div_iff₀ hL635] at hn1
      rw [div_lt_iff₀ hL635] at hn2
      by_cases hn : n0 < N
      · refine ⟨n0, hn, ?_, Or.inl ?_⟩
        · unfold multExtLow; linarith
        · unfold multExtLow; rw [pow_succ] at hn2; linarith
      · have hn' : N ≤ n0 := not_lt.1 hn
        refine ⟨N - 1, by omega, ?_, Or.inr hUtop⟩
        unfold multExtLow
        have h2 : (2 : ℝ) ^ (N - 1) ≤ 2 ^ n0 := pow_le_pow_right₀ (by norm_num) (by omega)
        have := mul_le_mul_of_nonneg_left h2 hL635.le
        linarith
    have hbd0 : 0 < multExtLow N b := by unfold multExtLow; positivity
    -- the speeds and intervals
    have hWt : lScale N ^ (-t) = (rangeOf β).Vcut N H U * 2 ^ a' := hW a'
    obtain ⟨hKle, hK3⟩ := multNet_K_ratio (r := rangeOf β) (H := H) (U := U) hN2
      (w := max w 0) (w' := t) (by rw [hWt]; exact ha1) (by rw [hWt]; exact ha2)
    rw [hKw₀] at hKle hK3
    have hFt : (rangeOf β).Fnet β N H U t ≤ (rangeOf β).Fnet β N H U w := by
      unfold PathRange.Fnet
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKle hη0.le) hHξ.le
      linarith
    set Dt : ℝ := lScale N ^ (0.005 : ℝ) * ((rangeOf β).Fnet β N H U t +
      N * multExtP β N H U b) with hDt
    have hD0 : 0 ≤ Dt := by
      rw [hDt]
      exact mul_nonneg (Real.rpow_pos_of_pos hL0 _).le (add_nonneg
        ((zero_le_one.trans (hFnet1 t))) (mul_nonneg hN0.le (hP0 b)))
    have hDt2 : Dt ≤ 2 * (lScale N ^ (0.005 : ℝ) * ((rangeOf β).Fnet β N H U w +
        N * (H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 *
          max 1 (U / phaseDist (Z i) (Z k)))) := by
      have hmax := multExt_max_le hU0 hbd0 hbd hbcl
      have hX : 0 ≤ (N : ℝ) * ((H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3) := by
        positivity
      have h1 : (N : ℝ) * multExtP β N H U b ≤ 2 * ((N : ℝ) * (H * etaScale β N) *
          (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 * max 1 (U / phaseDist (Z i) (Z k))) := by
        have := mul_le_mul_of_nonneg_left hmax hX
        unfold multExtP
        calc (N : ℝ) * ((H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 *
              max 1 (U / multExtLow N b))
            = (N : ℝ) * ((H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3) *
              max 1 (U / multExtLow N b) := by ring
          _ ≤ (N : ℝ) * ((H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3) *
              (2 * max 1 (U / phaseDist (Z i) (Z k))) := this
          _ = _ := by ring
      have hF0 := hFnet1 w
      have hM1 : 0 ≤ (N : ℝ) * (H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 *
          max 1 (U / phaseDist (Z i) (Z k)) := by
        have := mul_nonneg hX (le_trans zero_le_one (le_max_left 1 (U / phaseDist (Z i) (Z k))))
        calc (0 : ℝ) ≤ _ := this
          _ = _ := by ring
      rw [hDt, show ∀ X : ℝ, 2 * (lScale N ^ (0.005 : ℝ) * X) =
        lScale N ^ (0.005 : ℝ) * (2 * X) from fun X => by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hL0 _).le
    set K := (rangeOf β).Ksc N H U w with hK
    set Kb := (rangeOf β).Ksc N H U t with hKb
    have hKb0 : 0 < Kb := hKp _
    have hK0 : 0 < K := hKp _
    have hrep : ∀ qb : ℕ, ∃ e' : ℝ → Pos, ((qb : ℝ) * Kb ≤ LJ → e' ∈ net t qb ∧
        ∀ s ∈ win t qb, ‖e s - e' s‖ ≤ H * (rangeOf β).xi β N H U) := by
      intro qb
      by_cases h : (qb : ℝ) * Kb ≤ LJ
      · obtain ⟨e', he', hc⟩ := hnetn t qb h e ⟨he, hel⟩
        exact ⟨e', fun _ => ⟨he', hc⟩⟩
      · exact ⟨e, fun h' => absurd h' h⟩
    choose et het using hrep
    set Qset : Finset ℕ := (Finset.Icc ⌊(q : ℝ) * K / Kb⌋₊ ⌊((q : ℝ) * K + K) / Kb⌋₊).filter
      (fun qb => (qb : ℝ) * Kb ≤ LJ) with hQset
    set G : ℕ → Finset (Fin N) := fun qb =>
      ((Finset.univ.erase i \ 𝒪).erase k).filter
        (fun j => (Z i, Z k, Z j) ∈ A t ((qb, b), k, et qb)) with hG
    have hsub : ((multExtPartners φ β Z Cc U H a LJ i \ 𝒪).erase k).filter (fun j =>
        visitTest φ β N Cc' U H a LJ w q e (Z i) (Z k) (Z j)) ⊆ Qset.biUnion G := by
      intro j hj
      obtain ⟨hj1, hd1, ⟨s₁, hs₁, h₁⟩, s, hs, hs'⟩ := Finset.mem_filter.1 hj
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj1
      have hj2 := Finset.mem_of_mem_erase hj1
      obtain ⟨hjP, hjO⟩ := Finset.mem_sdiff.1 hj2
      have hji : j ≠ i := by
        simp only [multExtPartners, Finset.mem_filter] at hjP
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
          have h1 : s - (qb : ℝ) * Kb ≤ min Kb (LJ - qb * Kb) :=
            le_min (by linarith) (by linarith)
          show s ∈ Set.Icc _ _
          exact ⟨hqb1, by linarith⟩
        refine ⟨hbd, hd1.trans (mul_le_mul_of_nonneg_right (by linarith) hU0.le),
          ⟨s₁, hs₁, h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_pos hH0 hη0).le)⟩,
          s, hswin, ?_⟩
        have hcl := hclose s hswin
        calc ‖refPos φ a s (Z j) - refPos φ a s (Z k) - et qb s‖
            = ‖(refPos φ a s (Z j) - refPos φ a s (Z k) - e s) + (e s - et qb s)‖ := by
              congr 1; abel
          _ ≤ ‖refPos φ a s (Z j) - refPos φ a s (Z k) - e s‖ + ‖e s - et qb s‖ :=
              norm_add_le _ _
          _ ≤ Cc' * (H * (rangeOf β).xi β N H U) + H * (rangeOf β).xi β N H U :=
              add_le_add hs' hcl
          _ = Cv * (H * (rangeOf β).xi β N H U) := by rw [hCv]; ring
    have hGc : ∀ qb ∈ Qset, (G qb).card ≤ ⌊Dt / 64⌋₊ := by
      intro qb hqb
      have hqbL : (qb : ℝ) * Kb ≤ LJ := (Finset.mem_filter.1 hqb).2
      have hθ : ((qb, b), k, et qb) ∈ Θ t := Finset.mem_biUnion.2 ⟨qb, hQmem t qb hqbL,
        Finset.mem_image.2 ⟨((b, k), et qb), Finset.mem_product.2 ⟨Finset.mem_product.2
          ⟨Finset.mem_range.2 hbN, Finset.mem_univ _⟩, (het qb hqbL).1⟩, rfl⟩⟩
      have h' := hcnt _ hθ
      have hmD : m t ((qb, b), k, et qb) = ⌊Dt / 64⌋₊ + 1 := rfl
      rw [hmD] at h'
      have h'' : (G qb).card < ⌊Dt / 64⌋₊ + 1 := by
        convert h'
      omega
    have hQc : Qset.card ≤ 4 := (Finset.card_filter_le _ _).trans (multNet_window_card hK0.le hKb0
      (by linarith) (mul_nonneg (Nat.cast_nonneg _) hK0.le))
    have hn : (((multExtPartners φ β Z Cc U H a LJ i \ 𝒪).erase k).filter (fun j =>
        visitTest φ β N Cc' U H a LJ w q e (Z i) (Z k) (Z j))).card ≤ 4 * ⌊Dt / 64⌋₊ := by
      have h1 := Finset.card_le_card hsub
      have h2 : (Qset.biUnion G).card ≤ Qset.card * ⌊Dt / 64⌋₊ := by
        have := Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ _ hGc)
        rwa [smul_eq_mul] at this
      have h4 := Nat.mul_le_mul_right ⌊Dt / 64⌋₊ hQc
      omega
    exact multNet_count_real hD0 hDt2 hn

/-- rev3 L2006-2016 (B.5.11).  The hypothesis `hv` is `VisitTwiceStatement`
(`ProofPaths.lean`, downstream of this file) written out, as for `mult_ext_net`.  The union over
the starts and `eq:transfer` are done in `mult_ext_net_of_start`; what remains is the estimate at
a fixed start for the product law `μ^{⊗N}`, `μ ≤ (1 + C_g) g_a dz`.  Proof:
`mult_ext_start_of_family (mult_ext_family hv)` (step (iii) is the generic deletion lemma
`multNet_delete`; steps (i), (ii) are `mult_ext_family`).  Informal proof (the
deletion argument of `mult_net` with the joint visit probability, "use `N` times the joint probability in place of the
second term of `eq:multiplicity`"):
(i) *Tests.*  `(w, l)` ranges over a continuum; `W` enters `visitTest` only through `K(w)` (the
window of the visit of `k`) and `F`; replace `w` by a grid value `w̄ ≥ w` with
`K(w̄) ∈ [K(w), 2K(w)]` (the window of `q` lies in one or two windows of the `K(w̄)`-grid, and
`F(w̄) ≤ 2F(w)`); `l` does not enter `visitTest`.  So it suffices to bound the counts of the
`O(log N)` grid tests by `D_ext/4`.  The paths `e` restricted to a smaller interval have a net at
precision `Hξ = ρ'` of `exp(C F log N)` representatives (`lip_path_net`, as in `mult_net`); the test
with `e` implies the test with the representative (extended constantly outside the interval) at
radius `2C_c' ρ'`.
(ii) *Product law.*  Condition on `z_i` and on the centre `z_k` (`pi_centre_le`); for fixed
`i, k, e` with `D_1 ≥ L^{-6.35}` the test of `j` has probability `p_k ≤ C ρ (ρ')² U³ max(1, U/D_1)` by `hv`
(constant `2C_c'`), so `N p_k ≤ C L^{-0.005} D_ext(k)`, `D_ext(k) = L^{0.005}(F + N ρ (ρ')² U³
max(1, U/D_1))`.
(iii) *Deletion.*  Remove greedily disjoint groups of `m_k = ⌊D_ext(k)/4⌋ + 1` labels passing a test
with a common (centre `k`, interval, representative), centres allowed to be removed; each group has
probability `≤ (e N p_k/m_k)^{m_k} ≤ (C L^{-0.005})^{m_k}`, the choices cost `exp(O(F log N))
≤ exp(o(m_k log N))` (`m_k ≥ L^{0.005} F/4`), and more than `C_c ℳ` removed labels has probability
`≤ e^{-c ℳ log N} ≤ N^{-(D+2)} e^{-Bℳ}` for `N ≥ N₁` (`ℳ ≥ L^4`). -/
theorem mult_ext_start
    (hv : PathDet fun N _ _ Cc C e U H a LJ =>
      e.β ∈ Set.Ioc (67 / 120 : ℝ) (14 / 25) →
      let r := rangeOf e.β
      ∀ zi zk : Phase, lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist zi zk →
      ∀ ep : ℝ → Pos, (∀ s ∈ Set.Icc (0 : ℝ) LJ, ‖ep s‖ ≤ Cc * (H * etaScale e.β N)) →
        (∀ s s', ‖ep s - ep s'‖ ≤ Cc * etaScale e.β N * |s - s'|) →
        vlasovMeasure e.g a {zj | phaseDist zj zi ≤ Cc * U ∧
          (∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos e.φ a s zj - refPos e.φ a s zi‖ ≤ Cc * (H * etaScale e.β N)) ∧
          ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos e.φ a s zj - refPos e.φ a s zk - ep s‖ ≤ Cc * (H * r.xi e.β N H U)} ≤
          ENNReal.ofReal (C * (H * etaScale e.β N) * (H * r.xi e.β N H U) ^ 2 * U ^ 3 *
            max 1 (U / phaseDist zi zk))) :
    MultExtStartStatement :=
  mult_ext_start_of_family (mult_ext_family hv)

/-- The counts are monotone in the window: a set `𝒪` that is good on `[0, L_J']` is good on
`[0, L_J] ⊆ [0, L_J']` for any partner set `P` contained in the partners on `[0, L_J']` (the
path `e` is clamped to `[0, L_J]`). -/
theorem multExt_good_mono {φ : ℝ → ℝ → Phase → Phase} {β : ℝ} {N : ℕ} {Z : Config N}
    {Cc Cc' U H a LJ LJ' w M : ℝ} {i : Fin N} {P : Finset (Fin N)} (Bd : Fin N → ℝ)
    (hLJ : LJ ≤ LJ') (hK0 : 0 ≤ (rangeOf β).Ksc N H U w)
    (hP : P ⊆ multExtPartners φ β Z Cc U H a LJ' i)
    (hgood : ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ M ∧
      ∀ q : ℕ, (q : ℝ) * (rangeOf β).Ksc N H U w ≤ LJ' → ∀ k : Fin N,
        lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist (Z i) (Z k) → ∀ e : ℝ → Pos,
        (∀ s ∈ Set.Icc (0 : ℝ) LJ', ‖e s‖ ≤ Cc' * (H * etaScale β N)) →
        (∀ s s', ‖e s - e s'‖ ≤ Cc' * etaScale β N * |s - s'|) →
        ((((multExtPartners φ β Z Cc U H a LJ' i \ 𝒪).erase k).filter (fun j =>
          visitTest φ β N Cc' U H a LJ' w q e (Z i) (Z k) (Z j))).card : ℝ) ≤ Bd k) :
    ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ M ∧
      ∀ q : ℕ, (q : ℝ) * (rangeOf β).Ksc N H U w ≤ LJ → ∀ k : Fin N,
        lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist (Z i) (Z k) → ∀ e : ℝ → Pos,
        (∀ s ∈ Set.Icc (0 : ℝ) LJ, ‖e s‖ ≤ Cc' * (H * etaScale β N)) →
        (∀ s s', ‖e s - e s'‖ ≤ Cc' * etaScale β N * |s - s'|) →
        ((((P \ 𝒪).erase k).filter (fun j =>
          visitTest φ β N Cc' U H a LJ w q e (Z i) (Z k) (Z j))).card : ℝ) ≤ Bd k := by
  obtain ⟨𝒪, hc, hg⟩ := hgood
  refine ⟨𝒪, hc, fun q hq k hk e he hel => ?_⟩
  set K := (rangeOf β).Ksc N H U w with hK
  have hqK : 0 ≤ (q : ℝ) * K := mul_nonneg (Nat.cast_nonneg q) hK0
  have hLJ0 : 0 ≤ LJ := hqK.trans hq
  have hclamp : ∀ s, max 0 (min s LJ) ∈ Set.Icc (0 : ℝ) LJ := fun s =>
    ⟨le_max_left _ _, max_le hLJ0 (min_le_right _ _)⟩
  have he' : ∀ s ∈ Set.Icc (0 : ℝ) LJ', ‖e (max 0 (min s LJ))‖ ≤ Cc' * (H * etaScale β N) :=
    fun s _ => he _ (hclamp s)
  have hel' : ∀ s s', ‖e (max 0 (min s LJ)) - e (max 0 (min s' LJ))‖ ≤
      Cc' * etaScale β N * |s - s'| := by
    intro s s'
    have h2 : |max 0 (min s LJ) - max 0 (min s' LJ)| ≤ |s - s'| := by
      rw [max_comm 0 (min s LJ), max_comm 0 (min s' LJ)]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      simp
    have hc0 : 0 ≤ Cc' * etaScale β N := by
      have := hel 0 1
      have h1 : |(0 : ℝ) - 1| = 1 := by norm_num
      rw [h1, mul_one] at this
      exact (norm_nonneg _).trans this
    exact (hel _ _).trans (mul_le_mul_of_nonneg_left h2 hc0)
  refine le_trans ?_ (hg q (hq.trans hLJ) k hk (fun s => e (max 0 (min s LJ))) he' hel')
  refine Nat.cast_le.2 (Finset.card_le_card ?_)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff] at hj ⊢
  obtain ⟨⟨hjk, hjP, hjO⟩, hd, ⟨s, hs, hs'⟩, ⟨s₂, hs₂, hs₂'⟩⟩ := hj
  refine ⟨⟨hjk, hP hjP, hjO⟩, hd, ⟨s, ⟨hs.1, hs.2.trans hLJ⟩, hs'⟩, ⟨s₂, ⟨hs₂.1, ?_⟩, ?_⟩⟩
  · have : min K (LJ - q * K) ≤ min K (LJ' - q * K) := min_le_min_left _ (by linarith)
    linarith [hs₂.2]
  · have hs₂0 : 0 ≤ s₂ := hqK.trans hs₂.1
    have hs₂L : s₂ ≤ LJ := by
      have := hs₂.2
      have : min K (LJ - q * K) ≤ LJ - q * K := min_le_right _ _
      linarith
    have hcl : max 0 (min s₂ LJ) = s₂ := by rw [min_eq_left hs₂L, max_eq_right hs₂0]
    simp only [hcl]
    exact hs₂'

/-- The partners of `PathData` on `[0, L_J]` are mark-level partners on `[0, L_J'] ⊇ [0, L_J]`. -/
theorem multExt_partners_sub {N : ℕ} (pd : PathData N) (Z₀ : Config N) {Cc U H a LJ LJ' : ℝ}
    (i : Fin N) (hLJ : LJ ≤ LJ') :
    pd.partners Z₀ Cc U H a LJ i ⊆ multExtPartners pd.φ pd.β (pd.Φ a Z₀) Cc U H a LJ' i := by
  intro j hj
  rw [PathData.partners, Finset.mem_filter] at hj
  rw [multExtPartners, Finset.mem_filter]
  obtain ⟨-, h1, h2, h3, s, hs, h4⟩ := hj
  refine ⟨Finset.mem_univ _, ?_⟩
  exact ⟨h1, h2, h3, s, ⟨hs.1, hs.2.trans hLJ⟩, h4⟩

/-- The mark-level partners are monotone in the window. -/
theorem multExt_partners_mono {φ : ℝ → ℝ → Phase → Phase} {β : ℝ} {N : ℕ} {Z : Config N}
    {Cc U H a LJ LJ' : ℝ} (i : Fin N) (hLJ : LJ ≤ LJ') :
    multExtPartners φ β Z Cc U H a LJ i ⊆ multExtPartners φ β Z Cc U H a LJ' i := by
  intro j hj
  simp only [multExtPartners, Finset.mem_filter] at hj ⊢
  obtain ⟨hu, h1, h2, h3, s, hs, h4⟩ := hj
  exact ⟨hu, h1, h2, h3, s, ⟨hs.1, hs.2.trans hLJ⟩, h4⟩

/-- The bad event is monotone in the window (`multExt_good_mono`, `multExt_partners_mono`). -/
theorem multExt_bad_mono {φ : ℝ → ℝ → Phase → Phase} {β : ℝ} {N : ℕ} {Z : Config N}
    {Cc Cc' U H a LJ LJ' : ℝ} (hLJ : LJ ≤ LJ') (h : MultExtBad φ β Cc Cc' U H a LJ Z) :
    MultExtBad φ β Cc Cc' U H a LJ' Z := by
  obtain ⟨i, w, l, h1, h2, h3, h4, hno⟩ := h
  refine ⟨i, w, l, h1, h2, h3, h4, fun hgood => hno ?_⟩
  exact multExt_good_mono _ hLJ (Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)
    (multExt_partners_mono i hLJ) hgood

/-- rev3 L2006-2016 (B.5.11): the transfer of `mult_ext_net` to a fixed start (as
`mult_net_of_start`): local starts through `eq:transfer` (`initialLaw_scale_union`, cost `e^{Bp}`,
`p ≤ 𝒫 ≤ ℳ`) at the largest window of the start (`multNet_local_max`, `multExt_bad_mono`);
global scales (`L_J = T`) directly at time `0` (`f_in ≤ (1 + C_g) g_0`). -/
theorem mult_ext_net_of_start (hst : MultExtStartStatement) : MultExtNetStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc Cc' D hB hCs hΔ hCc hCc' hD
  have hT := hP.T_pos
  have hCg := hP.moll_const.1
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
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
    with hpd
  have hKsc : ∀ U H w : ℝ, 0 ≤ (rangeOf β).Ksc N H U w := fun U H w =>
    Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  -- local starts
  set S : ℝ → ℝ → ℝ → Set (Config N) := fun U H a =>
    {Z | 67 / 120 < β ∧ hExpo N H < 3 ∧ ∃ LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧
      MultExtBad φ β Cc Cc' U H a LJ Z} with hSdef
  have hglue := initialLaw_scale_union hP hS hΦ B Cs Δ hΔ S
    ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N))) (fun U H a _ ha => by
      by_cases hex : 67 / 120 < β ∧ hExpo N H < 3 ∧
          ∃ LJ₀ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ₀
      swap
      · have : S U H a = ∅ := by
          ext Z; simp only [hSdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun ⟨h1, h2, LJ, hl, _⟩ => hex ⟨h1, h2, LJ, hl⟩
        rw [this, measure_empty]; exact zero_le
      obtain ⟨hb, h3, LJ₀, hl₀⟩ := hex
      have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
        unfold rangeOf; split_ifs <;> simp
      obtain ⟨hH0, hU0, -⟩ := scale_exponents hr hN2 (Or.inr hl₀ :
        IsPathScale (rangeOf β) N T Δ U H a LJ₀)
      obtain ⟨LJm, hlm, hmax⟩ := multNet_local_max hΔ hH0.le hl₀
      have hμ := vlasovMeasure_ref_isProb hP hS ha
      have hbd := hN₁ f φ N Kε hS hN₁' hb U H a LJm (Or.inr hlm) h3 ha
        (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a) hμ
        (fun S' => le_mul_of_one_le_left (by positivity)
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)))
      have hsub : S U H a ⊆ {Z | MultExtBad φ β Cc Cc' U H a LJm Z} :=
        fun Z ⟨_, _, LJ, hl, hbad⟩ => multExt_bad_mono (hmax LJ hl) hbad
      refine (measure_mono hsub).trans (hbd.trans (ENNReal.ofReal_le_ofReal ?_))
      have hM4 := Pcal_le_Mcal_local (β := β) hN2 hU0 hlm.2.2.1
      have hpP := pLong_le_Pcal hP.β_mem hP.κ_mem hN2
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have : B * pLong β κ N ≤ B * (rangeOf β).Mcal N H U :=
        mul_le_mul_of_nonneg_left (hpP.trans hM4) hB.le
      linarith)
  have hloc : initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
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
    {Z₀ | lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k ≤ (rangeOf β).Rsc N ∧ 67 / 120 < β ∧
      MultExtBad φ β Cc Cc' (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) 1 0 T (Φ 0 Z₀)} with hG
  have hglob : initialLaw fin N (⋃ k ∈ Finset.range N, G k) ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range N, initialLaw fin N (G k) ≤
        ENNReal.ofReal ((N : ℝ) ^ (-(D + 2))) := by
      intro k _
      by_cases hUR : lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k ≤ (rangeOf β).Rsc N ∧ 67 / 120 < β
      swap
      · have : G k = ∅ := by
          ext Z; simp only [hG, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hUR ⟨h.1, h.2.1⟩
        rw [this, measure_empty]; exact zero_le
      have hsc : IsPathScale (rangeOf β) N T Δ (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) 1 0 T :=
        Or.inl ⟨rfl, rfl, rfl, ⟨k, rfl⟩, hUR.1⟩
      have h3 : hExpo N 1 < 3 := by simp [hExpo]
      have hbd := hN₁ f φ N Kε hS hN₁' hUR.2 _ 1 0 T hsc h3 ⟨le_refl _, hT.le⟩ (initialMeasure fin)
        hprobm
        (fun S' => midAux_initial_le hP.datum hP.moll_const (by omega) hS.char S')
      have hGk : G k ⊆ {Z | MultExtBad φ β Cc Cc' (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k)
          1 0 T Z} := by
        intro Z₀ hZ
        have := hZ.2.2
        rw [hΦ.zero Z₀] at this
        exact this
      refine (measure_mono hGk).trans ?_
      unfold initialLaw
      refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
      have hM0 : 0 ≤ (rangeOf β).Mcal N 1 (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) := by
        have := global_Mcal_ge (β := β) (T := T) hN2 rfl hUR.1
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
    have hpw : (N : ℝ) * (N : ℝ) ^ (-(D + 2)) ≤ (N : ℝ) ^ (-D) := by
      rw [show -(D + 2) = -D + -(2 : ℝ) by ring, Real.rpow_add hN0,
        Real.rpow_neg hN0.le (2 : ℝ), Real.rpow_two]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      have : (N : ℝ) * ((N : ℝ) ^ (-D) * ((N : ℝ) ^ 2)⁻¹) = (N : ℝ) ^ (-D) * (N : ℝ)⁻¹ := by
        field_simp
      rw [this]
      exact mul_le_of_le_one_right hNr.le (inv_le_one_of_one_le₀ hN1)
    exact hpw
  -- the cover
  refine (measure_mono (t := {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
      ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ Φ a Z₀ ∈ S U H a} ∪
      ⋃ k ∈ Finset.range N, G k) ?_).trans ((measure_union_le _ _).trans ?_)
  · rintro Z₀ ⟨ts, hts, hbs, hb, U, H, a, LJ, hscale, hats, h3, i, w, l, hVw, hεl, hlb, hlξ,
      hnot⟩
    rcases hscale with hg | hl
    · obtain ⟨hH, ha, hLJ, ⟨k, hk⟩, hUR⟩ := hg
      subst hH ha hk
      right
      refine Set.mem_biUnion (Finset.mem_range.2 (global_index_lt
        (by unfold rangeOf; split_ifs <;> simp) hN2 hUR)) ⟨hUR, hb, i, w, l, hVw, hεl, hlb, hlξ,
        fun hgood => hnot ?_⟩
      exact multExt_good_mono _ (le_of_eq hLJ) (hKsc _ _ _)
        (multExt_partners_sub pd Z₀ i (le_of_eq hLJ)) hgood
    · left
      refine ⟨ts, hts, hbs, U, H, a, LJ, Or.inr hl, hats, hb, h3, LJ, hl, i, w, l, hVw, hεl,
        hlb, hlξ, fun hgood => hnot ?_⟩
      exact multExt_good_mono _ le_rfl (hKsc _ _ _) (multExt_partners_sub pd Z₀ i le_rfl) hgood
  · refine (add_le_add hloc hglob).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hNr.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : (0 : ℝ) ≤ (N₃ : ℝ) ^ D * (N : ℝ) ^ (-D) := by positivity
    nlinarith

/-- rev3 L2006-2016 (B.5.11).  Proof: the union over the `O(N²)` starts and `eq:transfer`
(`mult_ext_net_of_start`, as `pathcount_net`) reduce to the product-law estimate at a fixed start,
`mult_ext_start` (which takes `hv`). -/
theorem mult_ext_net
    (hv : PathDet fun N _ _ Cc C e U H a LJ =>
      e.β ∈ Set.Ioc (67 / 120 : ℝ) (14 / 25) →
      let r := rangeOf e.β
      ∀ zi zk : Phase, lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist zi zk →
      ∀ ep : ℝ → Pos, (∀ s ∈ Set.Icc (0 : ℝ) LJ, ‖ep s‖ ≤ Cc * (H * etaScale e.β N)) →
        (∀ s s', ‖ep s - ep s'‖ ≤ Cc * etaScale e.β N * |s - s'|) →
        vlasovMeasure e.g a {zj | phaseDist zj zi ≤ Cc * U ∧
          (∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos e.φ a s zj - refPos e.φ a s zi‖ ≤ Cc * (H * etaScale e.β N)) ∧
          ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos e.φ a s zj - refPos e.φ a s zk - ep s‖ ≤ Cc * (H * r.xi e.β N H U)} ≤
          ENNReal.ofReal (C * (H * etaScale e.β N) * (H * r.xi e.β N H U) ^ 2 * U ^ 3 *
            max 1 (U / phaseDist zi zk))) :
    MultExtNetStatement :=
  mult_ext_net_of_start (mult_ext_start hv)

end CoulombCutoff
