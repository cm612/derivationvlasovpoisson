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
* `MultExtNetStatement` (probabilistic, leaf `mult_ext_net`, risk H): outside probability
  `O(N^{-D})`, for every extended-range scale with `h < 3`, centre `i` and test `(w, l)`,
  `l < Hξ`, one omitted set `𝒪` of `≤ C_c ℳ` labels such that for every interval `q`, every centre
  `k` with `D_1 = d(z_i, z_k) ≥ L^{-6.35}` and every admissible path `e`, at most
  `L^{0.005}(F + N ρ (ρ')² U³ max(1, U/D_1))` remaining partners pass `visitTest`: the deletion
  argument of Lemma `delete` with the joint visit probability `VisitTwiceStatement`.  Proved from
  `MultExtStartStatement` (leaf `mult_ext_start`: the same bad event `MultExtBad` for the marks at
  a fixed start under the product law `μ^{⊗N}`, `μ ≤ (1 + C_g) g_a dz`, with probability
  `≤ N^{-(D+2)} e^{-Bℳ}`) by the union over the starts and `eq:transfer`
  (`mult_ext_net_of_start`; the counts are monotone in the window `L_J`, `multExt_good_mono`).
  `mult_ext_start` is proved from the test family `MultExtFamilyStatement` (leaf
  `mult_ext_family`, which takes `hv`: dyadic tests, nets, the joint visit probability, the
  arithmetic) by the generic deletion argument `multNet_delete` (`MultNetAux.lean`) in
  `mult_ext_start_of_family`.

Differs from the paper: as in `MultiplicityAux.lean`, the net of representatives is internal to the
probabilistic leaf (stated for every admissible path); the visit of `k` is tested on the smaller
interval `q` (the window of `multTest`), the visit of `i` on `[0, L_J]`.  The retained test
`d(z_j, z_k) ≍ W` (L1984) is not part of `visitTest`.

Main declarations: `visitTest`, `MultExtDetStatement`, `mult_ext_det`, `MultExtNetStatement`,
`mult_ext_net`, `multExtPartners`, `MultExtBad`, `MultExtStartStatement`, `mult_ext_start`,
`mult_ext_net_of_start`, `MultExtFamilyStatement`, `mult_ext_start_of_family`, `mult_ext_family`.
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
with `h < 3` and a window `L_J ≤ max(T,1) H`, `a + L_J ≤ T`, the bad event `MultExtBad` has
probability `≤ N^{-(D+2)} e^{-Bℳ}` for `N ≥ N₁`. -/
def MultExtStartStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Δ Cc Cc' D B : ℝ, 0 < Δ → 1 ≤ Cc → 1 ≤ Cc' → 0 < D → 0 < B → ∃ N₁ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₁ ≤ N → 67 / 120 < β →
    ∀ U H a LJ₀ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ₀ → hExpo N H < 3 →
    a ∈ Set.Icc (0 : ℝ) T → ∀ LJ : ℝ, 0 ≤ LJ → LJ ≤ max T 1 * H → a + LJ ≤ T →
    ∀ μ : Measure Phase, IsProbabilityMeasure μ →
      (∀ S : Set Phase, μ S ≤ ENNReal.ofReal (1 + Cg) *
        vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a S) →
      Measure.pi (fun _ : Fin N => μ) {Z | MultExtBad φ β Cc Cc' U H a LJ Z} ≤
        ENNReal.ofReal ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * (rangeOf β).Mcal N H U)))

open Classical in
/-- **The extended-range test family at a fixed start** (rev3 L1982-2016; B.5.11): under the
hypotheses of `MultExtStartStatement`, for `N ≥ N₁` there are a finite set `𝒯` of dyadic tests
`t = (w̄, D̄₁)` (grid speed, dyadic class of `D_1 = d(z_i, z_k) ≥ L^{-6.35}`) and for each `t` a
finite family `Θ t` of tests `θ = (q, k, ẽ)` with relations `A t θ` on `(z_i, z_k, z_j)`, a group
size `m t ≥ 1` and a conditional probability `p t ≥ N^{-2}` satisfying the hypotheses of
`multNet_delete` with one `x ∈ [0, 1]`, with `2 N |𝒯| x^{M+1} ≤ N^{-(D+2)} e^{-Bℳ}`,
`M = ⌊C_c ℳ⌋`, and such that every configuration in `MultExtBad` is bad for the deletion argument
of some centre `i` and some `t ∈ 𝒯`. -/
def MultExtFamilyStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Δ Cc Cc' D B : ℝ, 0 < Δ → 1 ≤ Cc → 1 ≤ Cc' → 0 < D → 0 < B → ∃ N₁ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₁ ≤ N → 67 / 120 < β →
    ∀ U H a LJ₀ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ₀ → hExpo N H < 3 →
    a ∈ Set.Icc (0 : ℝ) T → ∀ LJ : ℝ, 0 ≤ LJ → LJ ≤ max T 1 * H → a + LJ ≤ T →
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
      ∀ Z : Config N, MultExtBad φ β Cc Cc' U H a LJ Z → ∃ i : Fin N, ∃ t ∈ 𝒯,
        ¬ ∃ 𝒪 : Finset (Fin N), 𝒪.card ≤ ⌊Cc * (rangeOf β).Mcal N H U⌋₊ ∧
          ∀ θ ∈ Θ t, (((Finset.univ.erase i \ 𝒪).erase θ.2.1).filter
            (fun j => (Z i, Z θ.2.1, Z j) ∈ A t θ)).card < m t

/-- rev3 L2006-2016 (B.5.11): the extended-range multiplicity at a fixed start from the test
family: union over the centres `i` and the dyadic tests `t ∈ 𝒯` of the deletion bound
`multNet_delete` (as `mult_net_start_of_family`). -/
theorem mult_ext_start_of_family (hfam : MultExtFamilyStatement) : MultExtStartStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc Cc' D B hΔ hCc hCc' hD hB
  obtain ⟨N₁, hN₁⟩ := hfam ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc Cc' D B hΔ hCc hCc' hD hB
  refine ⟨N₁, fun f φ N Kε hS hN hβ U H a LJ₀ hsc h3 ha LJ hLJ0 hLJH hLJT μ hμ hμle => ?_⟩
  obtain ⟨𝒯, Θ, A, m, p, x, hx0, hx1, hfin, ht, hcov⟩ :=
    hN₁ f φ N Kε hS hN hβ U H a LJ₀ hsc h3 ha LJ hLJ0 hLJH hLJT μ hμ hμle
  set M : ℕ := ⌊Cc * (rangeOf β).Mcal N H U⌋₊ with hM
  have hsub : {Z | MultExtBad φ β Cc Cc' U H a LJ Z} ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin N)),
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

/-- rev3 L1982-2016 (B.5.11), leaf (risk H).  The hypothesis `hv` is `VisitTwiceStatement`
(`ProofPaths.lean`, downstream of this file) written out, as for `mult_ext_start`.  Informal
proof (steps (i), (ii) of `mult_ext_start`; step (iii), the deletion, is `multNet_delete`, applied
in `mult_ext_start_of_family`).  Fix the start; `M = ⌊C_c ℳ⌋`, `ρ = Hη`, `ρ' = Hξ`.
(i) *Dyadic tests.*  `W` enters `visitTest` only through `K(w)` and `F`; replace `w` by a grid
value `w̄` with `K(w̄) ∈ [K(w), 2K(w)]` (the interval `q` meets at most `2` intervals of the
`K(w̄)`-grid, `F(w̄) ≤ 2F(w)`); `l` does not enter.  Replace `D_1 = d(z_i, z_k) ∈ [L^{-6.35}, C]`
by its dyadic class `D̄₁ ∈ [D_1, 2D_1]` (`max(1, U/D̄₁) ≥ max(1, U/D_1)/2`).  `𝒯` = the
`O(log² N)` pairs `t = (w̄, D̄₁)`.
(ii) *Nets.*  The admissible paths (`|e| ≤ C_c' ρ` on `[0, L_J]`, Lipschitz `C_c' η`) restricted
to an interval of the `K(w̄)`-grid have a net at precision `ρ'` of `exp(C F log N)` admissible
members (`lip_path_net`, as in `mult_net_family`).  `Θ t` = the triples `(q̄, k, ẽ)`;
`A t θ = {(z_i, z_k, z_j) : d(z_i, z_k) ∈ [D̄₁/2, D̄₁], j possible partner of i (marks) and
visitTest with (w̄, q̄, ẽ), constant C_c' + 1}` (closed); `m t = ⌊D_ext(t)/8⌋ + 1`,
`D_ext(t) = L^{0.005}(F(w̄) + N ρ (ρ')² U³ max(1, U/D̄₁))`.  If the counts of all `θ ∈ Θ t` are
`< m t`, the count for `(q, k, e)` is `≤ 2(m t - 1) ≤ D_ext(t)/4 ≤ D_ext(w, k)`.
(ii') *Probability.*  `μ{z_j : (z_i, z_k, z_j) ∈ A t θ} ≤ (1 + C_g) C ρ (ρ')² U³ max(1, U/D̄₁)`
by `hv` (constant `C_c + C_c' + 1`; empty unless `d(z_i, z_k)` is in the class); `p t` is the
maximum of this and `N^{-2}`.
(iii') *Arithmetic.*  As in `mult_net_family`: `e N p t/m t ≤ y = C' L^{-0.005}`,
`2 |Θ t| N² ≤ y^{-m t/2}`, `x = y^{1/2}`, `2 N |𝒯| x^{M+1} ≤ N^{-(D+2)} e^{-Bℳ}` (`ℳ ≥ L^4`). -/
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
  sorry

/-- rev3 L2006-2016 (B.5.11).  The hypothesis `hv` is `VisitTwiceStatement`
(`ProofPaths.lean`, downstream of this file) written out, as for `mult_ext_net`.  The union over
the starts and `eq:transfer` are done in `mult_ext_net_of_start`; what remains is the estimate at
a fixed start for the product law `μ^{⊗N}`, `μ ≤ (1 + C_g) g_a dz`.  Proof:
`mult_ext_start_of_family (mult_ext_family hv)` (step (iii) is the generic deletion lemma
`multNet_delete`; steps (i), (ii) are the leaf `mult_ext_family`).  Informal proof (the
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

/-- rev3 L2006-2016 (B.5.11): the transfer of `mult_ext_net` to a fixed start (as
`pathcount_net`). -/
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
    {Z | 67 / 120 < β ∧ hExpo N H < 3 ∧ (∃ LJ₀ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ₀) ∧
      MultExtBad φ β Cc Cc' U H a (min H (T - a)) Z} with hSdef
  have hglue := initialLaw_scale_union hP hS hΦ B Cs Δ hΔ S
    ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N))) (fun U H a _ ha => by
      by_cases hex : 67 / 120 < β ∧ hExpo N H < 3 ∧
          ∃ LJ₀ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ₀
      swap
      · have : S U H a = ∅ := by
          ext Z; simp only [hSdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hex ⟨h.1, h.2.1, h.2.2.1⟩
        rw [this, measure_empty]; exact zero_le
      obtain ⟨hb, h3, LJ₀, hl⟩ := hex
      obtain ⟨⟨k, hk⟩, -, hHdef, -, h0, hLH, -⟩ := id hl
      have hU0 : 0 < U := by
        rw [hk]
        have : 0 < (rangeOf β).Rsc N := Real.rpow_pos_of_pos (by
          have := one_lt_lScale hN2; linarith) _
        positivity
      have hH0 : 0 ≤ H := h0.trans hLH
      have hμ := vlasovMeasure_ref_isProb hP hS ha
      have hLJ'0 : 0 ≤ min H (T - a) := le_min hH0 (by linarith [ha.2])
      have hLJ'H : min H (T - a) ≤ max T 1 * H :=
        (min_le_left _ _).trans (le_mul_of_one_le_left hH0 (le_max_right _ _))
      have hLJ'T : a + min H (T - a) ≤ T := by have := min_le_right H (T - a); linarith
      have hbd := hN₁ f φ N Kε hS hN₁' hb U H a LJ₀ (Or.inr hl) h3 ha (min H (T - a)) hLJ'0
        hLJ'H hLJ'T (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a) hμ
        (fun S' => le_mul_of_one_le_left (by positivity)
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)))
      have hsub : S U H a ⊆ {Z | MultExtBad φ β Cc Cc' U H a (min H (T - a)) Z} :=
        fun Z hZ => hZ.2.2.2
      refine (measure_mono hsub).trans (hbd.trans (ENNReal.ofReal_le_ofReal ?_))
      have hM4 := Pcal_le_Mcal_local (β := β) hN2 hU0 hHdef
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
      have hbd := hN₁ f φ N Kε hS hN₁' hUR.2 _ 1 0 T hsc h3 ⟨le_refl _, hT.le⟩ T hT.le
        (by rw [mul_one]; exact le_max_left _ _) (by linarith) (initialMeasure fin) hprobm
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
      obtain ⟨-, -, -, -, -, hLH, haLJ⟩ := id hl
      have hLJ' : LJ ≤ min H (T - a) := le_min hLH (by linarith)
      refine ⟨ts, hts, hbs, U, H, a, LJ, Or.inr hl, hats, hb, h3, ⟨LJ, hl⟩, i, w, l, hVw, hεl,
        hlb, hlξ, fun hgood => hnot ?_⟩
      exact multExt_good_mono _ hLJ' (hKsc _ _ _) (multExt_partners_sub pd Z₀ i hLJ') hgood
  · refine (add_le_add hloc hglob).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hNr.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : (0 : ℝ) ≤ (N₃ : ℝ) ^ D * (N : ℝ) ^ (-D) := by positivity
    nlinarith

/-- rev3 L2006-2016 (B.5.11).  Proof: the union over the `O(N²)` starts and `eq:transfer`
(`mult_ext_net_of_start`, as `pathcount_net`) reduce to the product-law estimate at a fixed start,
the leaf `mult_ext_start` (which takes `hv`). -/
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
