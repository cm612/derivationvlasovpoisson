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
  argument of Lemma `delete` with the joint visit probability `VisitTwiceStatement`.

Differs from the paper: as in `MultiplicityAux.lean`, the net of representatives is internal to the
probabilistic leaf (stated for every admissible path); the visit of `k` is tested on the smaller
interval `q` (the window of `multTest`), the visit of `i` on `[0, L_J]`.  The retained test
`d(z_j, z_k) ≍ W` (L1984) is not part of `visitTest`.

Main declarations: `visitTest`, `MultExtDetStatement`, `mult_ext_det`, `MultExtNetStatement`,
`mult_ext_net`.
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

/-- rev3 L2006-2016 (B.5.11), leaf (risk H).  The hypothesis `hv` is `VisitTwiceStatement`
(`ProofPaths.lean`, downstream of this file) written out.  Informal proof (the deletion argument of
`mult_net` with the joint visit probability, "use `N` times the joint probability in place of the
second term of `eq:multiplicity`"):
(i) *Tests.*  `(w, l)` ranges over a continuum; `W` enters `visitTest` only through `K(w)` (the
window of the visit of `k`) and `F`; replace `w` by a grid value `w̄ ≥ w` with
`K(w̄) ∈ [K(w), 2K(w)]` (the window of `q` lies in one or two windows of the `K(w̄)`-grid, and
`F(w̄) ≤ 2F(w)`); `l` does not enter `visitTest`.  So it suffices to bound the counts of the
`O(log N)` grid tests by `D_ext/4`.  The paths `e` restricted to a smaller interval have a net at
precision `Hξ = ρ'` of `exp(C F log N)` representatives (`lip_path_net`, as in `mult_net`); the test
with `e` implies the test with the representative (extended constantly outside the interval) at
radius `2C_c' ρ'`.
(ii) *Product law.*  At the start `a` the marks are `μ_a^{⊗N}` after `eq:transfer`
(`initialLaw_scale_union`, cost `e^{Bp}`, `p ≤ 𝒫 ≤ ℳ`; at a global start `f_in ≤ (1 + C_g) g_0`).
Condition on `z_i` and on the centre `z_k` (`pi_centre_le`); for fixed `i, k, e` with
`D_1 ≥ L^{-6.35}` the test of `j` has probability `p_k ≤ C ρ (ρ')² U³ max(1, U/D_1)` by `hv`
(constant `2C_c'`), so `N p_k ≤ C L^{-0.005} D_ext(k)`, `D_ext(k) = L^{0.005}(F + N ρ (ρ')² U³
max(1, U/D_1))`.
(iii) *Deletion.*  Remove greedily disjoint groups of `m_k = ⌊D_ext(k)/4⌋ + 1` labels passing a test
with a common (centre `k`, interval, representative), centres allowed to be removed; each group has
probability `≤ (e N p_k/m_k)^{m_k} ≤ (C L^{-0.005})^{m_k}`, the choices cost `exp(O(F log N))
≤ exp(o(m_k log N))` (`m_k ≥ L^{0.005} F/4`), and more than `C_c ℳ` removed labels has probability
`≤ e^{-c ℳ log N}`; `e^{Bp} e^{-c ℳ log N} N^{O(1)} ≤ N^{-D}`. -/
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
    MultExtNetStatement := by
  sorry

end CoulombCutoff
