module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxuG
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Calculus for weighted series of symbols: local smoothness and continuity of series -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Finset Metric
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The Japanese bracket is at most `1 + 2‖z‖`. -/
lemma mxu_br_le (z : Phase) : japaneseBracket z ≤ 1 + 2 * ‖z‖ := by
  unfold japaneseBracket
  have h1 := norm_fst_le z
  have h2 := norm_snd_le z
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hn1 : 0 ≤ ‖z.1‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖z.2‖ := norm_nonneg _
  have hsq : 1 + phaseNormSq z ≤ (1 + 2 * ‖z‖) ^ 2 := by
    rw [phaseNormSq_def]
    nlinarith
  calc Real.sqrt (1 + phaseNormSq z) ≤ Real.sqrt ((1 + 2 * ‖z‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 1 + 2 * ‖z‖ := Real.sqrt_sq (by positivity)

/-- A bump function equal to one on the closed ball of radius `R`, supported in the closed ball
of radius `R + 1`. -/
noncomputable def mxuBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : Phase) :=
  { rIn := R, rOut := R + 1, rIn_pos := hR, rIn_lt_rOut := by linarith }

/-- The derivatives of a smooth compactly supported function are bounded, order by order. -/
lemma mxu_bump_bound {φ : Phase → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := Continuous.bounded_above_of_compact_support
    (hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top)) (hc.iteratedFDeriv j)
  exact ⟨max M 0, le_max_right _ _, fun x => (hM x).trans (le_max_left _ _)⟩

/-- Leibniz bound for a cut-off of a symbol with bounded derivatives on the support. -/
lemma mxu_cut_le {φ : Phase → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (ρ : ℝ)
    (hsupp : tsupport φ ⊆ closedBall (0 : Phase) ρ) (M : ℕ → ℝ) (hM0 : ∀ j, 0 ≤ M j)
    (hM : ∀ j x, ‖iteratedFDeriv ℝ j φ x‖ ≤ M j) {g : Phase → Pos}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (A : ℕ → ℝ) (hA0 : ∀ k, 0 ≤ A k)
    (hA : ∀ k x, ‖x‖ ≤ ρ → ‖iteratedFDeriv ℝ k g x‖ ≤ A k) (k : ℕ) (x : Phase) :
    ‖iteratedFDeriv ℝ k (fun y => φ y • g y) x‖ ≤
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * M j * A (k - j) := by
  have hN : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hL := norm_iteratedFDeriv_smul_le hφ hg x hN
  by_cases hx : ‖x‖ ≤ ρ
  · refine hL.trans (sum_le_sum fun j _ => ?_)
    have hC : (0 : ℝ) ≤ (k.choose j : ℝ) := Nat.cast_nonneg _
    have hMj : 0 ≤ M j := hM0 j
    have h1 : ‖iteratedFDeriv ℝ j φ x‖ ≤ M j := hM j x
    have h2 : ‖iteratedFDeriv ℝ (k - j) g x‖ ≤ A (k - j) := hA (k - j) x hx
    have h3 := mul_le_mul h1 h2 (norm_nonneg _) hMj
    have h4 := mul_le_mul_of_nonneg_left h3 hC
    linarith [h4, mul_assoc ((k.choose j : ℝ)) (M j) (A (k - j))]
  · have hx' : ‖x‖ > ρ := lt_of_not_ge hx
    have hzero : ∀ j, iteratedFDeriv ℝ j φ x = 0 := by
      intro j
      by_contra hne
      have hmem := support_iteratedFDeriv_subset (𝕜 := ℝ) (f := φ) j (Function.mem_support.2 hne)
      have : x ∈ closedBall (0 : Phase) ρ := hsupp hmem
      rw [mem_closedBall_zero_iff] at this
      linarith
    have h0 : ‖iteratedFDeriv ℝ k (fun y => φ y • g y) x‖ ≤ 0 := by
      refine hL.trans (le_of_eq ?_)
      apply sum_eq_zero
      intro j _
      rw [hzero j, norm_zero, mul_zero, zero_mul]
    refine h0.trans (sum_nonneg fun j _ => ?_)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0 j)) (hA0 _)

/-- A series of smooth functions with summable local bounds on all derivatives is smooth, and its
derivatives are the series of the derivatives. -/
lemma mxu_tsum_smooth {g : ℕ → Phase → Pos} {u : ℕ → ℝ} (hu : Summable u) (hu0 : ∀ i, 0 ≤ u i)
    (hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i))
    (hb : ∀ (k : ℕ) (ρ : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : ℕ) (x : Phase), ‖x‖ ≤ ρ →
      ‖iteratedFDeriv ℝ k (g i) x‖ ≤ u i * K) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => ∑' i, g i z) ∧
      ∀ (k : ℕ) (z : Phase), iteratedFDeriv ℝ k (fun z => ∑' i, g i z) z =
        ∑' i, iteratedFDeriv ℝ k (g i) z := by
  choose Kf hKf0 hKf using hb
  have hloc : ∀ ρ : ℝ, 0 < ρ → ∀ x0 : Phase, ‖x0‖ < ρ →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => ∑' i, g i z) x0 ∧
        ∀ k : ℕ, iteratedFDeriv ℝ k (fun z => ∑' i, g i z) x0 =
          ∑' i, iteratedFDeriv ℝ k (g i) x0 := by
    intro ρ hρ x0 hx0
    have hφs : ContDiff ℝ (⊤ : ℕ∞) (mxuBump ρ hρ) := (mxuBump ρ hρ).contDiff
    have hφc : HasCompactSupport (mxuBump ρ hρ) := (mxuBump ρ hρ).hasCompactSupport
    have hsupp : tsupport (mxuBump ρ hρ) ⊆ closedBall (0 : Phase) (ρ + 1) :=
      (mxuBump ρ hρ).tsupport_eq.subset
    have hφ1 : ∀ z : Phase, ‖z‖ ≤ ρ → mxuBump ρ hρ z = 1 := fun z hz =>
      (mxuBump ρ hρ).one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hz)
    choose M hM0 hM using fun j : ℕ => mxu_bump_bound hφs hφc j
    have hGs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z => mxuBump ρ hρ z • g i z) :=
      fun i => hφs.smul (hg i)
    have hG : ∀ (i k : ℕ) (x : Phase),
        ‖iteratedFDeriv ℝ k (fun z => mxuBump ρ hρ z • g i z) x‖ ≤
          u i * ∑ j ∈ range (k + 1), (k.choose j : ℝ) * M j * Kf (k - j) (ρ + 1) := by
      intro i k x
      have hA0 : ∀ k', 0 ≤ u i * Kf k' (ρ + 1) := fun k' => mul_nonneg (hu0 i) (hKf0 _ _)
      calc ‖iteratedFDeriv ℝ k (fun z => mxuBump ρ hρ z • g i z) x‖
          ≤ ∑ j ∈ range (k + 1), (k.choose j : ℝ) * M j * (u i * Kf (k - j) (ρ + 1)) :=
            mxu_cut_le hφs (ρ + 1) hsupp M hM0 hM (hg i) (fun k' => u i * Kf k' (ρ + 1)) hA0
              (fun k' x' hx' => hKf k' (ρ + 1) i x' hx') k x
        _ = u i * ∑ j ∈ range (k + 1), (k.choose j : ℝ) * M j * Kf (k - j) (ρ + 1) := by
            rw [mul_sum]
            exact sum_congr rfl fun j _ => by ring
    have hsum : ∀ k : ℕ, Summable (fun i => u i * ∑ j ∈ range (k + 1),
        (k.choose j : ℝ) * M j * Kf (k - j) (ρ + 1)) := fun k => hu.mul_right _
    have hHs : ContDiff ℝ (⊤ : ℕ∞) (fun z => ∑' i, mxuBump ρ hρ z • g i z) :=
      contDiff_tsum (N := (⊤ : ℕ∞)) hGs (v := fun k i => u i * ∑ j ∈ range (k + 1),
        (k.choose j : ℝ) * M j * Kf (k - j) (ρ + 1)) (fun k _ => hsum k)
        (fun k i x _ => hG i k x)
    have hHD : ∀ k : ℕ, iteratedFDeriv ℝ k (fun z => ∑' i, mxuBump ρ hρ z • g i z) =
        fun x => ∑' i, iteratedFDeriv ℝ k (fun z => mxuBump ρ hρ z • g i z) x :=
      fun k => iteratedFDeriv_tsum (N := (⊤ : ℕ∞)) hGs (v := fun k i => u i *
        ∑ j ∈ range (k + 1), (k.choose j : ℝ) * M j * Kf (k - j) (ρ + 1))
        (fun k _ => hsum k) (fun k i x _ => hG i k x) le_top
    have hev : (fun z => ∑' i, g i z) =ᶠ[𝓝 x0] (fun z => ∑' i, mxuBump ρ hρ z • g i z) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx0)] with z hz
      show (∑' i, g i z) = ∑' i, mxuBump ρ hρ z • g i z
      refine tsum_congr fun i => ?_
      rw [hφ1 z (le_of_lt (mem_ball_zero_iff.1 hz)), one_smul]
    have hevi : ∀ i, (fun z => mxuBump ρ hρ z • g i z) =ᶠ[𝓝 x0] g i := by
      intro i
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx0)] with z hz
      show mxuBump ρ hρ z • g i z = g i z
      rw [hφ1 z (le_of_lt (mem_ball_zero_iff.1 hz)), one_smul]
    refine ⟨hHs.contDiffAt.congr_of_eventuallyEq hev, fun k => ?_⟩
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, hHD k]
    exact tsum_congr fun i => ((hevi i).iteratedFDeriv ℝ k).eq_of_nhds
  refine ⟨contDiff_iff_contDiffAt.2 fun x0 => (hloc (‖x0‖ + 1) (by positivity) x0 (by linarith)).1,
    fun k z => (hloc (‖z‖ + 1) (by positivity) z (by linarith)).2 k⟩

/-- A series of functions on `I × Phase`, continuous on `I × Phase` and with summable bounds locally
uniform in the phase variable, is continuous on `I × Phase`. -/
lemma mxu_cont_tsum {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {I : Set ℝ}
    {h : ℕ → ℝ × Phase → V} {u : ℕ → ℝ} (hu : Summable u) (hu0 : ∀ i, 0 ≤ u i)
    (hc : ∀ i, ContinuousOn (h i) (I ×ˢ Set.univ))
    (hb : ∀ ρ : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : ℕ) (p : ℝ × Phase), p ∈ I ×ˢ Set.univ → ‖p.2‖ ≤ ρ →
      ‖h i p‖ ≤ u i * K) :
    ContinuousOn (fun p => ∑' i, h i p) (I ×ˢ Set.univ) := by
  intro p0 hp0
  obtain ⟨K, hK0, hK⟩ := hb (‖p0.2‖ + 2)
  have hR : 0 < ‖p0.2‖ + 1 := by positivity
  have hφc : Continuous (mxuBump (‖p0.2‖ + 1) hR) :=
    (ContDiffBump.contDiff (n := 0) (mxuBump _ hR)).continuous
  have hφ1 : ∀ z : Phase, ‖z‖ ≤ ‖p0.2‖ + 1 → mxuBump (‖p0.2‖ + 1) hR z = 1 := fun z hz =>
    (mxuBump _ hR).one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hz)
  have hφ0 : ∀ z : Phase, ‖p0.2‖ + 2 < ‖z‖ → mxuBump (‖p0.2‖ + 1) hR z = 0 := by
    intro z hz
    apply (mxuBump _ hR).zero_of_le_dist
    rw [dist_zero_right]
    show ‖p0.2‖ + 1 + 1 ≤ ‖z‖
    linarith
  have hφbd : ∀ z : Phase, 0 ≤ mxuBump (‖p0.2‖ + 1) hR z ∧ mxuBump (‖p0.2‖ + 1) hR z ≤ 1 :=
    fun z => ⟨(mxuBump _ hR).nonneg, (mxuBump _ hR).le_one⟩
  have hHc : ∀ i, ContinuousOn (fun p : ℝ × Phase => mxuBump (‖p0.2‖ + 1) hR p.2 • h i p)
      (I ×ˢ Set.univ) := fun i =>
    ((hφc.comp continuous_snd).continuousOn).smul (hc i)
  have hHb : ∀ (i : ℕ) (p : ℝ × Phase), p ∈ I ×ˢ Set.univ →
      ‖mxuBump (‖p0.2‖ + 1) hR p.2 • h i p‖ ≤ u i * K := by
    intro i p hp
    by_cases hz : ‖p.2‖ ≤ ‖p0.2‖ + 2
    · rw [norm_smul, Real.norm_of_nonneg (hφbd p.2).1]
      calc mxuBump (‖p0.2‖ + 1) hR p.2 * ‖h i p‖ ≤ 1 * ‖h i p‖ :=
            mul_le_mul_of_nonneg_right (hφbd p.2).2 (norm_nonneg _)
        _ ≤ u i * K := by rw [one_mul]; exact hK i p hp hz
    · rw [hφ0 p.2 (lt_of_not_ge hz), zero_smul, norm_zero]
      exact mul_nonneg (hu0 i) hK0
  have hcont : ContinuousOn (fun p => ∑' i, mxuBump (‖p0.2‖ + 1) hR p.2 • h i p) (I ×ˢ Set.univ) :=
    continuousOn_tsum hHc (hu.mul_right K) (fun i p hp => hHb i p hp)
  have hcomp : Continuous fun p : ℝ × Phase => ‖p.2 - p0.2‖ :=
    continuous_norm.comp (continuous_snd.sub continuous_const)
  have hev : ∀ᶠ p in 𝓝 p0, ‖p.2 - p0.2‖ < 1 :=
    hcomp.continuousAt.eventually_lt continuousAt_const (by simp)
  have hev' : (fun p => ∑' i, h i p) =ᶠ[𝓝[I ×ˢ Set.univ] p0]
      (fun p => ∑' i, mxuBump (‖p0.2‖ + 1) hR p.2 • h i p) := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [hev] with p hp
    refine tsum_congr fun i => ?_
    have hpn : ‖p.2‖ ≤ ‖p0.2‖ + 1 := by
      have := norm_sub_norm_le p.2 p0.2
      linarith
    rw [hφ1 p.2 hpn, one_smul]
  have hx0 : ∑' i, h i p0 = ∑' i, mxuBump (‖p0.2‖ + 1) hR p0.2 • h i p0 := by
    refine tsum_congr fun i => ?_
    rw [hφ1 p0.2 (by linarith), one_smul]
  exact (hcont p0 hp0).congr_of_eventuallyEq hev' hx0


end RieszChaos.ProofsB.Mxw
