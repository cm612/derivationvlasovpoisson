module

public import VPFPChaos.Tracking.F1.MaxEnergyCalc
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Block F1: smooth localised energy and compact stopped test functions

This file replaces the singular Coulomb potential at pair distances below a small scale
`ρ > 0` by a smooth bounded derivative-compatible cutoff `g_ρ`, equal to `|x|⁻¹` for
`|x| ≥ 2ρ` and zero for `|x| ≤ ρ`.  The resulting regularised energy

`E_ρ = N⁻¹ ∑ |V_i|² + 2 N⁻² ∑_{i<j} g_ρ(X_i - X_j)`

is `C^∞` on all of configuration space and agrees with the true F1 energy on configurations
whose pair distances are at least `2ρ`.

We also build the smooth energy truncations `φ_E` (equal to the identity on `[0,E]` and
compactly supported), the compact position cutoffs `χ_B`, and the compactly supported
`C^∞` test functions `χ_B * φ_E(E_ρ)`.  Each such test function is shown to be of class
`IsC3b`, so it can be inserted in the killed Dynkin formula.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

/-- A smooth radial cutoff equal to one on `{2ρ ≤ ‖x‖}` and supported in `{ρ < ‖x‖}`. -/
noncomputable def trkF1_outerCut (ρ : ℝ) : Pos → ℝ :=
  if hρ : 0 < ρ then
    Classical.choose (exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (s := {x : Pos | ρ < ‖x‖}) (t := {x : Pos | 2 * ρ ≤ ‖x‖})
      (isOpen_lt continuous_const continuous_norm)
      (isClosed_le continuous_const continuous_norm)
      (by intro x hx; have hx' : 2 * ρ ≤ ‖x‖ := hx; change ρ < ‖x‖; linarith [hx', hρ]))
  else fun _ => 1

/-- Basic properties of `trkF1_outerCut`: smoothness, range in `[0,1]`, exact support and
the two plateau values. -/
theorem trkF1_outerCut_spec (ρ : ℝ) (hρ : 0 < ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (trkF1_outerCut ρ) ∧
    (∀ x : Pos, 0 ≤ trkF1_outerCut ρ x ∧ trkF1_outerCut ρ x ≤ 1) ∧
    (∀ x : Pos, trkF1_outerCut ρ x ≠ 0 ↔ ρ < ‖x‖) ∧
    (∀ x : Pos, 2 * ρ ≤ ‖x‖ → trkF1_outerCut ρ x = 1) := by
  classical
  let χ : Pos → ℝ :=
    Classical.choose (exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (s := {x : Pos | ρ < ‖x‖}) (t := {x : Pos | 2 * ρ ≤ ‖x‖})
      (isOpen_lt continuous_const continuous_norm)
      (isClosed_le continuous_const continuous_norm)
      (by intro x hx; have hx' : 2 * ρ ≤ ‖x‖ := hx; change ρ < ‖x‖; linarith [hx', hρ]))
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ ∧
      range χ ⊆ Set.Icc (0 : ℝ) 1 ∧
      Function.support χ = {x : Pos | ρ < ‖x‖} ∧
      (∀ x : Pos, x ∈ {x : Pos | 2 * ρ ≤ ‖x‖} ↔ χ x = 1) :=
    Classical.choose_spec (exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (s := {x : Pos | ρ < ‖x‖}) (t := {x : Pos | 2 * ρ ≤ ‖x‖})
      (isOpen_lt continuous_const continuous_norm)
      (isClosed_le continuous_const continuous_norm)
      (by intro x hx; have hx' : 2 * ρ ≤ ‖x‖ := hx; change ρ < ‖x‖; linarith [hx', hρ]))
  have hfun : trkF1_outerCut ρ = χ := by
    unfold trkF1_outerCut
    rw [dite_eq_left hρ]
  rw [hfun]
  obtain ⟨hcd, hrange, hsupp, hone⟩ := hχ
  refine ⟨hcd, ?_, ?_, ?_⟩
  · intro x
    exact hrange (mem_range_self x)
  · intro x
    constructor
    · intro hne
      have hmem : x ∈ Function.support χ := hne
      rw [hsupp] at hmem
      exact hmem
    · intro hlt
      have hmem : x ∈ {y : Pos | ρ < ‖y‖} := hlt
      rw [← hsupp] at hmem
      exact hmem
  · intro x hx
    exact (hone x).mp hx

/-- The regularised Coulomb potential `g_ρ = χ_ρ |x|⁻¹`. -/
noncomputable def trkF1_gCut (ρ : ℝ) (x : Pos) : ℝ :=
  trkF1_outerCut ρ x * ‖x‖⁻¹

/-- The regularised Coulomb potential is smooth on all of `ℝ³`. -/
theorem trkF1_gCut_contDiff (ρ : ℝ) (hρ : 0 < ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (trkF1_gCut ρ) := by
  obtain ⟨hχcd, -, -, -⟩ := trkF1_outerCut_spec ρ hρ
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx0 : x = 0
  · subst hx0
    have hnear : trkF1_gCut ρ =ᶠ[𝓝 (0 : Pos)] fun _ => (0 : ℝ) := by
      have hball : Metric.ball (0 : Pos) ρ ∈ 𝓝 (0 : Pos) :=
        Metric.ball_mem_nhds 0 hρ
      filter_upwards [hball] with y hy
      have hy' : ‖y‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      obtain ⟨-, -, hsupp, -⟩ := trkF1_outerCut_spec ρ hρ
      have hzero : trkF1_outerCut ρ y = 0 := by
        have hspec := (trkF1_outerCut_spec ρ hρ).2.2.1 y
        by_contra hne
        exact (not_lt_of_ge hy'.le) (hspec.mp hne)
      simp [trkF1_gCut, hzero]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hnear
  · have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Pos => ‖y‖⁻¹) x := by
      have hn := (contDiffAt_norm ℝ hx0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Pos => ‖y‖) x)
      exact hn.inv (norm_ne_zero_iff.mpr hx0)
    exact hχcd.contDiffAt.mul hnorm

/-- `g_ρ` is nonnegative and bounded above by the true inverse distance. -/
theorem trkF1_gCut_bounds (ρ : ℝ) (hρ : 0 < ρ) (x : Pos) :
    0 ≤ trkF1_gCut ρ x ∧ trkF1_gCut ρ x ≤ ‖x‖⁻¹ := by
  obtain ⟨-, hrange, -, -⟩ := trkF1_outerCut_spec ρ hρ
  have hχnn : 0 ≤ trkF1_outerCut ρ x := (hrange x).1
  have hχle : trkF1_outerCut ρ x ≤ 1 := (hrange x).2
  have hinvnn : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr (norm_nonneg x)
  unfold trkF1_gCut
  exact ⟨mul_nonneg hχnn hinvnn,
    by simpa using mul_le_mul_of_nonneg_right hχle hinvnn⟩

/-- `g_ρ` vanishes for `‖x‖ ≤ ρ`. -/
theorem trkF1_gCut_eq_zero (ρ : ℝ) (hρ : 0 < ρ) {x : Pos} (hx : ‖x‖ ≤ ρ) :
    trkF1_gCut ρ x = 0 := by
  obtain ⟨-, -, hsupp, -⟩ := trkF1_outerCut_spec ρ hρ
  have hzero : trkF1_outerCut ρ x = 0 := by
    by_contra hne
    exact (not_lt_of_ge hx) ((hsupp x).mp hne)
  simp [trkF1_gCut, hzero]

/-- `g_ρ` equals the true inverse distance for `‖x‖ ≥ 2ρ`. -/
theorem trkF1_gCut_eq_inv (ρ : ℝ) (hρ : 0 < ρ) {x : Pos} (hx : 2 * ρ ≤ ‖x‖) :
    trkF1_gCut ρ x = ‖x‖⁻¹ := by
  obtain ⟨-, -, -, hone⟩ := trkF1_outerCut_spec ρ hρ
  simp [trkF1_gCut, hone x hx]

/-- The regularised scaled energy `E_ρ` with the cutoff potential `g_ρ`. -/
noncomputable def trkF1_energyCut (N : ℕ) (ρ : ℝ) {n : ℕ} (z : Config n) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin n, ‖(z i).2‖ ^ 2
    + 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          trkF1_gCut ρ ((z i).1 - (z j).1)

/-- The regularised energy is `C^∞` on all of configuration space. -/
theorem trkF1_energyCut_contDiff (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (trkF1_energyCut N ρ : Config n → ℝ) := by
  classical
  have hg := trkF1_gCut_contDiff ρ hρ
  have hxcoord : ∀ i : Fin n,
      ContDiff ℝ (⊤ : ℕ∞) (fun w : Config n => (w i).1) := fun i =>
    contDiff_fst.comp (contDiff_apply ℝ (fun _ : Fin n => Phase) i)
  have hvel : ∀ i : Fin n,
      ContDiff ℝ (⊤ : ℕ∞) (fun w : Config n => ‖(w i).2‖ ^ 2) := fun i =>
    (contDiff_norm_sq (E := Pos) (𝕜 := ℝ)).comp
      (contDiff_snd.comp (contDiff_apply ℝ (fun _ : Fin n => Phase) i))
  have hkin : ContDiff ℝ (⊤ : ℕ∞)
      (fun w : Config n => (N : ℝ)⁻¹ * ∑ i : Fin n, ‖(w i).2‖ ^ 2) :=
    contDiff_const.mul (ContDiff.sum fun i _ => hvel i)
  have hpot : ContDiff ℝ (⊤ : ℕ∞)
      (fun w : Config n => 2 * ((N : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          trkF1_gCut ρ ((w i).1 - (w j).1)) := by
    refine contDiff_const.mul (ContDiff.sum fun i _ => ?_)
    refine ContDiff.sum fun j _ => ?_
    exact hg.comp ((hxcoord i).sub (hxcoord j))
  exact hkin.add hpot

/-- The regularised energy is nonnegative. -/
theorem trkF1_energyCut_nonneg (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) {n : ℕ} (z : Config n) :
    0 ≤ trkF1_energyCut N ρ z := by
  unfold trkF1_energyCut
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      (trkF1_gCut_bounds ρ hρ _).1

/-- On configurations separated by at least `2ρ`, the regularised energy equals the true
scaled F1 energy. -/
theorem trkF1_energyCut_eq_energyReal (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) {n : ℕ} {z : Config n}
    (hsep : ∀ i j : Fin n, i ≠ j → 2 * ρ ≤ ‖(z i).1 - (z j).1‖) :
    trkF1_energyCut N ρ z = trkF1_energyReal N z := by
  classical
  unfold trkF1_energyCut trkF1_energyReal
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  exact trkF1_gCut_eq_inv ρ hρ (hsep i j (Finset.mem_filter.mp hj).2.ne)

/-- Smooth position cutoff equal to one on `closedBall 0 B` and supported in `ball 0 (B+1)`. -/
noncomputable def trkF1_posCut {n : ℕ} (B : ℝ) : Config n → ℝ :=
  Classical.choose (exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (s := Metric.ball (0 : Config n) (B + 1))
    (t := Metric.closedBall (0 : Config n) B)
    Metric.isOpen_ball Metric.isClosed_closedBall
    (Metric.closedBall_subset_ball (by linarith)))

/-- Specifications of the compact position cutoff. -/
theorem trkF1_posCut_spec {n : ℕ} (B : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (trkF1_posCut (n := n) B) ∧
    (∀ z : Config n, 0 ≤ trkF1_posCut B z ∧ trkF1_posCut B z ≤ 1) ∧
    (∀ z : Config n, trkF1_posCut B z ≠ 0 → z ∈ Metric.ball (0 : Config n) (B + 1)) ∧
    (∀ z : Config n, z ∈ Metric.closedBall (0 : Config n) B → trkF1_posCut B z = 1) := by
  classical
  unfold trkF1_posCut
  have h := Classical.choose_spec (exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (s := Metric.ball (0 : Config n) (B + 1))
    (t := Metric.closedBall (0 : Config n) B)
    Metric.isOpen_ball Metric.isClosed_closedBall
    (Metric.closedBall_subset_ball (by linarith)))
  obtain ⟨hcd, hrange, hsupp, hone⟩ := h
  refine ⟨hcd, fun z => hrange (mem_range_self z), ?_, fun z hz => (hone z).mp hz⟩
  intro z hz
  have hmem : z ∈ Function.support (trkF1_posCut (n := n) B) := Function.mem_support.mpr hz
  unfold trkF1_posCut at hmem
  rw [hsupp] at hmem
  exact hmem

/-- A smooth cutoff on `ℝ` equal to one on `[0,E]` and supported in `(-1,E+1)`. -/
noncomputable def trkF1_timeCut (E : ℝ) : ℝ → ℝ :=
  Classical.choose (exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (s := Set.Ioo (-1 : ℝ) (E + 1)) (t := Set.Icc (0 : ℝ) E)
    isOpen_Ioo isClosed_Icc (by intro t ht; constructor <;> linarith [ht.1, ht.2]))

/-- A smooth nonnegative truncation on `[0,∞)` equal to the identity on `[0,E]` and
compactly supported.  It is `t * θ_E(t)` for the cutoff `θ_E`. -/
noncomputable def trkF1_phiE (E : ℝ) (t : ℝ) : ℝ :=
  t * trkF1_timeCut E t

/-- Specifications of the compactly supported smooth truncation `trkF1_phiE`. -/
theorem trkF1_phiE_spec (E : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (trkF1_phiE E) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) E, trkF1_phiE E t = t) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ trkF1_phiE E t) ∧
    (∀ t : ℝ, trkF1_phiE E t ≠ 0 → -1 < t ∧ t < E + 1) := by
  classical
  let θ : ℝ → ℝ :=
    Classical.choose (exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (s := Set.Ioo (-1 : ℝ) (E + 1)) (t := Set.Icc (0 : ℝ) E)
      isOpen_Ioo isClosed_Icc (by intro t ht; constructor <;> linarith [ht.1, ht.2]))
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ ∧
      range θ ⊆ Set.Icc (0 : ℝ) 1 ∧
      Function.support θ = Set.Ioo (-1 : ℝ) (E + 1) ∧
      (∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) E ↔ θ t = 1) :=
    Classical.choose_spec (exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (s := Set.Ioo (-1 : ℝ) (E + 1)) (t := Set.Icc (0 : ℝ) E)
      isOpen_Ioo isClosed_Icc (by intro t ht; constructor <;> linarith [ht.1, ht.2]))
  have hfun : trkF1_phiE E = fun t : ℝ => t * θ t := by
    funext t
    unfold trkF1_phiE trkF1_timeCut
    rfl
  rw [hfun]
  obtain ⟨hcd, hrange, hsupp, hone⟩ := hθ
  refine ⟨contDiff_id.mul hcd, ?_, ?_, ?_⟩
  · intro t ht
    have h1 : θ t = 1 := (hone t).mp ht
    simp [h1]
  · intro t ht
    exact mul_nonneg ht (hrange (mem_range_self t)).1
  · intro t ht
    have hθne : θ t ≠ 0 := by
      intro h0
      exact ht (by simp [h0])
    have hmem : t ∈ Function.support θ := hθne
    rw [hsupp] at hmem
    exact hmem

/-- The compactly supported `C^∞` test function `χ_B * φ_E(E_ρ)`. -/
noncomputable def trkF1_energyTest (N : ℕ) (ρ E B : ℝ) {n : ℕ} (z : Config n) : ℝ :=
  trkF1_posCut (n := n) B z * trkF1_phiE E (trkF1_energyCut N ρ z)

/-- The localised test function is smooth. -/
theorem trkF1_energyTest_contDiff (N : ℕ) (ρ E B : ℝ) (hρ : 0 < ρ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (trkF1_energyTest N ρ E B : Config n → ℝ) := by
  have hpos := (trkF1_posCut_spec (n := n) B).1
  have hphi := (trkF1_phiE_spec E).1
  have hen := trkF1_energyCut_contDiff N ρ hρ n
  exact hpos.mul (hphi.comp hen)

/-- The localised test function is nonnegative. -/
theorem trkF1_energyTest_nonneg (N : ℕ) (ρ E B : ℝ) (hρ : 0 < ρ) {n : ℕ} (z : Config n) :
    0 ≤ trkF1_energyTest N ρ E B z := by
  obtain ⟨-, hposrange, -, -⟩ := trkF1_posCut_spec (n := n) B
  obtain ⟨-, -, hphinonneg, -⟩ := trkF1_phiE_spec E
  exact mul_nonneg (hposrange z).1 (hphinonneg _ (trkF1_energyCut_nonneg N ρ hρ z))

/-- On `closedBall 0 B` and below the energy threshold `E`, the test function is the
regularised energy. -/
theorem trkF1_energyTest_eq_energyCut (N : ℕ) (ρ E B : ℝ) (hρ : 0 < ρ)
    {n : ℕ} {z : Config n} (hzB : z ∈ Metric.closedBall (0 : Config n) B)
    (hzE : trkF1_energyCut N ρ z ≤ E) :
    trkF1_energyTest N ρ E B z = trkF1_energyCut N ρ z := by
  have hpos1 : trkF1_posCut (n := n) B z = 1 := (trkF1_posCut_spec (n := n) B).2.2.2 z hzB
  have hphi := (trkF1_phiE_spec E).2.1 (trkF1_energyCut N ρ z)
    ⟨trkF1_energyCut_nonneg N ρ hρ z, hzE⟩
  simp [trkF1_energyTest, hpos1, hphi]

/-- The localised test function has compact support. -/
theorem trkF1_energyTest_hasCompactSupport (N : ℕ) (ρ E B : ℝ) (hρ : 0 < ρ)
    (hN : 0 < N) (hB : 0 ≤ B) (hE : 0 ≤ E) (n : ℕ) :
    HasCompactSupport (trkF1_energyTest N ρ E B : Config n → ℝ) := by
  classical
  set R : ℝ := B + 1 + Real.sqrt ((N : ℝ) * (E + 1)) + 1
  have hRnonneg : 0 ≤ R := by
    dsimp [R]
    positivity
  have hsub : Function.support (trkF1_energyTest N ρ E B : Config n → ℝ) ⊆
      Metric.closedBall (0 : Config n) R := by
    intro z hz
    have hposne : trkF1_posCut (n := n) B z ≠ 0 := by
      intro hzero; exact hz (by simp [trkF1_energyTest, hzero])
    have hphine : trkF1_phiE E (trkF1_energyCut N ρ z) ≠ 0 := by
      intro hzero; exact hz (by simp [trkF1_energyTest, hzero])
    have hzball : z ∈ Metric.ball (0 : Config n) (B + 1) :=
      (trkF1_posCut_spec (n := n) B).2.2.1 z hposne
    have hzBnorm : ‖z‖ < B + 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hzball
    have hcut_mem : trkF1_energyCut N ρ z ∈ Set.Ioo (-1 : ℝ) (E + 1) :=
      (trkF1_phiE_spec E).2.2.2 _ hphine
    have hcut_nonneg := trkF1_energyCut_nonneg N ρ hρ z
    have hkin_le : (N : ℝ)⁻¹ * ∑ i : Fin n, ‖(z i).2‖ ^ 2 ≤ E + 1 := by
      have hp := trkF1_gCut_bounds ρ hρ
      have hpot_nonneg : 0 ≤ 2 * ((N : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            trkF1_gCut ρ ((z i).1 - (z j).1) := by
        refine mul_nonneg (by positivity) ?_
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hp _).1
      have := hcut_mem.2
      dsimp [trkF1_energyCut] at this
      linarith
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hNinv_nonneg : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
    have hcoord_bound : ∀ i : Fin n, ‖(z i).2‖ ≤ Real.sqrt ((N : ℝ) * (E + 1)) := by
      intro i
      have hsingle : ‖(z i).2‖ ^ 2 ≤ (N : ℝ) * (E + 1) := by
        have hsum : ‖(z i).2‖ ^ 2 ≤ ∑ j : Fin n, ‖(z j).2‖ ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin n => ‖(z j).2‖ ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have hmul : (N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ j : Fin n, ‖(z j).2‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum hNinv_nonneg
        have hineq : (N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2 ≤ E + 1 := hmul.trans hkin_le
        have hpos : 0 ≤ (N : ℝ) * (E + 1) := by positivity
        have := mul_le_mul_of_nonneg_left hineq hNpos.le
        have hleft : (N : ℝ) * ((N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2) = ‖(z i).2‖ ^ 2 := by
          field_simp
        rw [hleft] at this
        simpa [mul_comm] using this
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsingle
    have hcoord : ∀ i : Fin n, ‖z i‖ ≤ R := by
      intro i
      rw [Prod.norm_def]
      have hx : ‖(z i).1‖ ≤ B + 1 := by
        have h1 : ‖(z i).1‖ ≤ ‖z i‖ := norm_fst_le _
        have h2 : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
        exact h1.trans (h2.trans hzBnorm.le)
      have hv : ‖(z i).2‖ ≤ Real.sqrt ((N : ℝ) * (E + 1)) := hcoord_bound i
      have hsqrtnn : 0 ≤ Real.sqrt ((N : ℝ) * (E + 1)) := Real.sqrt_nonneg _
      have hs : Real.sqrt ((N : ℝ) * (E + 1)) ≤ R := by
        dsimp [R]; linarith [show (0 : ℝ) ≤ B + 1 by linarith]
      have hRge : B + 1 ≤ R := by dsimp [R]; linarith
      exact max_le (hx.trans hRge) (hv.trans hs)
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    have hpi := (pi_norm_le_iff_of_nonneg hRnonneg).mpr hcoord
    exact hpi
  have hclosed : IsClosed (Metric.closedBall (0 : Config n) R) := Metric.isClosed_closedBall
  have hcompact : IsCompact (Metric.closedBall (0 : Config n) R) := isCompact_closedBall _ _
  apply IsCompact.of_isClosed_subset hcompact isClosed_closure
  exact closure_minimal hsub hclosed

/-- Every localised test function is of class `IsC3b`. -/
theorem trkF1_energyTest_isC3b (N : ℕ) (ρ E B : ℝ) (hρ : 0 < ρ) (hN : 0 < N)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (n : ℕ) :
    ∃ K : ℝ, VPFPChaos.Dynkin.IsC3b (trkF1_energyTest N ρ E B : Config n → ℝ) K := by
  have hcd := trkF1_energyTest_contDiff N ρ E B hρ n
  have hcs := trkF1_energyTest_hasCompactSupport N ρ E B hρ hN hB hE n
  obtain ⟨C, hC0, hC⟩ := hcs.exists_bound_iteratedFDeriv hcd 3
  refine ⟨C, ⟨hcd.of_le (by norm_num), ?_, ?_, ?_, ?_⟩⟩
  · intro z
    have h := hC 0 (by norm_num) z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h
  · intro z
    have h := hC 1 (by norm_num) z
    rw [norm_iteratedFDeriv_one] at h
    exact h
  · intro z
    exact hC 2 (by norm_num) z
  · intro z
    exact hC 3 (by norm_num) z

end VPFPChaos.Tracking.F1
