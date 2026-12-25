module

public import ChaosF.Final.Proofs.AdjInt
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! # ADJ: jets of time-independent functions and of series of jets. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- A jet is jointly continuous. -/
theorem adj_pic_jet_cont {ι V W : Type} [TopologicalSpace ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {w : V → ℝ} {β : ℝ} {m : ℕ} {g : ι → V → W}
    (hg : JetH w β m W g) : Continuous (fun p : ι × V => g p.1 p.2) := by
  cases m with
  | zero =>
    rw [JetH] at hg
    exact hg.1
  | succ m =>
    rw [JetH] at hg
    exact hg.1

/-- Continuity on a set of `u ↦ G u (X u)`. -/
theorem adj_pic_contOn {Y : Type} [TopologicalSpace Y] {s : Set ℝ} {G : ℝ → Y → ℝ}
    (hG : Continuous (fun p : ↥s × Y => G p.1 p.2)) {X : ℝ → Y} (hX : Continuous (fun u : ↥s => X u)) :
    ContinuousOn (fun u => G u (X u)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact hG.comp (continuous_id.prodMk hX)

/-- A `C^m` function with bounded derivatives, seen as a constant family, is a jet. -/
theorem adj_pic_jet_const {ι V : Type} [TopologicalSpace ι] [NormedAddCommGroup V] [NormedSpace ℝ V] (m : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {ψ : V → W} {K : ℝ}, ContDiff ℝ m ψ →
      (∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j ψ y‖ ≤ K) → JetH unitW 0 m W (fun _ : ι => ψ) := by
  induction m with
  | zero =>
    intro W _ _ ψ K hψ hK
    have hb : ∀ y, ‖ψ y‖ ≤ K := fun y => by
      simpa only [norm_iteratedFDeriv_zero] using hK 0 le_rfl y
    rw [JetH]
    refine ⟨(contDiff_zero.1 hψ).comp continuous_snd, ⟨K, fun _ y => by simpa [unitW] using hb y⟩,
      2 * K, fun _ y y' _ => ?_⟩
    simp only [unitW, mul_one, Real.rpow_zero]
    exact (norm_sub_le _ _).trans (by linarith [hb y, hb y'])
  | succ m ih =>
    intro W _ _ ψ K hψ hK
    have h := contDiff_succ_iff_fderiv.1 (show ContDiff ℝ ((m : WithTop ℕ∞) + 1) ψ by exact_mod_cast hψ)
    rw [JetH]
    refine ⟨hψ.continuous.comp continuous_snd, fun _ => h.1, ⟨K, fun _ y => ?_⟩, ?_⟩
    · have := hK 1 (by omega) y
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
      simpa [unitW] using this
    · exact ih h.2.2 fun j hj y => by
        rw [norm_iteratedFDeriv_fderiv]
        exact hK (j + 1) (by omega) y

/-- A series of jets with summable derivative bounds is a jet, with the summed bounds. -/
theorem adj_pic_series {ι V : Type} [TopologicalSpace ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : ℕ → ℝ} (ha : Summable a) (m : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {g : ℕ → ι → V → W},
      (∀ n, JetH unitW 0 m W (g n)) → (∀ n i, ∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j (g n i) y‖ ≤ a n) →
      JetH unitW 0 m W (fun i y => ∑' n, g n i y) ∧
        ∀ i, ∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j (fun y => ∑' n, g n i y) y‖ ≤ ∑' n, a n := by
  induction m with
  | zero =>
    intro W _ _ _ g hg hb
    have hb0 : ∀ n i y, ‖g n i y‖ ≤ a n := fun n i y => by
      simpa only [norm_iteratedFDeriv_zero] using hb n i 0 le_rfl y
    have hc : ∀ n, Continuous (fun p : ι × V => g n p.1 p.2) := fun n => by
      have h := hg n
      rw [JetH] at h
      exact h.1
    have hs : ∀ i y, ‖∑' n, g n i y‖ ≤ ∑' n, a n := fun i y =>
      tsum_of_norm_bounded ha.hasSum fun n => hb0 n i y
    refine ⟨?_, fun i j hj y => ?_⟩
    · rw [JetH]
      refine ⟨continuous_tsum hc ha fun n p => hb0 n _ _,
        ⟨∑' n, a n, fun i y => by simpa [unitW] using hs i y⟩, 2 * ∑' n, a n, fun i y y' _ => ?_⟩
      simp only [unitW, mul_one, Real.rpow_zero]
      exact (norm_sub_le _ _).trans (by linarith [hs i y, hs i y'])
    · obtain rfl : j = 0 := by omega
      rw [norm_iteratedFDeriv_zero]
      exact hs i y
  | succ m ih =>
    intro W _ _ _ g hg hb
    have hb0 : ∀ n i y, ‖g n i y‖ ≤ a n := fun n i y => by
      simpa only [norm_iteratedFDeriv_zero] using hb n i 0 (by omega) y
    have hb1 : ∀ n i y, ‖fderiv ℝ (g n i) y‖ ≤ a n := fun n i y => by
      have := hb n i 1 (by omega) y
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
    have hg' : ∀ n, Continuous (fun p : ι × V => g n p.1 p.2) ∧ (∀ i, Differentiable ℝ (g n i)) ∧
        JetH unitW 0 m (V →L[ℝ] W) (fun i y => fderiv ℝ (g n i) y) := fun n => by
      have h := hg n
      rw [JetH] at h
      exact ⟨h.1, h.2.1, h.2.2.2⟩
    obtain ⟨hIH, hIHb⟩ := ih (W := V →L[ℝ] W) (g := fun n i y => fderiv ℝ (g n i) y)
      (fun n => (hg' n).2.2) (fun n i j hj y => by
        rw [norm_iteratedFDeriv_fderiv]
        exact hb n i (j + 1) (by omega) y)
    have hder : ∀ i y, HasFDerivAt (fun y => ∑' n, g n i y) (∑' n, fderiv ℝ (g n i) y) y := by
      intro i y
      exact hasFDerivAt_tsum (f := fun n => g n i) (f' := fun n y => fderiv ℝ (g n i) y) ha
        (fun n x => ((hg' n).2.1 i x).hasFDerivAt) (fun n x => hb1 n i x) (x₀ := 0)
        (Summable.of_norm_bounded ha fun n => hb0 n i 0) y
    have hfd : (fun i y => fderiv ℝ (fun y => ∑' n, g n i y) y) = fun i y => ∑' n, fderiv ℝ (g n i) y := by
      funext i y
      exact (hder i y).fderiv
    have hs : ∀ i y, ‖∑' n, g n i y‖ ≤ ∑' n, a n := fun i y =>
      tsum_of_norm_bounded ha.hasSum fun n => hb0 n i y
    refine ⟨?_, fun i j hj y => ?_⟩
    · rw [JetH]
      refine ⟨continuous_tsum (fun n => (hg' n).1) ha fun n p => hb0 n _ _,
        fun i y => (hder i y).differentiableAt, ⟨∑' n, a n, fun i y => ?_⟩, ?_⟩
      · rw [(hder i y).fderiv]
        simpa [unitW] using tsum_of_norm_bounded ha.hasSum fun n => hb1 n i y
      · rw [hfd]
        exact hIH
    · cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        exact hs i y
      | succ k =>
        rw [← norm_iteratedFDeriv_fderiv,
          show fderiv ℝ (fun y => ∑' n, g n i y) = fun y => ∑' n, fderiv ℝ (g n i) y from congrFun hfd i]
        exact hIHb i k (by omega) y

end ChaosF.Proofs
