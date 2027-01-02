module

public import VPFPChaos.Tracking.H1Time.BracketBound
public import VPFPChaos.Tracking.H1Time.Measurability
public import VPFPChaos.Tracking.H1.LimitAll
public import VPFPChaos.Hierarchy.EnergyMoll

/-!
# H1Sharp: the sharp energy bracket

The bracket of `trkH1SharpTime`: the weight error is `σ (|P|²/q - ((q-2)/q) Δ log w) + |P|²/(2q)`
in place of `σ Δ w / w + (q/2)|P|²`. The difference from the old bracket `trkH1_bracketT` is the
jointly continuous function `trkH1s_E`, so the measurability, continuity and boundedness lemmas of the
old bracket transfer.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1Sharp

open VPFPChaos.Hierarchy VPFPChaos.Tracking.H1 VPFPChaos.Tracking.H1Time

variable {k : ℕ}

/-- The sharp energy bracket (time-dependent drift). -/
noncomputable def trkH1s_bracketT (q : ℕ) (σ : ℝ)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (w : ℝ → (Fin k → Phase) → ℝ) (p : ℝ × (Fin k → Phase)) : ℝ :=
  (fderiv ℝ (fun r : ℝ => w r p.2) p.1 1 + (∑ i : Fin k,
      (inner ℝ (p.2 i).2 (gradient (fun x => w p.1 (Function.update p.2 i (x, (p.2 i).2))) (p.2 i).1)
        + inner ℝ (b p.1 p.2 i) (gradient (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2))))
    / w p.1 p.2
    + σ * (∑ i : Fin k, (‖gradient (fun v => Real.log (w p.1 (Function.update p.2 i ((p.2 i).1, v))))
          (p.2 i).2‖ ^ 2 / (q : ℝ)
        - ((q : ℝ) - 2) / (q : ℝ) * Laplacian.laplacian
          (fun v => Real.log (w p.1 (Function.update p.2 i ((p.2 i).1, v)))) (p.2 i).2))
    + (1 / (2 * (q : ℝ))) * ∑ i : Fin k,
        ‖gradient (fun v => Real.log (w p.1 (Function.update p.2 i ((p.2 i).1, v)))) (p.2 i).2‖ ^ 2

/-- The difference of the sharp and old brackets, a jointly continuous function of `(u, z)`. -/
noncomputable def trkH1s_E (q : ℕ) (σ : ℝ) (w : ℝ → (Fin k → Phase) → ℝ)
    (p : ℝ × (Fin k → Phase)) : ℝ :=
  -(σ * ((∑ i : Fin k, Laplacian.laplacian (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v)))
      (p.2 i).2) / w p.1 p.2))
    - ((q : ℝ) / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w p.1 (Function.update p.2 i ((p.2 i).1, v))))
        (p.2 i).2‖ ^ 2
    + σ * ((∑ i : Fin k, ‖gradient (fun v => Real.log (w p.1 (Function.update p.2 i ((p.2 i).1, v))))
        (p.2 i).2‖ ^ 2) / (q : ℝ)
        - ((q : ℝ) - 2) / (q : ℝ) * ∑ i : Fin k, Laplacian.laplacian
          (fun v => Real.log (w p.1 (Function.update p.2 i ((p.2 i).1, v)))) (p.2 i).2)
    + (1 / (2 * (q : ℝ))) * ∑ i : Fin k,
        ‖gradient (fun v => Real.log (w p.1 (Function.update p.2 i ((p.2 i).1, v)))) (p.2 i).2‖ ^ 2

/-- Joint form of the slice Laplacian. -/
theorem trkH1s_lap_joint {W : ℝ × (Fin k → Phase) → ℝ} (hW : ContDiff ℝ 2 W)
    (p : ℝ × (Fin k → Phase)) (i : Fin k) :
    Laplacian.laplacian (fun v => W (p.1, Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2
      = ∑ j : Fin 3, fderiv ℝ (fderiv ℝ W) p ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
          ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
  have hWc : ContDiff ℝ 2 (fun y => W (p.1, y)) := hW.comp (contDiff_const.prodMk contDiff_id)
  rw [laplacian_slice_eq (fun y => W (p.1, y)) hWc p.2 i]
  simp only [fderiv_fderiv_slice W hW p.1 p.2]

/-- Joint continuity of the sum of slice Laplacians. -/
theorem trkH1s_lap_cont {W : ℝ × (Fin k → Phase) → ℝ} (hW : ContDiff ℝ 2 W) :
    Continuous (fun p : ℝ × (Fin k → Phase) => ∑ i : Fin k,
      Laplacian.laplacian (fun v => W (p.1, Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2) := by
  have e : (fun p : ℝ × (Fin k → Phase) => ∑ i : Fin k,
      Laplacian.laplacian (fun v => W (p.1, Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2)
      = fun p => ∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fderiv ℝ W) p
          ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
          ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
    funext fun p => Finset.sum_congr rfl fun i _ => trkH1s_lap_joint hW p i
  rw [e]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_fderiv_fderiv_pair _ hW _ _

/-- The sharp bracket is the old bracket plus the jointly continuous `trkH1s_E`. -/
theorem trkH1s_bracketT_eq (q : ℕ) (σ : ℝ) (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (w : ℝ → (Fin k → Phase) → ℝ) (hw0 : ∀ u z, 0 < w u z) (p : ℝ × (Fin k → Phase)) :
    trkH1s_bracketT q σ b w p = trkH1_bracketT q σ b w p + trkH1s_E q σ w p := by
  have hz : w p.1 p.2 ≠ 0 := (hw0 p.1 p.2).ne'
  unfold trkH1s_bracketT trkH1_bracketT trkH1s_E
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  ring

/-- The joint continuity of `trkH1s_E`. -/
theorem trkH1s_E_cont (q : ℕ) (σ : ℝ) (w : ℝ → (Fin k → Phase) → ℝ)
    (hw : ContDiff ℝ 2 fun p : ℝ × (Fin k → Phase) => w p.1 p.2)
    (hw0 : ∀ u z, 0 < w u z) : Continuous (trkH1s_E (k := k) q σ w) := by
  have hwc : Continuous (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) := hw.continuous
  have hlog : ContDiff ℝ 2 (fun p : ℝ × (Fin k → Phase) => Real.log (w p.1 p.2)) :=
    hw.log (fun p => (hw0 p.1 p.2).ne')
  have hL := trkH1s_lap_cont (W := fun p : ℝ × (Fin k → Phase) => w p.1 p.2) hw
  have hΛ := trkH1s_lap_cont (W := fun p : ℝ × (Fin k → Phase) => Real.log (w p.1 p.2)) hlog
  have hS := continuous_joint_Q (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) hw (fun p => hw0 p.1 p.2)
  have hne : ∀ p : ℝ × (Fin k → Phase), w p.1 p.2 ≠ 0 := fun p => (hw0 p.1 p.2).ne'
  have hLw := hL.div hwc hne
  unfold trkH1s_E
  exact ((continuous_const.mul hLw).neg.sub (continuous_const.mul hS)).add
      (continuous_const.mul ((hS.div_const _).sub (continuous_const.mul hΛ))) |>.add
      (continuous_const.mul hS)

/-- Measurability of the sharp bracket. -/
theorem trkH1s_measurable_bracketT (q : ℕ) (σ : ℝ)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (hbm : Measurable fun p : ℝ × (Fin k → Phase) => b p.1 p.2)
    (w : ℝ → (Fin k → Phase) → ℝ)
    (hw : ContDiff ℝ 2 fun p : ℝ × (Fin k → Phase) => w p.1 p.2)
    (hw0 : ∀ u z, 0 < w u z) :
    Measurable (trkH1s_bracketT (k := k) q σ b w) := by
  have hE : Continuous (trkH1s_E (k := k) q σ w) := trkH1s_E_cont q σ w hw (fun u z => hw0 u z)
  have e : trkH1s_bracketT (k := k) q σ b w = fun p => trkH1_bracketT q σ b w p + trkH1s_E q σ w p :=
    funext fun p => trkH1s_bracketT_eq q σ b w (fun u z => hw0 u z) p
  rw [e]
  exact (trkH1_measurable_bracketT q σ b hbm w hw hw0).add hE.measurable

/-- Continuity in `z` of the sharp bracket at fixed time. -/
theorem trkH1s_bracket_cont (q : ℕ) (σ : ℝ) (b : ℝ → (Fin k → Phase) → Fin k → Pos) {Lb : ℝ≥0}
    (hb : ∀ u, LipschitzWith Lb (b u)) (w : ℝ → (Fin k → Phase) → ℝ)
    (hw : ContDiff ℝ 2 fun p : ℝ × (Fin k → Phase) => w p.1 p.2)
    (hw0 : ∀ u z, 0 < w u z) (u : ℝ) :
    Continuous (fun z => trkH1s_bracketT q σ b w (u, z)) := by
  have hE : Continuous (trkH1s_E (k := k) q σ w) := trkH1s_E_cont q σ w hw (fun u z => hw0 u z)
  have hc : Continuous (fun z : Fin k → Phase => ((u, z) : ℝ × (Fin k → Phase))) :=
    continuous_const.prodMk continuous_id
  have h1 := (trkH1_bracket_continuous q σ (b u) (hb u) w hw hw0).comp hc
  have h2 := hE.comp hc
  have e : (fun z => trkH1s_bracketT q σ b w (u, z))
      = fun z => trkH1_bracketT q σ b w (u, z) + trkH1s_E q σ w (u, z) :=
    funext fun z => trkH1s_bracketT_eq q σ b w (fun u z => hw0 u z) (u, z)
  rw [e]
  exact h1.add h2

/-- Boundedness of `w` times the sharp bracket on compact sets. -/
theorem trkH1s_bracketT_mul_bound_box {T : ℝ} (q : ℕ) (σ : ℝ)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (hbd : ∀ K : Set (Fin k → Phase), IsCompact K →
      ∃ Mb : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ z ∈ K, ‖b u z‖ ≤ Mb)
    (w : ℝ → (Fin k → Phase) → ℝ)
    (hw : ContDiff ℝ 2 fun p : ℝ × (Fin k → Phase) => w p.1 p.2)
    (hw0 : ∀ u z, 0 < w u z)
    {s t : ℝ} (hs : 0 ≤ s) (htT : t ≤ T)
    {K : Set (Fin k → Phase)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc s t, ∀ z ∈ K,
      |w u z * trkH1s_bracketT q σ b w (u, z)| ≤ M := by
  obtain ⟨M1, hM10, hM1⟩ := trkH1_bracketT_mul_bound_box (T := T) q σ b hbd w hw hw0 hs htT hK
  have hE : Continuous (trkH1s_E (k := k) q σ w) := trkH1s_E_cont q σ w hw (fun u z => hw0 u z)
  have hΦ : Continuous (fun p : ℝ × (Fin k → Phase) => w p.1 p.2 * trkH1s_E q σ w p) :=
    (hw.continuous).mul hE
  obtain ⟨M2, hM20, hM2⟩ := bound_on_box (Φ := fun p : ℝ × (Fin k → Phase) => w p.1 p.2 * trkH1s_E q σ w p)
    hΦ s t K hK
  refine ⟨M1 + M2, add_nonneg hM10 hM20, fun u hu z hz => ?_⟩
  have h1 := hM1 u hu z hz
  have h2 := hM2 u hu z hz
  dsimp only at h2
  have e : w u z * trkH1s_bracketT q σ b w (u, z)
      = w u z * trkH1_bracketT q σ b w (u, z) + w u z * trkH1s_E q σ w (u, z) := by
    rw [trkH1s_bracketT_eq q σ b w (fun u z => hw0 u z) (u, z), mul_add]
  rw [e]
  calc |w u z * trkH1_bracketT q σ b w (u, z) + w u z * trkH1s_E q σ w (u, z)|
      ≤ |w u z * trkH1_bracketT q σ b w (u, z)| + |w u z * trkH1s_E q σ w (u, z)| := abs_add_le _ _
    _ ≤ M1 + M2 := add_le_add h1 h2

end VPFPChaos.Tracking.H1Sharp
