module

public import VPFPChaos.Tracking.H2.GeneratorCalc

/-!
# H2 generator algebra: the exterior phase and its `genK`

The function `Φ(s,z) = ∑_{j>k}(u(s,z_j) - m_t)` only depends on the exterior coordinates.
Its slices are constant in the retained coordinates and equal to a shifted slice of `u`
in an exterior coordinate; this gives its gradients, Laplacians and `genK`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin

/-- The sum in `trkH2_extPhi` excluding one coordinate. -/
noncomputable def trkH2_extConst (k : ℕ) {n : ℕ} (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (t s : ℝ) (z : Fin n → Phase) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i,
    if k ≤ (j : ℕ) then (u s (z j) - mfun t) else 0

/-- Changing one coordinate changes only the corresponding summand of `Φ`. -/
lemma trkH2_extPhi_update (k : ℕ) {n : ℕ} (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (t s : ℝ) (z : Fin n → Phase) (i : Fin n) (w : Phase) :
    trkH2_extPhi k u mfun t s (Function.update z i w) =
      trkH2_extConst k u mfun t s z i
        + (if k ≤ (i : ℕ) then (u s w - mfun t) else 0) := by
  unfold trkH2_extPhi trkH2_extConst
  rw [← Finset.add_sum_erase Finset.univ
    (fun j : Fin n =>
      if k ≤ (j : ℕ) then (u s (Function.update z i w j) - mfun t) else 0)
    (Finset.mem_univ i)]
  have hsum : (∑ j ∈ Finset.univ.erase i,
      (if k ≤ (j : ℕ) then (u s (Function.update z i w j) - mfun t) else 0)) =
      ∑ j ∈ Finset.univ.erase i,
        (if k ≤ (j : ℕ) then (u s (z j) - mfun t) else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [Function.update_of_ne hji]
  rw [hsum]
  simp only [Function.update_self]
  ring

/-- Position gradient of a slice of `Φ`. -/
lemma trkH2_extPhi_gradX (k : ℕ) {n : ℕ} (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (t s : ℝ) (z : Fin n → Phase) (i : Fin n) :
    gradient (fun x : Pos =>
        trkH2_extPhi k u mfun t s (Function.update z i (x, (z i).2))) (z i).1 =
      if k ≤ (i : ℕ) then
        gradient (fun x : Pos => u s (x, (z i).2)) (z i).1
      else 0 := by
  by_cases hi : k ≤ (i : ℕ)
  · have hfun : (fun x : Pos =>
        trkH2_extPhi k u mfun t s (Function.update z i (x, (z i).2))) =
        fun x : Pos => u s (x, (z i).2)
          + (trkH2_extConst k u mfun t s z i - mfun t) := by
      funext x
      rw [trkH2_extPhi_update]
      simp only [hi, ↓reduceIte]
      ring
    rw [hfun, trkH2_gradient_add_const]
    simp [hi]
  · have hfun : (fun x : Pos =>
        trkH2_extPhi k u mfun t s (Function.update z i (x, (z i).2))) =
        fun _ : Pos => trkH2_extConst k u mfun t s z i := by
      funext x
      rw [trkH2_extPhi_update]
      simp only [hi, ↓reduceIte, add_zero]
    rw [hfun]
    have hgc : gradient (fun _ : Pos => trkH2_extConst k u mfun t s z i) (z i).1 = 0 := by
      unfold gradient
      simp
    rw [hgc]
    simp [hi]

/-- Velocity gradient of a slice of `Φ`. -/
lemma trkH2_extPhi_gradV (k : ℕ) {n : ℕ} (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (t s : ℝ) (z : Fin n → Phase) (i : Fin n) :
    gradient (fun v : Pos =>
        trkH2_extPhi k u mfun t s (Function.update z i ((z i).1, v))) (z i).2 =
      if k ≤ (i : ℕ) then
        gradient (fun v : Pos => u s ((z i).1, v)) (z i).2
      else 0 := by
  by_cases hi : k ≤ (i : ℕ)
  · have hfun : (fun v : Pos =>
        trkH2_extPhi k u mfun t s (Function.update z i ((z i).1, v))) =
        fun v : Pos => u s ((z i).1, v)
          + (trkH2_extConst k u mfun t s z i - mfun t) := by
      funext v
      rw [trkH2_extPhi_update]
      simp only [hi, ↓reduceIte]
      ring
    rw [hfun, trkH2_gradient_add_const]
    simp [hi]
  · have hfun : (fun v : Pos =>
        trkH2_extPhi k u mfun t s (Function.update z i ((z i).1, v))) =
        fun _ : Pos => trkH2_extConst k u mfun t s z i := by
      funext v
      rw [trkH2_extPhi_update]
      simp only [hi, ↓reduceIte, add_zero]
    rw [hfun]
    have hgc : gradient (fun _ : Pos => trkH2_extConst k u mfun t s z i) (z i).2 = 0 := by
      unfold gradient
      simp
    rw [hgc]
    simp [hi]

/-- Velocity Laplacian of a slice of `Φ`. -/
lemma trkH2_extPhi_laplacianV (k : ℕ) {n : ℕ} (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (t s : ℝ) (hu : ContDiff ℝ 2 (fun z : Phase => u s z))
    (z : Fin n → Phase) (i : Fin n) :
    Laplacian.laplacian (fun v : Pos =>
        trkH2_extPhi k u mfun t s (Function.update z i ((z i).1, v))) (z i).2 =
      if k ≤ (i : ℕ) then
        Laplacian.laplacian (fun v : Pos => u s ((z i).1, v)) (z i).2
      else 0 := by
  by_cases hi : k ≤ (i : ℕ)
  · have hslice : ContDiff ℝ 2 (fun v : Pos => u s ((z i).1, v)) := by
      have hline : ContDiff ℝ 2 (fun v : Pos => (((z i).1, v) : Phase)) :=
        contDiff_const.prodMk contDiff_id
      exact hu.comp hline
    have hfun : (fun v : Pos =>
        trkH2_extPhi k u mfun t s (Function.update z i ((z i).1, v))) =
        fun v : Pos => u s ((z i).1, v)
          + (trkH2_extConst k u mfun t s z i - mfun t) := by
      funext v
      rw [trkH2_extPhi_update]
      simp only [hi, ↓reduceIte]
      ring
    rw [hfun, trkH2_laplacian_add_const _ (hslice.contDiffAt)]
    simp [hi]
  · have hfun : (fun v : Pos =>
        trkH2_extPhi k u mfun t s (Function.update z i ((z i).1, v))) =
        fun _ : Pos => trkH2_extConst k u mfun t s z i := by
      funext v
      rw [trkH2_extPhi_update]
      simp only [hi, ↓reduceIte, add_zero]
    rw [hfun]
    have hlc : Laplacian.laplacian (fun _ : Pos => trkH2_extConst k u mfun t s z i) (z i).2 = 0 := by
      have h0 : Laplacian.laplacian (fun _ : Pos => trkH2_extConst k u mfun t s z i) =
          (0 : Pos → ℝ) := InnerProductSpace.laplacian_const
      exact congrFun h0 (z i).2
    rw [hlc]
    simp [hi]

/-- `Φ` is `C²` whenever the time slice of `u` is. -/
lemma trkH2_extPhi_contDiff (k n : ℕ) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (t s : ℝ) (hu : ContDiff ℝ 2 (fun z : Phase => u s z)) :
    ContDiff ℝ 2 (trkH2_extPhi (n := n) k u mfun t s) := by
  unfold trkH2_extPhi
  refine ContDiff.sum fun j _ => ?_
  by_cases hj : k ≤ (j : ℕ)
  · simp only [hj, ↓reduceIte]
    have hproj : ContDiff ℝ 2 (fun z : Fin n → Phase => z j) :=
      contDiff_apply ℝ (fun _ : Fin n => Phase) j
    exact (hu.comp hproj).sub contDiff_const
  · simp only [hj, ↓reduceIte]
    exact contDiff_const

/-- The velocity gradient of `Φ` is the exterior gradient `G`. -/
lemma trkH2_extPhi_gradV_eq (k n : ℕ) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (t s : ℝ) (Gfun : ℝ → Phase → Pos)
    (hG : ∀ z : Phase, Gfun s z = gradient (fun v : Pos => u s (z.1, v)) z.2)
    (z : Fin n → Phase) (i : Fin n) :
    gradient (fun v : Pos =>
        trkH2_extPhi (n := n) k u mfun t s (Function.update z i ((z i).1, v))) (z i).2 =
      if k ≤ (i : ℕ) then Gfun s (z i) else 0 := by
  rw [trkH2_extPhi_gradV k u mfun t s z i]
  by_cases hi : k ≤ (i : ℕ)
  · simp only [hi, ↓reduceIte]
    rw [hG (z i)]
  · simp [hi]

/-- The squared velocity gradients of `Φ` sum over the exterior labels. -/
lemma trkH2_extPhi_gradV_sq_sum (k n : ℕ) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (t s : ℝ) (Gfun : ℝ → Phase → Pos)
    (hG : ∀ z : Phase, Gfun s z = gradient (fun v : Pos => u s (z.1, v)) z.2)
    (z : Fin n → Phase) :
    (∑ i : Fin n, ‖gradient (fun v : Pos =>
        trkH2_extPhi (n := n) k u mfun t s (Function.update z i ((z i).1, v))) (z i).2‖ ^ 2) =
      ∑ j : Fin n, if k ≤ (j : ℕ) then ‖Gfun s (z j)‖ ^ 2 else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trkH2_extPhi_gradV_eq k n u mfun t s Gfun hG z i]
  by_cases hi : k ≤ (i : ℕ)
  · simp [hi]
  · simp [hi]

/-- The generator applied to `Φ`. -/
lemma trkH2_genK_extPhi (k n : ℕ) (σ : ℝ) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (t s : ℝ) (hu : ContDiff ℝ 2 (fun z : Phase => u s z))
    (Gfun : ℝ → Phase → Pos)
    (hG : ∀ z : Phase, Gfun s z = gradient (fun v : Pos => u s (z.1, v)) z.2)
    (z : Fin n → Phase) (β : Fin n → Pos) :
    genK σ (trkH2_extPhi (n := n) k u mfun t s) z β =
      ∑ j : Fin n, if k ≤ (j : ℕ) then
        (inner ℝ (z j).2 (gradient (fun x : Pos => u s (x, (z j).2)) (z j).1)
          + inner ℝ (β j) (Gfun s (z j))
          + σ * Laplacian.laplacian (fun v : Pos => u s ((z j).1, v)) (z j).2)
        else 0 := by
  unfold genK
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trkH2_extPhi_gradX k u mfun t s z i,
    trkH2_extPhi_gradV_eq k n u mfun t s Gfun hG z i,
    trkH2_extPhi_laplacianV k u mfun t s hu z i]
  by_cases hi : k ≤ (i : ℕ)
  · simp only [hi, ↓reduceIte, inner_zero_left, mul_zero, add_zero]
  · simp [hi]

/-- Generator chain rule for the exterior exponential. -/
lemma trkH2_genK_extExp (k n : ℕ) (σ : ℝ) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (t s : ℝ) (hu : ContDiff ℝ 2 (fun z : Phase => u s z))
    (α : ℝ) (Gfun : ℝ → Phase → Pos)
    (hG : ∀ z : Phase, Gfun s z = gradient (fun v : Pos => u s (z.1, v)) z.2)
    (z : Fin n → Phase) (β : Fin n → Pos) :
    genK σ (fun w : Fin n → Phase =>
        Real.exp (α * trkH2_extPhi (n := n) k u mfun t s w)) z β =
      Real.exp (α * trkH2_extPhi (n := n) k u mfun t s z) *
        (α * (∑ j : Fin n, if k ≤ (j : ℕ) then
            (inner ℝ (z j).2 (gradient (fun x : Pos => u s (x, (z j).2)) (z j).1)
              + inner ℝ (β j) (Gfun s (z j))
              + σ * Laplacian.laplacian (fun v : Pos => u s ((z j).1, v)) (z j).2)
          else 0)
          + σ * α ^ 2 * (∑ j : Fin n, if k ≤ (j : ℕ) then ‖Gfun s (z j)‖ ^ 2 else 0)) := by
  have hΦ : ContDiff ℝ 2 (trkH2_extPhi (n := n) k u mfun t s) :=
    trkH2_extPhi_contDiff k n u mfun t s hu
  have h := trkX2_genK_exp σ α hΦ z β
  rw [h, trkH2_genK_extPhi k n σ u mfun t s hu Gfun hG z β]
  rw [trkH2_extPhi_gradV_sq_sum k n u mfun t s Gfun hG z]

end VPFPChaos.Tracking.H2
