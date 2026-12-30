module
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvJetDiff01

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvJetBounds

/-!
# Differentiation of convolution jets
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos
lemma norm_taylor_shift_le {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)}
    {Φ' : Pos → (Pos [×(j + 1)]→L[ℝ] ℝ)} {C' c' : ℝ}
    (hC'0 : 0 ≤ C') (hc' : 0 < c')
    (hΦ'c : Continuous Φ') (hΦ'd : ∀ y : Pos, ‖Φ' y‖ ≤ C' * Real.exp (-(c' * ‖y‖)))
    (hderiv : ∀ y : Pos, HasFDerivAt Φ
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ (Φ' y)) y)
    (x h z : Pos) (hh : ‖h‖ ≤ 1) :
    ‖Φ (x + h - z) - Φ (x - z) -
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
          (Φ' (x - z))) h‖ ≤
      2 * C' * Real.exp (c' * (‖x‖ + 1)) * Real.exp (-(c' * ‖z‖)) * ‖h‖ := by
  let e : (Pos [×(j + 1)]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] (Pos →L[ℝ] (Pos [×j]→L[ℝ] ℝ)) :=
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
  let eC : (Pos [×(j + 1)]→L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] (Pos [×j]→L[ℝ] ℝ)) := e
  let a : Pos := x - z
  have hxa : x + h - z = a + h := by simp only [a]; abel
  rw [hxa]
  let M : ℝ := 2 * C' * Real.exp (c' * (‖x‖ + 1)) * Real.exp (-(c' * ‖z‖))
  have hM0 : 0 ≤ M := by
    have : 0 ≤ C' * Real.exp (c' * (‖x‖ + 1)) * Real.exp (-(c' * ‖z‖)) :=
      mul_nonneg (mul_nonneg hC'0 (Real.exp_pos _).le) (Real.exp_pos _).le
    simp only [M]; linarith
  let g : Pos → (Pos [×j]→L[ℝ] ℝ) := fun y => Φ y - (e (Φ' a)) y
  let s : Set Pos := Metric.closedBall a 1
  have hconv : Convex ℝ s := convex_closedBall a 1
  have hmem_a : a ∈ s := by simp [s, Metric.mem_closedBall]
  have hmem_ah : a + h ∈ s := by
    simp only [s, Metric.mem_closedBall, dist_eq_norm]
    rw [show a + h - a = h by abel]
    exact hh
  have hgdiff : ∀ y ∈ s, DifferentiableAt ℝ g y := by
    intro y hy
    exact (hderiv y).differentiableAt.sub (e (Φ' a)).differentiableAt
  have hgbound : ∀ y ∈ s, ‖fderiv ℝ g y‖ ≤ M := by
    intro y hy
    have hsub : HasFDerivAt g (eC (Φ' y - Φ' a)) y := by
      have h1 := (hderiv y).sub ((eC (Φ' a)).hasFDerivAt)
      have hEqd : eC (Φ' y) - eC (Φ' a) = eC (Φ' y - Φ' a) :=
        (map_sub eC (Φ' y) (Φ' a)).symm
      have h1' : HasFDerivAt (fun y : Pos => Φ y - eC (Φ' a) y)
          (eC (Φ' y - Φ' a)) y := by
        rw [← hEqd]
        exact h1
      simpa [g, eC] using h1'
    rw [hsub.fderiv]
    have hya : ‖y - a‖ ≤ 1 := by
      simpa [s, Metric.mem_closedBall, dist_eq_norm] using hy
    have hna : ‖a‖ ≥ ‖z‖ - ‖x‖ := by
      have hsub := norm_sub_le x (x - z)
      have hEq : x - (x - z) = z := by abel
      rw [hEq] at hsub
      have hsub' : ‖z‖ ≤ ‖x‖ + ‖a‖ := by simpa [a] using hsub
      linarith
    have hny : ‖y‖ ≥ ‖z‖ - (‖x‖ + 1) := by
      have hEq : y + (a - y) = a := by abel
      have hadd := norm_add_le y (a - y)
      rw [hEq] at hadd
      have h2 : ‖a‖ ≤ ‖y‖ + ‖y - a‖ := by simpa [norm_sub_rev] using hadd
      linarith [hna, hya]
    have hbound_y : ‖Φ' y‖ ≤ C' * Real.exp (c' * (‖x‖ + 1)) * Real.exp (-(c' * ‖z‖)) := by
      calc ‖Φ' y‖ ≤ C' * Real.exp (-(c' * ‖y‖)) := hΦ'd y
        _ ≤ C' * Real.exp (-(c' * (‖z‖ - (‖x‖ + 1)))) := by
            gcongr
        _ = C' * Real.exp (c' * (‖x‖ + 1)) * Real.exp (-(c' * ‖z‖)) := by
            have hexp : Real.exp (-(c' * (‖z‖ - (‖x‖ + 1)))) =
                Real.exp (c' * (‖x‖ + 1)) * Real.exp (-(c' * ‖z‖)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp]; ring
    have hbound_a : ‖Φ' a‖ ≤ C' * Real.exp (c' * (‖x‖ + 1)) * Real.exp (-(c' * ‖z‖)) := by
      calc ‖Φ' a‖ ≤ C' * Real.exp (-(c' * ‖a‖)) := hΦ'd a
        _ ≤ C' * Real.exp (-(c' * (‖z‖ - ‖x‖))) := by
            gcongr
        _ = C' * Real.exp (c' * ‖x‖) * Real.exp (-(c' * ‖z‖)) := by
            have hexp : Real.exp (-(c' * (‖z‖ - ‖x‖))) =
                Real.exp (c' * ‖x‖) * Real.exp (-(c' * ‖z‖)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp]; ring
        _ ≤ C' * Real.exp (c' * (‖x‖ + 1)) * Real.exp (-(c' * ‖z‖)) := by
            gcongr
            linarith [norm_nonneg x]
    calc ‖eC (Φ' y - Φ' a)‖
        = ‖Φ' y - Φ' a‖ := by
            change ‖e (Φ' y - Φ' a)‖ = _
            exact LinearIsometryEquiv.norm_map e _
      _ ≤ ‖Φ' y‖ + ‖Φ' a‖ := norm_sub_le _ _
      _ ≤ 2 * C' * Real.exp (c' * (‖x‖ + 1)) * Real.exp (-(c' * ‖z‖)) := by
          have hsum := add_le_add hbound_y hbound_a
          linarith
      _ = M := by simp only [M]
  have hmain := Convex.norm_image_sub_le_of_norm_fderiv_le (f := g) (C := M) (s := s)
    (x := a) (y := a + h) hgdiff hgbound hconv hmem_a hmem_ah
  have hgval : g (a + h) - g a = Φ (a + h) - Φ a - (e (Φ' a)) h := by
    simp only [g]
    rw [map_add]
    abel
  rw [hgval] at hmain
  rw [show a + h - a = h by abel] at hmain
  exact hmain



lemma continuous_curryLeft_shift {j : ℕ} {Φ' : Pos → (Pos [×(j + 1)]→L[ℝ] ℝ)}
    (hΦ'c : Continuous Φ') (x h : Pos) :
    Continuous (fun z : Pos =>
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ (Φ' (x - z)) h) := by
  have h1 : Continuous (fun z : Pos =>
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (Φ' (x - z))) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ).continuous.comp
      (hΦ'c.comp (continuous_const.sub continuous_id))
  have hcomp : Continuous ((fun (p : (Pos →L[ℝ] (Pos [×j]→L[ℝ] ℝ))) => p h) ∘
      (fun z : Pos =>
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
          (Φ' (x - z)))) :=
    (ContinuousLinearMap.apply ℝ (Pos [×j]→L[ℝ] ℝ) h).continuous.comp h1
  simpa [Function.comp_def] using hcomp

lemma norm_curryLeft_shift_le {j : ℕ} {Φ' : Pos → (Pos [×(j + 1)]→L[ℝ] ℝ)}
    {C' c' : ℝ} (hC'0 : 0 ≤ C') (hc' : 0 < c')
    (hΦ'd : ∀ y : Pos, ‖Φ' y‖ ≤ C' * Real.exp (-(c' * ‖y‖))) (x h z : Pos) :
    ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (Φ' (x - z)) h‖ ≤
      (C' * Real.exp (c' * ‖x‖) * ‖h‖) * Real.exp (-(c' * ‖z‖)) := by
  have h1 : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
    have := norm_add_le x (z - x)
    have hxz : x + (z - x) = z := by abel
    rw [hxz, norm_sub_rev] at this
    exact this
  calc ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (Φ' (x - z)) h‖
      = ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
            (Φ' (x - z))) h‖ := rfl
    _ ≤ ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
            (Φ' (x - z))‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
    _ = ‖Φ' (x - z)‖ * ‖h‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ (C' * Real.exp (-(c' * ‖x - z‖))) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (hΦ'd (x - z)) (norm_nonneg _)
    _ ≤ (C' * Real.exp (-(c' * (‖z‖ - ‖x‖)))) * ‖h‖ := by
        gcongr
        linarith
    _ = (C' * Real.exp (c' * ‖x‖) * ‖h‖) * Real.exp (-(c' * ‖z‖)) := by
        have hexp : Real.exp (-(c' * (‖z‖ - ‖x‖))) =
            Real.exp (c' * ‖x‖) * Real.exp (-(c' * ‖z‖)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]; ring


end RieszChaos.I1
