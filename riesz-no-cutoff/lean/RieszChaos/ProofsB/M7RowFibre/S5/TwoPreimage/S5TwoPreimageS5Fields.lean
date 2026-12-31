module

public import RieszChaos.ProofsB.M7RowFibre.S5.TwoPreimage.S5TwoPreimageRadius
public import RieszChaos.ProofsB.M7RowFibre.S7.S7Core
public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageRadius
public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageS5Fields


@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace


namespace RieszChaos.ProofsB.S5TwoPreimage

open RieszChaos
open RieszChaos.ProofsB.S7

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
  {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
  {u : ℝ} {Z : Config N}




theorem m7rf_fiberX_x_eq_of_good_zone_deriv
    {S : Set Phase}
    (hgood_zone : ∀ z z' : Phase,
      fiberGoodRow α T f χ row flow n s N i j Z z →
      fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1 → z' ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ
      (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
      (position z))
    (hderiv : ∀ z ∈ S,
      ‖fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
          (position z) - (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ))
    (hN : 1 ≤ N)
    {z z' : Phase}
    (hz : fiberGoodRow α T f χ row flow n s N i j Z z)
    (_hz' : fiberGoodRow α T f χ row flow n s N i j Z z')
    (hvel : velocity z = velocity z')
    (hclose : fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1)
    (hX : fiberX α χ row flow n s N i j u Z z =
      fiberX α χ row flow n s N i j u Z z') :
    position z = position z' := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos'' row hN
  let B : Set Phase := scaledClosedBall b h z 1
  have hBconv : Convex ℝ B := convex_scaledClosedBall b h z 1
  have hzB : z ∈ B := by
    rw [mem_scaledClosedBall_iff_fiberScaledDist_le hb hh]
    simp [fiberScaledDist_self]
  have hz'B : z' ∈ B := by
    rw [mem_scaledClosedBall_iff_fiberScaledDist_le hb hh]
    simpa [b, h, fiberScaledDist_symm] using hclose
  have hBS : B ⊆ S := by
    intro w hw
    have hdist : fiberScaledDist b h w z ≤ 1 :=
      (mem_scaledClosedBall_iff_fiberScaledDist_le hb hh).mp hw
    have hdist' : fiberScaledDist (signBPrime row N) (signH row N) z w ≤ 1 := by
      rw [fiberScaledDist_symm]
      simpa [b, h] using hdist
    exact hgood_zone z w hz hdist'
  exact fiberX_x_eq_of_convex hBconv
    (fun w hw => hdiff w (hBS hw))
    (fun w hw => hderiv w (hBS hw))
    hzB hz'B hvel hX


theorem m7rf_fiberX_v_eq_of_good_zone_deriv
    {S : Set Phase}
    (hgood_zone : ∀ z z' : Phase,
      fiberGoodRow α T f χ row flow n s N i j Z z →
      fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1 → z' ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ
      (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
      (velocity z))
    (hu : 0 < u)
    (hderiv : ∀ z ∈ S,
      ‖fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
          (velocity z) - u • (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ) * u)
    (hN : 1 ≤ N)
    {z z' : Phase}
    (hz : fiberGoodRow α T f χ row flow n s N i j Z z)
    (_hz' : fiberGoodRow α T f χ row flow n s N i j Z z')
    (hpos : position z = position z')
    (hclose : fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1)
    (hX : fiberX α χ row flow n s N i j u Z z =
      fiberX α χ row flow n s N i j u Z z') :
    velocity z = velocity z' := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos'' row hN
  let B : Set Phase := scaledClosedBall b h z 1
  have hBconv : Convex ℝ B := convex_scaledClosedBall b h z 1
  have hzB : z ∈ B := by
    rw [mem_scaledClosedBall_iff_fiberScaledDist_le hb hh]
    simp [fiberScaledDist_self]
  have hz'B : z' ∈ B := by
    rw [mem_scaledClosedBall_iff_fiberScaledDist_le hb hh]
    simpa [b, h, fiberScaledDist_symm] using hclose
  have hBS : B ⊆ S := by
    intro w hw
    have hdist : fiberScaledDist b h w z ≤ 1 :=
      (mem_scaledClosedBall_iff_fiberScaledDist_le hb hh).mp hw
    have hdist' : fiberScaledDist (signBPrime row N) (signH row N) z w ≤ 1 := by
      rw [fiberScaledDist_symm]
      simpa [b, h] using hdist
    exact hgood_zone z w hz hdist'
  exact fiberX_v_eq_of_convex hBconv
    (fun w hw => hdiff w (hBS hw))
    hu (fun w hw => hderiv w (hBS hw))
    hzB hz'B hpos hX




theorem m7rf_fiberX_preimage_close_x_v_of_local_good_and_deriv
    {S : Set Phase}
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
    (hsmall : LocalSmallnessCore row N 1 (hQ0.C 1) (hQ1.C 1))
    (n : ℕ) {u : ℝ} (hu0 : 0 < u) (huh : u ≤ signH row N) {Z : Config N}
    (hKLip : ∃ K : ℝ, 1 ≤ K ∧
      (∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
        ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ K * ‖z - z'‖) ∧
      K * Real.exp K * signH row N ≤ 1)
    (hgap : 16 * signB row N * predictionTarget row N 0 ≤ signBPrime row N)
    (hgood_zone : ∀ z z' : Phase,
      fiberGoodRow α T f χ row flow n s N i j Z z →
      fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1 → z' ∈ S)
    (hdiff_x : ∀ z ∈ S, DifferentiableAt ℝ
      (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
      (position z))
    (hderiv_x : ∀ z ∈ S,
      ‖fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
          (position z) - (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ))
    (hdiff_v : ∀ z ∈ S, DifferentiableAt ℝ
      (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
      (velocity z))
    (hderiv_v : ∀ z ∈ S,
      ‖fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
          (velocity z) - u • (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ) * u) :
    (∀ z z' : Phase,
      fiberGoodRow α T f χ row flow n s N i j Z z →
      fiberGoodRow α T f χ row flow n s N i j Z z' →
      velocity z = velocity z' →
      fiberX α χ row flow n s N i j u Z z =
        fiberX α χ row flow n s N i j u Z z' →
      ‖position z - position z'‖ ≤ (1 / 2 : ℝ) * signBPrime row N) ∧
    (∀ z z' : Phase,
      fiberGoodRow α T f χ row flow n s N i j Z z →
      fiberGoodRow α T f χ row flow n s N i j Z z' →
      position z = position z' →
      fiberX α χ row flow n s N i j u Z z =
        fiberX α χ row flow n s N i j u Z z' →
      ‖velocity z - velocity z'‖ ≤
        (1 / 2 : ℝ) * (signBPrime row N / signH row N)) := by
  have hb : 0 < signBPrime row N := signBPrime_pos' row hN
  have hh : 0 < signH row N := signH_pos'' row hN
  constructor
  · intro z z' hz hz' hvel hX
    have hrad := m7rf_fiberX_preimage_close_x_of_local_good (flow := flow)
      (s := s) (N := N) (i := i) (j := j) hij hα hχ hf hrow hd hN hs hT
      hQ0 hQ1 hsmall n hu0 huh hKLip hgap hz hz' hvel hX
    -- upgrade to equality using the local derivative input and good_zone
    have hclose : fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1 := by
      rw [fiberScaledDist, hvel, sub_self, norm_zero, zero_mul, max_le_iff]
      refine ⟨?_, by norm_num⟩
      rw [div_le_iff₀ hb]
      linarith
    have heq := m7rf_fiberX_x_eq_of_good_zone_deriv (flow := flow) (n := n)
      (s := s) (N := N) (i := i) (j := j) (u := u) (Z := Z)
      hgood_zone hdiff_x hderiv_x hN hz hz' hvel hclose hX
    rw [heq, sub_self, norm_zero]
    positivity
  · intro z z' hz hz' hpos hX
    have hrad := m7rf_fiberX_preimage_close_v_of_local_good (flow := flow)
      (s := s) (N := N) (i := i) (j := j) hij hα hχ hf hrow hd hN hs hT
      hQ0 hQ1 hsmall n hu0 huh hKLip hgap hz hz' hpos hX
    have hclose : fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1 := by
      rw [fiberScaledDist, hpos, sub_self, norm_zero, zero_div, max_le_iff]
      refine ⟨by norm_num, ?_⟩
      have hmul := mul_le_mul_of_nonneg_right hrad
        (show 0 ≤ signH row N / signBPrime row N by positivity)
      have hEq : (1 / 2 : ℝ) * (signBPrime row N / signH row N) *
          (signH row N / signBPrime row N) = (1 / 2 : ℝ) := by
        field_simp [hb.ne', hh.ne']
      rw [hEq] at hmul
      linarith
    have heq := m7rf_fiberX_v_eq_of_good_zone_deriv (flow := flow) (n := n)
      (s := s) (N := N) (i := i) (j := j) (u := u) (Z := Z)
      hgood_zone hdiff_v hu0 hderiv_v hN hz hz' hpos hclose hX
    rw [heq, sub_self, norm_zero]
    positivity



theorem m7rf_fiberX_preimage_close_x_v_of_S5FiberInput_of_local_good
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
    (hsmall : LocalSmallnessCore row N 1 (hQ0.C 1) (hQ1.C 1))
    (n : ℕ) {u : ℝ} (hu0 : 0 < u) (huh : u ≤ signH row N) {Z : Config N}
    (hKLip : ∃ K : ℝ, 1 ≤ K ∧
      (∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
        ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ K * ‖z - z'‖) ∧
      K * Real.exp K * signH row N ≤ 1)
    (hgap : 16 * signB row N * predictionTarget row N 0 ≤ signBPrime row N)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z) :
    (∀ z z' : Phase,
      fiberGoodRow α T f χ row flow n s N i j Z z →
      fiberGoodRow α T f χ row flow n s N i j Z z' →
      velocity z = velocity z' →
      fiberX α χ row flow n s N i j u Z z =
        fiberX α χ row flow n s N i j u Z z' →
      ‖position z - position z'‖ ≤ (1 / 2 : ℝ) * signBPrime row N) ∧
    (∀ z z' : Phase,
      fiberGoodRow α T f χ row flow n s N i j Z z →
      fiberGoodRow α T f χ row flow n s N i j Z z' →
      position z = position z' →
      fiberX α χ row flow n s N i j u Z z =
        fiberX α χ row flow n s N i j u Z z' →
      ‖velocity z - velocity z'‖ ≤
        (1 / 2 : ℝ) * (signBPrime row N / signH row N)) :=
  m7rf_fiberX_preimage_close_x_v_of_local_good_and_deriv (flow := flow) hij hα hχ hf hrow hd hN
    hs hT hQ0 hQ1 hsmall n hu0 huh hKLip hgap hS5.good_zone hS5.diff_x
    hS5.deriv_x_bound hS5.diff_v hS5.deriv_v_bound

end RieszChaos.ProofsB.S5TwoPreimage
