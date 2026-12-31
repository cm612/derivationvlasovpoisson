module

public import RieszChaos.ProofsB.Cut.AsmRefRegular

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

private theorem cut_asm_ref_interval_congr {F G : ℝ → ℝ} {a b : ℝ}
    (hF : Continuous F) (hEq : ∀ u ∈ uIcc a b, F u = G u) :
    IntervalIntegrable G volume a b :=
  (hF.continuousOn.congr fun u hu => (hEq u hu).symm).intervalIntegrable

private theorem cut_asm_ref_visit_cont (h C B : ℝ) {η L : ℝ → ℝ}
    (hη : ContDiff ℝ 1 η) (hL : Continuous L) :
    Continuous (fun u => (1-u/h)*((deriv η u*C-η u*B)*L u)) :=
  (continuous_const.sub (continuous_id.div_const _)).mul
    (((hη.continuous_deriv_one.mul (continuous_const (y := C))).sub
      (hη.continuous.mul (continuous_const (y := B)))).mul hL)

set_option maxHeartbeats 440000 in
theorem cut_asm_ref_visit_interval (D : CutTrial) (hf : cut_flow_smooth D) (n : ℕ)
    {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N) (s : ℝ) (Z : Config N)
    (i j : Fin N) :
    IntervalIntegrable (fun u => (1-u/signH D.row N)*cut_asm_visit_jet D n s i j u Z)
      volume 0 (signH D.row N) := by
  let h := signH D.row N
  let C := cutSwitch D.χ D.row i j Z
  let B := fderiv ℝ (cutSwitch D.χ D.row i j) Z (cut_asm_reference D s Z)
  let L (u : ℝ) := cut_raw D n N s i j u Z
  have hmap : Continuous (fun u : ℝ => (u,Z)) :=
    continuous_id.prodMk (continuous_const (y := Z))
  have hLc := (cut_asm_ref_raw_cont D hf n hN ha s i j).comp hmap
  have hL : Continuous L := hLc
  have hc := cut_asm_ref_visit_cont h C B (cut_asm_ref_eta_smooth D N) hL
  refine cut_asm_ref_interval_congr hc ?_
  rw [uIcc_of_le (signH_pos D.row hN).le]
  intro u hu
  simp only [h,C,B,L,cut_asm_visit_jet,cut_asm_ref_eta_eq D hN hu.1]

set_option maxHeartbeats 440000 in
theorem cut_asm_ref_linear_intervals (D : CutTrial) (hf : cut_flow_smooth D) (n : ℕ)
    {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N) (s R : ℝ) (Z : Config N)
    (i j : Fin N) (hlh : 20*signm D.row N ≤ signH D.row N)
    (e : Fin N × Bool) :
    let h := signH D.row N
    let l := 20*signm D.row N
    IntervalIntegrable (fun u => cut_asm_ref_coefficient₀ D N u*cut_raw D n N s i j u Z*
      cut_twoVisitC D.χ D.row i j Z e) volume l h ∧
    IntervalIntegrable (fun u => cut_asm_ref_coefficient₁ D N u*cut_raw D n N s i j u Z*
      cut_asm_visit_clip D N s R (Z (cut_twoVisitMark i j e.2)) (Z e.1)) volume l h := by
  intro h l
  have hl : 0 ≤ l := mul_nonneg (by norm_num) (signm_pos D.row hN).le
  let L (u : ℝ) := cut_raw D n N s i j u Z
  have hmap : Continuous (fun u : ℝ => (u,Z)) :=
    continuous_id.prodMk (continuous_const (y := Z))
  have hLc := (cut_asm_ref_raw_cont D hf n hN ha s i j).comp hmap
  have hL : Continuous L := hLc
  let X := cut_twoVisitC D.χ D.row i j Z e
  let Y := cut_asm_visit_clip D N s R (Z (cut_twoVisitMark i j e.2)) (Z e.1)
  have hX : Continuous (fun u => cut_asm_ref_coefficient₀ D N u*L u*X) :=
    ((cut_asm_ref_beta_zero_cont D N).mul hL).mul (continuous_const (y := X))
  refine ⟨hX.intervalIntegrable _ _,?_⟩
  have hc : Continuous (fun u => cut_asm_ref_beta D N u*L u*Y) :=
    ((cut_asm_ref_beta_cont D N).mul hL).mul (continuous_const (y := Y))
  refine cut_asm_ref_interval_congr hc ?_
  rw [uIcc_of_le hlh]
  intro u hu
  simp only [L,Y,cut_asm_ref_beta,cut_asm_ref_coefficient₁,cut_asm_ref_eta_eq D hN (hl.trans hu.1)]

set_option maxHeartbeats 450000 in
theorem cut_asm_ref_beta_triple (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (Θ : Phase → Phase → ℝ)
    (hlh : 20*signm D.row N ≤ signH D.row N) :
    cut_triple D n N s (cut_asm_ref_beta D N) Θ =
      cut_triple D n N s (cut_asm_ref_coefficient₁ D N) Θ := by
  funext Z
  unfold cut_triple
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hlh]
  intro u hu
  have hu₀ : 0 ≤ u := (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) (signm_pos D.row hN).le).trans hu.1
  simp only [cut_asm_ref_beta,cut_asm_ref_coefficient₁,cut_asm_ref_eta_eq D hN hu₀]

end RieszChaos.ProofsB
