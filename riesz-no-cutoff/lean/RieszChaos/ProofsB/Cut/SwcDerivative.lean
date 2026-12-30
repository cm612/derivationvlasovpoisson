module

public import RieszChaos.ProofsB.Cut.TwoVisitSwitch
public import RieszChaos.ProofsB.Cut.CutMicroRows
public import Mathlib.Analysis.Calculus.FDeriv.Pi

@[expose] public section
namespace RieszChaos.ProofsB

open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- In a velocity-only direction, each edge contributes the two physical
velocity derivatives evaluated against its two accelerations. -/
theorem cut_swc_edge_derivative {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) (i k : Fin N) (Z : Config N) (A : Fin N → Pos) :
    DifferentiableAt ℝ (fun W : Config N => switchC χ row N (W i) (W k)) Z ∧
    fderiv ℝ (fun W : Config N => switchC χ row N (W i) (W k)) Z (fun l => (0, A l)) =
      fderiv ℝ (fun v : Pos => switchC χ row N ((Z i).1, v) (Z k)) (Z i).2 (A i) +
        fderiv ℝ (fun v : Pos => switchC χ row N (Z i) ((Z k).1, v)) (Z k).2 (A k) := by
  let F (p : Phase × Phase) := switchC χ row N p.1 p.2
  let P (W : Config N) := (W i, W k)
  let P₁ (v : Pos) := (((Z i).1,v), Z k)
  let P₂ (v : Pos) := (Z i, ((Z k).1,v))
  have hF : Differentiable ℝ F := (swi_C_contDiff hχ row hN).differentiable (by simp)
  have hP (W : Config N) : HasFDerivAt P
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i).prod
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) k)) W :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i).hasFDerivAt (x := W)).prodMk
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) k).hasFDerivAt (x := W))
  have hP₁ : HasFDerivAt P₁
      (((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)).prod 0) (Z i).2 :=
    ((hasFDerivAt_const (Z i).1 (Z i).2).prodMk (hasFDerivAt_id (Z i).2)).prodMk
      (hasFDerivAt_const (Z k) (Z i).2)
  have hP₂ : HasFDerivAt P₂
      ((0 : Pos →L[ℝ] Phase).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)))
      (Z k).2 :=
    (hasFDerivAt_const (Z i) (Z k).2).prodMk
      ((hasFDerivAt_const (Z k).1 (Z k).2).prodMk (hasFDerivAt_id (Z k).2))
  letI : ContinuousSMul ℝ Pos := inferInstance
  letI : ContinuousSMul ℝ Phase := Prod.continuousSMul
  letI : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  have hFE : HasFDerivAt F (fderiv ℝ F (P Z)) (P Z) := (hF (P Z)).hasFDerivAt
  have hD := hFE.comp Z (hP Z)
  have hD₁ := hFE.comp (Z i).2 hP₁
  have hD₂ := hFE.comp (Z k).2 hP₂
  refine ⟨hD.differentiableAt, ?_⟩
  change fderiv ℝ (F ∘ P) Z _ =
    fderiv ℝ (F ∘ P₁) (Z i).2 _ + fderiv ℝ (F ∘ P₂) (Z k).2 _
  rw [hD.fderiv, hD₁.fderiv, hD₂.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply]
  rw [← map_add]
  congr 1
  simp

/-- Absolute derivative of the full product switch along a velocity-only
direction. The remaining factors in each differentiated product have magnitude
at most one. -/
theorem cut_swc_switch_derivative {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) (Z : Config N) (A : Fin N → Pos) :
    |fderiv ℝ (cutSwitch χ row i j) Z (fun l => ((0 : Pos), A l))| ≤
      ∑ e ∈ cut_twoVisitFactors i j,
        let l := cut_twoVisitMark i j e.2
        ‖fderiv ℝ (fun v : Pos => switchC χ row N ((Z l).1,v) (Z e.1)) (Z l).2‖ * ‖A l‖ +
        ‖fderiv ℝ (fun v : Pos => switchC χ row N (Z l) ((Z e.1).1,v)) (Z e.1).2‖ * ‖A e.1‖ := by
  classical
  let E := cut_twoVisitFactors i j
  let c (e : Fin N × Bool) (W : Config N) := cut_twoVisitC χ row i j W e
  have h (e : Fin N × Bool) := cut_swc_edge_derivative hχ row hN
    (cut_twoVisitMark i j e.2) e.1 Z A
  have hc : ∀ e ∈ E, HasFDerivAt (c e) (fderiv ℝ (c e) Z) Z :=
    fun e _ => (h e).1.hasFDerivAt
  rw [show cutSwitch χ row i j = (fun W => 1 - ∏ e ∈ E, (1 - c e W)) from
    funext (cut_twoVisit_switch_eq χ row i j)]
  rw [cut_twoVisit_fderiv E hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  have hp₀ : 0 ≤ ∏ z ∈ E.erase e, (1 - c z Z) :=
    Finset.prod_nonneg fun z _ => sub_nonneg.mpr (swi_C_le_one hχ _ _ _ _)
  have hp₁ : (∏ z ∈ E.erase e, (1 - c z Z)) ≤ 1 :=
    Finset.prod_le_one₀ (fun z _ => sub_nonneg.mpr (swi_C_le_one hχ _ _ _ _))
      (fun z _ => sub_le_self _ (swi_C_nonneg hχ _ _ _ _))
  rw [abs_mul, abs_of_nonneg hp₀]
  refine (mul_le_of_le_one_right (abs_nonneg _) hp₁).trans ?_
  change |fderiv ℝ (fun W : Config N =>
    switchC χ row N (W (cut_twoVisitMark i j e.2)) (W e.1)) Z _| ≤ _
  rw [(h e).2]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  all_goals
    rw [← Real.norm_eq_abs]
    exact ContinuousLinearMap.le_opNorm _ _

/-- The product bound for the Newton–Vlasov direction used in E3. -/
theorem cut_swc_newton_derivative (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) (s : ℝ)
    (i j : Fin N) (Z : Config N) :
    let A := fun l => S10.newtonAccel D.α N Z l - rieszField D.α D.g s (position (Z l))
    |fderiv ℝ (cutSwitch D.χ D.row i j) Z (fun l => ((0 : Pos), A l))| ≤
      ∑ e ∈ cut_twoVisitFactors i j,
        let l := cut_twoVisitMark i j e.2
        ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N ((Z l).1,v) (Z e.1)) (Z l).2‖ * ‖A l‖ +
        ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N (Z l) ((Z e.1).1,v)) (Z e.1).2‖ * ‖A e.1‖ :=
  cut_swc_switch_derivative D.hχ D.row hN i j Z _

end RieszChaos.ProofsB
