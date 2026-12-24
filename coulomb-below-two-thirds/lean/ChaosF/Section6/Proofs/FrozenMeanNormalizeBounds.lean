module
public import ChaosF.Section6.Proofs.FrozenMeanModel
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace ChaosF.S6
open Set Metric
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- Pass the physical estimates of the position assembly to uniformly
bounded normalized jets. A common center permits the full value error
without an additional unknown offset. -/
theorem frozen_normalize_bounds (r M η : ℝ) (hr : 0<r) (hη : η ≤ 1/16)
    (Z W : Pos → Pos) (h0 : Z 0=W 0)
    (hZ : ∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ Z x)
    (hW : ContDiffOn ℝ ∞ₛ W (ball (0:Pos) 3))
    (hn : ∀ x∈ball (0:Pos) 3, ‖fderiv ℝ W x+r • ContinuousLinearMap.id ℝ Pos‖ ≤ r/16)
    (hv : ∀ x∈ball (0:Pos) 3, ‖Z x-W x‖ ≤ r*η)
    (hd : ∀ x∈ball (0:Pos) 3, ‖fderiv ℝ Z x-fderiv ℝ W x‖ ≤ r*η)
    (hJ : ∀ x∈ball (0:Pos) 3, ∀ j, 1 ≤ j → j ≤ 9 → ‖iteratedFDeriv ℝ j W x‖ ≤ r*M) :
    let φ := frozenNormalize r Z
    let ψ := frozenNormalize r W
    (∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ φ x) ∧
    ContDiffOn ℝ ∞ₛ ψ (ball (0:Pos) 3) ∧
    (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) ∧
    (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) ∧
    (∀ x∈ball (0:Pos) 3, dist (φ x) (ψ x) ≤ η) ∧
    (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ φ x-fderiv ℝ ψ x‖ ≤ η) ∧
    (∀ x∈ball (0:Pos) 3, ∀ j, 1 ≤ j → j ≤ 9 → ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) := by
  let U := ball (0:Pos) 3
  let φ := frozenNormalize r Z
  let ψ := frozenNormalize r W
  have hWd (x : Pos) (hx : x∈U) : DifferentiableAt ℝ W x :=
    (hW.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hnd (x : Pos) (hx : x∈U) :
      ‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/16 := by
    rw [show ψ=frozenNormalize r W from rfl,frozen_normalize_fderiv r W (hWd x hx)]
    have he : ((-r)⁻¹ : ℝ) • (fderiv ℝ W x+r • ContinuousLinearMap.id ℝ Pos) =
        ((-r)⁻¹ : ℝ) • fderiv ℝ W x-ContinuousLinearMap.id ℝ Pos := by
      rw [smul_add,smul_smul,inv_neg,neg_mul,inv_mul_cancel₀ hr.ne']
      simp only [sub_eq_add_neg]
      congr 1
      exact neg_one_smul ℝ (ContinuousLinearMap.id ℝ Pos)
    rw [←he,norm_smul,norm_inv,norm_neg,Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (hn x hx) (inv_nonneg.mpr hr.le)).trans_eq (by field_simp)
  have hp (x : Pos) (hx : x∈U) := frozen_normalize_perturb r η η hr Z W h0 x (hZ x hx) (hWd x hx) (hv x hx) (hd x hx)
  refine ⟨?_,?_,?_,fun x hx => (hnd x hx).trans (by norm_num),?_,fun x hx => (hp x hx).2,?_⟩
  · intro x hx
    exact ((hZ x hx).sub_const _).const_smul ((-r)⁻¹ : ℝ)
  · exact (hW.sub contDiffOn_const).const_smul ((-r)⁻¹ : ℝ)
  · intro x hx
    have hh := norm_add_le (fderiv ℝ φ x-fderiv ℝ ψ x) (fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos)
    rw [sub_add_sub_cancel] at hh
    exact hh.trans ((add_le_add (hp x hx).2 (hnd x hx)).trans (by linarith))
  · intro x hx
    simpa only [dist_eq_norm] using (hp x hx).1
  · intro x hx j hj hj9
    let L : Pos →L[ℝ] Pos := ((-r)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ Pos
    have hL : ‖L‖=r⁻¹ := by rw [show L = ((-r)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ Pos from rfl,
      norm_smul,norm_inv,norm_neg,Real.norm_of_nonneg hr.le,ContinuousLinearMap.norm_id,mul_one]
    have hf : ContDiffAt ℝ j (fun x => W x-W 0) x :=
      ((hW.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp : (j:WithTop ENat) ≤ ∞ₛ)).sub contDiffAt_const
    change ‖iteratedFDeriv ℝ j (L ∘ fun x => W x-W 0) x‖ ≤ M
    refine (L.norm_iteratedFDeriv_comp_left hf le_rfl).trans ?_
    rw [hL]
    change r⁻¹ * ‖iteratedFDeriv ℝ j (W - fun _ : Pos => W 0) x‖ ≤ M
    rw [iteratedFDeriv_sub_apply (hW.contDiffAt (isOpen_ball.mem_nhds hx) |>.of_le (by simp)) contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : j≠0)]
    simp only [Pi.zero_apply,sub_zero]
    exact (mul_le_mul_of_nonneg_left (hJ x hx j hj hj9) (inv_nonneg.mpr hr.le)).trans_eq (by field_simp)

end ChaosF.S6
