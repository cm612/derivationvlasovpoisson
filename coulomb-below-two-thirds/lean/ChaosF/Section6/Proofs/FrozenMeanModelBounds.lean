module
public import ChaosF.Section6.Proofs.FrozenMeanNormalizeBounds
public import ChaosF.Section6.Proofs.FrozenMeanCorrectionSum

@[expose] public section
namespace ChaosF.S6
open Set Metric
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- Combine reference, integrated interactions, and mean-field
corrections into the two normalized maps. All smallness requirements
are scalar and are isolated in the two final inequalities. -/
theorem frozen_model_bounds (r M η δ₁ δ₂ : ℝ) (hr : 0<r) (hη : η ≤ 1/16)
    (hδ : δ₁+δ₂ ≤ 1/16) (X Y E Ē : Pos → Pos) (a : Pos) (L : Pos →L[ℝ] Pos)
    (hX : ∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ X x)
    (hY : ∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ Y x)
    (hE : ∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ E x)
    (hĒ : ContDiffOn ℝ ∞ₛ Ē (ball (0:Pos) 3))
    (h0 : X 0+Y 0-E 0 = a + Ē 0)
    (hL : ‖L+r • ContinuousLinearMap.id ℝ Pos‖ ≤ r*δ₁)
    (hĒ₁ : ∀ x∈ball (0:Pos) 3, ‖fderiv ℝ Ē x‖ ≤ r*δ₂)
    (hM : 2 ≤ M)
    (hĒj : ∀ x∈ball (0:Pos) 3, ∀ j, 2 ≤ j → j ≤ 9 → ‖iteratedFDeriv ℝ j Ē x‖ ≤ r*M)
    (hv : ∀ x∈ball (0:Pos) 3, ‖X x+Y x-E x-(a+L x+Ē x)‖ ≤ r*η)
    (hd : ∀ x∈ball (0:Pos) 3,
      ‖fderiv ℝ X x+fderiv ℝ Y x-fderiv ℝ E x-(L+fderiv ℝ Ē x)‖ ≤ r*η) :
    let Z := fun x => X x+Y x-E x
    let W := fun x => a+L x+Ē x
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
  let Z := fun x => X x+Y x-E x
  let W := fun x => a+L x+Ē x
  have hCd : ContDiff ℝ ∞ₛ (fun x => a+L x) := contDiff_const.add L.contDiff
  have hW : ContDiffOn ℝ ∞ₛ W U := hCd.contDiffOn.add hĒ
  have fZ (x : Pos) (hx : x∈U) : HasFDerivAt Z (fderiv ℝ X x+fderiv ℝ Y x-fderiv ℝ E x) x :=
    (((hX x hx).hasFDerivAt.add (hY x hx).hasFDerivAt).sub (hE x hx).hasFDerivAt)
  have fW (x : Pos) (hx : x∈U) : HasFDerivAt W (L+fderiv ℝ Ē x) x :=
    (L.hasFDerivAt.const_add _).add
      ((hĒ.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hn (x : Pos) (hx : x∈U) : ‖fderiv ℝ W x+r • ContinuousLinearMap.id ℝ Pos‖ ≤ r/16 := by
    rw [(fW x hx).fderiv,add_right_comm]
    exact (norm_add_le _ _).trans ((add_le_add hL (hĒ₁ x hx)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hδ hr.le]))
  have hJ (x : Pos) (hx : x∈U) (j : ℕ) (hj : 1 ≤ j) (hj9 : j ≤ 9) :
      ‖iteratedFDeriv ℝ j W x‖ ≤ r*M := by
    by_cases h1 : j=1
    · rw [h1,norm_iteratedFDeriv_one]
      have hh := norm_sub_le (fderiv ℝ W x+r • ContinuousLinearMap.id ℝ Pos)
        (r • ContinuousLinearMap.id ℝ Pos)
      rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hr.le,ContinuousLinearMap.norm_id,mul_one] at hh
      exact hh.trans (by nlinarith [hn x hx,mul_le_mul_of_nonneg_left hM hr.le])
    · have haff : iteratedFDeriv ℝ j (fun x => a+L x) x=0 := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
        apply norm_eq_zero.mp
        rw [←norm_iteratedFDeriv_fderiv]
        have he : fderiv ℝ (fun x => a+L x) = fun _ => L := by
          funext y
          exact (L.hasFDerivAt.const_add a).fderiv
        rw [he,iteratedFDeriv_const_of_ne (by omega : k≠0),Pi.zero_apply,norm_zero]
      rw [show W = (fun x => a+L x) + Ē from rfl,
        iteratedFDeriv_add_apply (hCd.contDiffAt.of_le (by simp)) ((hĒ.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp)),
        haff,zero_add]
      exact hĒj x hx j (by omega) hj9
  exact frozen_normalize_bounds r M η hr hη Z W (by simpa [Z,W] using h0)
    (fun x hx => (fZ x hx).differentiableAt) hW hn hv
    (fun x hx => by rw [(fZ x hx).fderiv,(fW x hx).fderiv]; exact hd x hx) hJ

end ChaosF.S6
