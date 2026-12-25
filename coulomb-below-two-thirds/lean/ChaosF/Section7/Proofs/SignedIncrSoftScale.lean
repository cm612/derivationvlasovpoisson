module

public import ChaosF.Section7.Proofs.SignedIncrSoftRadial

@[expose] public section
namespace ChaosF.S7

/-- A bounded displacement in radius units does not change the
inverse-power row envelope, including its first two derivative jets. -/
theorem signed_incr_soft_radial_near (κ B : ℝ) (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (x y : Pos) (hxy : ‖x-y‖ ≤ B) :
    let c := (2*(1+B)^2)^κ
    let d := (1+‖y‖)^(-(2*κ))
    let f := fun z : Pos => (1+‖z‖^2)^(-κ)
    f x ≤ c*d ∧ ‖fderiv ℝ f x‖ ≤ (2*κ)*c*d ∧
      ‖iteratedFDeriv ℝ 2 f x‖ ≤ (2*κ+4*κ*(κ+1))*c*d := by
  let v := 1+‖x‖^2
  let M := 2*(1+B)^2
  let u := 1+‖y‖
  have hM : 0<M := by unfold M; positivity
  have hu : 0<u := by unfold u; positivity
  have hv : 0<v := by unfold v; positivity
  have hy : ‖y‖≤‖x‖+B := by
    have hh := norm_add_le x (y-x)
    rw [show x+(y-x)=y by abel,norm_sub_rev] at hh
    linarith
  have hux : u≤(1+B)*(1+‖x‖) := by
    unfold u
    nlinarith [mul_nonneg hB (norm_nonneg x)]
  have hs : (1+‖x‖)^2≤2*v := by
    unfold v
    nlinarith [sq_nonneg (‖x‖-1)]
  have huM : u^2≤M*v := by
    calc
      _ ≤ ((1+B)*(1+‖x‖))^2 := pow_le_pow_left₀ hu.le hux 2
      _ = (1+B)^2*(1+‖x‖)^2 := by ring
      _ ≤ (1+B)^2*(2*v) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by unfold M; ring
  have hdecay : v^(-κ) ≤ M^κ*u^(-(2*κ)) := by
    have hbase : 0<u^2/M := by positivity
    calc
      _ ≤ (u^2/M)^(-κ) := Real.rpow_le_rpow_of_nonpos hbase
        ((div_le_iff₀ hM).2 (huM.trans_eq (mul_comm _ _))) (neg_nonpos.mpr hκ)
      _ = _ := by
        rw [Real.div_rpow (by positivity) hM.le,Real.rpow_neg hM.le,div_inv_eq_mul,
          ←Real.rpow_natCast_mul hu.le]
        norm_num [mul_neg,mul_comm]
  obtain ⟨h₁,h₂⟩ := (signed_incr_soft_radial_jets κ hκ).2 x
  refine ⟨hdecay,?_⟩
  exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left hdecay (by positivity)).trans_eq (by ring)),
    h₂.trans ((mul_le_mul_of_nonneg_left hdecay (by positivity)).trans_eq (by ring))⟩

end ChaosF.S7
