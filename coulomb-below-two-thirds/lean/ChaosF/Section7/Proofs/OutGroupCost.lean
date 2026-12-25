module

public import ChaosF.Section7.Proofs.OutGroupScales

/-! # The group impulse bound in units of the long step allowance -/

@[expose] public section

namespace ChaosF.Proofs

lemma out_group_cost_num {h d A u s b H X k J n C R L : ℝ}
    (hh : 0 < h) (hd : 0 < d) (hA : 0 ≤ A) (hu : 0 < u) (hs : 0 < s)
    (hk : 0 ≤ k) (hJ : 0 ≤ J) (hn : 0 ≤ n) (hC : 0 ≤ C) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hX : X ≤ 3*C*(k*H)) (hb : b ≤ h) (hH : h*H ≤ d) (hh2 : h^2 ≤ d)
    (hU : h*A/u ≤ d) (hS : h^2*A/s ≤ d) :
    J + h * (n*X + J*n*(R*(h+b)+C*L*A*(1/u+h/s))) / d ≤
      J + 3*n*C*k + J*n*(2*R+2*C*L) := by
  have hx : h*X ≤ 3*C*k*d := by
    calc
      _ ≤ h*(3*C*(k*H)) := mul_le_mul_of_nonneg_left hX hh.le
      _ = 3*C*k*(h*H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (by positivity)
  have hf : h*(R*(h+b)+C*L*A*(1/u+h/s)) ≤ (2*R+2*C*L)*d := by
    calc
      _ = R*(h*(h+b))+C*L*(h*A/u+h^2*A/s) := by ring
      _ ≤ R*(2*d)+C*L*(2*d) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (by nlinarith only [hh, hb, hh2]) hR)
          (mul_le_mul_of_nonneg_left (by linarith only [hU, hS]) (mul_nonneg hC hL))
      _ = _ := by ring
  rw [add_assoc J (3*n*C*k), add_le_add_iff_left, div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left hx hn,
    mul_le_mul_of_nonneg_left hf (mul_nonneg hJ hn)]

lemma out_group_cost_poly {J k P n C R A L : ℝ} (hk : k ≤ R*P)
    (hp : 0 ≤ P) (hn : 0 ≤ n) (hC : 0 ≤ C) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hL : 1 ≤ L) (m l : ℕ) (hJ : J ≤ A * L^l * P) :
    J + 3*n*C*k + J*n*(2*R+2*C*L^m) ≤
      (A + 3*n*C*R + A*n*(2*R+2*C)) * L^(l+m) * P := by
  have hL' := zero_lt_one.trans_le hL
  have h₁ : J ≤ A*L^(l+m)*P :=
    hJ.trans (by gcongr; omega)
  have h₂ : 3*n*C*k ≤ 3*n*C*R*L^(l+m)*P := by
    calc
      _ ≤ 3*n*C*(R*P) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3*n*C*R*P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)) hp
  have h₃ : J*n*(2*R+2*C*L^m) ≤ A*n*(2*R+2*C)*L^(l+m)*P := by
    calc
      _ ≤ (A*L^l*P)*n*((2*R+2*C)*L^m) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hJ hn) _ (by positivity) (by positivity)
        rw [add_mul]
        exact add_le_add_left (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)) _
      _ = _ := by rw [pow_add]; ring
  linarith only [h₁,h₂,h₃]

end ChaosF.Proofs
