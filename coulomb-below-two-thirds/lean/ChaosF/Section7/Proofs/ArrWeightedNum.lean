module

public import ChaosF.Section2.Proofs.ImpDet

/-! # Constants in the weighted impulse tail bound -/

@[expose] public section

namespace ChaosF.Proofs

lemma arr_weighted_num {N : ℕ} (hN : 2 ≤ N) {A C h l d W B t Y : ℝ}
    (ha : 0 < A) (hc : 0 < C) (hl : 0 ≤ l) (hh : l ≤ h) (hd : 0 < d)
    (hw : 0 ≤ W) (hb : 0 ≤ B) (ht : 1 ≤ t)
    (hy : Y ≤ W * (A * logScale N ^ 3 * Real.sqrt (charge N * h))) :
    Y + 16 * (Real.sqrt (t * (N * ((64*charge N)^2 * (l^2*(C*W*(W+B/d)))))) +
      t * (64*charge N * (l*(C*(W+B/d^2))))) ≤
      (A + 1024*(Real.sqrt C + C)) * logScale N ^ 3 *
        (W * Real.sqrt (charge N * h) + Real.sqrt (t * (charge N * h^2 * W * (W+B/d))) +
          t * (charge N * h * (W+B/d^2))) := by
  let q := charge N
  let L := logScale N
  let K := A + 1024*(Real.sqrt C + C)
  let S := W*Real.sqrt (q*h)
  let R := Real.sqrt (t*(q*h^2*W*(W+B/d)))
  let D := t*(q*h*(W+B/d^2))
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq : 0 < q := inv_pos.mpr hn
  have hNq : (N:ℝ)*q = 1 := mul_inv_cancel₀ hn.ne'
  have hh₀ : 0 ≤ h := hl.trans hh
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hL : 1 ≤ L := eib_L_ge_one hN
  have hL₃ : 1 ≤ L^3 := one_le_pow₀ hL
  have hsqrt (v : ℝ) (hv : 0 ≤ v) :
      Real.sqrt ((64:ℝ)^2*C*v) = 64*Real.sqrt C*Real.sqrt v := by
    rw [Real.sqrt_mul (show 0 ≤ (64:ℝ)^2*C by positivity),
      Real.sqrt_mul (sq_nonneg (64:ℝ)), Real.sqrt_sq (by norm_num : 0 ≤ (64:ℝ))]
  have hRad : t * (N * ((64*q)^2 * (l^2*(C*W*(W+B/d))))) =
      (64:ℝ)^2*C*(t*(q*l^2*W*(W+B/d))) := calc
    _ = ((N:ℝ)*q) * ((64:ℝ)^2*C*(t*(q*l^2*W*(W+B/d)))) := by ring
    _ = _ := by rw [hNq, one_mul]
  have hterm :
      Real.sqrt (t * (N * ((64*q)^2 * (l^2*(C*W*(W+B/d)))))) ≤ 64*Real.sqrt C*R := by
    rw [hRad, hsqrt _ (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    apply mul_le_mul_of_nonneg_left _ ht₀
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hh 2) hq.le) hw)
      (by positivity)
  have hlin : t*(64*q*(l*(C*(W+B/d^2)))) ≤ 64*C*D := calc
    _ = (64*C)*(t*q*(W+B/d^2))*l := by ring
    _ ≤ (64*C)*(t*q*(W+B/d^2))*h := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by dsimp [D]; ring
  have hy' : Y ≤ (A*L^3)*S := hy.trans_eq (by dsimp [L,S,q]; ring)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hAK : A ≤ K := by dsimp [K]; linarith [Real.sqrt_nonneg C]
  have hRK : 1024 * Real.sqrt C ≤ K := by dsimp [K]; linarith
  have hDK : 1024 * C ≤ K := by dsimp [K]; linarith [Real.sqrt_nonneg C]
  have hK₃ : K ≤ K*L^3 := le_mul_of_one_le_right hK hL₃
  change Y + 16 * (Real.sqrt (t * (N * ((64*q)^2 * (l^2*(C*W*(W+B/d)))))) +
    t*(64*q*(l*(C*(W+B/d^2))))) ≤ K*L^3*(S+R+D)
  calc
    _ ≤ (A*L^3)*S + 16*(64*Real.sqrt C*R + 64*C*D) :=
      add_le_add hy' (mul_le_mul_of_nonneg_left (add_le_add hterm hlin) (by norm_num))
    _ = (A*L^3)*S + (1024*Real.sqrt C)*R + (1024*C)*D := by ring
    _ ≤ (K*L^3)*S + (K*L^3)*R + (K*L^3)*D := by
      exact add_le_add
        (add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAK (by positivity))
            (by dsimp [S]; positivity))
          (mul_le_mul_of_nonneg_right (hRK.trans hK₃) (by dsimp [R]; positivity)))
        (mul_le_mul_of_nonneg_right (hDK.trans hK₃) (by dsimp [D]; positivity))
    _ = _ := by ring

end ChaosF.Proofs
