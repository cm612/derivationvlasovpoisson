module
public import RieszChaos.ProofsB.Cut.OuterMixTarget

@[expose] public section
namespace RieszChaos.ProofsB

set_option maxHeartbeats 480000 in
theorem cut_outer_mix_rates {n h p q w C A B E F K : ℝ}
    (hn : 1 ≤ n) (hh : 0 < h) (h1 : h ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 ≤ w)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hF : 0 ≤ F) (hK : 0 ≤ K) :
    C*h^(-(1/2:ℝ))*p +
      (A*p + 2*B*(A*h^2*p) + 2*n*(A*h^2*p)*(E*q) + F*(A*h^2*p)/n +
        K*(h^(-(1/2:ℝ))*p+w)) ≤
      (C+A+2*B*A+2*A*E+F*A+K)*(h^(-(1/2:ℝ))*p+n*h^2*p*q+w) := by
  let u := h^(-(1/2:ℝ))*p
  let v := n*h^2*p*q
  have hu : p ≤ u := le_mul_of_one_le_left hp (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh h1 (by norm_num))
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu' := hp.trans hu
  have hh' : h^2 ≤ 1 := pow_le_one₀ hh.le h1
  have hA' : A*h^2*p ≤ A*u :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA hh') hp).trans
      (mul_le_mul_of_nonneg_left hu hA)
  have he := (div_le_self (by positivity : 0 ≤ F*(A*h^2*p)) hn).trans (mul_le_mul_of_nonneg_left hA' hF)
  have hc : C*h^(-(1/2:ℝ))*p = C*u := by unfold u; ring
  have hb : 2*n*(A*h^2*p)*(E*q) = 2*A*E*v := by unfold v; ring
  rw [hc,hb]
  change C*u + (A*p + _ + _ + _ + K*(u+w)) ≤ _*(u+v+w)
  have ha := mul_le_mul_of_nonneg_left hu hA
  have ht := mul_le_mul_of_nonneg_left hA' (by positivity : 0 ≤ 2*B)
  have hr := add_le_add (add_le_add (add_le_add ha ht) (le_refl (2*A*E*v))) he
  calc
    _ ≤ C*u + (A*u+2*B*(A*u)+2*A*E*v+F*(A*u)+K*(u+w)) :=
      add_le_add le_rfl (add_le_add hr le_rfl)
    _ = (C+A+2*B*A+F*A)*u + (2*A*E)*v + K*(u+w) := by ring
    _ ≤ (C+A+2*B*A+F*A)*(u+v+w) + (2*A*E)*(u+v+w) + K*(u+v+w) := by
      gcongr <;> linarith
    _ = _ := by ring

end RieszChaos.ProofsB
