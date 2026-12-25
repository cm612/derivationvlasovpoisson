module
public import ChaosF.Section4.Proofs.FrameFinePower

@[expose] public section
namespace ChaosF.Proofs

/-- All constants in the output-list bound precede C' and m';
only the final error coefficient may depend on them. -/
theorem current_list_budget_dom (L C₀ Ct : ℝ) (hL : 1≤L) (hC₀ : 0≤C₀) (hCt : 0≤Ct)
    (m₀ mt d : ℕ) :
    C₀*L^m₀+(d:ℝ)*(Ct*L^mt)≤(C₀+(d:ℝ)*Ct+1)*L^(m₀+mt) := by
  have h₀ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show m₀≤m₀+mt by omega)) hC₀
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show mt≤m₀+mt by omega))
    (show 0≤(d:ℝ)*Ct by positivity)
  nlinarith only [h₀,h₁,pow_nonneg (show 0≤L by linarith) (m₀+mt)]

theorem current_point_budget_dom (L C₀ Ct Kp Kv C' P ss : ℝ)
    (hL : 1≤L) (hC₀ : 0≤C₀) (hCt : 0≤Ct) (hKp : 0≤Kp) (hKv : 0≤Kv)
    (hP : 0≤P) (hss : 0≤ss) (m₀ mt m' d : ℕ) :
    let q := m'+m₀+mt
    let K := Kp+(d:ℝ)*Kv+2*Ct+1
    let B := max 0 C'+C₀+3*Ct+Ct*C₀+1
    (Kp+(d:ℝ)*Kv+2*(Ct*L^mt))*
      (C'*L^m'+Ct*L^mt+C₀*L^m₀+Ct*L^mt*(1+C₀*L^m₀)+Ct*L^mt)*P*ss
      ≤ (K*B)*L^(mt+q)*(P*ss) := by
  intro q K B
  have hL0 : 0≤L := by linarith
  have hK₀ : 0≤Kp+(d:ℝ)*Kv := by positivity
  have hK : Kp+(d:ℝ)*Kv+2*(Ct*L^mt)≤K*L^mt := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n:=mt)) hK₀
    unfold K
    nlinarith only [h,pow_nonneg hL0 mt]
  have hqp (j : ℕ) (hj : j≤q) (x : ℝ) (hx : 0≤x) : x*L^j≤x*L^q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hj) hx
  have hB₀ : C'*L^m'≤max 0 C'*L^q :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hL0 _)).trans
      (hqp m' (by unfold q; omega) _ (le_max_left _ _))
  have hB₁ := hqp m₀ (by unfold q; omega) C₀ hC₀
  have hB₂ := hqp mt (by unfold q; omega) Ct hCt
  have hB₃ : Ct*L^mt*(C₀*L^m₀)≤Ct*C₀*L^q := by
    calc
      _ = Ct*C₀*L^(mt+m₀) := by rw [pow_add]; ring
      _ ≤ _ := hqp _ (by unfold q; omega) _ (mul_nonneg hCt hC₀)
  have hB : C'*L^m'+Ct*L^mt+C₀*L^m₀+Ct*L^mt*(1+C₀*L^m₀)+Ct*L^mt≤B*L^q := by
    unfold B
    nlinarith only [hB₀,hB₁,hB₂,hB₃,pow_nonneg hL0 q]
  have hb : 0≤B := by unfold B; positivity
  have hk' : 0≤Kp+(d:ℝ)*Kv+2*(Ct*L^mt) := by positivity
  have hprod := (mul_le_mul_of_nonneg_left hB hk').trans
    (mul_le_mul_of_nonneg_right hK (mul_nonneg hb (pow_nonneg hL0 q)))
  calc
    _ ≤ (K*L^mt*(B*L^q))*P*ss :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hP) hss
    _ = _ := by rw [pow_add]; ring

end ChaosF.Proofs
