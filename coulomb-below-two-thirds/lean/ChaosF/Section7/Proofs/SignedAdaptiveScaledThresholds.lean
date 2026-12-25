module
public import ChaosF.Section7.Proofs.SignedAdaptiveEnvelopeScale

@[expose] public section
namespace ChaosF.S7

/-- The actual unscaled near-event variance and replacement range,
when converted by the physical prefactor, have both impulse budgets. -/
theorem signed_adaptive_scaled_thresholds
    (j c q h W B b A Γ s t : ℝ)
    (hj : 0 ≤ j) (hc : 0 ≤ c) (hq : 0<q) (hh : 0<h)
    (hW : 0<W) (hB : 0<B) (hb : 0 ≤ b) (hA : 0 ≤ A) (hΓ : 1 ≤ Γ) (hs : 0<s) (ht : 0 ≤ t)
    (hAq : A^2=q*h) :
    let p := Γ*A
    let H := 3200*(j+1)*(c+1)
    let V := H^2*(q*h*W*(W*h*b^2+B))
    let E := Real.sqrt (2*V*t)+(2*(j*(1600*W*q*(c*h)*b+B*p))*t)/3
    t*H^2*Γ*A*b ≤ 1 → t*H^2*Γ^2*h*b^2 ≤ 1 → t*H^2*Γ^2*(s*B) ≤ s*W →
    0<V ∧ 0 ≤ E ∧ 4*j^2*(1600^2*q*(c*h)*W*(W*(c*h)*b^2+B)) ≤ V ∧
      s*E ≤ 4*(s*W)*A ∧ p*(s*E) ≤ 4*(s*W)*A^2 := by
  dsimp only
  intro h₁ h₂ h₃
  let p := Γ*A
  let H := 3200*(j+1)*(c+1)
  let V := H^2*(q*h*W*(W*h*b^2+B))
  let L := j*(1600*W*q*(c*h)*b+B*p)
  let D := H*(W*q*h*b+B*p)
  have hΓ₀ : 0 ≤ Γ := by linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨hH,hV,hD,hVar,hL'⟩ :=
    signed_adaptive_envelope_scale j c q h W B b p hj hc hq hh hW hB hb hp
  change L ≤ D at hL'
  let W' := s*W
  let D' := H*(W'*q*h*b+(s*B)*p)
  let V' := H^2*(q*h*W'*(W'*h*b^2+(s*B)))
  have heD : D' = s*D := by unfold D' D W'; ring
  have heV : V' = s^2*V := by unfold V' V W'; ring
  -- Apply the Bernstein arithmetic to the enlarged time, then drop
  -- the extra enlargement where the coefficients are already scaled.
  have hfactor : 1 ≤ H := hH
  have hH₀ : 0 ≤ H := by linarith
  have hth : 0 ≤ t*H^2 := by positivity
  have hs' : 0 ≤ s := hs.le
  have h₁' : (t*H^2)*Γ*A*b ≤ 1 := h₁
  have h₂' : (t*H^2)*Γ^2*h*b^2 ≤ 1 := h₂
  have h₃' : (t*H^2)*Γ^2*(s*B) ≤ W' := h₃
  obtain ⟨a₁,a₂,a₃,a₄⟩ := signed_near_bernstein_arithmetic W' (s*B) q h b A Γ (t*H^2)
    (by positivity) (by positivity) hq.le hh.le hb hA hΓ hth hAq h₁' h₂' h₃'
  have hHt : t*H  ≤  t*H^2 := by
    apply mul_le_mul_of_nonneg_left _ ht
    nlinarith [mul_nonneg hH₀ (sub_nonneg.mpr hH)]
  have hDTime : t*D'  ≤  (t*H^2)*(W'*q*h*b+(s*B)*p) := by
    unfold D'
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hHt (by positivity)
  have hVTime : t*V' = (t*H^2)*(q*h*W'*(W'*h*b^2+(s*B))) := by unfold V'; ring
  have a₁' : t*D' ≤ 2*W'*A := hDTime.trans a₁
  have a₂' : Real.sqrt (t*V') ≤ Real.sqrt 2*W'*A := by rw [hVTime]; exact a₂
  have a₃' : p*(t*D') ≤ 2*W'*A^2 := (mul_le_mul_of_nonneg_left hDTime hp).trans a₃
  have a₄' : p*Real.sqrt (t*V') ≤ Real.sqrt 2*W'*A^2 := by rw [hVTime]; exact a₄
  have hRL : s*(2*L*t/3) ≤ s*(t*D) := by
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL' ht) hs',
      mul_nonneg hs' (mul_nonneg hL ht)]
  have hRR : s*Real.sqrt (2*V*t)=Real.sqrt 2*Real.sqrt (t*V') := by
    rw [heV,show t*(s^2*V)=s^2*(V*t) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs',show 2*V*t=2*(V*t) by ring,Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
    ring
  have hRange₁ : s*(2*L*t/3) ≤ 2*W'*A := hRL.trans (by rwa [heD,show t*(s*D)=s*(t*D) by ring] at a₁')
  have hRange₂ : p*(s*(2*L*t/3)) ≤ 2*W'*A^2 := (mul_le_mul_of_nonneg_left hRL hp).trans
    (by rwa [heD,show t*(s*D)=s*(t*D) by ring] at a₃')
  have hVar₁ : s*Real.sqrt (2*V*t) ≤ 2*W'*A := by
    rw [hRR]
    exact (mul_le_mul_of_nonneg_left a₂' (Real.sqrt_nonneg _)).trans_eq (by
      rw [←mul_assoc,←mul_assoc,Real.mul_self_sqrt (by norm_num)])
  have hVar₂ : p*(s*Real.sqrt (2*V*t)) ≤ 2*W'*A^2 := by
    rw [hRR,show p*(Real.sqrt 2*Real.sqrt (t*V'))=Real.sqrt 2*(p*Real.sqrt (t*V')) by ring]
    exact (mul_le_mul_of_nonneg_left a₄' (Real.sqrt_nonneg _)).trans_eq (by
      rw [←mul_assoc,←mul_assoc,Real.mul_self_sqrt (by norm_num)])
  change 0<V ∧ 0 ≤ Real.sqrt (2*V*t)+2*L*t/3 ∧ _ ∧
    s*(Real.sqrt (2*V*t)+2*L*t/3) ≤ _ ∧ p*(s*(Real.sqrt (2*V*t)+2*L*t/3)) ≤ _
  refine ⟨hV,by positivity,hVar,?_,?_⟩
  · rw [mul_add]
    linarith
  · rw [mul_add,mul_add]
    linarith

end ChaosF.S7
