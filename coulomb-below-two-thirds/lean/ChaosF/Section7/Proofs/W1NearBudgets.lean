module
public import ChaosF.Section7.Proofs.W1NearPrices

@[expose] public section
namespace ChaosF.Proofs

/-- Dense target tubes: the past edge is counted first at its actual
price, so the additive unit is absorbed without a lower price bound
on any unused past edge. -/
theorem w1_near_target_budget (N τ s A θ B Y m Q E C D : ℝ)
    (hN : 0≤N) (hτ : 0≤τ) (hs : 0≤s) (hA : 0≤A) (hθ : 0≤θ)
    (hB : 0≤B) (hY : 0≤Y) (hm : 0≤m) (hQ : 0≤Q) (hE : 0≤E) (hC : 0≤C) (hD : 0≤D)
    (hAm : A*m≤τ) (hθY : θ*Y≤τ^2) (hBQ : B*Q≤E)
    (hEbound : E≤D*N*s) (hdense : 1≤Y*m) (X : ℝ)
    (hX : 0≤X) (hcount : X≤C*(1+Y*m)*Q) :
    A*θ*B*X≤2*C*D*(N*τ^3*s) := by
  calc
    _ ≤ A*θ*B*(C*(1+Y*m)*Q) := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ ≤ A*θ*B*(2*C*(Y*m)*Q) :=
      mul_le_mul_of_nonneg_left (w1_near_dense_count Y m C Q hY hm hC hQ hdense) (by positivity)
    _ = 2*C*((A*m)*(θ*Y)*(B*Q)) := by ring
    _ ≤ 2*C*(τ*τ^2*E) := by gcongr
    _ ≤ 2*C*(τ*τ^2*(D*N*s)) := by gcongr
    _ = _ := by ring

/-- Dense past tubes: the fine pair is counted first. -/
theorem w1_near_past_regime_budget (N τ s A θ B Y lam Q C D : ℝ)
    (hN : 0≤N) (hτ : 0≤τ) (hs : 0≤s) (hA : 0≤A) (hθ : 0≤θ)
    (hB : 0≤B) (hY : 0≤Y) (hlam : 0≤lam) (hQ : 0≤Q) (hC : 0≤C) (hD : 0≤D)
    (hAQ : A*Q≤D*N*τ) (hθY : θ*Y≤τ^2) (hBlam : B*lam≤s)
    (hdense : 1≤Y*lam) (X : ℝ) (hX : 0≤X) (hcount : X≤C*(1+Y*lam)*Q) :
    A*θ*B*X≤2*C*D*(N*τ^3*s) := by
  calc
    _ ≤ A*θ*B*(C*(1+Y*lam)*Q) := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ ≤ A*θ*B*(2*C*(Y*lam)*Q) :=
      mul_le_mul_of_nonneg_left (w1_near_dense_count Y lam C Q hY hlam hC hQ hdense) (by positivity)
    _ = 2*C*((A*Q)*(θ*Y)*(B*lam)) := by ring
    _ ≤ 2*C*((D*N*τ)*τ^2*s) := by gcongr
    _ = _ := by ring

/-- The shared-receiver dense row is a triple test, not a quadruple
probability with a potentially large degree. -/
theorem w1_near_row_budget (N τ s A θ B Y m lam C D : ℝ)
    (hN : 0≤N) (hτ : 0≤τ) (hs : 0≤s) (hA : 0≤A) (hθ : 0≤θ)
    (hB : 0≤B) (hY : 0≤Y) (hm : 0≤m) (hlam : 0≤lam) (hC : 0≤C) (hD : 0≤D)
    (hAm : A*m≤τ) (hθY : θ*Y≤τ^2) (hBlam : B*lam≤s)
    (hdense : 1≤Y) (X : ℝ) (hX : 0≤X)
    (hcount : X≤C*(1+Y)*(D*N*m*lam)) :
    A*θ*B*X≤2*C*D*(N*τ^3*s) := by
  apply w1_near_regime_budget N m Y lam A θ B τ s (2*C*D)
    hN hm hY hlam hA hθ hB hτ hs (by positivity) hAm hθY hBlam X hX
  calc
    _ ≤ C*(1+Y)*(D*N*m*lam) := hcount
    _ ≤ 2*C*Y*(D*N*m*lam) := by
      have h := w1_near_dense_count Y 1 C (D*N*m*lam) hY zero_le_one hC (by positivity) (by simpa using hdense)
      simpa only [mul_one] using h
    _ = _ := by ring

end ChaosF.Proofs
