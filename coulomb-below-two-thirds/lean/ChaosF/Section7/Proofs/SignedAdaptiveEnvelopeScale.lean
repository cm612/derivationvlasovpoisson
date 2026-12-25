module
public import ChaosF.Section7.Proofs.SignedNearTailThresholds
public import ChaosF.Section7.Proofs.SignedNearMomentScale

@[expose] public section
namespace ChaosF.S7

/-- Dominate the coefficients of the boxed adaptive envelope by one
factor in both the replacement range and the square root of its
variance. The factor costs only the number of dyadic classes. -/
theorem signed_adaptive_envelope_scale (j c q h W B b p : ℝ)
    (hj : 0 ≤ j) (hc : 0 ≤ c) (hq : 0 < q) (hh : 0 < h)
    (hW : 0 < W) (hB : 0 < B) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    let H := 3200*(j+1)*(c+1)
    let V := H^2*(q*h*W*(W*h*b^2+B))
    let D := H*(W*q*h*b+B*p)
    1 ≤ H ∧ 0 < V ∧ 0 ≤ D ∧
    4*j^2*(1600^2*q*(c*h)*W*(W*(c*h)*b^2+B)) ≤ V ∧
    j*(1600*W*q*(c*h)*b+B*p) ≤ D := by
  dsimp only
  let H := 3200*(j+1)*(c+1)
  have hH : 1≤H := by
    unfold H
    have h : 1≤(j+1)*(c+1) := by nlinarith [mul_nonneg hj hc]
    linarith
  have hH₀ : 0<H := by linarith
  have hh₁ : 1600*j*(c+1)≤H := by unfold H; nlinarith [mul_nonneg hj hc]
  have hh₂ : 3200*j*(c+1)≤H := by unfold H; nlinarith
  refine ⟨hH,by positivity,by positivity,?_,?_⟩
  · have hi : c*(W*(c*h)*b^2+B) ≤ (c+1)^2*(W*h*b^2+B) := by
      have hc₁ : c≤c+1 := by linarith
      have hc₂ : c+1≤(c+1)^2 := by nlinarith [sq_nonneg c]
      calc
        _ ≤ (c+1)*((c+1)*(W*h*b^2+B)) := by
          apply mul_le_mul hc₁ _ (by positivity) (by positivity)
          calc
            _ = c*(W*h*b^2)+B := by ring
            _ ≤ (c+1)*(W*h*b^2)+(c+1)*B := by
              gcongr
              exact le_mul_of_one_le_left hB.le (by linarith)
            _ = _ := by ring
        _ = _ := by ring
    calc
      _ = (3200*j)^2*(q*h*W*(c*(W*(c*h)*b^2+B))) := by ring
      _ ≤ (3200*j)^2*(q*h*W*((c+1)^2*(W*h*b^2+B))) := by gcongr
      _ = (3200*j*(c+1))^2*(q*h*W*(W*h*b^2+B)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh₂ 2) (by positivity)
  · have hD : 1600*W*q*(c*h)*b+B*p ≤
        1600*(c+1)*(W*q*h*b+B*p) := by
      rw [mul_add]
      refine add_le_add ?_ ?_
      · calc
          _ = (1600*(W*q*h*b))*c := by ring
          _ ≤ (1600*(W*q*h*b))*(c+1) := by gcongr; linarith
          _ = _ := by ring
      · have hc' : 1≤1600*(c+1) := by linarith
        exact le_mul_of_one_le_left (by positivity) hc'
    calc
      _ ≤ j*(1600*(c+1)*(W*q*h*b+B*p)) := mul_le_mul_of_nonneg_left hD hj
      _ = (1600*j*(c+1))*(W*q*h*b+B*p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh₁ (by positivity)

end ChaosF.S7
