module
public import RepulsiveChaos.Step.Rest.PriceCandidateMoments
public import RepulsiveChaos.Step.Rest.PriceCandidateCount

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Explicit polynomial count of one-edge, shared-edge and disjoint-edge
candidate families, and cancellation using D³=q. -/
theorem aggregate_price_cap (N J : ℕ) (hN : 2≤N) (hJ : (J:ℝ)≤5*logScale N)
    (A M P : ℝ) (hA : 0≤A) (hM : 0≤M) (hP : 0≤P) :
    let prox := P*(spacingD N)^3*logScale N^3
    (∑ a : PriceIndex N J, priceMeanCap N J A M prox a)≤
      (800*M*A+20000*M^2*A^7*(1+P))*logScale N^14*spacingD N := by
  intro prox
  let D := spacingD N
  let L := logScale N
  have hL : 1≤L := step_logScale_one_le hN
  have hL0 : 0≤L := by linarith
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hD : 0<D := spacingD_pos (by omega)
  have hq : charge N=D^3 := by unfold charge D spacingD;rw [← Real.rpow_mul_natCast hn.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one]
  have hNq : (N:ℝ)*charge N=1 := by unfold charge;field_simp
  have hJ2 : (J:ℝ)^2≤25*L^2 := (pow_le_pow_left₀ (by positivity) hJ 2).trans_eq (by ring)
  have hJ4 : (J:ℝ)^4≤625*L^4 := (pow_le_pow_left₀ (by positivity) hJ 4).trans_eq (by ring)
  have he : (∑ a : PriceIndex N J,priceMeanCap N J A M prox a) =
    (N:ℝ)^2*(J:ℝ)^2*(32*M*D*(charge N)^2*(A*L))+
    (N:ℝ)^3*(J:ℝ)^4*(32*M^2*D^4*(charge N)^2*(A*L)^7)+
    (N:ℝ)^4*(J:ℝ)^4*(32*M^2*D^4*(charge N)^2*(A*L)^7*prox) := by
      simp [PriceIndex,SinglePriceIndex,SharedPriceIndex,DisjointPriceIndex,PriceBin,priceMeanCap,
        Fintype.sum_sum_type,Finset.sum_const,nsmul_eq_mul,Fintype.card_prod,D,L]
      ring
  have hcancel1 : (N:ℝ)^2*(charge N)^2=1 := by rw [← mul_pow,hNq,one_pow]
  have hcancel2 : (N:ℝ)^3*D^4*(charge N)^2=D := by
    calc
      _ = ((N:ℝ)*charge N)^3*D := by rw [hq];ring
      _ = _ := by rw [hNq,one_pow,one_mul]
  have hcancel3 : (N:ℝ)^4*D^4*(charge N)^2*prox=P*L^3*D := by
    unfold prox
    calc
      _ = ((N:ℝ)*charge N)^4*P*L^3*D := by rw [hq];ring
      _ = _ := by rw [hNq,one_pow,one_mul]
  rw [he]
  have h1 : (N:ℝ)^2*(J:ℝ)^2*(32*M*D*(charge N)^2*(A*L))≤800*M*A*L^3*D := by
    calc _ = ((N:ℝ)^2*(charge N)^2)*(J:ℝ)^2*(32*M*D*A*L) := by ring
      _ ≤ _ := by rw [hcancel1,one_mul];nlinarith [mul_le_mul_of_nonneg_right hJ2 (show 0≤32*M*D*A*L by positivity)]
  have h2 : (N:ℝ)^3*(J:ℝ)^4*(32*M^2*D^4*(charge N)^2*(A*L)^7)≤20000*M^2*A^7*L^11*D := by
    calc _ = ((N:ℝ)^3*D^4*(charge N)^2)*(J:ℝ)^4*(32*M^2*(A*L)^7) := by ring
      _ ≤ _ := by rw [hcancel2];nlinarith [mul_le_mul_of_nonneg_right hJ4 (show 0≤D*(32*M^2*(A*L)^7) by positivity)]
  have h3 : (N:ℝ)^4*(J:ℝ)^4*(32*M^2*D^4*(charge N)^2*(A*L)^7*prox)≤20000*M^2*A^7*P*L^14*D := by
    calc _ = ((N:ℝ)^4*D^4*(charge N)^2*prox)*(J:ℝ)^4*(32*M^2*(A*L)^7) := by ring
      _ ≤ _ := by rw [hcancel3];nlinarith [mul_le_mul_of_nonneg_right hJ4 (show 0≤P*L^3*D*(32*M^2*(A*L)^7) by positivity)]
  change _ ≤ (800*M*A+20000*M^2*A^7*(1+P))*L^14*D
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by decide : 3≤14)) (show 0≤800*M*A*D by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by decide : 11≤14)) (show 0≤20000*M^2*A^7*D by positivity)]

theorem aggregate_product_cap (N J : ℕ) (hN : 2≤N) (hJ : (J:ℝ)≤5*logScale N)
    (A M P : ℝ) (hA : 0≤A) (hM : 0≤M) (hP : 0≤P) :
    let prox := P*(spacingD N)^3*logScale N^3
    (∑ a : PriceIndex N J, productMeanCap N J A M prox a)≤
      40000*M^2*A^6*(1+P)*logScale N^33*spacingD N := by
  intro prox
  let D := spacingD N
  let L := logScale N
  have hL : 1≤L := step_logScale_one_le hN
  have hL0 : 0≤L := by linarith
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hD : 0<D := spacingD_pos (by omega)
  have hq : charge N=D^3 := by unfold charge D spacingD;rw [← Real.rpow_mul_natCast hn.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one]
  have hNq : (N:ℝ)*charge N=1 := by unfold charge;field_simp
  have hJ4 : (J:ℝ)^4≤625*L^4 := (pow_le_pow_left₀ (by positivity) hJ 4).trans_eq (by ring)
  have he : (∑ a : PriceIndex N J,productMeanCap N J A M prox a) =
    (N:ℝ)^3*(J:ℝ)^4*(64*M^2*D^4*(charge N)^2*L^20*(A*L)^6)+
    (N:ℝ)^4*(J:ℝ)^4*(64*M^2*D^4*(charge N)^2*L^20*(A*L)^6*prox) := by
      simp [PriceIndex,SinglePriceIndex,SharedPriceIndex,DisjointPriceIndex,PriceBin,productMeanCap,
        Fintype.sum_sum_type,Finset.sum_const,nsmul_eq_mul,Fintype.card_prod,D,L]
      ring
  have hcancel2 : (N:ℝ)^3*D^4*(charge N)^2=D := by
    calc _ = ((N:ℝ)*charge N)^3*D := by rw [hq];ring
      _ = _ := by rw [hNq,one_pow,one_mul]
  have hcancel3 : (N:ℝ)^4*D^4*(charge N)^2*prox=P*L^3*D := by
    unfold prox
    calc _ = ((N:ℝ)*charge N)^4*P*L^3*D := by rw [hq];ring
      _ = _ := by rw [hNq,one_pow,one_mul]
  rw [he]
  have h2 : (N:ℝ)^3*(J:ℝ)^4*(64*M^2*D^4*(charge N)^2*L^20*(A*L)^6)≤40000*M^2*A^6*L^30*D := by
    calc _ = ((N:ℝ)^3*D^4*(charge N)^2)*(J:ℝ)^4*(64*M^2*L^20*(A*L)^6) := by ring
      _ ≤ _ := by rw [hcancel2];nlinarith [mul_le_mul_of_nonneg_right hJ4 (show 0≤D*(64*M^2*L^20*(A*L)^6) by positivity)]
  have h3 : (N:ℝ)^4*(J:ℝ)^4*(64*M^2*D^4*(charge N)^2*L^20*(A*L)^6*prox)≤40000*M^2*A^6*P*L^33*D := by
    calc _ = ((N:ℝ)^4*D^4*(charge N)^2*prox)*(J:ℝ)^4*(64*M^2*L^20*(A*L)^6) := by ring
      _ ≤ _ := by rw [hcancel3];nlinarith [mul_le_mul_of_nonneg_right hJ4 (show 0≤P*L^3*D*(64*M^2*L^20*(A*L)^6) by positivity)]
  change _ ≤ 40000*M^2*A^6*(1+P)*L^33*D
  exact (add_le_add h2 h3).trans (by
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by decide : 30≤33)) (show 0≤40000*M^2*A^6*D by positivity)])

end RepulsiveChaos.StepRest
