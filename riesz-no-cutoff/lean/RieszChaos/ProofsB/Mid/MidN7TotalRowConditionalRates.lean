module
public import RieszChaos.ProofsB.Mid.MidRawTableRowConditional
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
/-- Full N7 normalized distinct quadruple moment from physical
conditional columns with the exact manuscript rates. -/
theorem mid_N7_total_row_conditional_rates {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0<N)
    (V : Phase→Phase→Phase→Phase→ℝ)
    (hV : MidRegular (fun z : Fin 4→Phase=>V (z 0) (z 1) (z 2) (z 3)))
    (hc : ∀ i j k,∫ m,V i j k m ∂μ=0)
    (R₀ Ri Rj Rk Rij Rik Rjk Rijk : ℝ) (hRijk : 0≤Rijk)
    (h0 : (∫ q : Phase×Phase×Phase×Phase,V q.1 q.2.2.1 q.2.1 q.2.2.2 ^2 ∂(μ.prod (μ.prod (μ.prod μ))))≤R₀^2)
    (hi : ∀ k,∫ q : Phase×Phase,(∫ i,V i q.1 k q.2 ∂μ)^2 ∂(μ.prod μ)≤Ri^2)
    (hj : ∀ i,∫ q : Phase×Phase,(∫ j,V i j q.1 q.2 ∂μ)^2 ∂(μ.prod μ)≤Rj^2)
    (hk : ∀ i,∫ q : Phase×Phase,(∫ k,V i q.1 k q.2 ∂μ)^2 ∂(μ.prod μ)≤Rk^2)
    (hij : ∀ k,∫ m,(∫ i,∫ j,V i j k m ∂μ ∂μ)^2 ∂μ≤Rij^2)
    (hik : ∀ j,∫ m,(∫ i,∫ k,V i j k m ∂μ ∂μ)^2 ∂μ≤Rik^2)
    (hjk : ∀ i,∫ m,(∫ j,∫ k,V i j k m ∂μ ∂μ)^2 ∂μ≤Rjk^2)
    (hijk : ∀ i,∫ m,(∫ j,∫ k,V i j k m ∂μ ∂μ)^2 ∂μ≤Rijk^2)
    :
    (∫ Z : Config N,((((N:ℝ)^2)⁻¹)*(∑ p : Fin 4→Fin N,beTuple (fun z=>V (z 0) (z 1) (z 2) (z 3)) p Z))^2
      ∂(Measure.pi fun _ : Fin N=>μ))≤192*(R₀^2+(N:ℝ)*(Ri^2+Rj^2+Rk^2)+(N:ℝ)^2*(Rij^2+Rik^2+Rjk^2)+(N:ℝ)^3*Rijk^2) := by
  let K (z : Fin 4→Phase) := V (z 0) (z 1) (z 2) (z 3)
  have hcenter : midP μ 3 K=0 := by
    funext z
    unfold midP K
    have h03 : (0:Fin 4)≠3 := by decide
    have h13 : (1:Fin 4)≠3 := by decide
    have h23 : (2:Fin 4)≠3 := by decide
    simp [h03,h13,h23,hc]
  have H := mid_raw_table_of_row_conditional (μ:=μ) V hV R₀ Ri Rj Rk Rij Rik Rjk Rijk hRijk h0 hi hj hk hij hik hjk hijk
  classical
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let S : Finset (Finset (Fin 4)) := ({0,1,2}:Finset (Fin 4)).powerset
  let r (s : Finset (Fin 4)) := if s=∅ then R₀ else if s={0} then Ri else if s={1} then Rj else if s={2} then Rk else if s={0,1} then Rij else if s={0,2} then Rik else if s={1,2} then Rjk else Rijk
  have hcen (a : Fin 4) (ha : a∉([0,1,2]:List (Fin 4))) : midP μ a K=0 := by fin_cases a <;> simp_all
  have H' := mid_projection_general (μ:=μ) (N:=N) K hV [0,1,2] (by decide) hcen
  have hlist : ([0,1,2]:List (Fin 4)).toFinset=({0,1,2}:Finset (Fin 4)) := by decide
  rw [hlist] at H'
  change _≤(S.card:ℝ)*(Nat.factorial 4:ℝ)*∑ s∈S,(N:ℝ)^(4+s.card)*_ at H'
  have hcard : S.card=8 := by decide
  rw [hcard] at H'
  simp only [Nat.factorial, Nat.cast_ofNat] at H'
  simp_rw [mul_pow,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left H' (sq_nonneg _)).trans ?_
  have hterm (s : Finset (Fin 4)) (hs : s∈S) :
      (((N:ℝ)^2)⁻¹)^2*((N:ℝ)^(4+s.card)*(∫ z,midRaw μ s K [0,1,2] z^2 ∂(Measure.pi fun _ : Fin 4=>μ)))≤(N:ℝ)^s.card*r s^2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H s hs) (by positivity)) (sq_nonneg _)).trans_eq ?_
    rw [pow_add]
    field_simp
    rfl
  calc
    _ = 192*∑ s∈S,(((N:ℝ)^2)⁻¹)^2*((N:ℝ)^(4+s.card)*(∫ z,midRaw μ s K [0,1,2] z^2 ∂(Measure.pi fun _ : Fin 4=>μ))) := by
      simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s hs; ring
    _ ≤ 192*∑ s∈S,(N:ℝ)^s.card*r s^2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
    _ = _ := by
      have hS : S={∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}} := by decide
      rw [hS]
      have hsum : (∑ s∈({∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}}:Finset (Finset (Fin 4))),(N:ℝ)^s.card*r s^2)=
        R₀^2+(N:ℝ)*(Ri^2+Rj^2+Rk^2)+(N:ℝ)^2*(Rij^2+Rik^2+Rjk^2)+(N:ℝ)^3*Rijk^2 := by
        rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
        norm_num [r,Finset.card_insert_of_notMem,Finset.card_singleton]
        simp (disch := decide) only [if_neg,if_pos]
        ring
      rw [hsum]
end RieszChaos.ProofsB
