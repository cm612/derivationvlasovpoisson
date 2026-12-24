module
public import ChaosF.Section4.Proofs.PriceColourShift
public import ChaosF.Section4.Proofs.PriceColourTest

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Deterministic final colour averaging. Only off-diagonal retained pairs
are charged, and the positive envelope may be summed over any sublist. -/
theorem price_colour_selection {N : ℕ} (hN : 2≤N) (S : Finset (Fin N))
    (U W : Fin N → Fin N → ℝ) (hU : ∀ i j,0≤U i j)
    (B : (Fin N → Bool) → Fin N → ℝ) (hB : ∀ c i,0≤B c i)
    (q : ℝ) (hq : 0≤q) (P : Fin N → Fin N → Prop)
    (hW : ∀ i∈S,∀ j∈(S.erase i).filter (P i), W i j≤U i j)
    (G : Finset (Fin N → Bool)) (L M ε : ℝ) (hL : 0≤L) (hM : 0≤M)
    (hgood : ∀ c∉G,priceColourCross U S (fun c i => B c i+q) c≤L)
    (hall : ∀ c,priceColourCross U S (fun c i => B c i+q) c≤M)
    (hsmall : (G.card:ℝ)≤ε*(2:ℝ)^N) :
    ∑ i∈S,∑ j∈(S.erase i).filter (P i), W i j*(priceColourS B i j+q)≤8*(L+ε*M) := by
  classical
  have hS (i j : Fin N) : 0≤priceColourS B i j := by
    unfold priceColourS
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun c _ => by split_ifs <;> simp [hB]
  have hA (i j : Fin N) : 0≤priceColourS (fun c i => B c i+q) i j := by
    unfold priceColourS
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun c _ => by split_ifs <;> simp [add_nonneg, hB, hq]
  have h1 : ∑ i∈S,∑ j∈(S.erase i).filter (P i), W i j*(priceColourS B i j+q)≤
      ∑ i∈S,∑ j∈S.erase i,U i j*priceColourS (fun c i => B c i+q) i j := by
    apply sum_le_sum
    intro i hi
    calc
      _ ≤ ∑ j∈(S.erase i).filter (P i),U i j*priceColourS (fun c i => B c i+q) i j := by
        apply sum_le_sum
        intro j hj
        have hij := (ne_of_mem_erase (mem_filter.mp hj).1).symm
        calc
          _ ≤ U i j*(priceColourS B i j+q) := mul_le_mul_of_nonneg_right (hW i hi j hj) (add_nonneg (hS i j) hq)
          _ ≤ _ := by rw [price_colour_shift hN B i j hij q]; exact mul_le_mul_of_nonneg_left (by linarith) (hU i j)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => mul_nonneg (hU i j) (hA i j)
  refine h1.trans ?_
  rw [price_colour_sum]
  have hc : (Fintype.card (Fin N → Bool):ℝ)=(2:ℝ)^N := by simp [Fintype.card_fun]
  have ha := price_colour_average G (priceColourCross U S (fun c i => B c i+q)) L M ε hL hM hgood hall (by rwa [hc])
  rw [hc] at ha
  calc
    _ = 8*(((2:ℝ)^N)⁻¹*∑ c,priceColourCross U S (fun c i => B c i+q) c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by norm_num)

theorem price_cross_polynomial {N : ℕ} (S : Finset (Fin N))
    (U : Fin N → Fin N → ℝ) (A : (Fin N → Bool) → Fin N → ℝ)
    (hU : ∀ i j,0≤U i j ∧ U i j≤2*(N:ℝ)^2)
    (hA : ∀ c i,0≤A c i ∧ A c i≤3*(N:ℝ)^5) (c : Fin N → Bool) :
    priceColourCross U S A c≤6*(N:ℝ)^9 := by
  unfold priceColourCross
  have hcard (s : Finset (Fin N)) : (s.card:ℝ)≤N := by exact_mod_cast (show s.card≤N from (card_le_univ s).trans_eq (Fintype.card_fin N))
  have hi (j : Fin N) : ∑ i∈S.filter (fun i => c i=true),U i j*A c i≤6*(N:ℝ)^8 := by
    calc
      _ ≤ ∑ i∈S.filter (fun i => c i=true),6*(N:ℝ)^7 := by
        apply sum_le_sum
        intro i _
        calc
          _ ≤ (2*(N:ℝ)^2)*(3*(N:ℝ)^5) := mul_le_mul (hU i j).2 (hA c i).2 (hA c i).1 (by positivity)
          _ = _ := by ring
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; calc
        _ ≤ (N:ℝ)*(6*(N:ℝ)^7) := mul_le_mul_of_nonneg_right (hcard _) (by positivity)
        _ = _ := by ring
  calc
    _ ≤ ∑ j∈S.filter (fun j => c j=false),6*(N:ℝ)^8 := sum_le_sum fun j _ => hi j
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; calc
      _ ≤ (N:ℝ)*(6*(N:ℝ)^8) := mul_le_mul_of_nonneg_right (hcard _) (by positivity)
      _ = _ := by ring
end ChaosF.Proofs
