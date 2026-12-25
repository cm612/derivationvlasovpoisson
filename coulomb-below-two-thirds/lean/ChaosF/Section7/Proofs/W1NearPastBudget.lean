module
public import ChaosF.Section4.Proofs.SquareNearPrice
public import ChaosF.Section7.Proofs.MktFourD
public import ChaosF.Section7.Proofs.PthPropNear

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

/-- The total past price on the entire frozen source list. This
follows from the quadratic price certificate, without a new random
test or any change to the source list. -/
theorem w1_near_past_budget {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (S₀ : Finset (Fin N)) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hΛ : 0≤Λ) (hP : L.I.Prices F.E back Λ S₀ Z) :
    ∑ i∈S₀,∑ l∈S₀.erase i,bn F L back Z S₀ i l≤
      2*Λ*logScale N*((N:ℝ)*L.sq) := by
  have hI : L.I.Scales := by
    rcases hL.level with ⟨hh,hd⟩|⟨hh,hd⟩
    · exact Or.inr (Or.inl ⟨hh,hd.1⟩)
    · exact Or.inl ⟨hh,hd.1⟩
  have ht : L.I.InTime F.E.T := ⟨hF.ok.start.trans hL.start,hL.order,
    hL.suffix.trans (hL.stop.trans hF.ok.stop),hL.len⟩
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  obtain ⟨hh,_,_,_,_⟩ := miss_step_scales L.I hF.two hI
  have he : 0<F.E.ε N := Real.rpow_pos_of_pos hNpos _
  let row := fun i=>∑ l∈S₀.erase i,bn F L back Z S₀ i l
  let J := fun i=>(S₀.erase i).filter (fun l=>L.I.near F.E back (Z i) (Z l))
  have hrow (i : Fin N) (hi : i∈S₀) : ∑ l∈J i,128*L.I.pb F.E back (Z i) (Z l)=128*row i := by
    unfold J row
    rw [Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l hl
    have hmem := Finset.mem_erase.mp hl
    unfold bn
    by_cases h : L.I.near F.E back (Z i) (Z l)
    · rw [if_pos h,if_pos (show S7.Ne F L back Z S₀ i l from ⟨hi,hmem.2,hmem.1.symm,h⟩)]
    · rw [if_neg h,if_neg (fun H=>h H.2.2.2)]
      ring
  have hSq := square_near_price_sum L.I F.E hF.env ht hF.two hI back Z S₀ Λ hΛ hP
  have h₂ : ∑ i∈S₀,row i^2≤2*Λ^2*logScale N^2*L.I.h := by
    have hEq : ∑ i∈S₀,(∑ l∈J i,128*L.I.pb F.E back (Z i) (Z l))^2=
        16384*(∑ i∈S₀,row i^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hrow i hi]
      ring
    change _≤_ at hSq
    rw [hEq] at hSq
    linarith only [hSq]
  have hpos : 0≤∑ i∈S₀,row i := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    unfold bn
    split_ifs
    · exact mkt_pb_nonneg L.I F.E back (Z i) (Z j) hL.order he hh
    · exact le_rfl
  have hcs : (∑ i∈S₀,row i)^2≤(S₀.card:ℝ)*(∑ i∈S₀,row i^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S₀ (fun _=>(1:ℝ)) row
  have hc : (S₀.card:ℝ)≤N := by exact_mod_cast (show S₀.card≤N by simpa using Finset.card_le_univ S₀)
  have hLog := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  change 1≤logScale N at hLog
  have hLog₀ : 0≤logScale N := zero_le_one.trans hLog
  have hq : 0≤charge N := by unfold charge; positivity
  have htarget : 0≤2*Λ*logScale N*((N:ℝ)*L.sq) := by unfold Restart.sq; positivity
  change (∑ i∈S₀,row i)≤_
  apply (pow_le_pow_iff_left₀ hpos htarget (by norm_num : (2:ℕ)≠0)).mp
  calc
    _ ≤ (S₀.card:ℝ)*(∑ i∈S₀,row i^2) := hcs
    _ ≤ (N:ℝ)*(2*Λ^2*logScale N^2*L.I.h) := mul_le_mul hc h₂
      (Finset.sum_nonneg fun _ _=>sq_nonneg _) hNpos.le
    _ ≤ (2*Λ*logScale N*((N:ℝ)*L.sq))^2 := by
      unfold Restart.sq
      simp only [mul_pow,Real.sq_sqrt (mul_nonneg hq hh.le)]
      unfold charge
      have H : (N:ℝ)^2*(N:ℝ)⁻¹=N := by field_simp
      calc
        _ ≤ 4*Λ^2*logScale N^2*((N:ℝ)*L.I.h) := by
          nlinarith only [show 0≤(N:ℝ)*Λ^2*logScale N^2*L.I.h by positivity]
        _ = 4*Λ^2*logScale N^2*(((N:ℝ)^2*(N:ℝ)⁻¹)*L.I.h) := by rw [H]
        _ = _ := by ring

end ChaosF.Proofs
