module
public import ChaosF.Section5.Proofs.WeightedPieceScales
public import ChaosF.Section5.Proofs.FutureRootTime
public import ChaosF.Section5.Proofs.FutureRetained

@[expose] public section
namespace ChaosF.Proofs
open Set Filter Finset Classical

/-- Row sums suffice in the large-m regime; the nonnegative error
is retained on the same list. -/
theorem weighted_large_row {N : ℕ} (S : Finset (Fin N)) (I : Fin N→Fin N→ℝ)
    (Err : Fin N→ℝ) (W R U : ℝ) (hW : 0≤W) (hR : 0≤R)
    (hErr : ∀ i∈S,0≤Err i) (hRow : ∀ i∈S,∑ j∈S.erase i,I i j≤R)
    (hSum : ∑ i∈S,Err i≤U) :
    (∑ i∈S,∑ j∈S.erase i,W*I i j*Err i)≤W*R*U := by
  calc
    _ = W*(∑ i∈S,(∑ j∈S.erase i,I i j)*Err i) := by simp_rw [mul_assoc,←mul_sum,←sum_mul]
    _ ≤ W*(∑ i∈S,R*Err i) := mul_le_mul_of_nonneg_left (sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right (hRow i hi) (hErr i hi)) hW
    _ = W*R*(∑ i∈S,Err i) := by rw [←mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSum (mul_nonneg hW hR)

/-- Logarithms in the two estimates can be paid from the strict
power margin, uniformly in the endpoint configuration and shell. -/
theorem weighted_log_absorb (C : ℝ) (k : ℕ) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
      C*logScale N^k*(likelihoodScale N*scH N*(N:ℝ)^(-1/30:ℝ))≤
      (N:ℝ)^(-1/60:ℝ)*(likelihoodScale N*scH N) := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small C (1/60) 1 k (by norm_num) one_pos)
  refine ⟨N₀,?_⟩
  intro N hN h2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hh,_,_,_,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N h2
  have he := hN₀ N hN
  have he' : C*logScale N^k*(N:ℝ)^(-1/60:ℝ)≤1 := by simpa only [logScale,neg_div] using he
  have h := mul_le_mul_of_nonneg_right he' (show 0≤(N:ℝ)^(-1/60:ℝ)*(likelihoodScale N*scH N) by positivity)
  calc
    _ = (C*logScale N^k*(N:ℝ)^(-1/60:ℝ))*((N:ℝ)^(-1/60:ℝ)*(likelihoodScale N*scH N)) := by
      rw [show (N:ℝ)^(-1/30:ℝ)=(N:ℝ)^(-1/60:ℝ)*(N:ℝ)^(-1/60:ℝ) by rw [←Real.rpow_add hn]; congr 1; ring]
      ring
    _ ≤ _ := by simpa only [one_mul] using h

/-- Increase the polynomial test budget and the retained-list
constant without changing any deterministic tests. -/
theorem weighted_tested_enlarge {N : ℕ} (hN : 2≤N) {E : Env} {a : ℝ} {mt mt' : ℕ}
    (hmt : mt≤mt') {P Q : (ℝ→Config N)→ℝ→Prop} (h : Tested E a mt P) (he : ∀ Z te,P Z te→Q Z te) :
    Tested E a mt' Q := by
  obtain ⟨F,G,hF,hG,hP⟩ := h
  have hn : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  exact ⟨F,G,hF.trans (pow_le_pow_right₀ hn hmt),hG,fun te hte Z hZ hpass=>he Z te (hP te hte Z hZ hpass)⟩

end ChaosF.Proofs
