module

public import ChaosF.Section7.Proofs.ArrDirectApply
public import ChaosF.Section7.Proofs.ArrDirectThird

/-! # The pair and triple boundary tests on a single array -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem arr_direct_one_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 0 < κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ C _ _ S =>
      arr_DBound F L b Z κ C S (n:=0) (fun _ => 1) 1 := by
  intro Cl ml Ct mt
  obtain ⟨A,hA,m,n₁,hh⟩ := arr_direct_test P hP Bs T pad Cf cf κ a hκ ha 0
  refine ⟨A,1,hA,one_pos,m,n₁,?_⟩
  intro F N L b hn h ho
  obtain ⟨G,hG,hz⟩ := hh F N L b hn h ⟨_,ho⟩ _ _ (arr_direct_one _ _)
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ hp _
  obtain ⟨O,hO,hb⟩ := hz Z hZ
  refine ⟨O,hO,?_⟩
  intro S hs
  exact hb S (fun i hi => (Finset.mem_sdiff.mp (hs hi)).2)
    (fun i hi => hp.speed i (Finset.mem_sdiff.mp (hs hi)).1)

theorem arr_direct_three_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 0 < κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ C _ _ S =>
      ∃ D ∈ Ioc 0 C, ∃ X ∈ Ioc 0 C, arr_DBound F L b Z κ D S (n:=1)
        (fun w => min 1 (coarseB F L.nn (L.I.from' b) (w 0) (w 2))) (X*scTau L.nn^2) := by
  intro Cl ml Ct mt
  obtain ⟨A,hA,m,n₁,hh⟩ := arr_direct_test P hP Bs T pad Cf cf κ a hκ ha 1
  obtain ⟨R,hR,n₂,hthird⟩ := arr_direct_third P Bs T pad Cf cf
  refine ⟨A+R,1,by positivity,one_pos,m+1,n₁+n₂,?_⟩
  intro F N L b hn h ho
  obtain ⟨G,hG,hz⟩ := hh F N L b (by omega) h ⟨_,ho⟩ _ _ (hthird F N _ (by omega) h)
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ hp _
  obtain ⟨O,hO,hb⟩ := hz Z hZ
  have hl := st_logScale_one h.two
  have hlog : 0 < logScale N := zero_lt_one.trans_le hl
  have h₁ : A*logScale N^m ≤ (A+R)*logScale N^(m+1) :=
    mul_le_mul (le_add_of_nonneg_right hR.le) (pow_le_pow_right₀ hl (by omega))
      (by positivity) (by positivity)
  have h₂ : R*logScale N ≤ (A+R)*logScale N^(m+1) := by
    rw [pow_succ]
    exact mul_le_mul (le_add_of_nonneg_left hA.le)
      (le_mul_of_one_le_left hlog.le (one_le_pow₀ hl)) hlog.le (by positivity)
  have hpos : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨O,hO.trans (mul_le_mul_of_nonneg_right h₁ hpos),?_⟩
  intro S hs
  exact ⟨_,⟨by positivity,h₁⟩,_,⟨by positivity,h₂⟩,
    hb S (fun i hi => (Finset.mem_sdiff.mp (hs hi)).2)
      (fun i hi => hp.speed i (Finset.mem_sdiff.mp (hs hi)).1)⟩

end ChaosF.Proofs
