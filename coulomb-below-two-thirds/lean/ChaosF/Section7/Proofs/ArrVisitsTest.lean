module

public import ChaosF.Section7.Proofs.ArrVisitSums
public import ChaosF.Section7.Proofs.ArrVisitBallEvent
public import ChaosF.Section7.Proofs.ArrVisitBallDet

/-! # The visit tests on one retained array -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical
open scoped ENNReal

private theorem arr_visits_sample_inter {N : ℕ} {μ : Measure (Config N)} {a : ℝ}
    (hp : 1 ≤ likelihoodScale N) {G H : Set (Config N)}
    (hG : SampleGood (a+1) 1 μ G) (hH : SampleGood (a+1) 1 μ H) :
    SampleGood a 1 μ (G ∩ H) := by
  refine ⟨hG.1.inter hH.1,?_⟩
  rw [compl_inter,one_mul]
  exact (measure_union_le _ _).trans
    ((by simpa only [one_mul] using add_le_add hG.2 hH.2 : μ Gᶜ + μ Hᶜ ≤ _).trans
      (confidence_two le_rfl hp))

theorem arr_visits_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ Λ _ _ S =>
      Visits F L b Z (ypos F L b Z) κ Λ S := by
  intro Cl ml Ct mt
  obtain ⟨A,c,hA,hc,k,N₁,hsums⟩ := arr_visit_sums P hP Bs T pad Cf cf κ (a+1) hκ
    (by linarith) Cl ml Ct mt
  obtain ⟨B,_,hB,_,l,N₂,hcoarse⟩ := arr_coarse P hP Bs T pad Cf cf (a+1+1)
    (by linarith) Cl ml Ct mt
  obtain ⟨D,hD,r,N₃,hball⟩ := arr_visit_ball_event P hP Bs T pad Cf cf κ (a+1+1)
    hκ (by linarith) Cl ml
  obtain ⟨N₄,hdegree⟩ := arr_visit_degree P hP Bs T pad Cf cf κ hκ
  obtain ⟨N₅,hspeed⟩ := arr_visit_speed P Bs T pad Cf cf
  let C := A+B+D+4*D*B
  let m := k+l+r
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,c,hC,hc,m,2+N₁+N₂+N₃+N₄+N₅,?_⟩
  intro F N L b hN h hok
  let u := logScale N
  let p := likelihoodScale N
  let Λ := C*u^m
  have hn : 2 ≤ N := by omega
  have hu : 1 ≤ u := st_logScale_one hn
  have hp : 1 ≤ p := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hh : 0 ≤ L.I.h := by
    rcases hok.level with ho | hi
    · rw [ho.1]; unfold sch1 powScale; positivity
    · rw [hi.1]; unfold scH powScale; positivity
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA' : A*u^k ≤ Λ := by
    have he := pow_le_pow_right₀ hu (show k ≤ m by dsimp [m]; omega)
    have hAC : A ≤ C := by dsimp [C]; linarith [show 0 ≤ 4*D*B by positivity]
    exact mul_le_mul hAC he (by positivity) (by positivity)
  have hB' : 0 ≤ B*u^l := by positivity
  obtain ⟨G₁,hG₁,hG₁'⟩ := hsums F N L b (by omega) h hok
  obtain ⟨G₂,hG₂,hG₂'⟩ := hcoarse F N L b (by omega) h hok
  obtain ⟨G₃,hG₃,hG₃'⟩ := hball F N L b (by omega) h hok
  refine ⟨G₁ ∩ (G₂ ∩ G₃),arr_visits_sample_inter hp hG₁ (arr_visits_sample_inter hp hG₂ hG₃),?_⟩
  intro Z hZ S₀ hprices hrow
  obtain ⟨O₁,hO₁,hO₁'⟩ := hG₁' Z hZ.1 S₀ hprices hrow
  obtain ⟨O₂,hO₂,hO₂'⟩ := hG₂' Z hZ.2.1 S₀ hprices hrow
  obtain ⟨O₃,hO₃,hO₃'⟩ := hG₃' Z hZ.2.2
  let O := O₁ ∪ O₂ ∪ O₃
  refine ⟨O,?_,?_⟩
  · have ho : (O.card:ℝ) ≤ O₁.card+O₂.card+O₃.card := by
      exact_mod_cast (Finset.card_union_le (O₁ ∪ O₂) O₃).trans
        (Nat.add_le_add_right (Finset.card_union_le O₁ O₂) _)
    have hsum : A*u^k+B*u^l+D*u^r ≤ Λ := by
      have h₁ := pow_le_pow_right₀ hu (show k ≤ m by dsimp [m]; omega)
      have h₂ := pow_le_pow_right₀ hu (show l ≤ m by dsimp [m]; omega)
      have h₃ := pow_le_pow_right₀ hu (show r ≤ m by dsimp [m]; omega)
      calc
        _ ≤ A*u^m+B*u^m+D*u^m := by gcongr
        _ = (A+B+D)*u^m := by ring
        _ ≤ Λ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    refine ho.trans ((add_le_add (add_le_add hO₁ hO₂) hO₃).trans ?_)
    change A*u^k*p+B*u^l*p+D*u^r*p ≤ Λ*p
    rw [← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right hsum (by linarith)
  · intro S hS
    have hS₁ : S ⊆ S₀ \ O₁ := fun i hi =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hS hi)).1,fun hh' =>
        (Finset.mem_sdiff.mp (hS hi)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hh'))⟩
    have hS₂ : S ⊆ S₀ \ O₂ := fun i hi =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hS hi)).1,fun hh' =>
        (Finset.mem_sdiff.mp (hS hi)).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hh'))⟩
    have hS₃ : ∀ i ∈ S, i ∉ O₃ := fun i hi hm =>
      (Finset.mem_sdiff.mp (hS hi)).2 (Finset.mem_union_right _ hm)
    obtain ⟨S',hs,hco⟩ := hO₂' S hS₂
    have hv := hspeed F N L b (by omega) h Z S' S (B*u^l) hs hco
    have hf i hi j hj z hz := (hdegree F N L b (by omega) h hok.order hok.stop Z S' S
      (B*u^l) hs hco i hi).1 j hj z hz
    have htest := hO₁' S hS₁
    refine ⟨htest.speed,fun i hi => (htest.degree i hi).trans hA',?_,?_,?_⟩
    · intro z hz
      have hzn : 0 ≤ z := (Real.rpow_nonneg (Nat.cast_nonneg _) _ : 0 ≤ F.E.ε N).trans hz.1
      exact (htest.sum z hz).trans (mul_le_mul_of_nonneg_right hA' (by positivity))
    · intro z hz
      exact (htest.square z hz).trans (mul_le_mul_of_nonneg_right hA' hτ)
    · intro z hz x
      let Y := 1+N*L.I.h^3*(N*scTau N*z^2)
      have hY : 0 ≤ Y := by dsimp [Y]; positivity
      have hbnd := arr_visit_ball_det F L b Z S' S κ (B*u^l) z (D*u^r*Y) x hs hco hB'
        (by positivity) (fun i hi j hj => hf i hi j hj z hz) (by
          intro j M hM hvisit
          refine hO₃' z hz x j M hM fun e => ?_
          obtain ⟨h₀,h₁,hfine,hpos⟩ := hvisit e
          refine ⟨?_,hfine,hpos,hv _ h₀ _ h₁⟩
          intro i
          fin_cases i
          · exact hS₃ _ h₀
          · exact hS₃ _ h₁)
      refine hbnd.trans ?_
      change 4*(D*u^r*Y)*(B*u^l) ≤ Λ*Y
      calc
        _ = (4*D*B)*(u^(l+r))*Y := by rw [pow_add]; ring
        _ ≤ _ := by
          have hDB : 4*D*B ≤ C := by dsimp [C]; linarith
          have hpow := pow_le_pow_right₀ hu (show l+r ≤ m by dsimp [m]; omega)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hDB hpow (by positivity) hC.le) hY

end ChaosF.Proofs
