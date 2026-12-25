module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section3.Proofs.SparseCells

/-! # Joining tests on one array -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory
open scoped ENNReal

abbrev arr_Query :=
  ∀ {N : ℕ}, Pred → Restart N → Bool → Config N → (Λ Λ₁ c : ℝ) →
    (S₀ S : Finset (Fin N)) → Prop

private theorem arr_join_sample_inter {N : ℕ} {μ : Measure (Config N)} {a : ℝ}
    (hp : 1 ≤ likelihoodScale N) {G H : Set (Config N)}
    (hG : SampleGood (a+1) 1 μ G) (hH : SampleGood (a+1) 1 μ H) :
    SampleGood a 1 μ (G ∩ H) := by
  refine ⟨hG.1.inter hH.1,?_⟩
  rw [compl_inter,one_mul]
  exact (measure_union_le _ _).trans
    ((by simpa only [one_mul] using add_le_add hG.2 hH.2 : μ Gᶜ + μ Hᶜ ≤ _).trans
      (confidence_two le_rfl hp))

theorem arr_join {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf a : ℝ} {Q R V : arr_Query}
    (hQ : OnArray P Bs T pad Cf cf (a+1) Q) (hR : OnArray P Bs T pad Cf cf (a+1) R)
    (h : ∀ {N : ℕ}, 2 ≤ N → ∀ (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
      (Λ A B C c d : ℝ) (S₀ S : Finset (Fin N)), S ⊆ S₀ → 0 ≤ L.I.h → 0 ≤ L.I.d → 0 ≤ L.h' → 0 ≤ L.ℓ → 0 < c → 0 < d →
      0 < A → 0 < B → A ≤ C → B ≤ C → Q F L back Z Λ A c S₀ S →
      R F L back Z Λ B d S₀ S → V F L back Z Λ C (min c d) S₀ S) :
    OnArray P Bs T pad Cf cf a V := by
  classical
  intro Cl ml Ct mt
  obtain ⟨A,c,hA,hc,k,N₁,hq⟩ := hQ Cl ml Ct mt
  obtain ⟨B,d,hB,hd,l,N₂,hr⟩ := hR Cl ml Ct mt
  let m := max k l
  refine ⟨A+B,min c d,add_pos hA hB,lt_min hc hd,m,max 2 (max N₁ N₂),?_⟩
  intro F N L back hN hsetup hok
  have hN₂ : 2 ≤ N := (le_max_left _ _).trans hN
  have hN₁' : N₁ ≤ N := by omega
  have hN₂' : N₂ ≤ N := by omega
  have hlog : 1 ≤ logScale N := st_logScale_one hN₂
  have hp : 1 ≤ likelihoodScale N :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  obtain ⟨G,hG,hQG⟩ := hq F N L back hN₁' hsetup hok
  obtain ⟨H,hH,hRH⟩ := hr F N L back hN₂' hsetup hok
  refine ⟨G ∩ H,arr_join_sample_inter hp hG hH,?_⟩
  intro Z hZ S₀ hprices hBker
  obtain ⟨O₁,hO₁,hS₁⟩ := hQG Z hZ.1 S₀ hprices hBker
  obtain ⟨O₂,hO₂,hS₂⟩ := hRH Z hZ.2 S₀ hprices hBker
  have hLA : 0 < A*logScale N^k := mul_pos hA (pow_pos (zero_lt_one.trans_le hlog) _)
  have hLB : 0 < B*logScale N^l := mul_pos hB (pow_pos (zero_lt_one.trans_le hlog) _)
  have ha' : A*logScale N^k ≤ A*logScale N^m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (le_max_left _ _)) hA.le
  have hb' : B*logScale N^l ≤ B*logScale N^m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (le_max_right _ _)) hB.le
  have hsum : A*logScale N^k + B*logScale N^l ≤ (A+B)*logScale N^m := by
    rw [add_mul]
    exact add_le_add ha' hb'
  refine ⟨O₁ ∪ O₂, ?_, ?_⟩
  · have hcO : ((O₁ ∪ O₂).card : ℝ) ≤ O₁.card + O₂.card := by
      exact_mod_cast Finset.card_union_le O₁ O₂
    refine hcO.trans ((add_le_add hO₁ hO₂).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hp)
  · intro S hS
    have hS₁' : S ⊆ S₀ \ O₁ := fun i hi =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hS hi)).1, fun hn =>
        (Finset.mem_sdiff.mp (hS hi)).2 (Finset.mem_union_left _ hn)⟩
    have hS₂' : S ⊆ S₀ \ O₂ := fun i hi =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hS hi)).1, fun hn =>
        (Finset.mem_sdiff.mp (hS hi)).2 (Finset.mem_union_right _ hn)⟩
    have hpos : 0 ≤ L.I.h ∧ 0 ≤ L.I.d ∧ 0 ≤ L.h' ∧ 0 ≤ L.ℓ := by
      rcases hok.level with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩ <;>
        rw [h₁,h₂,h₃,h₄] <;> simp only [hMark,sch1,scd1,scH,scd,scTau,powScale] <;>
        refine ⟨?_,?_,?_,?_⟩ <;> positivity
    obtain ⟨hh,hd₀,hh',hl⟩ := hpos
    exact h hN₂ F L back Z (Ct*logScale N^mt) _ _ _ c d S₀ S
      (fun i hi => (Finset.mem_sdiff.mp (hS hi)).1) hh hd₀ hh' hl hc hd hLA hLB
      ((le_add_of_nonneg_right hLB.le).trans hsum)
      ((le_add_of_nonneg_left hLA.le).trans hsum) (hS₁ S hS₁') (hS₂ S hS₂')

end ChaosF.Proofs
