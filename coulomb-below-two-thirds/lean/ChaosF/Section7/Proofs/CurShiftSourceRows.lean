module
public import ChaosF.Section7.Proofs.CurShiftShellSparse
public import ChaosF.Section7.Proofs.CurShiftDegrees

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

/-- The near-impulse support has step-list row and column degree.
All possible third labels are tested, including omitted receivers. -/
theorem cur_near_source_rows {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N) (hr : 0<rCur L)
    (hεr : F.E.ε N≤rCur L/16) (hRr : scRf N≤rCur L/16) (hrd : rCur L<dPlus L.I.h N)
    (Z : Config N) (S₀ S : Finset (Fin N)) (hS : S⊆S₀)
    (hS₀ : L.I.Prices F.E false Λ S₀ Z)
    (hsep : ∀ i∈S,∀ k,k∉S₀→∀ u∈Icc L.I.a L.I.b,dPlus L.I.h N≤‖(F.rel L.I.a Z i k u).1‖) :
    let Q := fun i j=>0<curRow N S (curNearImp F L χ Z) i j
    (∀ i,((Finset.univ.filter (Q i)).card:ℝ)≤max 0 Λ) ∧
    ∀ j,((Finset.univ.filter (fun i=>Q i j)).card:ℝ)≤max 0 Λ := by
  intro Q
  apply cur_price_degree L F.E Λ S₀ Z hS₀ Q
  intro i j h
  unfold Q curRow at h
  split_ifs at h with hij
  · obtain ⟨hj,hnear⟩ := cur_shift_near_source L P Bs T pad Cf cf hF χ hχ hε hr hεr hRr hrd
      Z S₀ S hS i j hij.1 hsep h
    exact ⟨hij.2,hS hij.1,hj,hnear⟩
  · exact (lt_irrefl _ h).elim

noncomputable def curBadSource {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) : ℝ :=
  if 1≤gz 2 N*F.Lrow s Z i j then 1 else 0

theorem cur_bad_source_nonneg {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) :
    0≤curBadSource (F:=F) s Z i j := by unfold curBadSource; split_ifs <;> norm_num

/-- The capped coarse rows and columns also count every bad
multiplier source, with a universal factor 1000. -/
theorem cur_bad_source_rows {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf A Λ : ℝ) (hF : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hf : 4*scRf N≤2*scYf N) (hy : 4*scRf N≤2*scYv N) (hu : 4*scRf N≤2*scUv N)
    (S S' : Finset (Fin N)) (hS : F.Coarse s Z A Λ S) (hsub : S'⊆S) :
    let Q := fun i j=>0<curRow N S' (curBadSource (F:=F) s Z) i j
    (∀ i,((Finset.univ.filter (Q i)).card:ℝ)≤1000*max 0 Λ) ∧
    ∀ j,((Finset.univ.filter (fun i=>Q i j)).card:ℝ)≤1000*max 0 Λ := by
  intro Q
  obtain ⟨hr,hc⟩ := cur_shift_mult_rows s Z P Bs T pad Cf cf A Λ hF hP hexp hf hy hu S hS
  have hr' (i : Fin N) (hi : i∈S') : ∑ k∈Finset.univ.erase i,curBadSource (F:=F) s Z i k≤1000*max 0 Λ :=
    (hr i (hsub hi)).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  have hc' (k : Fin N) : ∑ i∈S'.erase k,curBadSource (F:=F) s Z i k≤1000*max 0 Λ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ hsub) (fun i _ _=>cur_bad_source_nonneg s Z i k)).trans ?_
    exact (hc k).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  obtain ⟨H₁,H₂⟩ := cur_row_sum S' (curBadSource (F:=F) s Z) (1000*max 0 Λ) (by positivity) hr' hc'
  have he (i j : Fin N) : (if Q i j then (1:ℝ) else 0)=curRow N S' (curBadSource (F:=F) s Z) i j := by
    unfold Q curRow curBadSource
    split_ifs <;> norm_num at *
  have hcnt (R : Fin N→Prop) : ((Finset.univ.filter R).card:ℝ)=∑ i,if R i then (1:ℝ) else 0 := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact ⟨fun i=>by rw [hcnt]; simp_rw [he]; exact H₁ i,fun j=>by rw [hcnt]; simp_rw [he]; exact H₂ j⟩

end ChaosF.Proofs
