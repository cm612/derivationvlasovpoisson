module
public import ChaosF.Section6.Proofs.PairCapWork
public import ChaosF.Section6.Proofs.PairCapScales
public import ChaosF.Section6.Proofs.PairCapAssembly

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open scoped RealInnerProductSpace
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem cap_mult_unit {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (hP : F.P.Ok) (i j : Fin N) :
    F.mult s Z i j ∈ Icc (0 : ℝ) 1 := by
  unfold Pred.mult
  exact ⟨Finset.prod_nonneg (fun k _ => mul_nonneg (hP.χ.range _).1 (hP.χ.range _).1),
    Finset.prod_le_one₀ (fun k _ => mul_nonneg (hP.χ.range _).1 (hP.χ.range _).1)
      (fun k _ => mul_le_one₀ (hP.χ.range _).2 (hP.χ.range _).1 (hP.χ.range _).2)⟩

theorem cap_erase_comm {N : ℕ} (i j : Fin N) :
    (Finset.univ.erase i).erase j = (Finset.univ.erase j).erase i := by
  ext k
  simp only [Finset.mem_erase,Finset.mem_univ,and_true]
  tauto

theorem cap_mult_symm {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) :
    F.mult s Z i j = F.mult s Z j i := by
  unfold Pred.mult
  rw [cap_erase_comm i j]
  apply Finset.prod_congr rfl
  intro k hk
  exact mul_comm _ _

theorem cap_mark_symm {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (Em : ℝ → ℝ) (i j : Fin N) :
    F.mark s Z Em i j = F.mark s Z Em j i := by
  unfold Pred.mark
  rw [cap_erase_comm i j]
  apply Finset.prod_congr rfl
  intro k hk
  exact mul_comm _ _

theorem cap_work_symm {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) {Bs : ℕ → ℝ}
    (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt) (J : Set ℝ) (i j : Fin N) :
    F.work s Z J i j = F.work s Z J j i := by
  have hd (t : ℝ) : (F.dz s Z j i t).1 = -(F.dz s Z i j t).1 := by
    simp only [Pred.dz,Prod.fst_sub,neg_sub]
  have hc (t : ℝ) : F.coef s Z j i t = -F.coef s Z i j t := by
    unfold Pred.coef
    have hv : ‖(F.rel s Z j i F.α).2‖ = ‖(F.rel s Z i j F.α).2‖ := by
      simp only [Pred.rel,Prod.snd_sub]
      exact norm_sub_rev _ _
    rw [hv,←smul_neg,neg_sub]
  unfold Pred.work Pred.workAt
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by
    change inner ℝ (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t) =
      inner ℝ (fineK F.E F.Kt N (F.dz s Z j i t).1) (F.coef s Z j i t)
    rw [hd,hc,cap_fine_odd hsm,inner_neg_left,inner_neg_right,neg_neg])

theorem pair_cap_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Z : Config N) (Em : ℝ → ℝ), (∀ t, Em t ∈ Icc (0 : ℝ) 1) →
      ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ Q : Finset (Fin N), let S := F.canon s Z A m₁
        ∑ i ∈ S ∩ Q, ∑ j ∈ S.erase i, |F.mult s Z i j * F.mark s Z Em i j * F.work s Z (Icc t₁ t₂) i j| ≤ C * Q.card * sStar2 F.E N ∧
        |F.Pi s Z Em (Icc t₁ t₂) S - F.Pi s Z Em (Icc t₁ t₂) (S \ Q)| ≤ C * Q.card * sStar2 F.E N := by
  classical
  let C₀ := 32*max 1 Cf*(2+max 0 (Bs 0))
  let C := (m₁+1 : ℝ)*C₀
  have hC₀ : 0 < C₀ := by unfold C₀; positivity
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨N₀,hsc⟩ := cap_scales Cf
  refine ⟨C,hC,N₀,?_⟩
  intro F N s hN h Z Em hEm t₁ t₂ ht₁ ht₁₂ ht₂ Q S
  obtain ⟨he,hρ,hR,hτ,hb,heρ,hρR,hs,hspace⟩ := hsc N hN F.E.β h.env.beta
  have hprof : F.P.Ok := h.prof ▸ hP
  let w := fun i j => F.mult s Z i j * F.mark s Z Em i j * F.work s Z (Icc t₁ t₂) i j
  have hsym (i j : Fin N) : w i j = w j i := by
    unfold w
    rw [cap_mult_symm s Z i j,cap_mark_symm s Z Em i j,cap_work_symm s Z h.ok.smoothed _ i j]
  have hss : 0 ≤ sStar2 F.E N := by unfold sStar2 charge; exact div_nonneg (by positivity) he.le
  have hbound (i j : Fin N) : |w i j| ≤ C₀*sStar2 F.E N := by
    have hm := cap_mult_unit s Z hprof i j
    have hd := pi_mark_unit s Z hprof Em hEm i j
    unfold w
    rw [abs_mul,abs_mul,abs_of_nonneg hm.1,abs_of_nonneg hd.1]
    calc
      _ ≤ |F.work s Z (Icc t₁ t₂) i j| :=
        mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ hm.2 hd.1 hd.2)
      _ ≤ _ := cap_work_abs s Z P Bs T pad Cf cf h hprof i j he heρ hρR hs hspace t₁ t₂ ht₁ ht₁₂ ht₂
  have hcount (i : Fin N) (hi : i ∈ S) :
      ((S.erase i).filter (fun j => w i j ≠ 0)).card ≤ m₁ := by
    have hsub : (S.erase i).filter (fun j => w i j ≠ 0) ⊆ F.ccomp s Z A i := by
      intro j hj
      obtain ⟨hj,hwn⟩ := Finset.mem_filter.mp hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hwork : F.work s Z (Icc t₁ t₂) i j ≠ 0 := by
        intro hh
        apply hwn
        simp [w,hh]
      have hvisit := cap_work_support s Z P Bs T pad Cf cf A hA h i j he heρ hρR t₁ t₂ ht₁ ht₂ hwork
      have hadj : (F.cgraph s Z A).Adj i j := by
        unfold Pred.cgraph
        exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hij,Or.inl hvisit⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj.reachable⟩
    have hc : (F.ccomp s Z A i).card ≤ m₁ := (Finset.mem_filter.mp hi).2.1
    exact (Finset.card_le_card hsub).trans hc
  have hrow := pi_deleted_rows S Q w m₁ (C₀*sStar2 F.E N) (mul_nonneg hC₀.le hss) hcount
      (fun i _ j _ => hbound i j)
  have hr : ∑ i ∈ S ∩ Q, ∑ j ∈ S.erase i, |w i j| ≤ C * Q.card * sStar2 F.E N := by
    refine hrow.trans ?_
    unfold C
    have hq : 0 ≤ (Q.card : ℝ) := by positivity
    nlinarith [mul_nonneg (mul_nonneg hC₀.le hq) hss]
  refine ⟨hr,?_⟩
  exact (pi_remove_pair_bound S Q w hsym).trans hr

end ChaosF.Proofs
