module
public import RepulsiveChaos.Restart.Rest.Coefficient.ExteriorTest
public import RepulsiveChaos.Restart.Rest.Coefficient.EncounterTest
public import RepulsiveChaos.Step.Rest.InternalBudget

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Deterministic whole-path split of a clipped coefficient. Exterior sources
stay below the clipping threshold. All the local terms are bounded by
their capped prices, irrespective of the retained-centre list. -/
theorem coefficient_row_split {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound d : ℝ)
    (hell : 0≤ell) (hb : 0≤bound)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (Z : Config N)
    (J : Finset (Fin N)) (i : Fin N)
    (hExt : ∀ j∈J.filter (fun j=>j≠i ∧ j∉localSet d φ a b Z i),
      clipImpulse ell bound (impulseAtEnd δ σ N back f φ a b (Z i) (Z j))=
        (impulseAtEnd δ σ N back f φ a b (Z i) (Z j),0)) :
    ‖coefficient δ σ back ell bound f φ a b Z J i‖≤
      ‖∑ j∈J.filter (fun j=>j≠i ∧ j∉localSet d φ a b Z i),impulseAtEnd δ σ N back f φ a b (Z i) (Z j)‖+
        ∑ j∈localSet d φ a b Z i,min ‖impulseAtEnd δ σ N back f φ a b (Z i) (Z j)‖ (ell+2*bound) := by
  let L := localSet d φ a b Z i
  let J₀ := J.filter (fun j=>j≠i)
  let Je := J.filter (fun j=>j≠i ∧ j∉L)
  let Jl := J₀∩L
  let A := fun j=>impulseAtEnd δ σ N back f φ a b (Z i) (Z j)
  let W := fun j=>clipImpulse ell bound (A j)
  have hep : J₀\Jl=Je := by ext j;simp [J₀,Jl,Je,Finset.mem_sdiff,and_assoc]
  have hsplit : (∑ j∈Je,W j)+(∑ j∈Jl,W j)=coefficient δ σ back ell bound f φ a b Z J i := by
    rw [← hep,Finset.sum_sdiff Finset.inter_subset_left]
    rfl
  have hsum : (∑ j∈Je,W j)=((∑ j∈Je,A j),0) := by
    rw [Finset.sum_congr rfl hExt]
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,A,Je,L]
  rw [← hsplit,hsum]
  refine (norm_add_le _ _).trans ?_
  rw [Prod.norm_def,Real.norm_eq_abs,abs_zero,max_eq_left (norm_nonneg _)]
  apply add_le_add le_rfl
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j _=>(clip_bounds ell bound hell hb (A j)).1).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun j _ _=>le_min (norm_nonneg _) (by positivity))

theorem coefficient_row_square {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound d : ℝ)
    (hell : 0≤ell) (hell1 : ell≤1) (hb : 0≤bound)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (Z : Config N)
    (J : Finset (Fin N)) (i : Fin N)
    (hExt : ∀ j∈J.filter (fun j=>j≠i ∧ j∉localSet d φ a b Z i),
      clipImpulse ell bound (impulseAtEnd δ σ N back f φ a b (Z i) (Z j))=
        (impulseAtEnd δ σ N back f φ a b (Z i) (Z j),0)) :
    ‖coefficient δ σ back ell bound f φ a b Z J i‖^2≤
      2*‖∑ j∈J.filter (fun j=>j≠i ∧ j∉localSet d φ a b Z i),impulseAtEnd δ σ N back f φ a b (Z i) (Z j)‖^2+
      2*((localSet d φ a b Z i).card:ℝ)*(∑ j∈localSet d φ a b Z i,
        (min ‖impulseAtEnd δ σ N back f φ a b (Z i) (Z j)‖ (1+2*bound))^2) := by
  let F := ‖∑ j∈J.filter (fun j=>j≠i ∧ j∉localSet d φ a b Z i),impulseAtEnd δ σ N back f φ a b (Z i) (Z j)‖
  let L := localSet d φ a b Z i
  let W := fun j=>min ‖impulseAtEnd δ σ N back f φ a b (Z i) (Z j)‖ (ell+2*bound)
  let V := fun j=>min ‖impulseAtEnd δ σ N back f φ a b (Z i) (Z j)‖ (1+2*bound)
  have h := coefficient_row_split δ σ back ell bound d hell hb f φ a b Z J i hExt
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  change ‖coefficient δ σ back ell bound f φ a b Z J i‖^2≤2*F^2+2*(L.card:ℝ)*(∑ j∈L,(V j)^2)
  refine h1.trans ?_
  have hs : (∑ j∈L,W j)^2≤(L.card:ℝ)*(∑ j∈L,(V j)^2) := by
    refine (sq_sum_le_card_mul_sum_sq (s:=L) (f:=W)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun j _=>pow_le_pow_left₀ (le_min (norm_nonneg _) (by positivity)) (min_le_min le_rfl (by linarith)) 2
  change (F+(∑ j∈L,W j))^2≤_
  nlinarith only [hs,sq_nonneg (F-(∑ j∈L,W j))]

theorem card_loss_inter {N : ℕ} (S U : Finset (Fin N)) :
    (N-(S∩U).card:ℕ)≤(N-S.card)+(N-U.card) := by
  have h := Finset.card_union_add_card_inter S U
  have h1 : S.card≤N := by simpa using S.card_le_univ
  have h2 : U.card≤N := by simpa using U.card_le_univ
  have h3 : (S∪U).card≤N := by simpa using (S∪U).card_le_univ
  omega

end RepulsiveChaos.RestartRest
