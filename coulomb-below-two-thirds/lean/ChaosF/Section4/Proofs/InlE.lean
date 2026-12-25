module
public import ChaosF.Section4.Proofs.InlA
public import ChaosF.Section4.Proofs.InlB
public import ChaosF.Section4.Proofs.ContactListRemove

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
/-- The target list and `S:missplus`: the omitted sources outside `J0` cost `Cs δ h Λ0` each, the others are kept as they are. -/
theorem inl_targets {N : ℕ} (I : Step N) (E : Env) (ht : I.InTime E.T) (hhI0 : 0<I.h) (hdI0 : 0<I.d) (χ : ℝ → ℝ)
    (Z : ℝ → Config N) (m₁ : ℕ) (S0 J0 : Finset (Fin N))
    (D3 : Bool → Finset (Fin N)) (δ Λ0 Λ2 Cs : ℝ) (hΛ00 : 0≤Λ0) (hΛ21 : 1≤Λ2) (hCs : 0≤Cs) (hδ0 : 0≤δ) (hP0 : 0≤I.P)
    (hS0 : I.IsContactList E Z δ Λ2 m₁ S0) (hS0J0 : Disjoint S0 J0) (hJJ0 : I.J⊆J0) (hD3 : ∀ back, D3 back⊆J0)
    (hCap : ∀ back i, ∑ l∈(D3 back)ᶜ.erase i, min 1 (I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) l))≤Λ0)
    (hdeg : ∀ back : Bool, ∀ i∈S0, (((S0.erase i).filter fun j => I.near E back (Z (I.from' back) i) (Z (I.from' back) j)).card:ℝ)≤Λ2)
    (hErr : ∀ i∉I.J, ∀ u∈Icc I.a I.b, ∀ back, ‖(Z u i).1-(I.ref E Z back u i).1‖≤δ)
    (hSec : ∀ back : Bool, ∀ i l : Fin N, (∀ u∈Icc I.a I.b,‖(Z u i).1-(I.ref E Z back u i).1‖≤δ) → (∀ u∈Icc I.a I.b,‖(Z u l).1-(I.ref E Z back u l).1‖≤δ) →
      I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i l≤Cs*δ*∫ u in I.a..I.b,charge N/max I.d ‖(I.ref E Z back u i).1-(I.ref E Z back u l).1‖^3) :
    ∃ S⊆S0, (∀ i∈S, I.comp Z i⊆S) ∧ (Sᶜ.card:ℝ)≤(Λ2+(m₁:ℝ)*(6*Λ0*Λ2*Λ2))*I.P ∧
      ∀ back, ∑ i∈S0.filter (fun i => i∈S ∨ ∃ j∈S, i≠j ∧ I.near E back (Z (I.from' back) i) (Z (I.from' back) j)),
        I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S0 i≤
          (Λ2*I.P)*(Cs*δ*I.h*Λ0)+∑ i∈S0,∑ l∈J0,I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i l := by
  classical
  have hq : 0≤charge N := by unfold charge; positivity
  set Kout := outForce χ E.ζ (E.ε N) I.d with hKout
  have hfd0 (back : Bool) (i k : Fin N) : 0≤I.fdiff E Z Kout back i k :=
    intervalIntegral.integral_nonneg ht.order (fun u _=>mul_nonneg hq (norm_nonneg _))
  have hmiss0 (back : Bool) (S : Finset (Fin N)) (i : Fin N) : 0≤I.miss E Z Kout back S i :=
    sum_nonneg (fun k _=>hfd0 back i k)
  have hnotJ0 (i : Fin N) (hi : i∈S0) : i∉J0 := Finset.disjoint_left.mp hS0J0 hi
  have hsubD (back : Bool) : S0⊆(D3 back)ᶜ := fun i hi=>Finset.mem_compl.mpr (fun h=>hnotJ0 i hi (hD3 back h))
  -- the targets
  let O := S0ᶜ\J0
  let W := S0.filter (fun i=>∃ back : Bool,∃ l∈O,1<I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) l))
  let V := W∪S0.filter (fun j=>∃ back : Bool,∃ i∈W,j≠i ∧ I.near E back (Z (I.from' back) i) (Z (I.from' back) j))
  have hB0' (back : Bool) (z z' : Phase) : 0≤I.Bker E back I.d z z' :=
    mul_nonneg (div_nonneg hq hhI0.le) (intervalIntegral.integral_nonneg ht.order
      (fun u _=>inv_nonneg.mpr (pow_nonneg (hdI0.le.trans (le_max_left _ _)) 3)))
  have hOJ0 (l : Fin N) (hl : l∈O) : l∉J0 := (mem_sdiff.mp hl).2
  have hcol (back : Bool) (l : Fin N) (hl : l∈O) (X : Finset (Fin N)) (hX : X⊆S0) :
      ∑ i∈X,min 1 (I.Bker E back I.d (Z (I.from' back) l) (Z (I.from' back) i))≤Λ0 := by
    refine le_trans ?_ (hCap back l)
    refine sum_le_sum_of_subset_of_nonneg (fun i hi=>mem_erase.mpr ⟨?_,hsubD back (hX hi)⟩)
      (fun i _ _=>le_min zero_le_one (hB0' back _ _))
    rintro rfl
    exact (Finset.mem_compl.mp (mem_sdiff.mp hl).1) (hX hi)
  have hOcard : (O.card:ℝ)≤Λ2*I.P :=
    (by exact_mod_cast Finset.card_le_card sdiff_subset : (O.card:ℝ)≤S0ᶜ.card).trans hS0.list.missing
  have hWcard : (W.card:ℝ)≤2*Λ0*(Λ2*I.P) := by
    have h1 : W⊆univ.biUnion (fun back : Bool=>O.biUnion (fun l=>
        S0.filter (fun i=>1<I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) l)))) := by
      intro i hi
      obtain ⟨hiS,back,l,hl,h⟩ := mem_filter.mp hi
      exact mem_biUnion.mpr ⟨back,Finset.mem_univ _,mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨hiS,h⟩⟩⟩
    have h2 (back : Bool) (l : Fin N) (hl : l∈O) :
        ((S0.filter (fun i=>1<I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) l))).card:ℝ)≤Λ0 := by
      refine le_trans (le_of_eq ?_) (hcol back l hl _ (filter_subset (fun i=>1<I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) l)) S0))
      rw [card_eq_sum_ones,Nat.cast_sum]
      refine sum_congr rfl (fun i hi=>?_)
      have h := (mem_filter.mp hi).2
      rw [inl_Bker_symm] at h
      rw [min_eq_left h.le,Nat.cast_one]
    have h3 (back : Bool) : ((O.biUnion (fun l=>
        S0.filter (fun i=>1<I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) l)))).card:ℝ)≤Λ0*(Λ2*I.P) := by
      refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
      rw [Nat.cast_sum]
      refine (sum_le_sum (h2 back)).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hOcard hΛ00
    have h4 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
    rw [Fintype.sum_bool] at h4
    have h5 := Nat.cast_le (α:=ℝ) |>.mpr h4
    rw [Nat.cast_add] at h5
    linear_combination h5+h3 true+h3 false
  have hVcard : (V.card:ℝ)≤(W.card:ℝ)*(3*Λ2) := by
    have h1 : V⊆W∪univ.biUnion (fun back : Bool=>W.biUnion (fun i=>
        (S0.erase i).filter (fun j=>I.near E back (Z (I.from' back) i) (Z (I.from' back) j)))) := by
      refine union_subset_union subset_rfl (fun j hj=>?_)
      obtain ⟨hjS,back,i,hi,hne,h⟩ := mem_filter.mp hj
      exact mem_biUnion.mpr ⟨back,Finset.mem_univ _,mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hjS⟩,h⟩⟩⟩
    have h3 (back : Bool) : ((W.biUnion (fun i=>
        (S0.erase i).filter (fun j=>I.near E back (Z (I.from' back) i) (Z (I.from' back) j)))).card:ℝ)≤(W.card:ℝ)*Λ2 := by
      refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
      rw [Nat.cast_sum]
      refine (sum_le_sum (fun i hi=>hdeg back i (mem_filter.mp hi).1)).trans ?_
      rw [sum_const,nsmul_eq_mul]
    have h4 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    rw [Fintype.sum_bool] at h4
    have h5 := Nat.cast_le (α:=ℝ) |>.mpr h4
    rw [Nat.cast_add,Nat.cast_add] at h5
    have h6 := mul_le_mul_of_nonneg_left hΛ21 (Nat.cast_nonneg (α:=ℝ) W.card)
    linear_combination h5+h3 true+h3 false+h6
  obtain ⟨S,hSS0,hSV,hScard,hSclosed⟩ := contact_list_remove I Z S0 V m₁ hS0.list.closed hS0.list.bounded
  refine ⟨S,hSS0,hSclosed,?_,fun back=>?_⟩
  · have h1 : (Sᶜ.card:ℝ)≤S0ᶜ.card+(m₁:ℝ)*V.card := by exact_mod_cast hScard
    have h2 : (V.card:ℝ)≤(2*Λ0*(Λ2*I.P))*(3*Λ2) :=
      hVcard.trans (mul_le_mul_of_nonneg_right hWcard (by linarith))
    have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) m₁)
    linear_combination h1+hS0.list.missing+this
  · have hsub : S0.filter (fun i => i∈S ∨ ∃ j∈S, i≠j ∧ I.near E back (Z (I.from' back) i) (Z (I.from' back) j))⊆S0\W := by
      intro i hi
      obtain ⟨hiS,h⟩ := mem_filter.mp hi
      refine mem_sdiff.mpr ⟨hiS,fun hW=>?_⟩
      rcases h with h|⟨j,hj,hne,hn⟩
      · exact Finset.disjoint_left.mp hSV h (mem_union_left _ hW)
      · exact Finset.disjoint_left.mp hSV hj (mem_union_right _ (mem_filter.mpr ⟨hSS0 hj,back,i,hW,hne.symm,hn⟩))
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>hmiss0 back S0 i)).trans ?_
    have hJS : J0⊆S0ᶜ := fun x hx=>Finset.mem_compl.mpr (fun h=>hnotJ0 x h hx)
    have hsplit : ∑ i∈S0\W,I.miss E Z Kout back S0 i=
        (∑ i∈S0\W,∑ l∈O,I.fdiff E Z Kout back i l)+∑ i∈S0\W,∑ l∈J0,I.fdiff E Z Kout back i l := by
      rw [←sum_add_distrib]
      refine sum_congr rfl (fun i hi=>?_)
      unfold Step.miss
      rw [erase_eq_of_notMem (show i∉S0ᶜ by simpa using (mem_sdiff.mp hi).1)]
      exact (sum_sdiff hJS).symm
    rw [hsplit]
    have h1 (l : Fin N) (hl : l∈O) : ∑ i∈S0\W,I.fdiff E Z Kout back i l≤Cs*δ*I.h*Λ0 := by
      have h2 (i : Fin N) (hi : i∈S0\W) : I.fdiff E Z Kout back i l≤
          Cs*δ*I.h*min 1 (I.Bker E back I.d (Z (I.from' back) l) (Z (I.from' back) i)) := by
        obtain ⟨hiS,hiW⟩ := mem_sdiff.mp hi
        have h := hSec back i l
          (fun u hu=>hErr i (Finset.disjoint_left.mp hS0.list.avoid hiS) u hu back)
          (fun u hu=>hErr l (fun h=>hOJ0 l hl (hJJ0 h)) u hu back)
        rw [inl_h_Bker I E hhI0.ne' Z back i l] at h
        have h1 : I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) l)≤1 := by
          by_contra hc
          exact hiW (mem_filter.mpr ⟨hiS,back,l,hl,not_le.mp hc⟩)
        rw [inl_Bker_symm] at h h1
        rw [min_eq_right h1]
        exact h.trans_eq (by ring)
      refine (sum_le_sum h2).trans ?_
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (hcol back l hl _ sdiff_subset) (mul_nonneg (mul_nonneg hCs hδ0) hhI0.le)
    have hfar : ∑ i∈S0\W,∑ l∈O,I.fdiff E Z Kout back i l≤(Λ2*I.P)*(Cs*δ*I.h*Λ0) := by
      rw [sum_comm]
      refine (sum_le_sum h1).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hOcard (mul_nonneg (mul_nonneg (mul_nonneg hCs hδ0) hhI0.le) hΛ00)
    exact add_le_add hfar (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _=>sum_nonneg fun l _=>hfd0 back i l))
end ChaosF.Proofs
