module
public import ChaosF.Section4.Proofs.ContactListRows
public import ChaosF.Section4.Proofs.MissContinuous

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Apply the omitted-column test on all three arrays and discard whole
components, while the source rows from the previous retained set remain
bounded after the extra deletions. -/
theorem contact_list_rows_refine {N : ℕ} (I : Step N) (Z : ℝ → Config N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (hZ : E.Solution Z) (ht : I.InTime E.T)
    (hh : 0<I.h) (hd : 0<I.d) (hq : 0≤charge N) (B : ℝ) (hB : 0<B)
    (S : Finset (Fin N)) (m : ℕ)
    (hclosed : ∀ i∈S,I.comp Z i⊆S) (hsize : ∀ i∈S,(I.comp Z i).card ≤ m)
    (hPhys : ∀ u∈Icc I.a I.b,∀ x,∑ j∈S,contactRowKernel (charge N) I.d x (Z u j).1≤B)
    (hRef : ∀ back,∀ u∈Icc I.a I.b,∀ x,∑ j∈S,contactRowKernel (charge N) I.d x (I.ref E Z back u j).1≤B) :
    ∃ S' : Finset (Fin N),S'⊆S ∧ (S'ᶜ.card:ℝ)≤(1+3*(m:ℝ))*(Sᶜ.card:ℝ) ∧
      (∀ i∈S',I.comp Z i⊆S') ∧
      (∀ i∈S',(∫ u in I.a..I.b,∑ k∈Finset.univ.erase i,contactRowKernel (charge N) I.d (Z u i).1 (Z u k).1)≤2*I.h*B ∧
        ∀ back,(∫ u in I.a..I.b,∑ k∈Finset.univ.erase i,contactRowKernel (charge N) I.d (I.ref E Z back u i).1 (I.ref E Z back u k).1)≤2*I.h*B) := by
  have hcP (i : Fin N) : ContinuousOn (fun u=>(Z u i).1) (Icc I.a I.b) := by
    exact (continuous_fst.comp ((continuous_apply i).comp (continuous_iff_continuousAt.mpr fun t=>(hZ.2 t).continuousAt))).continuousOn
  have hcR (back : Bool) (i : Fin N) : ContinuousOn (fun u=>(I.ref E Z back u i).1) (Icc I.a I.b) := by
    intro u hu
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (hE.flow.deriv (I.from' back) (miss_padded hE ht (miss_from_mem ht back)) u (miss_padded hE ht hu) (Z (I.from' back) i))).continuousAt.continuousWithinAt
  obtain ⟨D₀,hD₀,hc₀,hrow₀⟩ := contact_omitted_row_test S I.a I.b I.h (charge N) I.d B ht.order ht.length hh hq hd hB
    (fun u i=>(Z u i).1) hcP hPhys
  obtain ⟨D₁,hD₁,hc₁,hrow₁⟩ := contact_omitted_row_test S I.a I.b I.h (charge N) I.d B ht.order ht.length hh hq hd hB
    (fun u i=>(I.ref E Z false u i).1) (hcR false) (hRef false)
  obtain ⟨D₂,hD₂,hc₂,hrow₂⟩ := contact_omitted_row_test S I.a I.b I.h (charge N) I.d B ht.order ht.length hh hq hd hB
    (fun u i=>(I.ref E Z true u i).1) (hcR true) (hRef true)
  let D := D₀∪D₁∪D₂
  have hD : D.card≤3*Sᶜ.card := by
    have h := ((Finset.card_union_le (D₀∪D₁) D₂).trans (Nat.add_le_add_right (Finset.card_union_le D₀ D₁) _))
    change D.card≤D₀.card+D₁.card+D₂.card at h
    omega
  obtain ⟨S',hS',hdisj,hcard,hclose⟩ := contact_list_remove I Z S D m hclosed hsize
  refine ⟨S',hS',?_,hclose,?_⟩
  · have hcard' : (S'ᶜ.card:ℝ)≤Sᶜ.card+(m:ℝ)*D.card := by exact_mod_cast hcard
    exact hcard'.trans ((add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hD : (D.card:ℝ)≤3*(Sᶜ.card:ℝ)) (by positivity : 0≤(m:ℝ))) _).trans_eq (by ring))
  · intro i hi
    have hNot : i∉D := Finset.disjoint_left.mp hdisj hi
    have hn₀ : i∉D₀ := fun hi=>hNot (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
    have hn₁ : i∉D₁ := fun hi=>hNot (Finset.mem_union_left _ (Finset.mem_union_right _ hi))
    have hn₂ : i∉D₂ := fun hi=>hNot (Finset.mem_union_right _ hi)
    refine ⟨hrow₀ i (hS' hi) hn₀,?_⟩
    intro back; cases back
    · exact hrow₁ i (hS' hi) hn₁
    · exact hrow₂ i (hS' hi) hn₂
end ChaosF.Proofs
