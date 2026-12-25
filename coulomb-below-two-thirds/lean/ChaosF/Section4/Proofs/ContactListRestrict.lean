module
public import ChaosF.Section4.Proofs.ContactListRemove
public import ChaosF.Section4.Proofs.ContactOmittedSpeed

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- The contact geometry and row tests pass to a component-closed sublist.
Only missing cardinality and the weighted omitted list have to be paid again. -/
theorem contact_list_restrict {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (δ Λ Λ' : ℝ) (hΛ : Λ≤Λ') (m : ℕ) (S S' : Finset (Fin N)) (hsub : S'⊆S)
    (hS : I.IsContactList E Z δ Λ m S) (hclosed : ∀ i∈S',I.comp Z i⊆S')
    (hmissing : (S'ᶜ.card:ℝ)≤Λ'*I.P) (hq : 0≤charge N)
    (hh : 0≤I.h) (hd : 0<I.d)
    (homit : ∑ j∈S'ᶜ,(1+‖(Z I.a j).2‖+‖(Z I.b j).2‖+I.h⁻¹*∫ u in I.a..I.b,‖(Z u j).2‖)≤Λ'*I.P) :
    I.IsContactList E Z δ Λ' m S' := by
  refine ⟨⟨hclosed,hS.list.avoid.mono_left hsub,fun i hi=>hS.list.bounded i (hsub hi),
    fun i hi u hu=>hS.list.speed i (hsub hi) u hu,hmissing⟩,
    fun i hi u hu back=>hS.error i (hsub hi) u hu back,
    fun back i hi j hij hv=>hS.visit back i (hsub hi) j hij hv,?_,?_,?_,homit⟩
  · intro u hu x
    have h := hS.ball u hu x
    exact ⟨((by exact_mod_cast Finset.card_le_card (filter_subset_filter _ hsub) : (_:ℝ)≤_).trans h.1).trans hΛ,
      fun back=>((by exact_mod_cast Finset.card_le_card (filter_subset_filter _ hsub) : (_:ℝ)≤_).trans (h.2 back)).trans hΛ⟩
  · intro u hu x
    have h := hS.small_ball u hu x
    exact ⟨((by exact_mod_cast Finset.card_le_card (filter_subset_filter _ hsub) : (_:ℝ)≤_).trans h.1).trans hΛ,
      fun back=>((by exact_mod_cast Finset.card_le_card (filter_subset_filter _ hsub) : (_:ℝ)≤_).trans (h.2 back)).trans hΛ⟩
  · intro i hi
    have h := hS.rows i (hsub hi)
    have he := mul_le_mul_of_nonneg_right hΛ (show 0≤I.h*charge N/I.d^3 by positivity)
    exact ⟨h.1.trans he,fun back=>(h.2 back).trans he⟩

/-- Reweight the missing-list term after a component removal using the
global speed test, not a pointwise cap on the omitted velocities. -/
theorem contact_list_remove_weight {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (hZ : E.Solution Z) (ht : I.InTime E.T) (hh : 0<I.h) (hd : 0<I.d)
    (δ Λ Cs M : ℝ) (hΛ : 0≤Λ) (hCs : 0≤Cs) (hM : 0≤M) (m : ℕ) (S D : Finset (Fin N))
    (hS : I.IsContactList E Z δ Λ m S) (hD : (D.card:ℝ)≤M*I.P)
    (hp : likelihoodScale N≤I.P)
    (hFast : ∀ u∈Icc I.a I.b,∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(Z u i).2‖),(1+‖(Z u i).2‖)≤Cs*likelihoodScale N) :
    let Λ' := 3*((1+logScale N^2)*(Λ+(m:ℝ)*M)+Cs)
    ∃ S' : Finset (Fin N),S'⊆S ∧ Disjoint S' D ∧ I.IsContactList E Z δ Λ' m S' := by
  intro Λ'
  obtain ⟨S',hsub,hdisj,hcard,hclose⟩ := contact_list_remove I Z S D m hS.list.closed hS.list.bounded
  have hP : 0≤I.P := (by unfold likelihoodScale; positivity : 0≤likelihoodScale N).trans hp
  have hcard' : (S'ᶜ.card:ℝ)≤(Λ+(m:ℝ)*M)*I.P :=
    (by exact_mod_cast hcard : (S'ᶜ.card:ℝ)≤Sᶜ.card+(m:ℝ)*D.card).trans
      ((add_le_add hS.list.missing (mul_le_mul_of_nonneg_left hD (by positivity))).trans_eq (by ring))
  have hΛ' : Λ≤Λ' := by
    unfold Λ'
    nlinarith [mul_nonneg (sq_nonneg (logScale N)) (show 0≤Λ+(m:ℝ)*M by positivity),mul_nonneg (show 0≤(m:ℝ) by positivity) hM]
  have hCont (i : Fin N) : ContinuousOn (fun u=>(Z u i).2) (Icc I.a I.b) :=
    (continuous_snd.comp ((continuous_apply i).comp (continuous_iff_continuousAt.mpr fun t=>(hZ.2 t).continuousAt))).continuousOn
  have homit : ∑ j∈S'ᶜ,(1+‖(Z I.a j).2‖+‖(Z I.b j).2‖+I.h⁻¹*∫ u in I.a..I.b,‖(Z u j).2‖)≤Λ'*I.P := (contact_omitted_speed_integral Z S'ᶜ I.a I.b I.h Cs ht.order ht.length hh hCont hFast).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hcard' (by positivity)) (mul_le_mul_of_nonneg_left hp hCs)) (by norm_num)).trans_eq (by unfold Λ'; ring))
  have hmissing : (S'ᶜ.card:ℝ)≤Λ'*I.P := by
    refine hcard'.trans ?_
    apply mul_le_mul_of_nonneg_right _ hP
    unfold Λ'
    nlinarith [mul_nonneg (sq_nonneg (logScale N)) (show 0≤Λ+(m:ℝ)*M by positivity)]
  exact ⟨S',hsub,hdisj,contact_list_restrict I E Z δ Λ Λ' hΛ' m S S' hsub hS hclose hmissing
    (by unfold charge; positivity) hh.le hd homit⟩
end ChaosF.Proofs
