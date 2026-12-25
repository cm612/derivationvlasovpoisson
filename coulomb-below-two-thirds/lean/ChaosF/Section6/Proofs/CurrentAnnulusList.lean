module
public import ChaosF.Section7.OuterDefs
public import ChaosF.Section4.Proofs.ContactListRemove

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S4 ChaosF.S7

/-- Discard receivers of the frozen list which see an omitted source
at distance below dPlus. The estimate pays for the *weighted* missing
sources from IsContactList.omitted, not the number of all neighbours. -/
theorem current_annulus_list {N : ℕ} (I : Step N) (E : Env) (Z : ℝ→Config N)
    (χ : ℝ→ℝ) (c Λ Λa : ℝ) (m : ℕ) (S₀ : Finset (Fin N))
    (hList : StepList I E χ Z c Λ m S₀) (hh : 0<I.h) (ht : I.a≤I.b)
    (hΛa : 0≤Λa) (hp : likelihoodScale N≤I.P)
    (hAnn : ∀ D : Finset (Fin N),
      ((Dᶜ.filter fun i=>∃ k∈D,∃ u∈Icc I.a I.b,
        ‖(I.path E false u (Z I.a i)).1-(I.path E false u (Z I.a k)).1‖ < dPlus I.h N).card:ℝ)≤
        Λa*(likelihoodScale N+∑ k∈D,(1+‖(Z I.a k).2‖))) :
    ∃ R⊆S₀, (Rᶜ.card:ℝ)≤(Λ+Λa*(1+Λ))*I.P ∧
      (∀ i∈R,∀ k,k∉S₀→∀ u∈Icc I.a I.b,
        dPlus I.h N≤‖(I.ref E Z false u i).1-(I.ref E Z false u k).1‖) := by
  let O := S₀.filter fun i => ∃ k∈S₀ᶜ,∃ u∈Icc I.a I.b,
    ‖(I.path E false u (Z I.a i)).1-(I.path E false u (Z I.a k)).1‖ < dPlus I.h N
  let R := S₀\O
  have hsum : ∑ k∈S₀ᶜ,(1+‖(Z I.a k).2‖)≤Λ*I.P := by
    refine (sum_le_sum (fun k _=>?_)).trans hList.contact.omitted
    have hin : 0≤∫ u in I.a..I.b,‖(Z u k).2‖ := intervalIntegral.integral_nonneg ht (fun _ _=>norm_nonneg _)
    linarith [norm_nonneg (Z I.b k).2,mul_nonneg (inv_nonneg.mpr hh.le) hin]
  have hO : (O.card:ℝ)≤Λa*(1+Λ)*I.P := by
    have h := hAnn S₀ᶜ
    rw [compl_compl] at h
    change (O.card:ℝ)≤Λa*(likelihoodScale N+∑ k∈S₀ᶜ,(1+‖(Z I.a k).2‖)) at h
    exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add hp hsum) hΛa).trans_eq (by ring))
  have hRC : Rᶜ⊆S₀ᶜ∪O := by
    intro i hi
    simp only [R,Finset.mem_compl,Finset.mem_sdiff,not_and_or,not_not] at hi
    simpa only [Finset.mem_union,Finset.mem_compl] using hi
  have hcard : (Rᶜ.card:ℝ)≤(S₀ᶜ.card:ℝ)+O.card := by
    exact_mod_cast (Finset.card_le_card hRC).trans (Finset.card_union_le S₀ᶜ O)
  refine ⟨R,Finset.sdiff_subset, (hcard.trans (add_le_add hList.contact.list.missing hO)).trans_eq (by ring),?_⟩
  intro i hi k hk u hu
  by_contra! hn
  have hm : i∈O := by
    refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,?_⟩
    exact ⟨k,Finset.mem_compl.mpr hk,u,hu,by simpa only [Step.ref,Step.from',if_false,Env.bar,Step.path] using hn⟩
  exact (Finset.mem_sdiff.mp hi).2 hm

/-- Delete complete physical components meeting an exceptional set,
while preserving every speed and contact condition of the retained
list. This is the list operation at the end of the current step. -/
theorem current_component_remove {N : ℕ} (I : Step N) (Z : ℝ→Config N)
    (S D : Finset (Fin N)) (Λ K : ℝ) (m : ℕ)
    (hS : I.IsList Z Λ m S) (hD : (D.card:ℝ)≤K*I.P) :
    ∃ T⊆S, Disjoint T D ∧ I.IsList Z (Λ+(m:ℝ)*K) m T := by
  obtain ⟨T,hsub,hdis,hcard,hclose⟩ := contact_list_remove I Z S D m hS.closed hS.bounded
  refine ⟨T,hsub,hdis,hclose,hS.avoid.mono_left hsub,
    fun i hi=>hS.bounded i (hsub hi),fun i hi t ht=>hS.speed i (hsub hi) t ht,?_⟩
  calc
    _ ≤ (Sᶜ.card:ℝ)+(m:ℝ)*D.card := by exact_mod_cast hcard
    _ ≤ Λ*I.P+(m:ℝ)*(K*I.P) := add_le_add hS.missing (mul_le_mul_of_nonneg_left hD (by positivity))
    _ = _ := by ring

end ChaosF.Proofs
