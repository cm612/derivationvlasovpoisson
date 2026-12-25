module
public import ChaosF.Section5.Proofs.MidEndpointList
public import ChaosF.Section6.Proofs.TestedFamily

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

/-- Combine a fixed family of Tested conclusions with only a single
unit of additional confidence, not one unit per piece. -/
theorem mid_tested_family (a : ℝ) (mt : ℕ) :
    ∃ N₀ : ℕ,∀ E : Env,∀ N≥N₀,2≤N→∀ n : ℕ,n≤N→
      ∀ Q : Fin n→(ℝ→Config N)→ℝ→Prop,
        (∀ l,Tested (N:=N) E (a+1) mt (Q l)) →
        Tested E a (mt+1) (fun Z te=>∀ l,Q l Z te) := by
  obtain ⟨N₀,hT⟩ := tested_of_family_proof a (mt+1)
  refine ⟨N₀,?_⟩
  intro E N hNN hN n hn Q hQ
  classical
  choose T G hcard htest hpass using hQ
  let ι := (l : Fin n) × {s : ℝ // s∈T l}
  have hc : (Fintype.card ι:ℝ)≤(N:ℝ)^(mt+1) := by
    unfold ι
    rw [Fintype.card_sigma,Nat.cast_sum]
    simp only [Fintype.card_coe]
    calc
      _ ≤ ∑ _l : Fin n,(N:ℝ)^mt := sum_le_sum fun l _=>hcard l
      _ = (n:ℝ)*(N:ℝ)^mt := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right (show (n:ℝ)≤N by exact_mod_cast hn) (by positivity)).trans_eq (by rw [pow_succ]; ring)
  let s := fun (j : ι)=>j.2.val
  let H := fun (j : ι)=>G j.1 j.2.val
  refine hT E N hNN hN ι hc s H (fun j=>htest j.1 j.2.val j.2.property) _ ?_
  intro te hte Z hZ hgood l
  exact hpass l te hte Z hZ (fun s hs ht=>hgood ⟨l,⟨s,hs⟩⟩ ht)

theorem mid_list_family {N n : ℕ} (I : Step N) (Z : ℝ→Config N)
    (S₀ : Finset (Fin N)) (S : Fin n→Finset (Fin N)) (Λ₀ Λ : ℝ) (M₀ M : ℕ)
    (h₀ : I.IsList Z Λ₀ M₀ S₀) (h : ∀ l,I.IsList Z Λ M (S l)) :
    ∃ R : Finset (Fin N),R⊆S₀ ∧ (∀ l,R⊆S l) ∧ I.IsList Z (Λ₀+n*Λ) (max M₀ M) R := by
  let R := S₀.filter (fun i=>∀ l,i∈S l)
  have hR₀ : R⊆S₀ := filter_subset _ _
  have hR (l : Fin n) : R⊆S l := fun i hi=>(mem_filter.mp hi).2 l
  refine ⟨R,hR₀,hR,⟨?_,h₀.avoid.mono_left hR₀,fun i hi=>(h₀.bounded i (hR₀ hi)).trans (le_max_left _ _),fun i hi u hu=>h₀.speed i (hR₀ hi) u hu,?_⟩⟩
  · intro i hi j hj
    exact mem_filter.mpr ⟨h₀.closed i (hR₀ hi) hj,fun l=>(h l).closed i (hR l hi) hj⟩
  · have he : Rᶜ⊆S₀ᶜ∪univ.biUnion (fun l=>(S l)ᶜ) := by
      intro i hi
      simp [R] at hi ⊢
      tauto
    have hc : (Rᶜ.card:ℝ)≤(S₀ᶜ.card:ℝ)+∑ l,((S l)ᶜ.card:ℝ) := by
      exact_mod_cast (Finset.card_le_card he).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    calc
      _ ≤ _ := hc
      _ ≤ Λ₀*I.P+∑ _l : Fin n,Λ*I.P := add_le_add h₀.missing (sum_le_sum fun l _=>(h l).missing)
      _ = _ := by simp; ring

end ChaosF.Proofs
