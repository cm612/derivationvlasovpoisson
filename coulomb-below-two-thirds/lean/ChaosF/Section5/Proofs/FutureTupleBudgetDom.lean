module
public import ChaosF.Section5.Proofs.FutureTupleOmit

@[expose] public section
namespace ChaosF.Proofs
open Finset

/-- The abstract adaptive tuple budget transfers to any nonnegative
dominated term array on the same supports. -/
theorem future_tuple_budget_dom {ι : Type*} [Fintype ι] {N : ℕ}
    (support : ι→Finset (Fin N)) (F G : ι→ℝ) (m : ℝ) (n d : ℕ)
    (h : ∀ p,0≤G p ∧ G p≤F p) (hF : FutureTupleBudget support F m n d) :
    FutureTupleBudget support G m n d := by
  intro w hw R hR hInc
  let w' := fun p=>w p*(G p/F p)
  have hratio (p : ι) : 0≤G p/F p ∧ G p/F p≤1 := by
    by_cases hp : F p=0
    · simp [hp]
    · have hf : 0<F p := lt_of_le_of_ne ((h p).1.trans (h p).2) (Ne.symm hp)
      exact ⟨div_nonneg (h p).1 hf.le,(div_le_one hf).2 (h p).2⟩
  have hw' (p : ι) : 0≤w' p ∧ w' p≤1 :=
    ⟨mul_nonneg (hw p).1 (hratio p).1,(mul_le_mul (hw p).2 (hratio p).2 (hratio p).1 zero_le_one).trans_eq (by ring)⟩
  have he (p : ι) : w' p*F p=w p*G p := by
    by_cases hp : F p=0
    · have hg : G p=0 := le_antisymm (hp ▸ (h p).2) (h p).1
      simp [w',hp,hg]
    · unfold w'; rw [mul_assoc,div_mul_cancel₀ _ hp]
  have ht := hF w' hw' R hR (by simpa only [he] using hInc)
  simpa only [he] using ht

/-- A large actual term must flag the dominating tested term; hence
the original omission proof applies without changing the support. -/
theorem future_tuple_omit_dominated {ι : Type*} [Fintype ι] {N : ℕ}
    (support : ι→Finset (Fin N)) (anchor : ι→Fin N)
    (A : Finset ι) (F G flag : ι→ℝ) (L s mV mF : ℝ) (n d : ℕ)
    (hL : 0≤L) (hs : 0≤s) (hDom : ∀ p,0≤G p ∧ G p≤F p)
    (hFlag : ∀ p,0≤flag p ∧ flag p≤1)
    (hBad : ∀ p,s<F p → flag p=1)
    (hInc : ∀ i,((A.filter (fun p=>i∈support p)).card:ℝ)≤L)
    (hV : FutureTupleBudget support F mV n d) (hF : FutureTupleBudget support flag mF n d) :
    ∃ D : Finset (Fin N),(D.card:ℝ)≤2*Real.exp 1*mF+2*(n:ℝ)*d*L ∧
      (∀ p∈A,anchor p∉D → G p≤s) ∧
      ∀ A'⊆A,(∀ p∈A',anchor p∉D) → ∑ p∈A',G p≤2*Real.exp 1*mV+2*(n:ℝ)*d*(L*s) :=
  future_tuple_omit support anchor A G flag L s mV mF n d hL hs (fun p=>(hDom p).1) hFlag
    (fun p _ hp=>hBad p (hp.trans_le (hDom p).2)) hInc
    (future_tuple_budget_dom support F G mV n d hDom hV) hF
end ChaosF.Proofs
