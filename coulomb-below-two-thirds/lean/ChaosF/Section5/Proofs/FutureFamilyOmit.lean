module
public import ChaosF.Section5.Proofs.FutureBinInclusion

@[expose] public section
namespace ChaosF.Proofs
open Finset

/-- All dyadic bins may be combined after the product event. This
lemma omits only anchors, preserves S₀, and allows overlapping bins
with no independence assumption or measurable choice of a bin. -/
theorem future_family_omit {ι β : Type*} [Fintype ι] {N n d : ℕ}
    (support : ι→Finset (Fin N)) (anchor : ι→Fin N)
    (Bins : Finset β) (A : β→Finset ι) (T : Finset ι)
    (F : β→ι→ℝ) (v : ι→ℝ) (L s M : ℝ) (hL : 0≤L) (hs : 0<s) (hM : 0≤M)
    (hv : ∀ q,0≤v q) (hF : ∀ p∈Bins,∀ q,0≤F p q)
    (hDom : ∀ p∈Bins,∀ q∈A p,v q≤F p q)
    (hCover : ∀ q∈T,∃ p∈Bins,q∈A p)
    (hInc : ∀ p∈Bins,∀ i,((A p).filter (fun q=>i∈support q)).card≤L)
    (hV : ∀ p∈Bins,FutureTupleBudget support (F p) M n d)
    (hFlag : ∀ p∈Bins,FutureTupleBudget support (fun q=>if s<F p q then 1 else 0) (M/s) n d) :
    ∃ O : Finset (Fin N),
      (O.card:ℝ)≤(Bins.card:ℝ)*(2*Real.exp 1*(M/s)+2*(n:ℝ)*d*L) ∧
      ∀ T'⊆T,(∀ q∈T',anchor q∉O) →
        ∑ q∈T',v q≤(Bins.card:ℝ)*(2*Real.exp 1*M+2*(n:ℝ)*d*(L*s)) := by
  classical
  let v' := fun p q=>if q∈A p then v q else 0
  have hdom (p : β) (hp : p∈Bins) (q : ι) : 0≤v' p q ∧ v' p q≤F p q := by
    unfold v'
    split
    · exact ⟨hv q,hDom p hp q ‹q∈A p›⟩
    · exact ⟨le_rfl,hF p hp q⟩
  have hO (p : ↑Bins) : ∃ D : Finset (Fin N),(D.card:ℝ)≤2*Real.exp 1*(M/s)+2*(n:ℝ)*d*L ∧
      ∀ T'⊆A p,(∀ q∈T',anchor q∉D) → ∑ q∈T',v q≤2*Real.exp 1*M+2*(n:ℝ)*d*(L*s) := by
    obtain ⟨D,hD,_,hsum⟩ := future_tuple_omit_dominated support anchor (A p) (F p) (v' p)
      (fun q=>if s<F p q then 1 else 0) L s M (M/s) n d hL hs.le (hdom p p.property)
      (fun q=>by split <;> norm_num) (fun q hq=>if_pos hq) (hInc p p.property) (hV p p.property) (hFlag p p.property)
    refine ⟨D,hD,?_⟩
    intro T' hT' hno
    have he : (∑ q∈T',v' p q)=∑ q∈T',v q := by apply sum_congr rfl; intro q hq; simp [v',hT' hq]
    rw [← he]
    exact hsum T' hT' hno
  choose D hD hsum using hO
  let O := Bins.attach.biUnion D
  refine ⟨O,?_,?_⟩
  · calc
      _ ≤ ∑ p∈Bins.attach,((D p).card:ℝ) := by exact_mod_cast (card_biUnion_le (s:=Bins.attach) (t:=D))
      _ ≤ ∑ _p∈Bins.attach,(2*Real.exp 1*(M/s)+2*(n:ℝ)*d*L) := sum_le_sum fun p _=>hD p
      _ = _ := by simp [nsmul_eq_mul]; ring
  · intro T' hT' hno
    have hcover (q : ι) (hq : q∈T') : v q≤∑ p∈Bins.attach,if q∈A p then v q else 0 := by
      obtain ⟨p,hp,hqA⟩ := hCover q (hT' hq)
      let p' : ↑Bins := ⟨p,hp⟩
      have hp' : p'∈Bins.attach := by simp
      have he : (if q∈A p' then v q else 0)=v q := if_pos hqA
      calc
        _ = (if q∈A p' then v q else 0) := he.symm
        _ ≤ _ := single_le_sum (f:=fun p : ↑Bins=>if q∈A p then v q else 0) (fun p _=>by split <;> positivity [hv q]) hp' 
    calc
      _ ≤ ∑ q∈T',∑ p∈Bins.attach,if q∈A p then v q else 0 := sum_le_sum hcover
      _ = ∑ p∈Bins.attach,∑ q∈T'∩A p,v q := by rw [sum_comm]; apply sum_congr rfl; intro p _; rw [← sum_filter]; congr 1 <;> ext q <;> simp
      _ ≤ ∑ _p∈Bins.attach,(2*Real.exp 1*M+2*(n:ℝ)*d*(L*s)) := by
        apply sum_le_sum
        intro p hp
        exact hsum p _ inter_subset_right (fun q hq hd=>hno q (mem_inter.mp hq).1 (mem_biUnion.mpr ⟨p,hp,hd⟩))
      _ = _ := by simp [nsmul_eq_mul]; ring
end ChaosF.Proofs
