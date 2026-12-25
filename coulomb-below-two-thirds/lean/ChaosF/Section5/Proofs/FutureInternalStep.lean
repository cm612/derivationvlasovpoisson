module
public import ChaosF.Section5.Proofs.FutureInternalOmitScale

@[expose] public section
namespace ChaosF.Proofs
open Finset
namespace FutureActualData
variable {E : Env} {N : ℕ} {I : Step N} {back : Bool} {Z : Config N}
variable {pad Cf cf r : ℝ} {S₀ S : Finset (Fin N)}

set_option maxHeartbeats 700000 in
/-- The complete nonconstant internal-price contribution to (w:gain)
for a single orientation and endpoint event. The omission is a
target omission and every further retained S' is covered. -/
theorem internal_step (a C D Cl : ℝ) (k ml : ℕ) (ha : 0<a) (hC : 0<C) (hD : 0<D) (hCl : 0≤Cl)
    (h : FutureActualData E I back Z pad Cf cf r (Cl*logScale N^ml) S₀ S)
    {K n : ℕ} (hK : (K:ℝ)≤35*logScale N^2) (hn : (n:ℝ)≤(a+4)*likelihoodScale N)
    (hCover : ∀ x : ℝ,(N:ℝ)⁻¹≤x → x≤4*logScale N^2 → ∃ k<K,x≤futureBinY N k ∧ futureBinY N k≤2*x)
    (hRow : ∀ i∈S,∑ j∈S.erase i,visitKernel E I r N (I.path E back I.b (Z i)) (I.path E back I.b (Z j))≤D*logScale N^k)
    (hBudget : ∀ p : FutureBinIdx K,FutureBinValid N K p →
      let m := (N:ℝ)*scTau N*r^2
      let H := S4.aStep N*(scH N*m+r)
      let M := C*logScale N^20*H
      let s := H/likelihoodScale N
      FutureTupleBudget futureQuadSupport (fun q=>futureBinFirst E N K I.b r p q (fun i=>I.path E back I.b (Z i))) M n 4 ∧
      FutureTupleBudget futureQuadSupport (fun q=>if s<futureBinFirst E N K I.b r p q (fun i=>I.path E back I.b (Z i)) then 1 else 0) (M/s) n 4 ∧
      FutureTupleBudget futureQuadSupport (fun q=>futureBinWedge E N K I.b r p q (fun i=>I.path E back I.b (Z i))) M n 4 ∧
      FutureTupleBudget futureQuadSupport (fun q=>if s<futureBinWedge E N K I.b r p q (fun i=>I.path E back I.b (Z i)) then 1 else 0) (M/s) n 4) :
    let m := (N:ℝ)*scTau N*r^2
    let H := S4.aStep N*(scH N*m+r)
    let C' := 6*35^4*(2*Real.exp 1*C+32*(a+4)*D*Cl^2)
    let k' := 8+max 20 (k+2*ml)
    ∃ O : Finset (Fin N),(O.card:ℝ)≤C'*logScale N^k'*likelihoodScale N ∧
      ∀ S'⊆S,Disjoint S' O →
        ((∑ q∈futureFirstSet S₀ S' (near E I back Z) (hit E I back Z r),
          S4.aStep N*I.pb E back (Z q.1) (Z q.2.2.1)^2/I.pu E back (Z q.1) (Z q.2.2.1))+
        (∑ q∈futureWedgeSet S₀ S' (near E I back Z) (close E I back Z) (hit E I back Z r) false,
          I.h*I.pb E back (Z q.1) (Z q.2.2.1)*I.pb E back (Z q.1) (Z q.2.2.2)/I.pr E back (Z q.1) (Z q.2.2.1))+
        (∑ q∈futureWedgeSet S₀ S' (near E I back Z) (close E I back Z) (hit E I back Z r) true,
          I.h*I.pb E back (Z q.1) (Z q.2.2.1)*I.pb E back (Z q.2.2.1) (Z q.2.2.2)/I.pr E back (Z q.1) (Z q.2.2.1)))≤
          C'*logScale N^k'*H := by
  classical
  intro m H C' k'
  let M := C*logScale N^20*H
  let s := H/likelihoodScale N
  let L := D*logScale N^k
  let Λ := Cl*logScale N^ml
  let W := 2*35^4*(2*Real.exp 1*C+32*(a+4)*D*Cl^2)
  have hlog := mid_logScale_one_le N h.Nlarge
  obtain ⟨hh,hτ,_,_,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N h.Nlarge
  have hA := zero_lt_one.trans_le (future_aStep_lower N h.Nlarge).1
  have hH : 0<H := by unfold H m; positivity [h.hr]
  have hs : 0<s := by unfold s; positivity
  have hM : 0≤M := by unfold M; positivity
  have hL : 0≤L := by unfold L; positivity
  have hΛ : 0≤Λ := by unfold Λ; positivity
  obtain ⟨O₁,hO₁,hfirst⟩ := h.first_omit hCover L M s hL hΛ hM hs hRow
    (fun p hp=>⟨(hBudget p hp).1,(hBudget p hp).2.1⟩)
  obtain ⟨O₂,hO₂,hwedge₁⟩ := h.wedge_omit false hCover L M s hL hΛ hM hs hRow
    (fun p hp=>⟨(hBudget p hp).2.2.1,(hBudget p hp).2.2.2⟩)
  obtain ⟨O₃,hO₃,hwedge₂⟩ := h.wedge_omit true hCover L M s hL hΛ hM hs hRow
    (fun p hp=>⟨(hBudget p hp).2.2.1,(hBudget p hp).2.2.2⟩)
  obtain ⟨hc,hsum⟩ := future_internal_omit_scale N h.Nlarge K n a C D Cl r k ml ha hC hD hCl h.hr hK hn
  have hO₁' : (O₁.card:ℝ)≤W*logScale N^k'*likelihoodScale N := hO₁.trans hc
  have hO₂' : (O₂.card:ℝ)≤W*logScale N^k'*likelihoodScale N := hO₂.trans hc
  have hO₃' : (O₃.card:ℝ)≤W*logScale N^k'*likelihoodScale N := hO₃.trans hc
  let O := O₁∪O₂∪O₃
  refine ⟨O,?_,?_⟩
  · have he : (O.card:ℝ)≤(O₁.card:ℝ)+O₂.card+O₃.card := by
      exact_mod_cast (card_union_le (O₁∪O₂) O₃).trans (Nat.add_le_add_right (card_union_le O₁ O₂) _)
    exact he.trans ((add_le_add (add_le_add hO₁' hO₂') hO₃').trans_eq (by unfold W C'; ring))
  intro S' hsub hO
  have h₁ : Disjoint S' O₁ := hO.mono_right (fun i hi=>mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hi))))
  have h₂ : Disjoint S' O₂ := hO.mono_right (fun i hi=>mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hi))))
  have h₃ : Disjoint S' O₃ := hO.mono_right (fun i hi=>mem_union.mpr (Or.inr hi))
  have he₁ := (hfirst S' hsub h₁).trans hsum
  have he₂ := (hwedge₁ S' hsub h₂).trans hsum
  have he₃ := (hwedge₂ S' hsub h₃).trans hsum
  simp only [Bool.false_eq_true,ite_false,Bool.coe_true,ite_true] at he₂ he₃
  exact (add_le_add (add_le_add he₁ he₂) he₃).trans_eq (by unfold C' k' H m; ring)
end FutureActualData
end ChaosF.Proofs
