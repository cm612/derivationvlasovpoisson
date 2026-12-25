module
public import ChaosF.Section5.Proofs.CentralTrapSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

theorem central_cap_pair {V : Type} [NormedAddCommGroup V] (x y : V) :
    centralCapNorm (x,y)=max (centralCapNorm x) (centralCapNorm y) := by
  unfold centralCapNorm
  rw [Prod.norm_def]
  exact min_max_distrib_left _ _ _

theorem central_disjSum_erase_left {ι κ : Type} (J : Finset ι) (K : Finset κ) (i : ι) :
    (J.disjSum K).erase (.inl i)=(J.erase i).disjSum K := by
  classical
  ext x; cases x <;> simp

theorem central_disjSum_erase_right {ι κ : Type} (J : Finset ι) (K : Finset κ) (i : κ) :
    (J.disjSum K).erase (.inr i)=J.disjSum (K.erase i) := by
  classical
  ext x; cases x <;> simp

/-- Two independent rows, with their internal repeated-source costs
and the exact cross cost D₁ Z₂ + D₂ Z₁. -/
theorem central_trap_pair_sum {ι V : Type} [NormedAddCommGroup V]
    (T : V×V→ℝ) (K : ℝ) (hK : 0≤K)
    (hval : ∀ x, |T x|≤K*(centralCapNorm x)^3)
    (hsec : ∀ x y, |T x-T y|≤K*(max (centralCapNorm x) (centralCapNorm y))^2*centralCapNorm (x-y))
    (J₁ J₂ : Finset ι) (a₁ a₂ : ι→V) (b₁ b₂ : V) (L : ℝ) (hL : 1≤L)
    (hJ₁ : (J₁.card:ℝ)≤L) (hJ₂ : (J₂.card:ℝ)≤L) :
    let g₁ := centralCapNorm b₁
    let g₂ := centralCapNorm b₂
    let z₁ := fun i=>centralCapNorm (a₁ i)
    let z₂ := fun i=>centralCapNorm (a₂ i)
    let D₁ := ∑ i∈J₁,(z₁ i)^2
    let D₂ := ∑ i∈J₂,(z₂ i)^2
    let Z₁ := ∑ i∈J₁,z₁ i
    let Z₂ := ∑ i∈J₂,z₂ i
    let B₁ := ∑ i∈J₁,(z₁ i)^2*(∑ k∈J₁.erase i,z₁ k)
    let B₂ := ∑ i∈J₂,(z₂ i)^2*(∑ k∈J₂.erase i,z₂ k)
    |T (b₁+∑ i∈J₁,a₁ i,b₂+∑ i∈J₂,a₂ i)-(∑ i∈J₁,T (a₁ i,0))-(∑ i∈J₂,T (0,a₂ i))|≤
      2*K*(2*L+1)^3*(g₁^3+g₂^3+(g₁+g₂)*(D₁+D₂)+B₁+B₂+D₁*Z₂+D₂*Z₁) := by
  intro g₁ g₂ z₁ z₂ D₁ D₂ Z₁ Z₂ B₁ B₂
  let a : ι⊕ι→V×V := Sum.elim (fun i=>(a₁ i,0)) (fun i=>(0,a₂ i))
  let J := J₁.disjSum J₂
  have hJ : (J.card:ℝ)≤2*L := by unfold J; rw [card_disjSum,Nat.cast_add]; linarith
  have hb : centralCapNorm (b₁,b₂)=max g₁ g₂ := central_cap_pair _ _
  have ha₁ (i : ι) : centralCapNorm (a (.inl i))=z₁ i := by
    rw [show a (.inl i)=(a₁ i,0) by rfl,central_cap_pair]
    simp [centralCapNorm,z₁,norm_nonneg]
  have ha₂ (i : ι) : centralCapNorm (a (.inr i))=z₂ i := by
    rw [show a (.inr i)=(0,a₂ i) by rfl,central_cap_pair]
    simp [centralCapNorm,z₂,norm_nonneg]
  have hs : (b₁,b₂)+∑ i∈J,a i=(b₁+∑ i∈J₁,a₁ i,b₂+∑ i∈J₂,a₂ i) := by
    unfold J
    rw [sum_disjSum]
    ext <;> simp [a,Prod.fst_sum,Prod.snd_sum]
  have hTs : (∑ i∈J,T (a i))=(∑ i∈J₁,T (a₁ i,0))+(∑ i∈J₂,T (0,a₂ i)) := by
    unfold J
    rw [sum_disjSum]
    rfl
  have hD : (∑ i∈J,(centralCapNorm (a i))^2)=D₁+D₂ := by
    unfold J
    rw [sum_disjSum]
    simp only [ha₁,ha₂]
    rfl
  have hB : (∑ i∈J,(centralCapNorm (a i))^2*(∑ k∈J.erase i,centralCapNorm (a k)))=
      B₁+B₂+D₁*Z₂+D₂*Z₁ := by
    unfold J
    rw [sum_disjSum]
    simp_rw [central_disjSum_erase_left,central_disjSum_erase_right,sum_disjSum,ha₁,ha₂]
    simp only [mul_add,sum_add_distrib,←sum_mul]
    change B₁+D₁*Z₂+(D₂*Z₁+B₂)=_
    ring
  have h := central_trap_sum T K hK hval hsec J a (b₁,b₂) (2*L) (by linarith) hJ
  dsimp only at h
  rw [hb,hs,hTs,hD] at h
  have hinst : (fun a b : ι⊕ι=>Classical.propDecidable (a=b))=(inferInstance : DecidableEq (ι⊕ι)) := Subsingleton.elim _ _
  rw [hinst,hB] at h
  rw [show T (b₁+∑ i∈J₁,a₁ i,b₂+∑ i∈J₂,a₂ i)-(∑ i∈J₁,T (a₁ i,0))-(∑ i∈J₂,T (0,a₂ i))=
    T (b₁+∑ i∈J₁,a₁ i,b₂+∑ i∈J₂,a₂ i)-((∑ i∈J₁,T (a₁ i,0))+(∑ i∈J₂,T (0,a₂ i))) by ring]
  have hg₁ : 0≤g₁ := central_cap_nonneg _
  have hg₂ : 0≤g₂ := central_cap_nonneg _
  have hD₁ : 0≤D₁ := sum_nonneg fun i _=>sq_nonneg _
  have hD₂ : 0≤D₂ := sum_nonneg fun i _=>sq_nonneg _
  have hgm : max g₁ g₂≤g₁+g₂ := max_le (le_add_of_nonneg_right hg₂) (le_add_of_nonneg_left hg₁)
  have hcube : (max g₁ g₂)^3≤g₁^3+g₂^3 := by
    rcases le_total g₁ g₂ with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hprod := mul_le_mul_of_nonneg_right hgm (add_nonneg hD₁ hD₂)
  linarith only [hcube,hprod]

end ChaosF.Proofs
