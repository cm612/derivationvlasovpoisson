module
public import ChaosF.Section4.Proofs.FdiffNearRatio
public import ChaosF.Section4.Proofs.FdiffNearWeights

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Turning the refined position estimate into the integrated near
force estimate uses only the separately proved local pair lemma. -/
theorem fdiff_near_aggregate {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z) (hN : 2≤N)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (he : 0<E.ε N) (hd : 0<I.d) (hh : 0<I.h)
    (hed : E.ε N≤I.d/16) (hnear : I.d≤dPlus I.h N) (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ)
    (hlist : I.IsContactList E Z δ Λ m₁ S) (hδ : δ≤I.d/8) (back : Bool)
    (hhalf : ∀ t∈Icc I.a I.b,ratioHalf I E Z S back t)
    (hdwell : ∀ l∈S,∀ k∈S,
      (∫ v in Icc I.a I.b,charge N/(ratioRho I E back (Z (I.from' back) l) (Z (I.from' back) k) v)^2)≤
        16*I.pb E back (Z (I.from' back) l) (Z (I.from' back) k))
    (hweighted : ∀ l∈S,∀ k∈S,∀ t∈Icc I.a I.b,
      (∫ v in Icc I.a I.b,|t-v| *(charge N/(ratioRho I E back (Z (I.from' back) l) (Z (I.from' back) k) v)^2))≤
      112*logScale N*ratioRho I E back (Z (I.from' back) l) (Z (I.from' back) k) t*
        I.pb E back (Z (I.from' back) l) (Z (I.from' back) k)/I.pu E back (Z (I.from' back) l) (Z (I.from' back) k))
    (A : Fin N → Fin N → ℝ) (R M : Fin N → ℝ)
    (hA : ∀ l k,0≤A l k) (hR : ∀ l,0≤R l) (hM : ∀ l,0≤M l)
    (hExt : ∀ l k,∀ t∈Icc I.a I.b,‖I.extImp E χ I.d back (Z (I.from' back)) ((univ.erase l).erase k) t l‖≤A l k)
    (hDiff : ∀ l∈S,∑ k∈univ.erase l,I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back l k≤R l+M l)
    (C : ℝ) (hC : 0<C) (m : ℕ)
    (hpair : ∀ i∈S,∀ j∈S,i≠j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) →
      ∀ Δ : ℝ,0≤Δ → Δ≤1/2 →
      (∀ t∈Icc I.a I.b,‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤
        Δ*max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖) →
      ∀ K∈({E.K N,nearK E χ N} : Set (Pos → Pos)),I.fdiff E Z K back i j≤
        C*logScale N^m*(I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)*Δ))
    (Q : Fin N → Fin N → Prop) (hQ : ∀ i j,Q i j↔Q j i)
    (hQnear : ∀ i j,Q i j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j))
    (K : Pos → Pos) (hK : K∈({E.K N,nearK E χ N} : Set (Pos → Pos))) :
    let z := Z (I.from' back)
    let b := fun i j=>I.pb E back (z i) (z j)
    let u := fun i j=>I.pu E back (z i) (z j)
    let r := fun i j=>I.pr E back (z i) (z j)
    let U := fun i j=>I.h*b i j/r i j
    let V := fun i j=>∑ k∈((S.erase i).erase j).filter (fun k=>r i k≤I.d),b i k
    fdiffEdgeSum S Q (fun i j=>I.fdiff E Z K back i j)≤
      C*logScale N^m*(1792*logScale N*fdiffEdgeSum S Q (fun i j=>b i j^2/u i j)+
        128*fdiffEdgeSum S Q (fun i j=>U i j*(V i j+V j i))+
        fdiffEdgeSum S Q (fun i j=>U i j*(A i j+A j i+4*Cf*charge N*I.h))+
        fdiffEdgeSum S Q (fun i j=>U i j*(R i+R j))+
        fdiffEdgeSum S Q (fun i j=>U i j*(M i+M j))) := by
  classical
  intro z b u r U V
  have hL : 1≤logScale N := eib_L_ge_one hN
  have hpoint (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈(S.erase i).filter (Q i)) :
    I.fdiff E Z K back i j≤C*logScale N^m*(1792*logScale N*(b i j^2/u i j)+
      128*(U i j)*(V i j+V j i)+U i j*(A i j+A j i+R i+R j+M i+M j+4*Cf*charge N*I.h)) := by
    have hj' := (mem_filter.mp hj).1
    have hjS := mem_of_mem_erase hj'
    have hij := (ne_of_mem_erase hj').symm
    have hnear' := hQnear i j (mem_filter.mp hj).2
    obtain ⟨Δ,hΔ0,hΔ1,hΔ,hbΔ⟩ := fdiff_near_ratio I E Z hE ht hZ hN χ hχ he hd hh hed hnear S Λ δ m₁ hlist hδ back i j hi hjS hij hnear' hhalf hdwell hweighted A R M hA hR hM hExt hDiff
    exact (hpair i hi j hjS hij hnear' Δ hΔ0 hΔ1 hΔ K hK).trans (mul_le_mul_of_nonneg_left hbΔ (by positivity))
  calc
    _ ≤ fdiffEdgeSum S Q (fun i j=>C*logScale N^m*(1792*logScale N*(b i j^2/u i j)+
      128*(U i j)*(V i j+V j i)+U i j*(A i j+A j i+R i+R j+M i+M j+4*Cf*charge N*I.h))) := by unfold fdiffEdgeSum; exact sum_le_sum fun i hi=>sum_le_sum fun j hj=>hpoint i hi j hj
    _ = _ := by
      have heq (i j : Fin N) : U i j*(A i j+A j i+R i+R j+M i+M j+4*Cf*charge N*I.h)=
        U i j*(A i j+A j i+4*Cf*charge N*I.h)+U i j*(R i+R j)+U i j*(M i+M j) := by ring
      have heq₂ (i j : Fin N) : 128*U i j*(V i j+V j i)=128*(U i j*(V i j+V j i)) := by ring
      simp_rw [heq,heq₂,fdiff_edge_mul,fdiff_edge_add,fdiff_edge_mul]
      ring
end ChaosF.Proofs
