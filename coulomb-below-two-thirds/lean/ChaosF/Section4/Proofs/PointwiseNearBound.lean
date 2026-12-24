module
public import ChaosF.Section4.Proofs.PointwiseRatioInput
public import ChaosF.Section4.Proofs.PointwiseSumAssembly

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory
open scoped Interval

theorem pointwise_d_near {N : ℕ} (I : Step N) (hN : 2≤N) (hI : I.Inner) : I.d≤dPlus I.h N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  rw [hI.1,hI.2]
  unfold dPlus scH scd powScale
  nth_rw 2 [←Real.rpow_one (N:ℝ)]
  rw [←Real.rpow_add hn,←Real.rpow_mul hn.le]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])

/-- Combine the already-checked near pair lemma with the exact
half-bound ratio input. All neighbouring sources remain in S₀. -/
theorem pointwise_near_bound {N : ℕ} (hN : 2≤N) {E : Env} {I : Step N}
    (hI : I.Inner) (ht : I.InTime E.T) (hh : 0<I.h) (hε : 0<E.ε N)
    (Z : ℝ→Config N) (back : Bool) (S₀ : Finset (Fin N)) (Λ : ℝ)
    (hPrice : I.Prices E back Λ S₀ (Z (I.from' back)))
    (i j : Fin N) (hi : i∈S₀) (hj : j∈S₀) (hij : i≠j)
    (hNear : I.near E back (Z (I.from' back) i) (Z (I.from' back) j))
    (a B Cr Cp : ℝ) (k m : ℕ) (ha : 0≤a) (hB : 0≤B) (hCr : 0<Cr) (hCp : 0<Cp)
    (ha' : a≤B*logScale N^k*S4.aOne N)
    (K : Pos→Pos)
    (hPair : ∀ Δ : ℝ,0≤Δ → Δ≤1/2 →
      (∀ t∈Icc I.a I.b,‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤Δ*max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖) →
      I.fdiff E Z K back i j≤Cp*(I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)*Δ))
    (hHalf : ∀ t∈Icc I.a I.b, ‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤(1/2)*max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖)
    (hRatio : ∀ t∈Icc I.a I.b, let z := Z (I.from' back)
      ‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤
      Cr*logScale N^m*max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖*
        (I.h^2*a/I.pr E back (z i) (z j)+I.pb E back (z i) (z j)/I.pu E back (z i) (z j)+
         ∑ l∈({i,j}:Finset (Fin N)),∑ k∈((S₀.erase i).erase j).filter (fun k=>I.pr E back (z l) (z k)≤I.d),
           I.h*I.pb E back (z l) (z k)/I.pr E back (z i) (z j))) :
    I.fdiff E Z K back i j≤Cp*Cr*(4*B+1)*logScale N^(m+k+4)*pointwiseNearTerm I E back (Z (I.from' back)) S₀ i j := by
  let z := Z (I.from' back)
  let r := I.pr E back (z i) (z j)
  let u := I.pu E back (z i) (z j)
  let b := I.pb E back (z i) (z j)
  let W := ∑ l∈({i,j}:Finset (Fin N)),∑ k∈((S₀.erase i).erase j).filter (fun k=>I.pr E back (z l) (z k)≤I.d),I.h*I.pb E back (z l) (z k)/r
  obtain ⟨hr,hu,hb⟩ := pointwise_price_positive I E ht hh hε hN back (z i) (z j)
  have hW : 0≤W := by
    unfold W
    exact sum_nonneg fun l _=>sum_nonneg fun k _=>div_nonneg (mul_nonneg hh.le (pointwise_price_positive I E ht hh hε hN back (z l) (z k)).2.2) hr.le
  have hU := pointwise_price_speed hN I hI E back (z i) (z j) (hPrice.speed i hi) (hPrice.speed j hj) hNear
  have he := pointwise_near_from_ratio hN hI back i j S₀ a B Cr Cp k m ha hB hCr hCp ha' r u b hr hu rfl hU K hPair hHalf W hW hRatio
  exact he.trans_eq (by rw [←pointwise_wedge_eq I E back z S₀ i j hij])

end ChaosF.Proofs
