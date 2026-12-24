module
public import ChaosF.Section4.Proofs.FdiffNearPosBound

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 600000 in
/-- Refined relative displacement for the one pair, capped at the
existing half-ratio. Kept separate from the pair secant/dwell theorem
so the latter can be supplied as a checked closing term. -/
theorem fdiff_near_ratio {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z) (hN : 2≤N)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (he : 0<E.ε N) (hd : 0<I.d) (hh : 0<I.h)
    (hed : E.ε N≤I.d/16) (hnear : I.d≤dPlus I.h N) (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ)
    (hlist : I.IsContactList E Z δ Λ m₁ S) (hδ : δ≤I.d/8) (back : Bool)
    (i j : Fin N) (hi : i∈S) (hj : j∈S) (hij : i≠j)
    (hijnear : I.near E back (Z (I.from' back) i) (Z (I.from' back) j))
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
    (hDiff : ∀ l∈S,∑ k∈univ.erase l,I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back l k≤R l+M l) :
    let z := Z (I.from' back)
    let b := I.pb E back (z i) (z j)
    let u := I.pu E back (z i) (z j)
    let r := I.pr E back (z i) (z j)
    let V := fun l k=>∑ f∈((S.erase l).erase k).filter (fun f=>I.pr E back (z l) (z f)≤I.d),I.pb E back (z l) (z f)
    ∃ Δ : ℝ,0≤Δ ∧ Δ≤1/2 ∧
      (∀ t∈Icc I.a I.b,‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤
        Δ*max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖) ∧
      b*Δ≤1792*logScale N*(b^2/u)+
        128*(I.h*b/r)*(V i j+V j i)+(I.h*b/r)*(A i j+A j i+R i+R j+M i+M j+4*Cf*charge N*I.h) := by
  classical
  intro z b u r V
  have hr : 0<r := (ratio_price_min I E hE ht hN back (z i) (z j)).2.1
  have hu : 0<u := (div_pos hr hh).trans_le (le_max_right _ _)
  have hb : 0≤b := by unfold b Step.pb charge; positivity
  have hL : 1≤logScale N := eib_L_ge_one hN
  have hV (l k : Fin N) : 0≤V l k := by
    unfold V
    apply sum_nonneg
    intro f _
    have hr := (ratio_price_min I E hE ht hN back (z l) (z f)).2.1
    have hu : 0<I.pu E back (z l) (z f) := (div_pos hr hh).trans_le (le_max_right _ _)
    unfold Step.pb charge
    positivity
  let W := A i j+A j i+R i+R j+M i+M j+4*Cf*charge N*I.h
  have hW : 0≤W := by
    unfold W
    have hCf := hE.data.C_pos
    have hq : 0≤charge N := by unfold charge; positivity
    have hpart := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) hCf.le) hq) hh.le
    linarith [hA i j,hA j i,hR i,hR j,hM i,hM j]
  let D := 1792*logScale N*b/u+128*(I.h/r)*(V i j+V j i)+(I.h/r)*W
  have hD : 0≤D := by unfold D; have hiV := hV i j; have hjV := hV j i; positivity
  let Δ := min (1/2:ℝ) D
  refine ⟨Δ,le_min (by norm_num) hD,min_le_left _ _,?_,?_⟩
  · intro t ht₁
    let ρ := ratioRho I E back (z i) (z j) t
    have hρ : 0<ρ := he.trans_le (le_max_left _ _)
    have hrρ : r≤ρ := (ratio_price_min I E hE ht hN back (z i) (z j)).2.2.1 t ht₁
    have hhalf' := hhalf t ht₁ t right_mem_uIcc i hi j hj hij hijnear
    have hnear' : I.near E back (z j) (z i) := by unfold Step.near; rwa [ratio_pr_symm]
    have h_i := fdiff_near_pos_bound I E Z hE ht hZ hN χ hχ he hd hh hed hnear S Λ δ m₁ hlist hδ back t ht₁ i j hi hj hij hijnear (hhalf t ht₁) hdwell (hweighted i hi j hj t ht₁)
      (A i j) (R i) (M i) (hExt i j t ht₁) (hDiff i hi)
    have h_j := fdiff_near_pos_bound I E Z hE ht hZ hN χ hχ he hd hh hed hnear S Λ δ m₁ hlist hδ back t ht₁ j i hj hi hij.symm hnear' (hhalf t ht₁) hdwell (hweighted j hj i hi t ht₁)
      (A j i) (R j) (M j) (hExt j i t ht₁) (hDiff j hj)
    rw [ratio_rho_symm I E back (z j) (z i),ratio_pb_symm I E back (z j) (z i),ratio_pu_symm I E back (z j) (z i)] at h_j
    have h1 : ‖(Z t i).1-(I.ref E Z back t i).1‖≤896*logScale N*ρ*b/u+128*I.h*V i j+
        I.h*(A i j+R i+M i+2*Cf*charge N*I.h) := by
      refine h_i.trans_eq ?_
      congr 1
      congr 1
      unfold V
      rw [mul_sum]
    have h2 : ‖(Z t j).1-(I.ref E Z back t j).1‖≤896*logScale N*ρ*b/u+128*I.h*V j i+
        I.h*(A j i+R j+M j+2*Cf*charge N*I.h) := by
      refine h_j.trans_eq ?_
      congr 1
      congr 1
      unfold V
      rw [mul_sum]
    have hnorm : ‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤
        1792*logScale N*ρ*b/u+128*I.h*(V i j+V j i)+I.h*W := by
      rw [show ((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)=
        ((Z t i).1-(I.ref E Z back t i).1)-((Z t j).1-(I.ref E Z back t j).1) by abel]
      refine (norm_sub_le _ _).trans ?_
      exact (add_le_add h1 h2).trans_eq (by unfold W; ring)
    have hratio : 1≤ρ/r := (one_le_div hr).mpr hrρ
    have hbound : 1792*logScale N*ρ*b/u+128*I.h*(V i j+V j i)+I.h*W≤D*ρ := by
      have h1 : 128*I.h*(V i j+V j i)≤128*(I.h/r)*(V i j+V j i)*ρ := by
        calc
          _ ≤ 128*I.h*(V i j+V j i)*(ρ/r) := le_mul_of_one_le_right (by have hiV := hV i j; have hjV := hV j i; positivity) hratio
          _ = _ := by ring
      have h2 : I.h*W≤(I.h/r)*W*ρ := by
        calc
          _ ≤ I.h*W*(ρ/r) := le_mul_of_one_le_right (by positivity) hratio
          _ = _ := by ring
      exact (add_le_add (add_le_add le_rfl h1) h2).trans_eq (by unfold D; ring)
    have hbound' := hnorm.trans hbound
    have hf : Δ*ρ=min ((1/2:ℝ)*ρ) (D*ρ) := (min_mul_of_nonneg _ _ hρ.le)
    change _≤Δ*ρ
    rw [hf]
    exact le_min (by simpa [ρ,div_eq_mul_inv,mul_comm] using hhalf') hbound'
  · have hD' : Δ≤D := min_le_right _ _
    refine (mul_le_mul_of_nonneg_left hD' hb).trans_eq ?_
    unfold D W
    ring
end ChaosF.Proofs
