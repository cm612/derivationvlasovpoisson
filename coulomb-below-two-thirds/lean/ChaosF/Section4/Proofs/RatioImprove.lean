module
public import ChaosF.Section4.Proofs.RatioContinuation

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem ratio_price_row_small {N : ℕ} (I : Step N) (E : Env) (back : Bool)
    (S : Finset (Fin N)) (Z : Config N) (Λ : ℝ) (hp : I.Prices E back Λ S Z)
    (hnear : I.d≤dPlus I.h N) (i j : Fin N) (hi : i∈S) (hj : j∈S) (hij : i≠j)
    (hijn : I.near E back (Z i) (Z j)) (hr : 0<I.pr E back (Z i) (Z j)) :
    ∑ k∈((S.erase i).erase j).filter (fun k => I.pr E back (Z i) (Z k)≤I.d),
       128*I.h*I.pb E back (Z i) (Z k) ≤
       128*Λ*powScale (-9000) N*I.pr E back (Z i) (Z j) := by
  classical
  let C := ((S.erase i).erase j).filter (fun k => I.pr E back (Z i) (Z k)≤I.d)
  let r := I.pr E back (Z i) (Z j)
  have hsubset : C ⊆ (S.erase i).filter (fun k => I.near E back (Z i) (Z k)) := by
    intro k hk
    obtain ⟨hm,hk'⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨(mem_erase.mp hm).2,hk'.trans hnear⟩
  have hcard : (C.card:ℝ)≤Λ := (by exact_mod_cast Finset.card_le_card hsubset : (C.card:ℝ)≤_).trans (hp.degree i hi)
  have hp0 : 0≤powScale (-9000) N := Real.rpow_nonneg (by positivity) _
  calc
    _ ≤ ∑ k∈C, 128*powScale (-9000) N*r := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hm,hk'⟩ := mem_filter.mp hk
      obtain ⟨hkj,hm'⟩ := mem_erase.mp hm
      obtain ⟨hki,hkS⟩ := mem_erase.mp hm'
      have h := (div_le_iff₀ hr).mp (hp.max₃ i hi j hj k hkS hij hki.symm hkj.symm hijn hk')
      change I.h * I.pb E back (Z i) (Z k) ≤ powScale (-9000) N*r at h
      linarith
    _ = (C.card:ℝ)*(128*powScale (-9000) N*r) := by simp
    _ ≤ Λ*(128*powScale (-9000) N*r) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 500000 in
/-- The quantitative strict improvement from the price maxima on any
prefix where the simultaneous half-bound holds. -/
theorem ratio_prefix_improves {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (pad Cf cf : ℝ) (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (he : 0<E.ε N) (hd : 0<I.d) (hh : 0<I.h)
    (hed : E.ε N≤I.d/16) (hnear : I.d≤dPlus I.h N) (hN : 2≤N)
    (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ) (hlist : I.IsContactList E Z δ Λ m₁ S)
    (hδ : δ≤I.d/8) (back : Bool) (t : ℝ) (ht₁ : t∈Icc I.a I.b)
    (hp : I.Prices E back Λ S (Z (I.from' back)))
    (hhalf : ratioHalf I E Z S back t)
    (hdwell : ∀ l∈S, ∀ k∈S,
      let z := Z (I.from' back) l
      let z' := Z (I.from' back) k
      (∫ v in Icc I.a I.b,charge N/(ratioRho I E back z z' v)^2)≤16*I.pb E back z z' ∧
      (∫ v in Icc I.a I.b,|t-v| *(charge N/(ratioRho I E back z z' v)^2)) ≤
        112*logScale N*ratioRho I E back z z' t*I.pb E back z z'/I.pu E back z z')
    (hsmall : 2*powScale (-30) N + 1792*logScale N*powScale (-9000) N +
      256*Λ*powScale (-9000) N < 1/2)
    (i j : Fin N) (hi : i∈S) (hj : j∈S) (hij : i≠j)
    (hijnear : I.near E back (Z (I.from' back) i) (Z (I.from' back) j))
    (a₁ : ℝ) (ha : I.h^2*a₁≤powScale (-30) N*I.pr E back (Z (I.from' back) i) (Z (I.from' back) j))
    (hext : ∀ l∈({i,j}:Finset (Fin N)), ‖∫ u in I.from' back..t,(t-u)•
      (∑ k∈univ.erase l, charge N•outForce χ E.ζ (E.ε N) I.d ((Z u l).1-(Z u k).1) -
        RepulsiveChaos.E E.f u (I.ref E Z back u l).1)‖≤I.h^2*a₁) :
    ‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖ <
      ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) j) t/2 := by
  classical
  let Y := Z (I.from' back)
  let r := I.pr E back (Y i) (Y j)
  let u := I.pu E back (Y i) (Y j)
  let b := I.pb E back (Y i) (Y j)
  let ρ := ratioRho I E back (Y i) (Y j) t
  obtain ⟨_,hr,hrmin,_,_,_⟩ := ratio_price_min I E hE ht hN back (Y i) (Y j)
  have hρ : 0<ρ := hr.trans_le (hrmin t ht₁)
  have hL : 0≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; linarith
  have hpow : 0≤powScale (-9000) N := Real.rpow_nonneg (by positivity) _
  have hpow30 : 0≤powScale (-30) N := Real.rpow_nonneg (by positivity) _
  have hΛ : 0≤Λ := (by positivity : (0:ℝ)≤(((S.erase i).filter fun j => I.near E back (Y i) (Y j)).card:ℝ)).trans (hp.degree i hi)
  have ha' : 2*I.h^2*a₁≤2*powScale (-30) N*ρ := by
    calc
      _ ≤ 2*(powScale (-30) N*r) := by linarith
      _ ≤ 2*(powScale (-30) N*ρ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrmin t ht₁) hpow30) (by norm_num)
      _ = _ := by ring
  have hb' : 1792*logScale N*ρ*b/u≤1792*logScale N*powScale (-9000) N*ρ := by
    calc
      _ = (1792*logScale N*ρ)*(b/u) := by ring
      _ ≤ (1792*logScale N*ρ)*powScale (-9000) N :=
        mul_le_mul_of_nonneg_left (hp.max₂ i hi j hj hij hijnear) (by positivity)
      _ = _ := by ring
  have hirow := ratio_price_row_small I E back S Y Λ hp hnear i j hi hj hij hijnear hr
  have hjnear : I.near E back (Y j) (Y i) := by
    unfold Step.near at *
    rw [ratio_pr_symm I E back (Y j) (Y i)]
    exact hijnear
  have hjrow := ratio_price_row_small I E back S Y Λ hp hnear j i hj hi hij.symm hjnear
    (by rw [ratio_pr_symm I E back (Y j) (Y i)]; exact hr)
  have herase : (S.erase j).erase i=(S.erase i).erase j := by ext k; simp [and_left_comm]
  rw [herase,ratio_pr_symm I E back (Y j) (Y i)] at hjrow
  have hs : ∑ l∈({i,j}:Finset (Fin N)), ∑ k∈((S.erase i).erase j).filter (fun k => I.pr E back (Y l) (Y k)≤I.d),
        128*I.h*I.pb E back (Y l) (Y k) ≤ 256*Λ*powScale (-9000) N*ρ := by
    rw [sum_insert (by simp [hij]),sum_singleton]
    calc
      _ ≤ 128*Λ*powScale (-9000) N*r+128*Λ*powScale (-9000) N*r := add_le_add hirow hjrow
      _ = 256*Λ*powScale (-9000) N*r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrmin t ht₁) (by positivity)
  have H := ratio_prefix_two I E Z pad Cf cf hE ht hZ χ hχ he hd hh.le hed hnear S Λ δ m₁ hlist hδ back t ht₁ hhalf hdwell i j hi hj hij hijnear a₁ hext
  change _ ≤ 2*I.h^2*a₁+1792*logScale N*ρ*b/u+_ at H
  refine H.trans_lt ?_
  calc
    _ ≤ 2*powScale (-30) N*ρ+1792*logScale N*powScale (-9000) N*ρ+256*Λ*powScale (-9000) N*ρ :=
      add_le_add (add_le_add ha' hb') hs
    _ = (2*powScale (-30) N+1792*logScale N*powScale (-9000) N+256*Λ*powScale (-9000) N)*ρ := by ring
    _ < ρ/2 := (mul_lt_mul_of_pos_right hsmall hρ).trans_eq (by ring)
end ChaosF.Proofs
