module
public import ChaosF.Section4.Proofs.InlA
public import ChaosF.Section4.Proofs.RatioPrefix

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
/-- The relative displacement of all pairs of the source list, from the ratio bound on near pairs. -/
theorem inl_relative {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (htE : I.InTime E.T)
    (hN2 : 2≤N) (hI : I.Scales) (hhI0 : 0<I.h) (hε : 0<E.ε N) (Z : ℝ → Config N) (back : Bool) (S0 : Finset (Fin N))
    (δ Λ2 A a R K ν : ℝ) (ha : 0≤a) (hν0 : 0≤ν) (hR : 0≤R) (hK0 : 0≤K) (hsmallpow : powScale (-41400) N≤ν)
    (hPrices : I.Prices E back Λ2 S0 (Z (I.from' back))) (hInner : I.InnerPrices E back Λ2 S0 (Z (I.from' back)))
    (hErr : ∀ i∈S0, ∀ u∈Icc I.a I.b, ‖(Z u i).1-(I.ref E Z back u i).1‖≤δ)
    (hA : I.h^2*A≤a*ν*E.ε N) (hδfar : 2*δ≤K*ν*dPlus I.h N) (hK : R*(2*a+1+2*Λ2)≤K)
    (H : ∀ i∈S0, ∀ j∈S0, i≠j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) → ∀ u∈Icc I.a I.b,
      ‖((Z u i).1-(Z u j).1)-((I.ref E Z back u i).1-(I.ref E Z back u j).1)‖≤R*max (E.ε N) ‖(I.ref E Z back u i).1-(I.ref E Z back u j).1‖*
        (I.h^2*(A+A)/I.pr E back (Z (I.from' back) i) (Z (I.from' back) j)+
          I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)/I.pu E back (Z (I.from' back) i) (Z (I.from' back) j)+
          ∑ l∈({i,j}:Finset (Fin N)), ∑ k∈((S0.erase i).erase j).filter (fun k => I.pr E back (Z (I.from' back) l) (Z (I.from' back) k) ≤ I.d),
            I.h*I.pb E back (Z (I.from' back) l) (Z (I.from' back) k)/I.pr E back (Z (I.from' back) i) (Z (I.from' back) j))) :
    ∀ i∈S0, ∀ j∈S0, i≠j → ∀ u∈Icc I.a I.b,
      ‖((Z u i).1-(Z u j).1)-((I.ref E Z back u i).1-(I.ref E Z back u j).1)‖≤
        K*ν*max (E.ε N) ‖(I.ref E Z back u i).1-(I.ref E Z back u j).1‖ := by
  classical
  intro i hi j hj hij u hu
  set z := Z (I.from' back) i with hz
  set z' := Z (I.from' back) j with hz'
  obtain ⟨hεr,hr,hrmin,_⟩ := ratio_price_min I E hE htE hN2 back z z'
  have hmax0 : 0≤max (E.ε N) ‖(I.ref E Z back u i).1-(I.ref E Z back u j).1‖ := hε.le.trans (le_max_left _ _)
  by_cases hnear : I.near E back z z'
  swap
  · have hfar : dPlus I.h N<max (E.ε N) ‖(I.ref E Z back u i).1-(I.ref E Z back u j).1‖ :=
      (not_le.mp hnear).trans_le (hrmin u hu)
    have h1 : ‖((Z u i).1-(Z u j).1)-((I.ref E Z back u i).1-(I.ref E Z back u j).1)‖≤2*δ := by
      rw [show ((Z u i).1-(Z u j).1)-((I.ref E Z back u i).1-(I.ref E Z back u j).1)=
        ((Z u i).1-(I.ref E Z back u i).1)-((Z u j).1-(I.ref E Z back u j).1) by abel]
      exact (norm_sub_le _ _).trans (by
        linarith [hErr i hi u hu,
          hErr j hj u hu])
    refine h1.trans ?_
    exact hδfar.trans (mul_le_mul_of_nonneg_left hfar.le (mul_nonneg hK0 hν0))
  · have H' := H i hi j hj hij hnear u hu
    refine H'.trans ?_
    have hpu : I.pr E back z z'/I.h≤I.pu E back z z' := le_max_right _ _
    have hrel1 : I.h^2*(A+A)/I.pr E back z z'≤2*a*ν := by
      rw [div_le_iff₀ hr]
      have h2 : a*ν*E.ε N≤a*ν*I.pr E back z z' := mul_le_mul_of_nonneg_left hεr (mul_nonneg ha hν0)
      linear_combination 2*(hA.trans h2)
    have hrel2 : I.pb E back z z'/I.pu E back z z'≤ν :=
      (hInner.max₂ i hi j hj hij hnear).trans hsmallpow
    have hrel3 : ∑ l∈({i,j}:Finset (Fin N)), ∑ k∈((S0.erase i).erase j).filter (fun k => I.pr E back (Z (I.from' back) l) (Z (I.from' back) k) ≤ I.d),
        I.h*I.pb E back (Z (I.from' back) l) (Z (I.from' back) k)/I.pr E back z z'≤2*Λ2*ν := by
      have hone (l o : Fin N) (hl : l∈S0) (ho : o∈S0) (hlo : l≠o) (hn : I.near E back (Z (I.from' back) l) (Z (I.from' back) o))
          (hpr : I.pr E back (Z (I.from' back) l) (Z (I.from' back) o)=I.pr E back z z')
          (W : Finset (Fin N)) (hW : W⊆(S0.erase l).erase o) :
          ∑ k∈W.filter (fun k => I.pr E back (Z (I.from' back) l) (Z (I.from' back) k) ≤ I.d),
            I.h*I.pb E back (Z (I.from' back) l) (Z (I.from' back) k)/I.pr E back z z'≤Λ2*ν := by
        have hcard : ((W.filter (fun k => I.pr E back (Z (I.from' back) l) (Z (I.from' back) k) ≤ I.d)).card:ℝ)≤Λ2 := by
          refine le_trans ?_ (hPrices.degree l hl)
          exact_mod_cast Finset.card_le_card (fun k hk=>by
            obtain ⟨hk1,hk2⟩ := mem_filter.mp hk
            refine mem_filter.mpr ⟨(mem_erase.mp (hW hk1)).2,?_⟩
            exact hk2.trans (ratio_d_le_near I hN2 hI))
        refine le_trans (sum_le_card_nsmul _ _ ν (fun k hk=>?_)) ?_
        · obtain ⟨hk1,hk2⟩ := mem_filter.mp hk
          obtain ⟨hko,hk3⟩ := mem_erase.mp (hW hk1)
          obtain ⟨hkl,hkS⟩ := mem_erase.mp hk3
          rw [←hpr]
          exact (hInner.max₃ l hl o ho k hkS hlo hkl.symm hko.symm hn hk2).trans hsmallpow
        · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hν0
      have hsym : I.pr E back z' z=I.pr E back z z' := ratio_pr_symm I E back z' z
      rw [sum_pair hij]
      have h1 := hone i j hi hj hij hnear rfl ((S0.erase i).erase j) subset_rfl
      have h2 := hone j i hj hi hij.symm (by unfold Step.near at hnear ⊢; rw [←hz,←hz',hsym]; exact hnear) hsym
        ((S0.erase i).erase j) (by rw [erase_right_comm])
      linarith
    have hsum : I.h^2*(A+A)/I.pr E back z z'+I.pb E back z z'/I.pu E back z z'+
        ∑ l∈({i,j}:Finset (Fin N)), ∑ k∈((S0.erase i).erase j).filter (fun k => I.pr E back (Z (I.from' back) l) (Z (I.from' back) k) ≤ I.d),
          I.h*I.pb E back (Z (I.from' back) l) (Z (I.from' back) k)/I.pr E back z z'≤(2*a+1+2*Λ2)*ν := by
      linear_combination hrel1+hrel2+hrel3
    have hC1 : 0≤R*max (E.ε N) ‖(I.ref E Z back u i).1-(I.ref E Z back u j).1‖ := mul_nonneg hR hmax0
    refine (mul_le_mul_of_nonneg_left hsum hC1).trans ?_
    have := mul_le_mul_of_nonneg_right hK (mul_nonneg hν0 hmax0)
    linear_combination this
end ChaosF.Proofs
