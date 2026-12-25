module
public import ChaosF.Section4.Proofs.RatioPairIntegral

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- The inner force row is supported on partners whose minimum reference
separation is at most the step radius. -/
theorem out_inner_near {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (Z : ℝ → Config N) (hZ : E.Solution Z)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (he : 0<E.ε N) (hd : 0<I.d) (hed : E.ε N≤I.d/16)
    (hnear : I.d≤dPlus I.h N) (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ)
    (hlist : I.IsContactList E Z δ Λ m₁ S) (hδ : δ≤I.d/8) (back : Bool)
    (hhalf : ∀ i∈S,∀ j∈S,i≠j → I.pr E back (Z (I.from' back) i) (Z (I.from' back) j) ≤ I.d →
      ∀ v∈Icc I.a I.b,‖((Z v i).1-(Z v j).1)-((I.ref E Z back v i).1-(I.ref E Z back v j).1)‖≤
        max (E.ε N) ‖(I.ref E Z back v i).1-(I.ref E Z back v j).1‖/2)
    (hdwell : ∀ i∈S,∀ j∈S,
      (∫ v in Icc I.a I.b,charge N/(ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) j) v)^2)≤
        16*I.pb E back (Z (I.from' back) i) (Z (I.from' back) j))
    (i : Fin N) (hi : i∈S) :
    ∑ k∈univ.erase i,∫ u in I.a..I.b,charge N*‖ratioInnerForce χ I E ((Z u i).1-(Z u k).1)‖≤
      ∑ j∈(S.erase i).filter (fun j=>I.pr E back (Z (I.from' back) i) (Z (I.from' back) j) ≤ I.d),
        128*I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) := by
  classical
  let J := (S.erase i).filter (fun j => I.pr E back (Z (I.from' back) i) (Z (I.from' back) j) ≤ I.d)
  let F := fun k => ∫ u in I.a..I.b,charge N*‖ratioInnerForce χ I E ((Z u i).1-(Z u k).1)‖
  have hq : 0≤charge N := by unfold charge; positivity
  have hJ : J⊆univ.erase i := by intro j hj; exact mem_erase.mpr ⟨ne_of_mem_erase (mem_filter.mp hj).1,mem_univ _⟩
  have hzero (k : Fin N) (hk : k∈univ.erase i) (hkJ : k∉J) : F k=0 := by
    unfold F
    rw [←intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u∈Icc I.a I.b := by rwa [uIcc_of_le ht.order] at hu
    have hzero : ratioInnerForce χ I E ((Z u i).1-(Z u k).1)=0 := by
      by_contra hn
      obtain ⟨hkS,hkpr,_⟩ := ratio_inner_support I E Z χ hχ hd hed hnear S Λ δ m₁ hlist hδ back u hu' i hi k (ne_of_mem_erase hk).symm hn
      exact hkJ (mem_filter.mpr ⟨mem_erase.mpr ⟨ne_of_mem_erase hk,hkS⟩,hkpr⟩)
    simp [hzero]
  change ∑ k∈univ.erase i,F k≤_
  rw [←sum_subset hJ hzero]
  apply sum_le_sum
  intro j hj
  have hj' := (mem_filter.mp hj).1
  have hjS := mem_of_mem_erase hj'
  have hij := (ne_of_mem_erase hj').symm
  let ρ := ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) j)
  let G := fun v=>charge N/(ρ v)^2
  have hr (v : ℝ) : 0<ρ v := he.trans_le (le_max_left _ _)
  have hcρ : ContinuousOn ρ (Icc I.a I.b) :=
    continuousOn_const.sup' ((ratio_path_cont I E hE ht back _).fst.sub (ratio_path_cont I E hE ht back _).fst).norm
  have hcG : ContinuousOn G (Icc I.a I.b) := continuousOn_const.div (hcρ.pow 2) (fun v _=>pow_ne_zero _ (hr v).ne')
  have hcF : Continuous (fun v=>charge N*‖ratioInnerForce χ I E ((Z v i).1-(Z v j).1)‖) :=
    continuous_const.mul (ratio_inner_cont I E Z hZ χ hχ hE.cut he i j hij).norm
  unfold F
  rw [intervalIntegral.integral_of_le ht.order,←integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ ∫ v in Icc I.a I.b,8*G v := by
      apply setIntegral_mono_on hcF.continuousOn.integrableOn_Icc (hcG.const_mul 8).integrableOn_Icc measurableSet_Icc
      intro v hv
      have hcap := ratio_inner_cap I E χ hχ hE.cut he _ _ (hhalf i hi j hjS hij (mem_filter.mp hj).2 v hv)
      calc
        _ ≤ charge N*(8/(ρ v)^2) := mul_le_mul_of_nonneg_left hcap hq
        _ = _ := by unfold G; ring
    _ = 8*(∫ v in Icc I.a I.b,G v) := by rw [integral_const_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hdwell i hi j hjS) (by norm_num : (0:ℝ)≤8)).trans_eq (by ring)
end ChaosF.Proofs
