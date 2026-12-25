module
public import ChaosF.Section4.Proofs.InlA
public import ChaosF.Section4.Proofs.ContactExteriorDisplacement
public import ChaosF.Section4.Proofs.PriceExteriorRow

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
/-- The exterior displacement error of a retained target relative to its reference path, at most `h² B a₁`. -/
theorem inl_exterior {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (htE : I.InTime E.T)
    (hN2 : 2≤N) (hhI0 : 0<I.h) (hdI0 : 0<I.d) (hε : 0<E.ε N) (hed : E.ε N≤I.d/4) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (Z : ℝ → Config N) (hZ : E.Solution Z) (back : Bool) (S0 S1 : Finset (Fin N)) (hS01 : S0⊆S1) (m₁ : ℕ)
    (δ Λ0 Λ1 ds Cs B : ℝ) (hΛ0 : 0≤Λ0) (hΛ1 : 0≤Λ1) (hds : 0≤ds) (hCs : 0<Cs) (hδeq : δ=Λ0*(I.h*(I.h+ds))) (hδd : 2*δ≤I.d/4)
    (hS1' : I.IsContactList E Z δ Λ1 m₁ S1) (hErr : ∀ i∉I.J, ∀ u∈Icc I.a I.b, ∀ back, ‖(Z u i).1-(I.ref E Z back u i).1‖≤δ)
    (hmisslt : ∀ l∈S0, I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S1 l≤I.h*(charge N/I.d^2+I.h))
    (himp : ∀ l∈S0, ∀ t∈uIcc (I.from' back) (I.to' back),
      ‖impulseVec I.h (I.from' back) t (fun u=>outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (I.ref E Z back u) univ l)‖≤
        Λ0*(I.h*(scD N*likelihoodScale N^(1/3:ℝ)+charge N/I.d^2)))
    (hSec : ∀ i l : Fin N, (∀ u∈Icc I.a I.b,‖(Z u i).1-(I.ref E Z back u i).1‖≤δ) → (∀ u∈Icc I.a I.b,‖(Z u l).1-(I.ref E Z back u l).1‖≤δ) →
      I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i l≤Cs*δ*∫ u in I.a..I.b,charge N/max I.d ‖(I.ref E Z back u i).1-(I.ref E Z back u l).1‖^3)
    (hB : Λ0+1+Cs*Λ0*Λ1≤B) :
    ∀ l∈S0, ∀ t∈Icc I.a I.b,
      ‖∫ u in (I.from' back)..t,(t-u)•(∑ k∈univ.erase l,charge N • outForce χ E.ζ (E.ε N) I.d ((Z u l).1-(Z u k).1)-
        ChaosF.E E.f u (I.ref E Z back u l).1)‖≤I.h^2*(B*(I.h+(scD N*likelihoodScale N^(1/3:ℝ)+charge N/I.d^2)+I.h*(charge N/I.d^3)*(I.h+ds))) := by
  classical
  have ht := htE
  intro l hl t htI
  refine (contact_exterior_displacement I E hE htE hN2 hhI0 χ hχ hdI0 hε Z hZ back t htI l).trans ?_
  have hl1 : l∈S1 := hS01 hl
  have hq : 0≤charge N := by unfold charge; positivity
  have hp0 : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  set Kout := outForce χ E.ζ (E.ε N) I.d with hKout
  set p := likelihoodScale N with hpdef
  have hD0 : 0≤scD N*p^(1/3:ℝ) := mul_nonneg (by unfold scD; positivity) (Real.rpow_nonneg hp0 _)
  have hqd2 : 0≤charge N/I.d^2 := by positivity
  have hqd3 : 0≤charge N/I.d^3 := div_nonneg hq (pow_nonneg hdI0.le _)
  have hthird : 0≤I.h*(charge N/I.d^3)*(I.h+ds) := mul_nonneg (mul_nonneg hhI0.le hqd3) (by linarith [hhI0.le])
  set w := I.h*(charge N/I.d^2+I.h) with hwdef
  set aO := I.h+(scD N*p^(1/3:ℝ)+charge N/I.d^2)+I.h*(charge N/I.d^3)*(I.h+ds) with haOdef
  have haO0 : 0≤aO := by rw [haOdef]; linarith [hhI0.le]
  have huI : t∈uIcc (I.from' back) (I.to' back) := by rw [(price_step_ends ht back).2.2.1]; exact htI
  have himp' : ‖impulseVec I.h (I.from' back) t (fun u=>outRow Kout E.f u (I.ref E Z back u) univ l)‖≤
      Λ0*(I.h*(scD N*p^(1/3:ℝ)+charge N/I.d^2)) := himp l hl t huI
  have hsum : ∑ k∈univ.erase l,I.fdiff E Z Kout back l k=
      (∑ k∈S1.erase l,I.fdiff E Z Kout back l k)+I.miss E Z Kout back S1 l := by
    unfold Step.miss
    rw [erase_eq_of_notMem (show l∉S1ᶜ by simpa using hl1)]
    change _=_+∑ k∈S1ᶜ,I.fdiff E Z Kout back l k
    rw [←sum_union (disjoint_compl_right.mono_left (erase_subset _ _))]
    congr 1
    ext k
    simp only [mem_erase,Finset.mem_union,Finset.mem_compl,Finset.mem_univ,and_true]
    constructor
    · intro h
      by_cases hk : k∈S1
      · exact Or.inl ⟨h,hk⟩
      · exact Or.inr hk
    · rintro (h|h)
      · exact h.1
      · exact fun e=>h (e ▸ hl1)
  have hmissl : I.miss E Z Kout back S1 l≤w := hmisslt l hl
  have hnear : ∑ k∈S1.erase l,I.fdiff E Z Kout back l k≤Cs*δ*(Λ1*(I.h*charge N/I.d^3)) := by
    have h1 (k : Fin N) (hk : k∈S1.erase l) : I.fdiff E Z Kout back l k≤Cs*δ*∫ u in I.a..I.b,
        charge N/max I.d ‖(I.ref E Z back u l).1-(I.ref E Z back u k).1‖^3 := by
      have hk1 := (mem_erase.mp hk).2
      exact hSec l k
        (fun u hu=>hErr l (Finset.disjoint_left.mp hS1'.list.avoid hl1) u hu back)
        (fun u hu=>hErr k (Finset.disjoint_left.mp hS1'.list.avoid hk1) u hu back)
    refine (sum_le_sum h1).trans ?_
    rw [←mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCs.le (by rw [hδeq]; exact mul_nonneg hΛ0 (mul_nonneg hhI0.le (by linarith [hhI0.le])) : 0≤δ))
    have hint (k : Fin N) : IntervalIntegrable (fun u=>charge N/max I.d ‖(I.ref E Z back u l).1-(I.ref E Z back u k).1‖^3) volume I.a I.b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.order]
      have hY (i : Fin N) : ContinuousOn (fun u=>(I.ref E Z back u i).1) (Icc I.a I.b) :=
        continuous_fst.comp_continuousOn (miss_ref_cont I E Z hE htE back i)
      exact continuousOn_const.div ((continuousOn_const.sup ((hY l).sub (hY k)).norm).pow 3)
        (fun u _=>(pow_pos (hdI0.trans_le (le_max_left _ _)) 3).ne')
    rw [←intervalIntegral.integral_finsetSum (fun k _=>hint k)]
    refine le_trans ?_ ((hS1'.rows l hl1).2 back)
    refine intervalIntegral.integral_mono_on ht.order ?_ ?_ (fun u _=>?_)
    · have := IntervalIntegrable.sum (S1.erase l) (fun k _=>hint k)
      simpa only [Finset.sum_fn] using this
    · have := IntervalIntegrable.sum (univ.erase l) (fun k _=>hint k)
      simpa only [Finset.sum_fn] using this
    · exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (subset_univ _))
        (fun k _ _=>div_nonneg hq (pow_nonneg (hdI0.le.trans (le_max_left _ _)) 3))
  have htot : ‖impulseVec I.h (I.from' back) t (fun u=>outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (I.ref E Z back u) univ l)‖+
      ∑ k∈univ.erase l,I.fdiff E Z Kout back l k≤I.h*(B*aO) := by
    rw [hsum]
    refine (add_le_add himp' (add_le_add hnear hmissl)).trans ?_
    have hmain : Λ0*(scD N*p^(1/3:ℝ)+charge N/I.d^2)+(charge N/I.d^2+I.h)+
        Cs*Λ0*Λ1*(I.h*(charge N/I.d^3)*(I.h+ds))≤(Λ0+1+Cs*Λ0*Λ1)*aO := by
      have hX : 0≤Cs*Λ0*Λ1 := mul_nonneg (mul_nonneg hCs.le hΛ0) (hΛ1)
      rw [haOdef]
      have e1 := mul_nonneg hΛ0 (add_nonneg hhI0.le hthird)
      have e2 := mul_nonneg hX (add_nonneg hhI0.le (add_nonneg hD0 hqd2))
      nlinarith
    calc
      _ = I.h*(Λ0*(scD N*p^(1/3:ℝ)+charge N/I.d^2)+(charge N/I.d^2+I.h)+
          Cs*Λ0*Λ1*(I.h*(charge N/I.d^3)*(I.h+ds))) := by
        rw [hwdef,hδeq]; ring
      _ ≤ I.h*(B*aO) := mul_le_mul_of_nonneg_left (hmain.trans (mul_le_mul_of_nonneg_right hB haO0)) hhI0.le
  exact (mul_le_mul_of_nonneg_right htot hhI0.le).trans_eq (by ring)
end ChaosF.Proofs
