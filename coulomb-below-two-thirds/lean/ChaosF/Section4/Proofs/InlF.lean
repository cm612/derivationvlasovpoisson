module
public import ChaosF.Section4.Proofs.InlB
public import ChaosF.Section4.Proofs.InlC
public import ChaosF.Section4.Proofs.InlD
public import ChaosF.Section4.Proofs.InlE
public import ChaosF.Section4.Proofs.ContactExteriorDisplacement
public import ChaosF.Section4.Proofs.ContactMissSubset
public import ChaosF.Section4.Proofs.RatioBoundFinal
public import ChaosF.Section4.Proofs.SquareEstimate

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 790000 in
/-- The inner lists on one step from a contact list, the speed test and the product tests. -/
theorem inl_det (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) (m₁ : ℕ) (B0 : ℝ) (hB0 : 1≤B0) (M : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T → ∀ N≥N₀, 2≤N → ∀ I : Step N, I.Inner → I.InTime T →
      ∀ Z : ℝ → Config N, E.Solution Z →
      (I.J.card:ℝ)≤B0*logScale N^M*likelihoodScale N → likelihoodScale N≤I.P → I.P≤2*(B0*logScale N^M)*pPlus (scH N) N →
      (∀ i∉I.J, ∀ u∈Icc I.a I.b, ∀ back, ‖(Z u i).1-(I.ref E Z back u i).1‖≤Step.regErr (B0*logScale N^M) N) →
      (∃ S, I.IsContactList E Z (Step.regErr (B0*logScale N^M) N) (B0*logScale N^M) m₁ S) →
      (∀ u∈Icc I.a I.b, ∑ i∈univ.filter (fun i=>logScale N^2/2≤‖(Z u i).2‖),(1+‖(Z u i).2‖)≤B0*logScale N^M*likelihoodScale N) →
      (∀ back, InlData I E χ back (Z (I.from' back)) B0 M B0 M B0 M B0 M) →
      ∃ S₀ S : Finset (Fin N), S4.InnerLists I E χ Z (C*logScale N^m) m₁ S₀ S := by
  classical
  have hB00 : 0≤B0 := zero_le_one.trans hB0
  let Cl : ℝ := 3*(2*(1+9*(m₁:ℝ))+1)*B0
  let ml : ℕ := M+2
  have hCl : 0≤Cl := by positivity
  obtain ⟨Cm,hCm,mm,n₁,hMiss⟩ := miss_sum_proof χ hχ T pad Cf cf Cl ml m₁
  let Cl2 : ℝ := 3*(2*(Cl+2*(m₁:ℝ)*Cm)+B0)
  let ml2 : ℕ := ml+mm+2
  have hCl2 : 0≤Cl2 := by positivity
  obtain ⟨Cr,hCr,mr,n₂,hRatio⟩ := ratio_bound_proof χ hχ T pad Cf cf Cl2 ml2 m₁
  obtain ⟨Cq,hCq,mq,n₃,hSquare⟩ := square_estimate_proof χ hχ T pad Cf cf Cl2 ml2 m₁
  obtain ⟨Cs,hCs,hSec⟩ := inl_secant χ hχ
  obtain ⟨Cms,hCms,hSub⟩ := contact_miss_subset
  let K3 : ℝ := B0+1+Cs*B0*Cl
  let k3 : ℕ := M+ml
  have hK3 : 0≤K3 := by positivity
  let K5 : ℝ := Cr*(10*K3+1+2*Cl2)+4*B0
  let r5 : ℕ := mr+k3+ml2
  have hK5 : 0≤K5 := by positivity
  obtain ⟨n₄,hSmall⟩ := pointwise_smallness K5 (2*K3) r5 k3 hK5 (by positivity)
  obtain ⟨n₅,hScales⟩ := inl_scales
  let K6 : ℝ := Cms*Cl2*(2+|Cf|)*(57*B0)
  let r6 : ℕ := ml2+M+3
  let K7 : ℝ := 2*Cs*B0^3*Cl2
  let r7 : ℕ := 3*M+ml2
  let K8 : ℝ := Cl2*(1+6*(m₁:ℝ)*B0*Cl2)
  let r8 : ℕ := 2*ml2+M
  have hK6 : 0≤K6 := by positivity
  have hK7 : 0≤K7 := by positivity
  have hK8 : 0≤K8 := by positivity
  let C : ℝ := Cl2+Cq+K5+(K6+K7)+K8+1
  let m : ℕ := ml2+mq+r5+r6+r7+r8
  have hC0 : 0<C := by positivity
  refine ⟨C,hC0,m,max n₁ (max n₂ (max n₃ (max n₄ n₅))),?_⟩
  intro E hE hET N hN hN2 I hI ht Z hZ hJ hpP hPp hErr hContact hFast hData
  have hhI : I.h=scH N := hI.1
  have hdI : I.d=scd N := hI.2
  have hL1 : 1≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have : (2:ℝ)≤N := by exact_mod_cast hN2
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0≤logScale N := zero_le_one.trans hL1
  have hpow (k k' : ℕ) (h : k≤k') : logScale N^k≤logScale N^k' := pow_le_pow_right₀ hL1 h
  have hmono (K K' : ℝ) (k k' : ℕ) (hK' : 0≤K') (h : K≤K') (hk : k≤k') : K*logScale N^k≤K'*logScale N^k' :=
    mul_le_mul h (hpow k k' hk) (pow_nonneg hL0 _) hK'
  obtain ⟨hε,hed,hh,hh1,hd,hdh,hdD,hds,hmu,haOne,hsmallRel⟩ := hScales N (by omega) hN2 E.β hE.beta
  obtain ⟨_,_,_,_,hreg,hhalf,haSmall⟩ := hSmall N (by omega) hN2 E.β hE.beta
  change 0<E.ε N at hε
  change E.ε N≤scd N/16 at hed
  change Step.regErr (K5*logScale N^r5) N≤scd N/8 at hreg
  have hhI0 : 0<I.h := hhI ▸ hh
  have hhI1 : I.h≤1 := hhI ▸ hh1
  have hdI0 : 0<I.d := hdI ▸ hd
  have htE : I.InTime E.T := hET.symm ▸ ht
  have hedI : E.ε N≤I.d/16 := hdI ▸ hed
  have hp1 : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hp0 : 0≤likelihoodScale N := zero_le_one.trans hp1
  have hP0 : 0≤I.P := hp0.trans hpP
  have hq : 0<charge N := by
    have : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    unfold charge; positivity
  set L := logScale N with hLdef
  set p := likelihoodScale N with hpdef
  set Λ0 := B0*L^M with hΛ0def
  have hΛ01 : 1≤Λ0 := one_le_mul_of_one_le_of_one_le hB0 (one_le_pow₀ hL1)
  have hΛ00 : 0≤Λ0 := zero_le_one.trans hΛ01
  set δ := Step.regErr Λ0 N with hδdef
  have hδeq : δ=Λ0*(scH N*(scH N+scds N)) := rfl
  have hδ0 : 0≤δ := by rw [hδeq]; exact mul_nonneg hΛ00 (mul_nonneg hh.le (by linarith))
  have hΛ0K5 : Λ0≤K5*L^r5 := hmono B0 K5 M r5 hK5 (by
    have : 0≤Cr*(10*K3+1+2*Cl2) := by positivity
    show B0≤Cr*(10*K3+1+2*Cl2)+4*B0
    linarith) (by omega)
  have hδd : δ≤I.d/8 := by
    rw [hdI]
    refine le_trans ?_ hreg
    exact mul_le_mul_of_nonneg_right hΛ0K5 (mul_nonneg hh.le (by linarith))
  -- the excluded set
  choose D1 hD1 hPr using fun back => (hData back).1
  choose D2 hD2 hIn using fun back => (hData back).2.1
  choose D3 hD3 hCap using fun back => (hData back).2.2.1
  choose s hs1 hs2 hs3 R hR hsR using fun back => (hData back).2.2.2
  let J0 : Finset (Fin N) := I.J∪univ.biUnion (fun back : Bool=>D1 back∪D2 back∪D3 back∪R back)
  have hJ0 : (J0.card:ℝ)≤9*Λ0*p := by
    have h1 (back : Bool) : ((D1 back∪D2 back∪D3 back∪R back).card:ℝ)≤4*(Λ0*p) := by
      have h : (D1 back∪D2 back∪D3 back∪R back).card≤(D1 back).card+(D2 back).card+(D3 back).card+(R back).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
      have h' : ((D1 back∪D2 back∪D3 back∪R back).card:ℝ)≤(D1 back).card+(D2 back).card+(D3 back).card+(R back).card := by
        exact_mod_cast h
      linarith [hD1 back,hD2 back,hD3 back,hR back]
    have h2 : (J0.card:ℝ)≤I.J.card+∑ back : Bool,((D1 back∪D2 back∪D3 back∪R back).card:ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    rw [Fintype.sum_bool] at h2
    linarith [h1 true,h1 false]
  have hJJ0 : I.J⊆J0 := subset_union_left
  have hsubJ0 (back : Bool) : D1 back⊆J0 ∧ D2 back⊆J0 ∧ D3 back⊆J0 ∧ R back⊆J0 := by
    have h : D1 back∪D2 back∪D3 back∪R back⊆J0 :=
      (subset_biUnion_of_mem (fun back : Bool=>D1 back∪D2 back∪D3 back∪R back) (Finset.mem_univ back)).trans subset_union_right
    exact ⟨fun x hx=>h (by simp [hx]),fun x hx=>h (by simp [hx]),fun x hx=>h (by simp [hx]),fun x hx=>h (by simp [hx])⟩
  -- the first removal
  obtain ⟨Sc,hSc⟩ := hContact
  have hrem1 := contact_list_remove_weight I E Z hZ htE hhI0 hdI0 δ Λ0 Λ0 (9*Λ0) hΛ00 hΛ00 (by positivity) m₁ Sc J0 hSc
    (hJ0.trans (mul_le_mul_of_nonneg_left hpP (by positivity))) hpP hFast
  obtain ⟨S1,_,hS1J,hS1⟩ := hrem1
  have hΛ1 : 3*((1+L^2)*(Λ0+(m₁:ℝ)*(9*Λ0))+Λ0)≤Cl*L^ml := by
    have h1 : 1+L^2≤2*L^2 := by nlinarith
    have h2 : Λ0≤Λ0*L^2 := le_mul_of_one_le_right hΛ00 (one_le_pow₀ hL1)
    have h3 : (1+L^2)*(Λ0+(m₁:ℝ)*(9*Λ0))≤(2*L^2)*(Λ0+(m₁:ℝ)*(9*Λ0)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : Cl*L^ml=3*((2*L^2)*(Λ0+(m₁:ℝ)*(9*Λ0))+Λ0*L^2) := by
      simp only [Cl,ml,hΛ0def,pow_add]; ring
    rw [h4]; linarith
  have restrict (S : Finset (Fin N)) (Λ Λ' : ℝ) (h : Λ≤Λ') (hS : I.IsContactList E Z δ Λ m₁ S) :
      I.IsContactList E Z δ Λ' m₁ S :=
    contact_list_restrict I E Z δ Λ Λ' h m₁ S S subset_rfl hS hS.list.closed
      (hS.list.missing.trans (mul_le_mul_of_nonneg_right h hP0)) hq.le hhI0.le hdI0
      (hS.omitted.trans (mul_le_mul_of_nonneg_right h hP0))
  have hS1' : I.IsContactList E Z δ (Cl*L^ml) m₁ S1 := restrict S1 _ _ hΛ1 hS1
  -- the second removal: targets with a large exterior difference from the omitted sources
  let Kout := outForce χ E.ζ (E.ε N) I.d
  have hfd0 (back : Bool) (i k : Fin N) : 0≤I.fdiff E Z Kout back i k :=
    intervalIntegral.integral_nonneg ht.order (fun u _=>mul_nonneg hq.le (norm_nonneg _))
  have hmiss0 (back : Bool) (S : Finset (Fin N)) (i : Fin N) : 0≤I.miss E Z Kout back S i :=
    sum_nonneg (fun k _=>hfd0 back i k)
  set w := I.h*(charge N/I.d^2+I.h) with hwdef
  have hw : 0<w := mul_pos hhI0 (add_pos (div_pos hq (pow_pos hdI0 2)) hhI0)
  let Bad := S1.filter (fun i=>∃ back : Bool,w<I.miss E Z Kout back S1 i)
  have hBad : (Bad.card:ℝ)≤(2*Cm*L^mm)*I.P := by
    have h1 (back : Bool) : ∑ i∈S1,I.miss E Z Kout back S1 i≤(Cm*L^mm*I.P)*w :=
      (hMiss E hE hET N (by omega) hN2 I (Or.inl hI) ht Z hZ δ S1 hδd hS1' back).trans_eq (by rw [hwdef]; ring)
    have h2 : (Bad.card:ℝ)*w≤∑ i∈S1,∑ back : Bool,I.miss E Z Kout back S1 i := by
      calc
        _ = ∑ _i∈Bad,w := by simp
        _ ≤ ∑ i∈Bad,∑ back : Bool,I.miss E Z Kout back S1 i := by
          refine sum_le_sum fun i hi=>?_
          obtain ⟨back,hb⟩ := (mem_filter.mp hi).2
          exact hb.le.trans (single_le_sum (f:=fun b=>I.miss E Z Kout b S1 i) (fun b _=>hmiss0 b S1 i) (Finset.mem_univ back))
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _=>sum_nonneg fun b _=>hmiss0 b S1 i)
    rw [sum_comm,Fintype.sum_bool] at h2
    refine le_of_mul_le_mul_right ?_ hw
    linear_combination h2+h1 true+h1 false
  have hrem2 := contact_list_remove_weight I E Z hZ htE hhI0 hdI0 δ (Cl*L^ml) Λ0 (2*Cm*L^mm)
    (mul_nonneg hCl (pow_nonneg hL0 _)) hΛ00 (by positivity) m₁ S1 Bad hS1' hBad hpP hFast
  obtain ⟨S0,hS01,hS0Bad,hS0raw⟩ := hrem2
  set Λ2 := Cl2*L^ml2 with hΛ2def
  have hΛ2 : 3*((1+L^2)*(Cl*L^ml+(m₁:ℝ)*(2*Cm*L^mm))+Λ0)≤Λ2 := by
    have h1 : 1+L^2≤2*L^2 := by nlinarith
    have h2 : Cl*L^ml≤Cl*L^(ml+mm) := mul_le_mul_of_nonneg_left (hpow _ _ (by omega)) hCl
    have h3 : (m₁:ℝ)*(2*Cm*L^mm)≤(m₁:ℝ)*(2*Cm*L^(ml+mm)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow _ _ (by omega)) (by positivity)) (by positivity)
    have h4 : Λ0≤B0*L^(ml+mm+2) := mul_le_mul_of_nonneg_left (hpow _ _ (by omega)) hB00
    have h5 : (1+L^2)*(Cl*L^ml+(m₁:ℝ)*(2*Cm*L^mm))≤(2*L^2)*(Cl*L^(ml+mm)+(m₁:ℝ)*(2*Cm*L^(ml+mm))) :=
      mul_le_mul h1 (add_le_add h2 h3) (by positivity) (by positivity)
    have h6 : Λ2=3*((2*L^2)*(Cl*L^(ml+mm)+(m₁:ℝ)*(2*Cm*L^(ml+mm)))+B0*L^(ml+mm+2)) := by
      simp only [hΛ2def,Cl2,ml2,pow_add _ (ml+mm) 2]; ring
    rw [h6]; linarith
  have hS0 : I.IsContactList E Z δ Λ2 m₁ S0 := restrict S0 _ _ hΛ2 hS0raw
  have hS0J0 : Disjoint S0 J0 := hS1J.mono_left hS01
  have hB0Cl2 : B0*3≤Cl2 := by
    have : 0≤Cl+2*(m₁:ℝ)*Cm := by positivity
    show B0*3≤3*(2*(Cl+2*(m₁:ℝ)*Cm)+B0)
    linarith
  have hΛ0Λ2 : 2*Λ0≤Λ2 := by
    have h := hmono (2*B0) Cl2 M ml2 hCl2 (by linarith) (by omega)
    rw [hΛ0def,hΛ2def,←mul_assoc]
    exact h
  have hΛ21 : 1≤Λ2 := by linarith
  have hnotJ0 (i : Fin N) (hi : i∈S0) : i∉J0 := Finset.disjoint_left.mp hS0J0 hi
  have hsubD (D : Finset (Fin N)) (hD : D⊆J0) : S0⊆Dᶜ := fun i hi=>Finset.mem_compl.mpr (fun h=>hnotJ0 i hi (hD h))
  have hPrices (back : Bool) : I.Prices E back Λ2 S0 (Z (I.from' back)) :=
    contact_prices_restrict I E hE htE hN2 hhI0 back _ _ _ (hsubD _ (hsubJ0 back).1) Λ0 Λ2 (by linarith) (hPr back)
  have hInner (back : Bool) : I.InnerPrices E back Λ2 S0 (Z (I.from' back)) :=
    contact_inner_prices_restrict I E hE htE hN2 hhI0 back _ _ _ (hsubD _ (hsubJ0 back).2.1) Λ0 Λ2 (by linarith) (hIn back)
  -- the exterior displacement errors
  set aO := S4.aOne N with haOdef
  have ha0 : S4.aOne N=scH N+(scD N*p^(1/3:ℝ)+charge N/scd N^2)+scH N*(charge N/scd N^3)*(scH N+scds N) := rfl
  have hD0 : 0≤scD N*p^(1/3:ℝ) := mul_nonneg (by unfold scD; positivity) (Real.rpow_nonneg hp0 _)
  have hqd2 : 0≤charge N/scd N^2 := by positivity
  have hqd3 : 0≤charge N/scd N^3 := div_nonneg hq.le (pow_nonneg hd.le _)
  have hthird : 0≤scH N*(charge N/scd N^3)*(scH N+scds N) := mul_nonneg (mul_nonneg hh.le hqd3) (by linarith)
  have haO0 : 0≤aO := by rw [haOdef,ha0]; linarith [hh.le]
  set A := K3*L^k3*aO with hAdef
  have hA0 : 0≤A := mul_nonneg (mul_nonneg hK3 (pow_nonneg hL0 _)) haO0
  have hcoef : Λ0+1+Cs*Λ0*(Cl*L^ml)≤K3*L^k3 := by
    have h1 : Λ0≤B0*L^k3 := mul_le_mul_of_nonneg_left (hpow _ _ (by omega)) hB00
    have h2 : (1:ℝ)≤L^k3 := one_le_pow₀ hL1
    have h3 : Cs*Λ0*(Cl*L^ml)=Cs*B0*Cl*L^k3 := by simp only [hΛ0def,k3,pow_add]; ring
    have h4 : K3*L^k3=B0*L^k3+L^k3+Cs*B0*Cl*L^k3 := by simp only [K3]; ring
    rw [h3,h4]; linarith
  have hext (back : Bool) : ∀ l∈S0, ∀ t∈Icc I.a I.b,
      ‖∫ u in (I.from' back)..t,(t-u)•(∑ k∈univ.erase l,charge N • outForce χ E.ζ (E.ε N) I.d ((Z u l).1-(Z u k).1)-
        ChaosF.E E.f u (I.ref E Z back u l).1)‖≤I.h^2*A := by
    have hmisslt (l : Fin N) (hl : l∈S0) : I.miss E Z Kout back S1 l≤w := by
      by_contra h
      exact Finset.disjoint_left.mp hS0Bad hl (Finset.mem_filter.mpr ⟨hS01 hl,back,not_le.mp h⟩)
    have himp : ∀ l∈S0, ∀ t∈uIcc (I.from' back) (I.to' back),
        ‖impulseVec I.h (I.from' back) t (fun u=>outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (I.ref E Z back u) univ l)‖≤
          Λ0*(I.h*(scD N*likelihoodScale N^(1/3:ℝ)+charge N/I.d^2)) := fun l hl t ht' =>
      (hs1 back l t ht').trans (hsR back l (fun h=>hnotJ0 l hl ((hsubJ0 back).2.2.2 h)))
    have h := inl_exterior I E hE htE hN2 hhI0 hdI0 hε (by linarith) χ hχ Z hZ back S0 S1 hS01 m₁ δ Λ0 (Cl*L^ml) (scds N) Cs (K3*L^k3)
      hΛ00 (mul_nonneg hCl (pow_nonneg hL0 _)) hds.le hCs (by rw [hδeq,hhI]) (by linarith) hS1' hErr hmisslt himp
      (fun i l hi hl=>hSec I E pad Cf cf hE htE hε hdI0 (by linarith) Z hZ back δ (by linarith) i l hi hl) hcoef
    intro l hl t htI
    refine (h l hl t htI).trans_eq ?_
    rw [hAdef,haOdef,ha0,hhI,hdI]

  -- relative displacement of all pairs
  set ν := powScale (-20700) N with hνdef
  have hν0 : 0≤ν := Real.rpow_nonneg (by positivity) _
  have hcoefR : Cr*L^mr*(2*(5*(K3*L^k3))+1+2*Λ2)≤K5*L^r5 := by
    have h1 : (1:ℝ)≤L^(k3+ml2) := one_le_pow₀ hL1
    have h2 : L^k3≤L^(k3+ml2) := hpow _ _ (by omega)
    have h3 : L^ml2≤L^(k3+ml2) := hpow _ _ (by omega)
    have h4 : 2*(5*(K3*L^k3))+1+2*Λ2≤(10*K3+1+2*Cl2)*L^(k3+ml2) := by
      have a := mul_le_mul_of_nonneg_left h2 (show 0≤10*K3 by positivity)
      have b := mul_le_mul_of_nonneg_left h3 (show 0≤2*Cl2 by positivity)
      rw [hΛ2def]; linear_combination a+b+h1
    refine (mul_le_mul_of_nonneg_left h4 (mul_nonneg hCr.le (pow_nonneg hL0 _))).trans ?_
    have h5 : Cr*L^mr*((10*K3+1+2*Cl2)*L^(k3+ml2))=Cr*(10*K3+1+2*Cl2)*L^r5 := by
      simp only [r5,pow_add]; ring
    rw [h5]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL0 _)
    show Cr*(10*K3+1+2*Cl2)≤Cr*(10*K3+1+2*Cl2)+4*B0
    linarith
  have hsmallpow : powScale (-41400) N≤ν := by
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) ?_
    norm_num [eta]
  have h4Λ : 4*Λ0≤K5*L^r5 := by
    have h := hmono (4*B0) K5 M r5 hK5 (by
      have : 0≤Cr*(10*K3+1+2*Cl2) := by positivity
      show 4*B0≤Cr*(10*K3+1+2*Cl2)+4*B0
      linarith) (by omega)
    rw [hΛ0def,←mul_assoc]; exact h
  have hδfar : 2*δ≤K5*L^r5*ν*dPlus I.h N := by
    have h2 : δ≤Λ0*(2*ν*dPlus (scH N) N) := by
      rw [hδeq]; exact mul_le_mul_of_nonneg_left hsmallRel hΛ00
    rw [←hhI] at h2
    calc
      2*δ ≤ (4*Λ0)*ν*dPlus I.h N := by linear_combination 2*h2
      _ ≤ (K5*L^r5)*ν*dPlus I.h N := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4Λ hν0)
          (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hhI0.le) _)
  have hAν : I.h^2*A≤5*(K3*L^k3)*ν*E.ε N := by
    have h1 : scH N^2*aO≤5*ν*E.ε N := haOne
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0≤K3*L^k3 from mul_nonneg hK3 (pow_nonneg hL0 _))
    rw [hhI,hAdef]
    linear_combination h3
  have hpairs (back : Bool) : ∀ l∈S0, ∀ k∈S0, l≠k → I.near E back (Z (I.from' back) l) (Z (I.from' back) k) →
      I.h^2*(A+A)≤powScale (-30) N*I.pr E back (Z (I.from' back) l) (Z (I.from' back) k) := by
    intro l _ k _ _ _
    have h1 := (ratio_price_min I E hE htE hN2 back (Z (I.from' back) l) (Z (I.from' back) k)).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _))
    refine le_trans (le_of_eq ?_) haSmall
    rw [hAdef,hhI,haOdef]; ring
  have hrel (back : Bool) : ∀ i∈S0, ∀ j∈S0, i≠j → ∀ u∈Icc I.a I.b,
      ‖((Z u i).1-(Z u j).1)-((I.ref E Z back u i).1-(I.ref E Z back u j).1)‖≤
        K5*L^r5*ν*max (E.ε N) ‖(I.ref E Z back u i).1-(I.ref E Z back u j).1‖ := by
    refine inl_relative I E hE htE hN2 (Or.inl hI) hhI0 hε Z back S0 δ Λ2 A (5*(K3*L^k3)) (Cr*L^mr) (K5*L^r5) ν
      (mul_nonneg (by norm_num) (mul_nonneg hK3 (pow_nonneg hL0 _))) hν0 (mul_nonneg hCr.le (pow_nonneg hL0 _))
      (mul_nonneg hK5 (pow_nonneg hL0 _)) hsmallpow (hPrices back) (hInner back)
      (fun i hi u hu=>hErr i (Finset.disjoint_left.mp hS0.list.avoid hi) u hu back) hAν hδfar hcoefR ?_
    intro i hi j hj hij hnear u hu
    exact hRatio E hE hET N (by omega) hN2 I (Or.inl hI) ht Z hZ δ S0 hδd hS0 back (hPrices back) (fun _=>A)
      (hext back) (hpairs back) i hi j hj hij hnear u hu
  -- the square estimate
  have hsquare (back : Bool) : ∃ sq : Fin N → ℝ, (∀ i∈S0, ∀ u∈Icc I.a I.b, ‖I.dev E Z back u i‖≤sq i) ∧
      ∑ i∈S0,sq i^2≤Cq*L^mq*I.h := by
    have hPP : I.P≤Cl2*L^ml2*pPlus I.h N := by
      rw [hhI]
      refine hPp.trans (mul_le_mul_of_nonneg_right hΛ0Λ2 (mul_nonneg hp0 ?_))
      unfold muPlus hc
      have : 0≤scH N/min (scH N) (scD N*scW N^(-(2/3:ℝ))) :=
        div_nonneg hh.le (le_min hh.le (mul_nonneg (by unfold scD; positivity)
          (Real.rpow_nonneg (by unfold scW powScale; positivity) _)))
      linarith
    have hE' := inl_ext_mono (Λ':=Cl2*L^ml2) (show Λ0≤Cl2*L^ml2 by rw [←hΛ2def]; linarith) hhI0.le
      (show ExteriorImpulseBounds Λ0 I.h I.d (I.from' back) (I.to' back)
        (fun u i=>outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (I.ref E Z back u) univ i) from
        ⟨s back,hs1 back,hs2 back,hs3 back,R back,hR back,hsR back⟩)
    refine hSquare E hE hET N (by omega) hN2 I (Or.inl hI) ht hPP Z hZ δ S0 hδd hS0 back (hPrices back) hE'
      (fun i hi j hj hij _ u hu=>?_)
    refine (hrel back i hi j hj hij u hu).trans ?_
    have h1 : K5*L^r5*ν≤1/2 := hhalf
    have := mul_le_mul_of_nonneg_right h1 (show 0≤max (E.ε N) ‖(I.ref E Z back u i).1-(I.ref E Z back u j).1‖ from
      hε.le.trans (le_max_left _ _))
    linear_combination this
  -- the targets
  obtain ⟨S,hSS0,hSclosed,hScard,hmiss⟩ := inl_targets I E htE hhI0 hdI0 χ Z m₁ S0 J0 D3 δ Λ0 Λ2 Cs hΛ00 hΛ21 hCs.le hδ0 hP0
    hS0 hS0J0 hJJ0 (fun back=>(hsubJ0 back).2.2.1) (fun back i=>hCap back i) (fun back=>(hPrices back).degree) hErr
    (fun back i l hi hl=>hSec I E pad Cf cf hE htE hε hdI0 (by linarith) Z hZ back δ (by linarith) i l hi hl)
  -- the missing sources
  have hmissplus (back : Bool) : ∑ i∈S0.filter (fun i => i∈S ∨ ∃ j∈S, i≠j ∧ I.near E back (Z (I.from' back) i) (Z (I.from' back) j)),
      I.miss E Z Kout back S0 i≤(K6*L^r6+K7*L^r7)*(I.h*p*(charge N/I.d^2+I.h)) := by
    refine (hmiss back).trans ?_
    have hfar : (Λ2*I.P)*(Cs*δ*I.h*Λ0)≤(K7*L^r7)*(I.h*p*(charge N/I.d^2+I.h)) := by
      have hOc : Λ2*I.P≤Λ2*(2*Λ0*pPlus (scH N) N) := mul_le_mul_of_nonneg_left hPp (zero_le_one.trans hΛ21)
      have hfac : 0≤Cs*δ*I.h*Λ0 := mul_nonneg (mul_nonneg (mul_nonneg hCs.le hδ0) hhI0.le) hΛ00
      refine (mul_le_mul_of_nonneg_right hOc hfac).trans ?_
      have hmu' : muPlus (scH N) N*(scH N+scds N)≤1 := hmu
      have hcoef7 : 2*Cs*Λ0^3*Λ2=K7*L^r7 := by
        have hr : L^r7=(L^M)^3*L^ml2 := by rw [←pow_mul,←pow_add]; congr 1; simp only [r7]; omega
        rw [hr]; simp only [K7,hΛ0def,hΛ2def]; ring
      have hX : 0≤2*Cs*Λ0^3*Λ2*(scH N*scH N*p) := by
        have h1 : 0≤Λ2 := zero_le_one.trans hΛ21
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCs.le) (pow_nonneg hΛ00 _)) h1)
          (mul_nonneg (mul_nonneg hh.le hh.le) hp0)
      calc
        _ = (2*Cs*Λ0^3*Λ2*(scH N*scH N*p))*(muPlus (scH N) N*(scH N+scds N)) := by
          unfold pPlus
          rw [hδeq,hhI,←hpdef]; ring
        _ ≤ (2*Cs*Λ0^3*Λ2*(scH N*scH N*p))*1 := mul_le_mul_of_nonneg_left hmu' hX
        _ = (K7*L^r7)*(I.h*p*I.h) := by rw [hcoef7,hhI]; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hhI0.le hp0))
            (mul_nonneg hK7 (pow_nonneg hL0 _))
          exact le_add_of_nonneg_left (div_nonneg hq.le (sq_nonneg _))
    have hJpart : ∑ i∈S0,∑ l∈J0,I.fdiff E Z Kout back i l≤(K6*L^r6)*(I.h*p*(charge N/I.d^2+I.h)) := by
      have hbud := inl_speed_budget I E Z hZ htE hhI0 J0 L (Λ0*p) hL0 hFast
      set Bd := 57*Λ0*L^2*p with hBd
      have hL2 : 1≤L^2 := one_le_pow₀ hL1
      have hB1 : 3*((J0.card:ℝ)*(1+L^2)+Λ0*p)≤Bd := by
        have h1 : (J0.card:ℝ)*(1+L^2)≤(9*Λ0*p)*(2*L^2) :=
          mul_le_mul hJ0 (by linarith) (by positivity) (mul_nonneg (by positivity) hp0)
        have h2 := mul_le_mul_of_nonneg_left hL2 (mul_nonneg hΛ00 hp0)
        rw [hBd]; linear_combination 3*h1+3*h2
      have hB2 : (J0.card:ℝ)≤Bd := by
        have h1 := mul_le_mul_of_nonneg_left hL2 (mul_nonneg hΛ00 hp0)
        have h2 := mul_nonneg (mul_nonneg hΛ00 hp0) (zero_le_one.trans hL2)
        rw [hBd]; linear_combination hJ0+9*h1+48*h2
      have hBd0 : 0≤Bd := by rw [hBd]; exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hp0
      have h := hSub χ hχ N hN2 I E Z pad Cf cf hE htE hZ hhI0 hhI1 hdI0 (hdI ▸ hhI ▸ hdh) (hdI ▸ hdD) hε hedI S0 J0
        Λ2 δ Λ2 Bd m₁ hS0 hδd hΛ21 le_rfl hBd0 hB2 (hbud.trans hB1) back
      refine h.trans ?_
      rw [←hwdef,←hLdef]
      have hCf : 2+Cf≤2+|Cf| := by linarith [le_abs_self Cf]
      have hCf0 : 0≤2+Cf := by linarith [hE.data.C_pos]
      have hcoef : Cms*Λ2*L*(2+|Cf|)*Bd=K6*L^r6*p := by
        have hr : L^r6=L^ml2*L^M*L^3 := by rw [←pow_add,←pow_add]
        rw [hr,hBd]; simp only [K6,hΛ0def,hΛ2def]; ring
      have h1 : Cms*Λ2*L*(2+Cf)*Bd≤Cms*Λ2*L*(2+|Cf|)*Bd :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCf
          (mul_nonneg (mul_nonneg hCms.le (zero_le_one.trans hΛ21)) hL0)) hBd0
      refine (mul_le_mul_of_nonneg_right (h1.trans_eq hcoef) hw.le).trans_eq ?_
      rw [hwdef]; ring
    linear_combination hfar+hJpart
  -- conclusion
  have hle (K : ℝ) (k : ℕ) (hK : K≤C) (hk : k≤m) : K*L^k≤C*L^m := hmono K C k m hC0.le hK hk
  have hsumC : 0≤Cl2 ∧ 0≤Cq ∧ 0≤K5 ∧ 0≤K6+K7 ∧ 0≤K8 := ⟨hCl2,hCq.le,hK5,add_nonneg hK6 hK7,hK8⟩
  have hCdef : C=Cl2+Cq+K5+(K6+K7)+K8+1 := rfl
  have hΛ2f : Λ2≤C*L^m := by
    rw [hΛ2def]; exact hle _ _ (by linarith [hsumC.2.1,hsumC.2.2.1,hsumC.2.2.2.1,hsumC.2.2.2.2]) (by omega)
  have hfinal : I.IsContactList E Z δ (C*L^m) m₁ S0 := restrict S0 _ _ hΛ2f hS0
  have hδf : δ≤Step.regErr (C*L^m) N := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hh.le (by linarith))
    linarith
  refine ⟨S0,S,?_,?_,hSS0,fun back=>?_,fun back=>?_,fun back=>?_,fun back i hi j hj hij u hu=>?_⟩
  · exact { hfinal with error := fun i hi u hu back=>(hfinal.error i hi u hu back).trans hδf }
  · refine ⟨hSclosed,hS0.list.avoid.mono_left hSS0,fun i hi=>hS0.list.bounded i (hSS0 hi),
      fun i hi=>hS0.list.speed i (hSS0 hi),?_⟩
    refine hScard.trans (mul_le_mul_of_nonneg_right ?_ hP0)
    have h4 : Λ2+(m₁:ℝ)*(6*Λ0*Λ2*Λ2)≤K8*L^r8 := by
      have h5 : Λ2≤Cl2*L^r8 := by
        rw [hΛ2def]; exact mul_le_mul_of_nonneg_left (hpow _ _ (by omega)) hCl2
      have h6 : (m₁:ℝ)*(6*Λ0*Λ2*Λ2)=6*(m₁:ℝ)*B0*Cl2*Cl2*L^r8 := by
        have hr : L^r8=L^ml2*L^ml2*L^M := by
          rw [←pow_add,←pow_add]; congr 1; simp only [r8]; omega
        rw [hr]; simp only [hΛ0def,hΛ2def]; ring
      have h7 : K8*L^r8=Cl2*L^r8+6*(m₁:ℝ)*B0*Cl2*Cl2*L^r8 := by simp only [K8]; ring
      rw [h6,h7]; linarith
    exact h4.trans (hle _ _ (by linarith [hsumC.1,hsumC.2.1,hsumC.2.2.1,hsumC.2.2.2.1]) (by omega))
  · exact ⟨contact_prices_restrict I E hE htE hN2 hhI0 back _ _ _ subset_rfl Λ2 _ hΛ2f (hPrices back),
      contact_inner_prices_restrict I E hE htE hN2 hhI0 back _ _ _ subset_rfl Λ2 _ hΛ2f (hInner back)⟩
  · obtain ⟨sq,h1,h2⟩ := hsquare back
    refine ⟨sq,h1,h2.trans ?_⟩
    rw [hhI]
    exact mul_le_mul_of_nonneg_right (hle _ _ (by linarith [hsumC.1,hsumC.2.2.1,hsumC.2.2.2.1,hsumC.2.2.2.2]) (by omega)) hh.le
  · refine (hmissplus back).trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (mul_nonneg hhI0.le hp0) (add_nonneg (div_nonneg hq.le (sq_nonneg _)) hhI0.le)))
    have h1 : K6*L^r6≤K6*L^(r6+r7) := mul_le_mul_of_nonneg_left (hpow _ _ (by omega)) hK6
    have h2 : K7*L^r7≤K7*L^(r6+r7) := mul_le_mul_of_nonneg_left (hpow _ _ (by omega)) hK7
    have h3 : K6*L^r6+K7*L^r7≤(K6+K7)*L^(r6+r7) := by linear_combination h1+h2
    exact h3.trans (hle _ _ (by linarith [hsumC.1,hsumC.2.1,hsumC.2.2.1,hsumC.2.2.2.2]) (by omega))
  · refine (hrel back i hi j hj hij u hu).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hν0)
      (hε.le.trans (le_max_left _ _)))
    exact hle _ _ (by linarith [hsumC.1,hsumC.2.1,hsumC.2.2.2.1,hsumC.2.2.2.2]) (by omega)
end ChaosF.Proofs
