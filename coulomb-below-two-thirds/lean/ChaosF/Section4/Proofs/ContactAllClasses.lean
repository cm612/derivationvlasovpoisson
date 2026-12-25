module
public import ChaosF.Section4.Proofs.ContactStepClass
public import ChaosF.Section4.Proofs.ContactFreeTube
public import ChaosF.Section4.Proofs.ContactWideTests
public import ChaosF.Section4.Proofs.ContactSpeedGrid

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S4
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
/-- All selected slow labels on the inner step, after the wide tube
deletions. The speed classes and contact marks are chosen after testing. -/
theorem contact_all_classes_bound (CR C Cs Ce : ℝ) (hCR : 1≤CR) (hC : 0≤C) (hCs : 0≤Cs) (hCe : 0≤Ce) :
    ∃ C' : ℝ,0<C' ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N → ∀ β, BetaRange β →
      ∀ (ζ : ℝ→ℝ),Cutoff ζ → ∀ P : Work.Pars,P.U=scW N → P.ε=coreRadius β N →
      0≤P.k → P.k≤CR*likelihoodScale N →
      ∀ (γ : ℝ → Config N) (tf : ℝ),0 ≤ tf → tf ≤ scH N →
      Sparse.IsSystem ζ P.ε Finset.univ 0 tf γ (fun _ _=>0) →
      ∀ U : Finset (Fin N),(U.card:ℝ)≤P.k →
      ContactScalarInput ζ P U γ tf C eta →
      (∫ u in (0:ℝ)..tf,contactExtSum ζ P.ε U γ u)≤Ce*P.k*scBigH N →
      (∀ u∈Icc 0 tf,∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(γ u i).2‖),(1+‖(γ u i).2‖)≤Cs*likelihoodScale N) →
      (∀ i,‖(γ 0 i).1‖≤(N:ℝ)^3) →
      (∀ u∈Icc 0 tf,∀ i,‖(γ u i).2‖≤(N:ℝ)^3) →
      ∀ (Del : Finset (Fin N)) (M : ℝ),1≤M →
      (∀ x v : Pos,‖x‖≤2*(N:ℝ)^3→‖v‖≤2*(N:ℝ)^3→
        ∀ u₀∈Icc (-1:ℝ) 1,∀ l∈Icc 0 (10*hc (scH N) N*logScale N^2/(logScale N^2+‖v‖)),
        ((Delᶜ.filter (fun i=>‖(γ 0 i).2‖≤logScale N^2 ∧
          ∃ u∈Icc u₀ (u₀+l),‖x+(u-u₀)•v-((γ 0 i).1+u•(γ 0 i).2)‖≤20*contactRPlus N)).card:ℝ)≤M) →
      ∀ (S : Finset (Fin N)) (τ : Fin N→ℝ) (partner : Fin N→Fin N),
      (∀ j∈S,j∉Del ∧ ‖(γ 0 j).2‖≤logScale N^2 ∧ τ j∈Icc 0 tf ∧ partner j∈U ∧
        ‖(γ (τ j) (partner j)).1-((γ 0 j).1+τ j•(γ 0 j).2)‖≤3*contactRPlus N) →
      (S.card:ℝ)≤C'*M*logScale N^13*pPlus (scH N) N := by
  classical
  obtain ⟨C₀,hC₀,n₀,hClass⟩ := contact_step_class_bound CR C Cs Ce hCR hC hCs hCe
  obtain ⟨n₁,hn₁⟩ := mk_absorb 4 (279816/1000000:ℝ) (by norm_num)
  obtain ⟨n₂,hn₂⟩ := exists_nat_ge (2*Cs)
  refine ⟨10*C₀,by positivity,max 20 (max n₀ (max n₁ n₂)),?_⟩
  intro N hN hN2 β hβ ζ hζ P hW hε hk0 hkP γ tf htf hth hS U hcard hScalar hExt hFast hbox hvel Del M hM hTube S τ partner hContact
  have hN1 : 1≤N := by omega
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN1
  have hn20 : (20:ℝ)≤N := by exact_mod_cast (show 20≤N by omega)
  have hL := mid_logScale_one_le N hN2
  have hL' : logScale N≤2*(N:ℝ) := by
    unfold logScale RepulsiveChaos.logScale
    linarith [Real.log_le_sub_one_of_pos (show 0<2*(N:ℝ) by positivity)]
  have hL2 : logScale N^2≤4*(N:ℝ)^2 := by
    nlinarith [pow_le_pow_left₀ (by linarith : 0≤logScale N) hL' 2]
  let H := hc (scH N) N
  let r := contactRPlus N
  have hH : 0<H := by unfold H hc scH scD scW powScale; positivity
  have hh1 : scH N≤1 := by unfold scH powScale; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hsc := contact_step_scales N hN1
  have hr : 0<r := hsc.2.2.2.2.1
  have hr1 : r≤1 := hsc.2.2.2.2.2.1.trans (hsc.2.2.2.2.2.2.trans hh1)
  have hHsmall : H≤1/4 := by
    have hh := hn₁ N (by omega)
    have hp : 0<(N:ℝ)^(279816/1000000:ℝ) := Real.rpow_pos_of_pos hn0 _
    unfold H
    rw [hsc.1,show -(279816:ℝ)/1000000= -(279816/1000000:ℝ) by ring,Real.rpow_neg hn0.le]
    rw [inv_eq_one_div,div_le_iff₀ hp]
    linarith
  obtain ⟨J,hJ,hcat⟩ := contact_class_catalogue N hN2
  let k : Fin N→ℕ := fun j=>if hj : j∈S then Classical.choose (hcat (γ (τ j) (partner j)).2 (hvel (τ j) (hContact j hj).2.2.1 (partner j))) else 0
  have hk (j : Fin N) (hj : j∈S) :
      k j≤J ∧ SpeedClass N (contactClassB (k j)) (contactClassLo N (k j)) (contactClassHi N (k j)) (γ (τ j) (partner j)).2 ∧
      (k j=0 ∨ contactClassB (k j)*logScale N^2≤‖(γ (τ j) (partner j)).2‖) := by
    unfold k
    rw [dif_pos hj]
    exact Classical.choose_spec (hcat _ (hvel _ (hContact j hj).2.2.1 _))
  have hcount (k₀ : ℕ) (hk₀ : k₀<J+1) :
      ((S.filter (fun j=>k j=k₀)).card:ℝ)≤C₀*M*logScale N^12*pPlus (scH N) N := by
    let A := S.filter (fun j=>k j=k₀)
    by_cases hn : A.Nonempty
    swap
    · change (A.card:ℝ)≤_
      rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp
      unfold pPlus muPlus
      exact mul_nonneg (mul_nonneg (mul_nonneg hC₀.le (zero_le_one.trans hM)) (by positivity))
        (mul_nonneg (by unfold likelihoodScale; positivity)
          (add_nonneg (by norm_num) (div_nonneg (by unfold scH powScale; positivity) hH.le)))
    obtain ⟨j₀,hj₀⟩ := hn
    have hj₀S := (Finset.mem_filter.mp hj₀).1
    have hk₀' := (Finset.mem_filter.mp hj₀).2
    let B := contactClassB k₀
    let V₀ := contactClassLo N k₀
    let V₁ := contactClassHi N k₀
    let v₀ := (γ (τ j₀) (partner j₀)).2
    have hclass : SpeedClass N B V₀ V₁ v₀ := by
      have h := (hk j₀ hj₀S).2.1
      rw [hk₀'] at h
      exact h
    have hB : 1≤B := (contact_speed_parameters N hL B V₀ V₁ v₀ hclass).1
    have hB' : 0<B := zero_lt_one.trans_le hB
    let a := H/B
    have ha : 0<a := div_pos hH hB'
    have haH : a≤H := div_le_self hH.le hB
    have hV₁ : V₁≤2*(N:ℝ)^3 := by
      by_cases hlow : k₀=0
      · unfold V₁ contactClassHi contactClassB
        rw [hlow,pow_zero]
        norm_num
        nlinarith [mul_le_mul_of_nonneg_right hn20 (sq_nonneg (N:ℝ))]
      · have hv : B*logScale N^2≤‖v₀‖ := by
          have hh := (hk j₀ hj₀S).2.2
          rw [hk₀'] at hh
          exact hh.resolve_left hlow
        have hv' : logScale N^2/2≤‖v₀‖ := by
          have hh := le_mul_of_one_le_left (sq_nonneg (logScale N)) hB
          exact (show logScale N^2/2≤logScale N^2 by nlinarith [sq_nonneg (logScale N)]).trans (hh.trans hv)
        have hFast' := hFast (τ j₀) (hContact j₀ hj₀S).2.2.1
        have hmem : partner j₀∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(γ (τ j₀) i).2‖) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩
        have h1 := (Finset.single_le_sum (f:=fun i=>1+‖(γ (τ j₀) i).2‖)
          (fun i _=>by positivity) hmem).trans hFast'
        have hp : likelihoodScale N≤(N:ℝ) := by
          unfold likelihoodScale
          calc
            _ ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
            _ = _ := by rw [Real.rpow_one]
        have hNcs : 2*Cs≤N := hn₂.trans (by exact_mod_cast (show n₂≤N by omega))
        change 4*B*logScale N^2≤_
        nlinarith [mul_le_mul_of_nonneg_left hp hCs,mul_le_mul_of_nonneg_right hNcs hn0.le]
    have hlen (v : Pos) (hlo : V₀≤‖v‖) (hhi : ‖v‖≤V₁) :
        a≤10*H*logScale N^2/(logScale N^2+‖v‖) := by
      have hL0 : 0<logScale N^2 := by positivity
      have hh : logScale N^2+‖v‖≤5*B*logScale N^2 := by
        change ‖v‖≤4*B*logScale N^2 at hhi
        nlinarith [mul_le_mul_of_nonneg_right hB (sq_nonneg (logScale N))]
      apply (le_div_iff₀ (by positivity : 0<logScale N^2+‖v‖)).mpr
      calc
        _ ≤ a*(5*B*logScale N^2) := mul_le_mul_of_nonneg_left hh ha.le
        _ = 5*H*logScale N^2 := by unfold a; field_simp
        _ ≤ _ := by linarith [mul_nonneg hH.le (sq_nonneg (logScale N))]
    have hboxnum : tf*logScale N^2+20*r+a*(2*(N:ℝ)^3)≤(N:ℝ)^3 := by
      have h1 := mul_le_mul (hth.trans hh1) hL2 (sq_nonneg _) (by norm_num : (0:ℝ)≤1)
      have h2 := mul_le_mul_of_nonneg_left hr1 (by norm_num : (0:ℝ)≤20)
      have h3 := mul_le_mul_of_nonneg_right (haH.trans hHsmall) (by positivity : 0≤2*(N:ℝ)^3)
      nlinarith [mul_le_mul_of_nonneg_right hn20 (sq_nonneg (N:ℝ))]
    let e := A.equivFin.symm
    let ii : Fin A.card→Fin N := fun j=>(e j).val
    have hii (j : Fin A.card) : ii j∈A := (e j).property
    have hinj : Function.Injective ii := fun j j' h=>e.injective (Subtype.ext h)
    let tt := fun j : Fin A.card=>τ (ii j)
    let yy := fun j : Fin A.card=>(γ 0 (ii j)).1+tt j•(γ 0 (ii j)).2
    let pp := fun j : Fin A.card=>partner (ii j)
    have ht' (j : Fin A.card) : tt j∈Icc 0 tf := (hContact _ (Finset.mem_filter.mp (hii j)).1).2.2.1
    have hslow (j : Fin A.card) : ii j∉Del ∧ ‖(γ 0 (ii j)).2‖≤logScale N^2 :=
      ⟨(hContact _ (Finset.mem_filter.mp (hii j)).1).1,(hContact _ (Finset.mem_filter.mp (hii j)).1).2.1⟩
    have hTube' : ContactTubes tt yy a (20*r) M V₀ V₁ :=
      contact_tubes_from_free (γ 0) Del tf H r r a M V₀ V₁ htf (hth.trans hh1) ha.le hr.le le_rfl
        (by linarith) hV₁ hbox hboxnum hlen hTube tt ii hinj ht' hslow
    have hcont (j : Fin A.card) : pp j∈U ∧ ‖(γ (tt j) (pp j)).1-yy j‖≤3*r ∧
        SpeedClass N B V₀ V₁ (γ (tt j) (pp j)).2 := by
      obtain ⟨hj,hkj⟩ := Finset.mem_filter.mp (hii j)
      obtain ⟨_,_,_,hp,hd⟩ := hContact _ hj
      have hc := (hk (ii j) hj).2.1
      rw [hkj] at hc
      exact ⟨hp,hd,hc⟩
    have hn' : (A.card:ℝ)≤(N:ℝ)^10 := by
      have h : (A.card:ℝ)≤N := by exact_mod_cast (A.card_le_univ.trans_eq (Fintype.card_fin N))
      exact h.trans (by
        have hge : (N:ℝ)≤(N:ℝ)^1 := by simp
        exact hge.trans (pow_le_pow_right₀ hn1 (by omega)))
    exact hClass N (by omega) hN2 β hβ ζ hζ P hW hε hk0 hkP γ tf htf hth hS U hcard hScalar hExt hFast
      A.card hn' B V₀ V₁ M hM v₀ hclass tt yy ht' hTube' pp hcont
  have hcardeq : S.card=∑ k₀∈Finset.range (J+1),(S.filter (fun j=>k j=k₀)).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun hj=>⟨hj,by have hh := (hk j hj).1; omega⟩,fun hj=>hj.1⟩
  calc
    _ = ∑ k₀∈Finset.range (J+1),((S.filter (fun j=>k j=k₀)).card:ℝ) := by exact_mod_cast hcardeq
    _ ≤ ∑ _k∈Finset.range (J+1),C₀*M*logScale N^12*pPlus (scH N) N :=
      Finset.sum_le_sum fun k₀ hk₀=>hcount k₀ (Finset.mem_range.mp hk₀)
    _ = (J+1:ℝ)*(C₀*M*logScale N^12*pPlus (scH N) N) := by simp [nsmul_eq_mul]
    _ ≤ (10*logScale N)*(C₀*M*logScale N^12*pPlus (scH N) N) :=
      mul_le_mul_of_nonneg_right (by linarith) (by unfold pPlus muPlus; exact mul_nonneg (mul_nonneg (mul_nonneg hC₀.le (zero_le_one.trans hM)) (by positivity)) (mul_nonneg (by unfold likelihoodScale; positivity) (add_nonneg (by norm_num) (div_nonneg (by unfold scH powScale; positivity) hH.le))))
    _ = _ := by ring

end ChaosF.Proofs
