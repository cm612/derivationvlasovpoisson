module
public import ChaosF.Section4.Proofs.ContactListInitial
public import ChaosF.Section4.Proofs.ContactCatalogue
public import ChaosF.Section4.Proofs.RegularTests
public import ChaosF.Section4.Proofs.ContactListBall
public import ChaosF.Section4.Proofs.ContactOmittedSpeed
public import ChaosF.Section4.Proofs.ContactListVisit
public import ChaosF.Section4.Proofs.ContactListRowsRefine

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
theorem contact_list_det {N : ℕ} (hN : 8≤N) (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hZ : E.Solution Z) (ht : I.InTime E.T)
    (hh : 0<I.h) (hh1 : I.h≤1) (hd : 0<I.d) (hdD : I.d ≤ scD N) (hD1 : scD N≤1)
    (hnarrow : (N:ℝ)*I.h*I.d^2≤1) (hCsmall : Cf*I.h^2≤I.d)
    (Λ δ Cpack : ℝ) (hΛ : 1≤Λ) (hδ : δ≤I.d/8) (hCpack : 0<Cpack) (m : ℕ)
    (hpack : ∀ (X : Fin N→Pos) (S : Finset (Fin N)) (d M : ℝ),0<d → 1≤M →
      (∀ x : Pos,((S.filter fun j=>‖X j-x‖≤d).card:ℝ)≤M) →
      ∀ x : Pos,∑ j∈S,(max d ‖x-X j‖^3)⁻¹≤Cpack*M*Real.log (2*N)/d^3)
    (hP : I.P=likelihoodScale N+(I.touched Z).card)
    (Ex : Finset (Fin N)) (hEx : (Ex.card:ℝ)≤Λ*likelihoodScale N)
    (hGood : ∀ i,i∉I.J→i∉Ex→(I.regComp Z i).card ≤ m ∧ ∀ u∈Icc I.a I.b,‖(Z u i).2‖≤2*logScale N^2)
    (hpos : ∀ i,i∉I.J→∀ u∈Icc I.a I.b,∀ back,
      ‖(Z u i).1-(I.ref E Z back u i).1‖≤δ ∧
      ‖(Z u i).1-((Z (I.from' back) i).1+(u-I.from' back)•(Z (I.from' back) i).2)‖≤δ)
    (hFast : ∀ u∈Icc I.a I.b,∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(Z u i).2‖),(1+‖(Z u i).2‖)≤Λ*likelihoodScale N)
    (Del : Bool→Finset (Fin N)) (DD : Finset (Fin N))
    (hDel : ∀ back,((Del back).card:ℝ)≤Λ*likelihoodScale N) (hDD : (DD.card:ℝ)≤Λ*likelihoodScale N)
    (hbox : ∀ back i,‖Z (I.from' back) i‖≤(N:ℝ)^3)
    (hTube : ∀ back,∀ x v : Pos,‖x‖≤2*(N:ℝ)^3→‖v‖≤2*(N:ℝ)^3 →
      ∀ u₀∈Icc (-1:ℝ) 1,∀ l∈Icc 0 (10*I.h*logScale N^2/(logScale N^2+‖v‖)),
      (((Del back)ᶜ.filter fun i=>‖(Z (I.from' back) i).2‖≤logScale N^2 ∧
        ∃ u∈Icc u₀ (u₀+l),‖x+(u-u₀)•v-((Z (I.from' back) i).1+u•(Z (I.from' back) i).2)‖≤20*I.d).card:ℝ)≤
        Λ*(1+(N:ℝ)*I.h*I.d^2))
    (hTubeD : ∀ x v : Pos,‖x‖≤2*(N:ℝ)^3→‖v‖≤2*(N:ℝ)^3 →
      ∀ u₀∈Icc (-1:ℝ) 1,∀ l∈Icc 0 (10*scD N*logScale N^2/(logScale N^2+‖v‖)),
      ((DDᶜ.filter fun i=>‖(Z I.a i).2‖≤logScale N^2 ∧
        ∃ u∈Icc u₀ (u₀+l),‖x+(u-u₀)•v-((Z I.a i).1+u•(Z I.a i).2)‖≤20*scD N).card:ℝ)≤2*Λ) :
    let K₀ := 5*(2+3*(m:ℝ))
    let K₁ := (1+3*(m:ℝ))*(K₀+8*(m:ℝ)*(2*K₀+1))
    let C₀ := 3*(2*K₁+1)+4*Cpack+2
    ∃ S : Finset (Fin N),I.IsContactList E Z δ (C₀*Λ^2*logScale N^4) m S := by
  intro K₀ K₁ C₀
  have hN2 : 2≤N := by omega
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn8 : (8:ℝ)≤N := by exact_mod_cast hN
  have hL := mid_logScale_one_le N hN2
  have hL0 : 0≤logScale N := by linarith
  have hL2 : 1≤logScale N^2 := one_le_pow₀ hL
  have hL4 : 1≤logScale N^4 := one_le_pow₀ hL
  have hΛ0 : 0<Λ := by linarith
  have hK₀ : 0<K₀ := by unfold K₀; positivity
  have hK₁ : 0<K₁ := by unfold K₁; positivity
  have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hP0 : 0≤I.P := by rw [hP]; positivity
  have hpP : likelihoodScale N≤I.P := by rw [hP]; exact le_add_of_nonneg_right (by positivity)
  have hdD0 : 0<scD N := hd.trans_le hdD
  have hq : 0<charge N := by unfold RepulsiveChaos.charge; positivity
  let F := fun back=>regularFast (Z (I.from' back))
  have hF (back : Bool) : ((F back).card:ℝ)≤Λ*likelihoodScale N := by
    have hsub : F back⊆Finset.univ.filter (fun i=>logScale N^2/2≤‖(Z (I.from' back) i).2‖) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      have he : logScale N^2<‖(Z (I.from' back) i).2‖ := (Finset.mem_filter.mp hi).2
      nlinarith
    calc
      _ = ∑ _i∈F back,(1:ℝ) := by simp
      _ ≤ ∑ i∈F back,(1+‖(Z (I.from' back) i).2‖) := Finset.sum_le_sum fun i _=>le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>by positivity)).trans (hFast (I.from' back) (miss_from_mem ht back))
  let D := Del false∪Del true∪DD∪F false∪F true
  have hD : (D.card:ℝ)≤5*Λ*likelihoodScale N := by
    have h1 : (((Del false∪Del true):Finset (Fin N)).card:ℝ)≤(Del false).card+(Del true).card := by exact_mod_cast Finset.card_union_le (Del false) (Del true)
    have h2 : (((Del false∪Del true∪DD):Finset (Fin N)).card:ℝ)≤(Del false∪Del true).card+DD.card := by exact_mod_cast Finset.card_union_le (Del false∪Del true) DD
    have h3 : (((Del false∪Del true∪DD∪F false):Finset (Fin N)).card:ℝ)≤(Del false∪Del true∪DD).card+(F false).card := by exact_mod_cast Finset.card_union_le (Del false∪Del true∪DD) (F false)
    have h4 : (D.card:ℝ)≤(Del false∪Del true∪DD∪F false).card+(F true).card := by exact_mod_cast Finset.card_union_le (Del false∪Del true∪DD∪F false) (F true)
    linarith only [h1,h2,h3,h4,hDel false,hDel true,hDD,hF false,hF true]
  obtain ⟨S,hS,hSD⟩ := contact_list_initial I Z Ex D m (likelihoodScale N) (5*Λ) hp (by linarith) hP
    (hEx.trans (by nlinarith [mul_nonneg hΛ0.le hp])) hD hGood
  have hScard : (Sᶜ.card:ℝ)≤K₀*Λ*I.P := hS.missing.trans_eq (by unfold K₀; ring)
  have hnotD (i : Fin N) (hi : i∈S) : i∉D := Finset.disjoint_left.mp hSD hi
  have hslow (back : Bool) (i : Fin N) (hi : i∈S) : i∉Del back ∧ ‖(Z (I.from' back) i).2‖≤logScale N^2 := by
    have he := hnotD i hi
    cases back
    · exact ⟨fun h=>he (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))),
      le_of_not_gt (fun h=>he (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))))⟩
    · exact ⟨fun h=>he (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))),
      le_of_not_gt (fun h=>he (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))⟩
  have hslowD (i : Fin N) (hi : i∈S) : i∉DD ∧ ‖(Z I.a i).2‖≤logScale N^2 :=
    ⟨fun h=>hnotD i hi (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))), (hslow false i hi).2⟩
  have hreg (i : Fin N) (hi : i∈S) (u : ℝ) (hu : u∈Icc I.a I.b) (back : Bool) :=
    hpos i (Finset.disjoint_left.mp hS.avoid hi) u hu back
  have hLnum : logScale N≤2*(N:ℝ) := by
    unfold logScale RepulsiveChaos.logScale
    linarith [Real.log_le_sub_one_of_pos (show 0<2*(N:ℝ) by positivity)]
  have hLnum2 : logScale N^2≤4*(N:ℝ)^2 := by nlinarith [pow_le_pow_left₀ hL0 hLnum 2]
  have hboxnum (u : ℝ) (hu : u∈Icc I.a I.b) (r' : ℝ) (hr' : r' ≤ scD N) :
      |u-I.a| *logScale N^2+2*r'≤(N:ℝ)^3 := by
    have ht' : |u-I.a|≤1 := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2,ht.length]
    have h1 := mul_le_mul ht' hLnum2 (sq_nonneg _) (by norm_num : (0:ℝ)≤1)
    have h2 := hr'.trans hD1
    nlinarith [mul_le_mul_of_nonneg_right hn8 (sq_nonneg (N:ℝ))]
  have htime (u : ℝ) (hu : u∈Icc I.a I.b) : u-I.a∈Icc (-1:ℝ) 1 := ⟨by linarith [hu.1],by linarith [hu.2,ht.length]⟩
  have hYphys (i : Fin N) (hi : i∈S) (u : ℝ) (hu : u∈Icc I.a I.b) :
      ‖(Z u i).1-((Z I.a i).1+(u-I.a)•(Z I.a i).2)‖≤I.d :=
    (hreg i hi u hu false).2.trans (by linarith)
  have hYref (i : Fin N) (hi : i∈S) (u : ℝ) (hu : u∈Icc I.a I.b) (back : Bool) :
      ‖(I.ref E Z back u i).1-((Z I.a i).1+(u-I.a)•(Z I.a i).2)‖≤I.d := by
    have he := norm_sub_le_norm_sub_add_norm_sub (I.ref E Z back u i).1 (Z u i).1 ((Z I.a i).1+(u-I.a)•(Z I.a i).2)
    rw [norm_sub_rev (I.ref E Z back u i).1 (Z u i).1] at he
    have hfree := (hreg i hi u hu false).2
    change ‖(Z u i).1-((Z I.a i).1+(u-I.a)•(Z I.a i).2)‖≤δ at hfree
    linarith [(hreg i hi u hu back).1,hfree]
  have hTube0 (x v : Pos) (hx : ‖x‖≤2*(N:ℝ)^3) (hv : ‖v‖≤2*(N:ℝ)^3) (u₀ : ℝ)
      (hu₀ : u₀∈Icc (-1:ℝ) 1) (l : ℝ) (hl : l∈Icc 0 (10*I.h*logScale N^2/(logScale N^2+‖v‖))) :
      (((Del false)ᶜ.filter fun i=>‖(Z I.a i).2‖≤logScale N^2 ∧ ∃ u∈Icc u₀ (u₀+l),
        ‖x+(u-u₀)•v-((Z I.a i).1+u•(Z I.a i).2)‖≤20*I.d).card:ℝ)≤2*Λ :=
    (hTube false x v hx hv u₀ hu₀ l hl).trans ((mul_le_mul_of_nonneg_left (show 1+(N:ℝ)*I.h*I.d^2≤2 by linarith) hΛ0.le).trans_eq (by ring))
  have hball (u : ℝ) (hu : u∈Icc I.a I.b) (x : Pos) :
      ((S.filter fun i=>‖(Z u i).1-x‖ ≤ scD N).card:ℝ)≤2*Λ ∧
      ∀ back,((S.filter fun i=>‖(I.ref E Z back u i).1-x‖ ≤ scD N).card:ℝ)≤2*Λ := by
    exact ⟨contact_ball_from_tube (Z I.a) DD S (scD N) (u-I.a) (scD N) (2*Λ) hdD0 hdD0 (htime u hu) (by positivity)
      (fun i=>(norm_fst_le _).trans (hbox false i)) hslowD (hboxnum u hu (scD N) le_rfl) hTubeD (fun i=>(Z u i).1)
      (fun i hi=>(hYphys i hi u hu).trans hdD) x,
      fun back=>contact_ball_from_tube (Z I.a) DD S (scD N) (u-I.a) (scD N) (2*Λ) hdD0 hdD0 (htime u hu) (by positivity)
      (fun i=>(norm_fst_le _).trans (hbox false i)) hslowD (hboxnum u hu (scD N) le_rfl) hTubeD (fun i=>(I.ref E Z back u i).1)
      (fun i hi=>(hYref i hi u hu back).trans hdD) x⟩
  have hballSmall (u : ℝ) (hu : u∈Icc I.a I.b) (x : Pos) :
      ((S.filter fun i=>‖(Z u i).1-x‖≤I.d).card:ℝ)≤2*Λ ∧
      ∀ back,((S.filter fun i=>‖(I.ref E Z back u i).1-x‖≤I.d).card:ℝ)≤2*Λ := by
    exact ⟨contact_ball_from_tube (Z I.a) (Del false) S I.d (u-I.a) I.h (2*Λ) hd hh (htime u hu) (by positivity)
      (fun i=>(norm_fst_le _).trans (hbox false i)) (hslow false) (hboxnum u hu I.d hdD) hTube0 (fun i=>(Z u i).1)
      (fun i hi=>hYphys i hi u hu) x,
      fun back=>contact_ball_from_tube (Z I.a) (Del false) S I.d (u-I.a) I.h (2*Λ) hd hh (htime u hu) (by positivity)
      (fun i=>(norm_fst_le _).trans (hbox false i)) (hslow false) (hboxnum u hu I.d hdD) hTube0 (fun i=>(I.ref E Z back u i).1)
      (fun i hi=>hYref i hi u hu back) x⟩
  let Bvisit := 4*Λ*((1+logScale N^2)*(K₀*Λ*I.P)+Λ*I.P)
  have hBvisit : 0≤Bvisit := by unfold Bvisit; positivity
  have hColumn (back : Bool) : ∑ j∈Sᶜ,((contactRefVisit I E Z S back j).card:ℝ)≤Bvisit := by
    calc
      _ ≤ ∑ j∈Sᶜ,2*(1+‖(Z (I.from' back) j).2‖)*Λ*(1+(N:ℝ)*I.h*I.d^2) :=
        Finset.sum_le_sum fun j _=>(contact_ref_visit_column I E Z hE ht hN2 hh hh1 hd hCsmall S (Del back) Λ 0 hΛ0.le back
          (hbox back) (hslow back) (by simpa using hTube back) j).trans_eq (by simp)
      _ ≤ ∑ j∈Sᶜ,4*Λ*(1+‖(Z (I.from' back) j).2‖) := Finset.sum_le_sum fun j _=>by
        have he := mul_le_mul_of_nonneg_left (show 1+(N:ℝ)*I.h*I.d^2≤2 by linarith) (show 0≤2*(1+‖(Z (I.from' back) j).2‖)*Λ by positivity)
        linarith only [he]
      _ = 4*Λ*(∑ j∈Sᶜ,(1+‖(Z (I.from' back) j).2‖)) := by rw [Finset.mul_sum]
      _ ≤ Bvisit := by
        have hu : I.from' back∈Icc I.a I.b := miss_from_mem ht back
        have hw := contact_weighted_omission (Z (I.from' back)) Sᶜ Λ (hFast _ hu)
        unfold Bvisit
        exact mul_le_mul_of_nonneg_left (hw.trans (add_le_add (mul_le_mul_of_nonneg_left hScard (by positivity)) (mul_le_mul_of_nonneg_left hpP hΛ0.le))) (by positivity)
  obtain ⟨S₁,hS₁,hcard₁,hclosed₁,hvisit⟩ := contact_list_remove_visits I E Z S m Bvisit hBvisit hd δ hδ hS.closed hS.bounded
    (fun i hi u hu back=>(hreg i hi u hu back).1) hColumn
  let B := Cpack*(2*Λ)*logScale N*charge N/I.d^3
  have hB : 0<B := by unfold B; positivity
  have hRow (X : Fin N→Pos) (hBall : ∀ x,(S.filter (fun i=>‖X i-x‖≤I.d)).card≤(2*Λ)) (x : Pos) :
      ∑ j∈S₁,contactRowKernel (charge N) I.d x (X j)≤B := by
    have hPack := hpack X S I.d (2*Λ) hd (by linarith) hBall x
    have hPack' : (∑ j∈S,(max I.d ‖x-X j‖^3)⁻¹)≤Cpack*(2*Λ)*logScale N/I.d^3 := hPack
    calc
      _ ≤ ∑ j∈S,contactRowKernel (charge N) I.d x (X j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS₁ (fun j _ _=>contact_row_kernel_nonneg _ _ hq.le hd _ _)
      _ = charge N*(∑ j∈S,(max I.d ‖x-X j‖^3)⁻¹) := by unfold contactRowKernel; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [div_eq_mul_inv]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hPack' hq.le).trans_eq (by unfold B; ring)
  -- The row kernel uses (max d r)^3, whereas notation (max d r^3) is parsed
  -- by the original packing theorem exactly as the parenthesized norm.
  obtain ⟨S₂,hS₂,hcard₂,hclosed₂,hrows⟩ := contact_list_rows_refine I Z E hE hZ ht hh hd hq.le B hB S₁ m hclosed₁
    (fun i hi=>hS.bounded i (hS₁ hi))
    (fun u hu x=>hRow (fun j=>(Z u j).1) (fun x=>(hballSmall u hu x).1) x)
    (fun back u hu x=>hRow (fun j=>(I.ref E Z back u j).1) (fun x=>(hballSmall u hu x).2 back) x)
  have hS₂' : S₂⊆S := hS₂.trans hS₁
  have hΛ2 : Λ≤Λ^2 := by nlinarith
  have hLL : 1+logScale N^2≤2*logScale N^2 := by linarith
  have hcard₂' : (S₂ᶜ.card:ℝ)≤K₁*Λ^2*logScale N^2*I.P := by
    have hBvisit' : Bvisit≤4*(2*K₀+1)*Λ^2*logScale N^2*I.P := by
      unfold Bvisit
      have h1 := mul_le_mul_of_nonneg_right hLL (show 0≤K₀*Λ*I.P by positivity)
      have h2 := le_mul_of_one_le_left (show 0≤Λ*I.P by positivity) hL2
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0≤4*Λ by positivity)]
    have hScard' : (Sᶜ.card:ℝ)≤K₀*Λ^2*logScale N^2*I.P := by
      refine hScard.trans ?_
      have he := le_mul_of_one_le_right (show 0≤K₀*Λ^2 by positivity) hL2
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hΛ2 hK₀.le).trans he) hP0
    have h1 := hcard₁.trans (add_le_add hScard' (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBvisit' (by norm_num)) (by positivity : 0≤(m:ℝ))))
    refine hcard₂.trans ((mul_le_mul_of_nonneg_left h1 (show 0≤1+3*(m:ℝ) by positivity)).trans_eq ?_)
    unfold K₁; ring
  have hCont (i : Fin N) : ContinuousOn (fun u=>(Z u i).2) (Icc I.a I.b) :=
    (continuous_snd.comp ((continuous_apply i).comp (continuous_iff_continuousAt.mpr fun t=>(hZ.2 t).continuousAt))).continuousOn
  have homit := contact_omitted_speed_integral Z S₂ᶜ I.a I.b I.h Λ ht.order ht.length hh hCont hFast
  have hFinal : 1≤C₀*Λ^2*logScale N^4 := by
    have hC : 1≤C₀ := by unfold C₀; nlinarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hΛ)) hL4
  have hC₁ : 2*Λ≤C₀*Λ^2*logScale N^4 := by
    have hC : 2≤C₀ := by unfold C₀; nlinarith
    have he := mul_le_mul hC hΛ2 (by positivity) (by positivity)
    exact he.trans (le_mul_of_one_le_right (by positivity) hL4)
  have hrowC : 2*I.h*B≤C₀*Λ^2*logScale N^4*(I.h*charge N/I.d^3) := by
    unfold B
    have hC : 4*Cpack≤C₀ := by unfold C₀; nlinarith
    have hL' : logScale N≤logScale N^4 := by simpa using (pow_le_pow_right₀ hL (by norm_num : 1≤4))
    have he := mul_le_mul (mul_le_mul hC hΛ2 hΛ0.le (by positivity)) hL' hL0 (by positivity)
    have he' := mul_le_mul_of_nonneg_right he (show 0≤I.h*charge N/I.d^3 by positivity)
    convert he' using 1 <;> ring
  have homit' : (∑ j∈S₂ᶜ,(1+‖(Z I.a j).2‖+‖(Z I.b j).2‖+I.h⁻¹*(∫ u in I.a..I.b,‖(Z u j).2‖)))≤C₀*Λ^2*logScale N^4*I.P := by
    refine homit.trans ?_
    have h1 := mul_le_mul hLL hcard₂' (by positivity : 0≤(S₂ᶜ.card:ℝ)) (by positivity : 0≤2*logScale N^2)
    have h2 := mul_le_mul_of_nonneg_right hΛ2 hp
    have h3 := (mul_le_mul_of_nonneg_left hpP (show 0≤Λ^2 by positivity))
    have h4 := le_mul_of_one_le_left (show 0≤Λ^2*I.P by positivity) hL4
    unfold C₀
    nlinarith [show 0≤(4*Cpack+2)*Λ^2*logScale N^4*I.P by positivity]
  refine ⟨S₂,⟨⟨hclosed₂,?_,fun i hi=>hS.bounded i (hS₂' hi),fun i hi u hu=>hS.speed i (hS₂' hi) u hu,?_⟩,
    (fun i hi u hu back=>(hreg i (hS₂' hi) u hu back).1),?_,?_,?_,?_,homit'⟩⟩
  · exact Finset.disjoint_left.mpr fun i hi hJ=>Finset.disjoint_left.mp hS.avoid (hS₂' hi) hJ
  · refine hcard₂'.trans ?_
    have he : K₁≤C₀ := by unfold C₀; nlinarith
    have hL' : logScale N^2≤logScale N^4 := pow_le_pow_right₀ hL (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right he (sq_nonneg Λ)) hL' (by positivity) (by positivity)) hP0
  · intro back i hi j hij hv
    exact hvisit back i (hS₂ hi) j hij.symm hv
  · intro u hu x
    refine ⟨(by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hS₂') : (_:ℝ)≤_).trans ((hball u hu x).1.trans hC₁),?_⟩
    intro back
    exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hS₂') : (_:ℝ)≤_).trans ((hball u hu x).2 back |>.trans hC₁)
  · intro u hu x
    refine ⟨(by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hS₂') : (_:ℝ)≤_).trans ((hballSmall u hu x).1.trans hC₁),?_⟩
    intro back
    exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hS₂') : (_:ℝ)≤_).trans ((hballSmall u hu x).2 back |>.trans hC₁)
  · intro i hi
    exact ⟨(hrows i hi).1.trans hrowC,fun back=>((hrows i hi).2 back).trans hrowC⟩
end ChaosF.Proofs
