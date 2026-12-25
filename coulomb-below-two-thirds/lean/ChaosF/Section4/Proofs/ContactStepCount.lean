module
public import ChaosF.Section4.Proofs.ContactAllClasses
public import ChaosF.Section4.Proofs.ContactSelectMarks

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S4
set_option backward.isDefEq.respectTransparency false

/-- Count all regular labels making contact with the fixed set on a
step. Both tube deletions and the fast launch labels are restored. -/
theorem contact_step_count (CR C Cs Ce Cw Cf₀ : ℝ) (mw : ℕ)
    (hCR : 1≤CR) (hC : 0≤C) (hCs : 0≤Cs) (hCe : 0≤Ce) (hCw : 0<Cw) (hCf₀ : 0≤Cf₀) :
    ∃ C' : ℝ,0<C' ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N → ∀ β,BetaRange β →
      ∀ (ζ : ℝ→ℝ),Cutoff ζ → ∀ P : Work.Pars,P.U=scW N → P.ε=coreRadius β N →
      P.k≤CR*likelihoodScale N →
      ∀ (I : Step N) (Z : ℝ → Config N), I.a≤I.b → I.b-I.a ≤ scH N → I.d=scd N →
      (∀ i,i∉I.J→∀ u∈Icc I.a I.b,
        ‖(Z u i).1-((Z I.a i).1+(u-I.a)•(Z I.a i).2)‖ ≤ scd N/8) →
      (∀ i,‖Z I.a i‖≤(N:ℝ)^3) →
      (∑ i∈regularFast (Z I.a),(1+‖(Z I.a i).2‖)≤Cf₀*likelihoodScale N) →
      ContactWideTest (Z I.a) Cw mw →
      let γ := fun u=>Z (I.a+u)
      let tf := I.b-I.a
      Work.Data ζ P (1/100000) Ce 3 I.J (fun _=>0) γ tf →
      ContactScalarInput ζ P I.J γ tf C eta →
      (∫ u in (0:ℝ)..tf,contactExtSum ζ P.ε I.J γ u)≤Ce*P.k*scBigH N →
      (∀ u∈Icc 0 tf,∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(γ u i).2‖),(1+‖(γ u i).2‖)≤Cs*likelihoodScale N) →
      ((contactSeeds I Z).card:ℝ)≤C'*logScale N^(mw+13)*pPlus (scH N) N := by
  obtain ⟨C₁,hC₁,N₀,hAll⟩ := contact_all_classes_bound CR C Cs Ce hCR hC hCs hCe
  let C' := C₁*(1+2*Cw)+Cw+Cf₀
  have hC' : 0<C' := by unfold C'; positivity
  refine ⟨C',hC',N₀,?_⟩
  intro N hN hN2 β hβ ζ hζ P hW hε hk I Z hab htf hd hpos hbox hfast hwide γ tf hData hScalar hExt hFast
  have hL : 1≤logScale N := mid_logScale_one_le N hN2
  have hL0 : 0≤logScale N := by linarith
  obtain ⟨Del,hDel,hTube⟩ := hwide
  let M := 1+2*Cw*logScale N^mw
  have hM : 1≤M := le_add_of_nonneg_right (by positivity)
  obtain ⟨S,τ,partner,hCount,hContact⟩ := contact_select_marks (by omega) I Z Del hab hd hpos
  have hbox' (i : Fin N) : ‖(γ 0 i).1‖≤(N:ℝ)^3 := by
    change ‖(Z (I.a+0) i).1‖≤_
    rw [add_zero]
    exact (norm_fst_le _).trans (hbox i)
  have hvel (u : ℝ) (hu : u∈Icc 0 tf) (i : Fin N) : ‖(γ u i).2‖≤(N:ℝ)^3 := by
    exact (norm_snd_le _).trans (by simpa [Real.rpow_natCast] using hData.box i u hu)
  have hTube' (x v : Pos) (hx : ‖x‖≤2*(N:ℝ)^3) (hv : ‖v‖≤2*(N:ℝ)^3)
      (u₀ : ℝ) (hu₀ : u₀∈Icc (-1:ℝ) 1) (l : ℝ)
      (hl : l∈Icc 0 (10*hc (scH N) N*logScale N^2/(logScale N^2+‖v‖))) :
      ((Delᶜ.filter (fun i=>‖(γ 0 i).2‖≤logScale N^2 ∧
          ∃ u∈Icc u₀ (u₀+l),‖x+(u-u₀)•v-((γ 0 i).1+u•(γ 0 i).2)‖≤20*contactRPlus N)).card:ℝ)≤M := by
    have h := hTube x v hx hv u₀ hu₀ l hl
    simpa only [γ,add_zero] using h.trans (le_add_of_nonneg_left (by norm_num))
  have hContact' : ∀ j∈S,j∉Del ∧ ‖(γ 0 j).2‖≤logScale N^2 ∧ τ j∈Icc 0 tf ∧ partner j∈I.J ∧
        ‖(γ (τ j) (partner j)).1-((γ 0 j).1+τ j•(γ 0 j).2)‖≤3*contactRPlus N := by
    intro j hj
    simpa only [γ,add_zero,tf] using hContact j hj
  have hBound := hAll N hN hN2 β hβ ζ hζ P hW hε (zero_le_one.trans hData.pos.2.2.1) hk
    γ tf (sub_nonneg.mpr hab) htf hData.system I.J hData.card hScalar hExt hFast hbox' hvel Del M hM hTube'
    S τ partner hContact'
  have hfast_card : ((regularFast (Z I.a)).card:ℝ)≤Cf₀*likelihoodScale N := by
    calc
      _ = ∑ _i∈regularFast (Z I.a),(1:ℝ) := by simp
      _ ≤ ∑ i∈regularFast (Z I.a),(1+‖(Z I.a i).2‖) := Finset.sum_le_sum fun i hi=>le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ _ := hfast
  have hM' : M≤(1+2*Cw)*logScale N^mw := by
    unfold M
    have h := one_le_pow₀ hL (n:=mw)
    nlinarith
  have hp0 : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hmu : 1 ≤ muPlus (scH N) N := by unfold muPlus; exact le_add_of_nonneg_right (by unfold hc scH scD scW powScale; positivity)
  have hp : likelihoodScale N≤pPlus (scH N) N := by unfold pPlus; exact le_mul_of_one_le_right hp0 hmu
  have hp' : 0≤pPlus (scH N) N := hp0.trans hp
  have hpow : 1≤logScale N^(mw+13) := one_le_pow₀ hL
  have hpow' : logScale N^mw≤logScale N^(mw+13) := pow_le_pow_right₀ hL (by omega)
  have hCount' : ((contactSeeds I Z).card:ℝ)≤(S.card:ℝ)+Del.card+(regularFast (Z I.a)).card := by exact_mod_cast hCount
  calc
    _ ≤ (S.card:ℝ)+Del.card+(regularFast (Z I.a)).card := hCount'
    _ ≤ C₁*M*logScale N^13*pPlus (scH N) N+Cw*logScale N^mw*likelihoodScale N+Cf₀*likelihoodScale N :=
      add_le_add (add_le_add hBound hDel) hfast_card
    _ ≤ C₁*((1+2*Cw)*logScale N^mw)*logScale N^13*pPlus (scH N) N+
        Cw*logScale N^(mw+13)*pPlus (scH N) N+Cf₀*logScale N^(mw+13)*pPlus (scH N) N := by
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM' hC₁.le) (by positivity)) hp'
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hpow' hCw.le) hp hp0 (by positivity)
      · exact mul_le_mul (le_mul_of_one_le_right hCf₀ hpow) hp hp0 (by positivity)
    _ = _ := by unfold C'; rw [pow_add]; ring

end ChaosF.Proofs
