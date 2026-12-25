module
public import ChaosF.Section4.Proofs.ContactStepCost
public import ChaosF.Section4.Proofs.ContactStepInsertion
public import ChaosF.Section4.Proofs.ContactIntegrability

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S4
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

/-- Deterministic step contact estimate for one speed class. The signed
scalar conclusion is supplied with constants fixed before the data. -/
theorem contact_step_class_bound (CR C Cs Ce : ℝ) (hCR : 1≤CR) (hC : 0≤C) (hCs : 0≤Cs) (hCe : 0≤Ce) :
    ∃ C' : ℝ,0<C' ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N → ∀ β, BetaRange β →
      ∀ (ζ : ℝ→ℝ),Cutoff ζ → ∀ P : Work.Pars,P.U=scW N → P.ε=coreRadius β N →
      0≤P.k → P.k≤CR*likelihoodScale N →
      ∀ (γ : ℝ→Config N) (tf : ℝ),0≤tf → tf≤scH N →
      Sparse.IsSystem ζ P.ε Finset.univ 0 tf γ (fun _ _=>0) →
      ∀ U : Finset (Fin N),(U.card:ℝ)≤P.k →
      ContactScalarInput ζ P U γ tf C eta →
      (∫ u in (0:ℝ)..tf,contactExtSum ζ P.ε U γ u)≤Ce*P.k*scBigH N →
      (∀ u∈Icc 0 tf,∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(γ u i).2‖),(1+‖(γ u i).2‖)≤Cs*likelihoodScale N) →
      ∀ (n : ℕ),(n:ℝ)≤(N:ℝ)^10 →
      ∀ B V₀ V₁ M : ℝ,1≤M → ∀ v₀ : Pos,SpeedClass N B V₀ V₁ v₀ →
      ∀ (t : Fin n→ℝ) (y : Fin n→Pos), (∀ j,t j∈Icc 0 tf) →
      ContactTubes t y (hc (scH N) N/B) (20*contactRPlus N) M V₀ V₁ →
      ∀ i : Fin n→Fin N, (∀ j,i j∈U ∧ ‖(γ (t j) (i j)).1-y j‖≤3*contactRPlus N ∧
        SpeedClass N B V₀ V₁ (γ (t j) (i j)).2) →
      (n:ℝ)≤C'*M*logScale N^12*pPlus (scH N) N := by
  let K₀ := 3744*CR+(144*C+576)*CR+12*Ce
  let C' := Real.exp 18*21168*(3*(CR+2*Cs)+2*CR*K₀)
  have hK₀ : 0≤K₀ := by unfold K₀; positivity [show 0≤CR by linarith]
  have hC' : 0<C' := by unfold C' K₀; positivity [show 0<CR by linarith]
  obtain ⟨n₁,hn₁⟩ := exists_nat_ge (Real.exp 40)
  obtain ⟨n₂,hn₂⟩ := mk_absorb (288*C*CR) (133/1000000) (by norm_num)
  refine ⟨C',hC',max n₁ n₂,?_⟩
  intro N hN hN2 β hβ ζ hζ P hW hε hk0 hk γ tf htf hth hS U hcard hScalar hExt hFast n hn B V₀ V₁ M hM v₀ hclass t y ht hT i hcontact
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hL : 40≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have hh : (n₁:ℝ)≤N := by exact_mod_cast (show n₁≤N by omega)
    exact hn₁.trans (by linarith)
  have hsmall : C*144*CR*(N:ℝ)^(-(133:ℝ)/1000000)≤1/2 := by
    have hh := hn₂ N (by omega)
    have hp : 0<(N:ℝ)^(133/1000000:ℝ) := Real.rpow_pos_of_pos hn0 _
    rw [show -(133:ℝ)/1000000 = -(133/1000000:ℝ) by ring,Real.rpow_neg hn0.le,←div_eq_mul_inv]
    apply (div_le_iff₀ hp).mpr
    linarith [hh]
  have hB : 1≤B := (contact_speed_parameters N (by linarith) B V₀ V₁ v₀ hclass).1
  have hB' : 0<B := zero_lt_one.trans_le hB
  have hPε : 0<P.ε := by rw [hε]; unfold coreRadius; positivity
  have hPW : 0≤P.U := by rw [hW]; unfold scW powScale; positivity
  have hhc : 0<hc (scH N) N := by unfold hc scH scD scW powScale; positivity
  let a := hc (scH N) N/B
  let r := contactRPlus N
  let s := fun j=>contactWindowStart a (t j)
  let F := contactGateFactor B V₀ V₁ r t y
  let G := 21168*M*logScale N^12
  let A := 6/B
  let L := a/r
  let K := A+6*L
  let X := (36*L+6*A)*r⁻¹
  let D := 72*r⁻¹*L+12*r⁻¹*A
  let Price := ∫ u in (0:ℝ)..tf,contactPriceSum P.ε U γ u
  let Ext := ∫ u in (0:ℝ)..tf,contactExtSum ζ P.ε U γ u
  have ha : 0<a := div_pos hhc hB'
  have hr : 0<r := (contact_step_scales N (by omega)).2.2.2.2.1
  have hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j) := fun j=>
    contact_factor_smooth _ (contact_speed_scaled_smooth _ _ _) r (t j) (y j)
  obtain ⟨_,_,_,hPint,hEint⟩ := contact_gated_work_integrable ζ hζ P.ε hPε tf htf γ hS U s t F hF
  have hP0 : 0≤Price := intervalIntegral.integral_nonneg htf fun u _=>
    Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>contact_price_nonneg P.ε hPε (γ u) i j
  have hE0 : 0≤Ext := intervalIntegral.integral_nonneg htf fun u _=>Finset.sum_nonneg fun i _=>norm_nonneg _
  have hP : Price≤P.k^2*Work.s P N^2*scH N :=
    (contact_price_integral_bound P hPε U hcard γ tf htf hPint).trans (mul_le_mul_of_nonneg_left hth (by positivity))
  have hG0 : 0≤G := by dsimp [G]; positivity
  obtain ⟨hsmall',hcost⟩ := contact_step_cost N (by omega) β CR C Ce hβ hCR hC hCe P hW hε hk0 hk B G Price Ext
    hB hG0 hP0 hE0 hP hExt hsmall
  have hwin (j : Fin n) : 0≤s j ∧ s j≤t j ∧ t j≤tf ∧ t j-s j≤a := by
    obtain ⟨h1,h2,h3⟩ := contact_window_start a (t j) ha (ht j).1
    exact ⟨h1,h2,(ht j).2,h3⟩
  have hcnt := contact_gate_count (by omega : 1≤N) hL hn ζ hζ P hPε hPW tf C eta htf hC γ hS U hcard hScalar
    B V₀ V₁ a r M ha.le hr hM v₀ hclass s t y hT hwin i hcontact hsmall'
  have hIns := contact_step_insertion_budget hN2 hL hn CR Cs hCR hCs U (hcard.trans hk) γ tf htf hth hFast
    B V₀ V₁ M hM v₀ hclass t y ht hT
  change contactEndpoint U γ F s≤G*(CR+2*Cs)*pPlus (scH N) N at hIns
  change (n:ℝ)≤Real.exp 18*(3*contactEndpoint U γ F s+
    2*((N:ℝ)^eta*(K^2*G+P.U*(K^3*G))*Work.gain P N +
      (C*(D*G)+8*(X*G))*Price+(K*G)*Ext)) at hcnt
  have hμ : 0≤muPlus (scH N) N := by unfold muPlus; exact add_nonneg (by norm_num) (div_nonneg (by unfold scH powScale; positivity) hhc.le)
  have hpk : P.k*muPlus (scH N) N≤CR*pPlus (scH N) N := by
    unfold pPlus
    exact (mul_le_mul_of_nonneg_right hk hμ).trans_eq (by ring)
  have hcost' : (N:ℝ)^eta*(K^2*G+P.U*(K^3*G))*Work.gain P N +
      (C*(D*G)+8*(X*G))*Price+(K*G)*Ext ≤ G*K₀*CR*pPlus (scH N) N := by
    refine hcost.trans ?_
    change G*P.k*K₀*muPlus (scH N) N≤_
    calc
      _ = (G*K₀)*(P.k*muPlus (scH N) N) := by ring
      _ ≤ (G*K₀)*(CR*pPlus (scH N) N) := mul_le_mul_of_nonneg_left hpk (mul_nonneg hG0 hK₀)
      _ = _ := by ring
  refine hcnt.trans ?_
  calc
    _ ≤ Real.exp 18*(3*(G*(CR+2*Cs)*pPlus (scH N) N)+2*(G*K₀*CR*pPlus (scH N) N)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hIns (by norm_num))
        (mul_le_mul_of_nonneg_left hcost' (by norm_num))) (Real.exp_pos _).le
    _ = _ := by unfold C' G; ring

end ChaosF.Proofs
