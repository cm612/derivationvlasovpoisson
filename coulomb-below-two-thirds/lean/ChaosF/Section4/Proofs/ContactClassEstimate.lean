module
public import ChaosF.Section4.Proofs.ContactBlockSelect
public import ChaosF.Section4.Proofs.ContactBlockCost
public import ChaosF.Section3.WorkUnif

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S4
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
/-- The deterministic block speed-class estimate, with scalar and fixed
stress consequences supplied by their uniform Section 3 interfaces. -/
theorem contact_class_estimate (CR C Ce Cs Cfix : ℝ) (mfix : ℕ)
    (hCR : 1≤CR) (hC : 0<C) (hCe : 0≤Ce) (hCs : 0≤Cs) (hCfix : 0<Cfix) :
    ∃ C' : ℝ,0<C' ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N → ∀ β,BetaRange β →
      ∀ ζ : ℝ→ℝ,Cutoff ζ → ∀ P : Work.Pars,P.U=scW N → P.ε=coreRadius β N →
      ∀ (U : Finset (Fin N)) (γ : ℝ→Config N) (tf : ℝ),
      Work.Data ζ P (1/100000) Ce 3 U (fun _=>0) γ tf →
      tf≤2*scBigH N → P.k≤CR*likelihoodScale N →
      ContactScalarInput ζ P U γ tf C eta →
      Work.FixedBounds ζ P U γ tf (Cfix*logScale N^mfix) →
      (∫ u in (0:ℝ)..tf,contactExtSum ζ P.ε U γ u)≤Ce*P.k*scBigH N →
      (∀ u∈Icc 0 tf,∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(γ u i).2‖),(1+‖(γ u i).2‖)≤Cs*likelihoodScale N) →
      ∀ n : ℕ,(n:ℝ)≤(N:ℝ)^10 → ∀ (t : Fin n→ℝ) (y : Fin n→Pos) (i : Fin n→Fin N)
      (B V₀ V₁ M : ℝ),1≤M →
      (∀ j,t j∈Icc 0 tf ∧ i j∈U ∧ ‖(γ (t j) (i j)).1-y j‖≤3*rc' N ∧ SpeedClass N B V₀ V₁ (γ (t j) (i j)).2) →
      ContactTubes t y (hc' N/B) (20*rc' N) M V₀ V₁ →
      (n:ℝ)≤C'*logScale N^(mfix+12)*(M*(likelihoodScale N*(1+scBigH N/hc' N))) := by
  obtain ⟨Cθ,hCθ,hθ⟩ := contact_activation_deriv_bound
  obtain ⟨c,hc,n₁,hscale⟩ := block_count_scales_proof
  obtain ⟨n₂,hn₂⟩ := exists_nat_ge (Real.exp 52)
  obtain ⟨n₃,hn₃⟩ := mk_absorb (72*C*CR) (133/1000000) (by norm_num)
  let K₀ := 3744*CR+(144*C*(1+Cθ)+576)*2*Cfix*CR+12*Ce
  let K₁ := CR*(1+144*C*CR)+2*(CR+2*Cs)*Cθ+CR*K₀
  let C' := Real.exp 18*2*21168*K₁
  have hK₀ : 0≤K₀ := by unfold K₀; positivity [show 0≤CR by linarith]
  have hK₁ : 0<K₁ := by unfold K₁; positivity [show 0<CR by linarith]
  refine ⟨C',by unfold C'; positivity,max n₁ (max n₂ n₃),?_⟩
  intro N hN hN2 β hβ ζ hζ P hW hε U γ tf hData htf hk hScalar hFixed hExt hFast n hn t y i B V₀ V₁ M hM hContact hTube
  by_cases hnzero : n=0
  · have hL0 := mid_logScale_one_le N hN2
    have hh : 0<hc' N := (contact_block_basic_scales N (by omega)).2.2.2.1
    rw [hnzero]; simp only [Nat.cast_zero]
    have hLnn : 0≤logScale N := by linarith
    have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
    have hH : 0<scBigH N := by unfold scBigH powScale; positivity
    unfold C'; positivity [show 0≤M by linarith]
  have hnpos : 0<n := by omega
  let j₀ : Fin n := ⟨0,hnpos⟩
  let v₀ := (γ (t j₀) (i j₀)).2
  have hclass : SpeedClass N B V₀ V₁ v₀ := (hContact j₀).2.2.2
  have hNreal : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hL : 52≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have hh : (n₂:ℝ)≤N := by exact_mod_cast (show n₂≤N by omega)
    exact hn₂.trans (by linarith)
  have hL1 : 1≤logScale N := by linarith
  have hB : 1≤B := (contact_speed_parameters N hL1 B V₀ V₁ v₀ hclass).1
  have hB0 : 0<B := by linarith
  have hBmax : B≤(N:ℝ)^3 := by
    have hv : ‖v₀‖≤(N:ℝ)^3 := (norm_snd_le _).trans (by simpa [Real.rpow_natCast] using hData.box (i j₀) (t j₀) (hContact j₀).1)
    rcases hclass with h|h
    · exact h.1.trans_le (one_le_pow₀ hNreal)
    · obtain ⟨V,hV,hb,_,_,hv₀,_⟩ := h
      rw [hb]
      exact (div_le_self (zero_le_one.trans (le_trans (by nlinarith : (1:ℝ)≤logScale N^2) hV)) (by nlinarith)).trans (hv₀.trans hv)
  obtain ⟨hw,hwW,hW1,hh,hr,hhr⟩ := contact_block_basic_scales N (by omega)
  have hH : 0<scBigH N := by unfold scBigH powScale; positivity
  have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hNpow : (N:ℝ)^(-c)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hNreal (by linarith)
  obtain ⟨_,hstep,_,hRatio,hPriceScale⟩ := hscale N (by omega)
  have hstep' : hc' N≤scw N := hstep.trans (mul_le_of_le_one_left hw.le hNpow)
  have hRatio' : (scW N/scw N)^3≤scBigH N/hc' N := hRatio.trans (mul_le_of_le_one_left (by positivity) hNpow)
  have hPriceScale' : likelihoodScale N*Real.sqrt (charge N*scW N/scBigH N)≤scw N^2 :=
    hPriceScale.trans (mul_le_of_le_one_left (by positivity) hNpow)
  let a := hc' N/B
  let r := rc' N
  let A := 6/B
  let L := a/r
  let K := A+6*L
  let X := (36*L+6*A)*r⁻¹
  let D := Cθ/a*K^2+72*r⁻¹*L+12*r⁻¹*A
  let G := 21168*M*logScale N^12
  let Psum := ∫ u in (0:ℝ)..tf,contactPriceSum P.ε U γ u
  let Esum := ∫ u in (0:ℝ)..tf,contactExtSum ζ P.ε U γ u
  let Λ := Cfix*logScale N^mfix
  have hG0 : 0≤G := by unfold G; positivity
  have hΛ : 0≤Λ := by unfold Λ; positivity
  have hk0 : 0≤P.k := zero_le_one.trans hData.pos.2.2.1
  have htf0 := hData.horizon.1
  have hP0 : 0≤Psum := intervalIntegral.integral_nonneg htf0 fun u _=>Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>contact_price_nonneg P.ε hData.pos.2.1 (γ u) i j
  have hE0 : 0≤Esum := intervalIntegral.integral_nonneg htf0 fun u _=>Finset.sum_nonneg fun i _=>norm_nonneg _
  have hPrice := hFixed.price 0 ⟨le_rfl,htf0⟩ tf ⟨htf0,le_rfl⟩
  simp only [sub_zero] at hPrice
  have hPrice' : Psum≤Λ*P.k^2*Real.sqrt (charge N*P.U*tf) := by
    have he : Psum=(∫ u in (0:ℝ)..tf,∑ i∈U,∑ l∈U.filter (fun l=>i<l),
        Work.s P N^2*Sparse.mu (‖(γ u i).1-(γ u l).1‖/P.ε)) := by
      unfold Psum contactPriceSum
      apply intervalIntegral.integral_congr
      intro u hu
      simp_rw [contact_price_eq P hData.pos.2.1]
    rw [he]
    exact hPrice.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have hPrice'' : Psum≤2*Λ*P.k^2*Real.sqrt (charge N*scW N*scBigH N) := by
    rw [hW] at hPrice'
    refine hPrice'.trans ?_
    have hq : 0≤charge N := by unfold RepulsiveChaos.charge; positivity
    have hroot : Real.sqrt (charge N*scW N*tf)≤2*Real.sqrt (charge N*scW N*scBigH N) := by
      have he : charge N*scW N*tf≤4*(charge N*scW N*scBigH N) := by
        have h := mul_le_mul_of_nonneg_left htf (mul_nonneg hq (hw.trans_le hwW).le)
        have hpos : 0≤charge N*scW N*scBigH N := mul_nonneg (mul_nonneg hq (hw.trans_le hwW).le) hH.le
        linarith only [h,hpos]
      exact (Real.sqrt_le_sqrt he).trans_eq (by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4 = 2 by norm_num])
    exact (mul_le_mul_of_nonneg_left hroot (by positivity)).trans_eq (by ring)
  have hsmall : C*36*CR*(N:ℝ)^(-(133:ℝ)/1000000)≤1/2 := by
    have hp : 0<(N:ℝ)^(133/1000000:ℝ) := Real.rpow_pos_of_pos (by linarith) _
    rw [show -(133:ℝ)/1000000 = -(133/1000000:ℝ) by ring,Real.rpow_neg (zero_le_one.trans hNreal),←div_eq_mul_inv]
    exact (div_le_iff₀ hp).mpr (by linarith [hn₃ N (by omega)])
  obtain ⟨hsmall',hplus,hcost⟩ := contact_block_cost N (by omega) β CR C Ce Cθ Λ hβ hCR hC.le hCe hCθ.le hΛ P hW hε hk0 hk
    hstep' hRatio' hPriceScale' B G Psum Esum hB hG0 hP0 hE0 hPrice'' hExt hsmall
  have hcnt := contact_block_selection hN2 hL hn ζ hζ P hData.pos.2.1 hData.pos.1.le tf C eta Cθ CR Cs htf0 hC.le hCθ.le
    hθ hCR hCs γ hData.system U hData.card hk hFast hScalar B V₀ V₁ (hc' N) r M hBmax hh hr hM v₀ hclass t y
    (fun j=>(hContact j).1) hTube i (fun j=>(hContact j).2) hsmall'
  let μ := 1+scBigH N/hc' N
  have hμ : 1≤μ := le_add_of_nonneg_right (by positivity)
  have hμ0 : 0≤μ := by linarith
  have hpow : 1≤logScale N^mfix := one_le_pow₀ hL1
  have hK : 3744*CR+(144*C*(1+Cθ)+576)*2*Λ*CR+12*Ce≤K₀*logScale N^mfix := by
    unfold K₀ Λ
    have h₁ := mul_le_mul_of_nonneg_left hpow (show 0≤3744*CR+12*Ce by positivity)
    linarith only [h₁]
  have hcost' : (N:ℝ)^eta*(K^2*G+P.U*(K^3*G))*Work.gain P N+(C*(D*G)+8*(X*G))*Psum+(K*G)*Esum≤
      G*likelihoodScale N*μ*logScale N^mfix*(CR*K₀) := by
    refine hcost.trans ?_
    calc
      _ ≤ G*(CR*likelihoodScale N)*(K₀*logScale N^mfix)*(scBigH N/hc' N) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hk hG0) hK (by positivity) (by positivity)) (by positivity)
      _ ≤ G*likelihoodScale N*μ*logScale N^mfix*(CR*K₀) := by
        have hh' : scBigH N/hc' N≤μ := by unfold μ; linarith
        have he := mul_le_mul_of_nonneg_left hh' (show 0≤G*(CR*likelihoodScale N)*(K₀*logScale N^mfix) by positivity)
        linarith only [he]
  have hinit : (1+C*Work.s P N^2*P.k*K^2)*(G*P.k)≤G*likelihoodScale N*μ*logScale N^mfix*(CR*(1+144*C*CR)) := by
    have hplus' : 1+C*Work.s P N^2*P.k*K^2 ≤ (1+144*C*CR)*μ := by
      unfold μ
      nlinarith [hplus,mul_nonneg (show 0≤144*C*CR by positivity) (show 0≤scBigH N/hc' N by positivity)]
    calc
      _ ≤ ((1+144*C*CR)*μ)*(G*(CR*likelihoodScale N)) := mul_le_mul hplus' (mul_le_mul_of_nonneg_left hk hG0) (by positivity) (by positivity)
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_left hpow (show 0≤((1+144*C*CR)*μ)*(G*(CR*likelihoodScale N)) by positivity)
        linarith only [he]
  have hfree : G*(CR+2*Cs)*likelihoodScale N*(Cθ*tf/hc' N)≤G*likelihoodScale N*μ*logScale N^mfix*(2*(CR+2*Cs)*Cθ) := by
    have hh' : tf/hc' N≤2*μ := by
      unfold μ
      have ht := div_le_div_of_nonneg_right htf hh.le
      rw [mul_div_assoc] at ht
      linarith only [ht]
    calc
      _ = G*(CR+2*Cs)*likelihoodScale N*Cθ*(tf/hc' N) := by ring
      _ ≤ G*(CR+2*Cs)*likelihoodScale N*Cθ*(2*μ) := mul_le_mul_of_nonneg_left hh' (by positivity)
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_left hpow (show 0≤G*(CR+2*Cs)*likelihoodScale N*Cθ*(2*μ) by positivity)
        linarith only [he]
  change (n:ℝ)≤Real.exp 18*2*((1+C*Work.s P N^2*P.k*K^2)*(G*P.k)+
    G*(CR+2*Cs)*likelihoodScale N*(Cθ*tf/hc' N)+
    ((N:ℝ)^eta*(K^2*G+P.U*(K^3*G))*Work.gain P N+(C*(D*G)+8*(X*G))*Psum+(K*G)*Esum)) at hcnt
  refine hcnt.trans ?_
  calc
    _ ≤ Real.exp 18*2*(G*likelihoodScale N*μ*logScale N^mfix*K₁) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold K₁
      linarith only [hinit,hfree,hcost']
    _ = _ := by unfold C' G μ; rw [pow_add]; ring

end ChaosF.Proofs
