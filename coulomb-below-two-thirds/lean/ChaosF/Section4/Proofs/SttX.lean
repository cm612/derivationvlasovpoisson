module

public import ChaosF.Section4.Proofs.SttXb

/-! # `signed_to_triple`, P6 (third part): `stt_ExtPiece` -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset Classical
open ChaosF ChaosF.S4


set_option maxHeartbeats 800000 in
/-- **P6**: the exterior replacement. -/
theorem stt_extPiece (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) (r : RunConst) : stt_ExtPiece χ T pad Cf cf r := by
  classical
  intro a ha Cl ml m₁
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,fun _ _ => ⟨1,one_pos,0,fun E hE => (hCf hE.data.C_pos).elim⟩⟩
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,fun _ _ => ⟨1,one_pos,0,fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩⟩
  by_cases hCl : 0≤Cl
  swap
  · refine ⟨1,one_pos,0,0,fun _ _ => ⟨1,one_pos,0,?_⟩⟩
    intro E hE hET N _ hN
    refine ⟨∅,fun _=>univ,by simp,by simp,?_⟩
    intro te hte Z hZ hpass R hR j hj I S₀ S hl
    obtain ⟨s,_,hs⟩ := hl.square false
    have hsum : 0≤∑ i∈S₀,s i^2 := sum_nonneg fun _ _=>sq_nonneg _
    have hH : 0<scH N := by unfold scH powScale; positivity
    have hL : 1≤logScale N := eib_L_ge_one hN
    have hneg : Cl*logScale N^ml*scH N<0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lt_of_not_ge hCl) (by positivity)) hH
    linarith
  obtain ⟨C₁,Cp,hC₁,_,mf,mp,n₂,htests⟩ := fdiff_inner_tests χ hχ T pad Cf cf a ha Cl ml
  obtain ⟨CH,hCH,n₁,hHb⟩ := stt_Hbound_int χ hχ pad Cf cf
  obtain ⟨Cs,hCs,hsec⟩ := square_exterior_secant χ hχ
  obtain ⟨n₃,hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
  obtain ⟨n₄,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n₆,hcore⟩ := miss_core_small
  obtain ⟨n₇,hsmall⟩ := cap_small_power (3/10) (1/16) (by norm_num) (by norm_num)
  set c1 := 1+Cl with hc1
  have hc11 : 1≤c1 := by rw [hc1]; linarith
  set Ctot := CH*(16*(16*Cs+4)*c1^3+8*Cs*(1+C₁)*c1^3+2*c1^3) with hCtot
  have hCtot0 : 0≤Ctot := by
    have : 0≤c1 := by linarith
    positivity
  set M := 3*ml+mf+1 with hM
  obtain ⟨n₉,hsm⟩ := RepulsiveChaos.polylog_le_rpow (600 * eta) Ctot (by norm_num [eta]) M hCtot0
  refine ⟨Cl+1,by linarith,ml,16,fun C' m' => ⟨100*eta,by norm_num [eta],?_⟩⟩
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ (max n₆ (max n₇ n₉))))),?_⟩
  intro E hE hET N hN hN2
  obtain ⟨𝒯,G,hcard,hG,hAll⟩ := htests E hE hET N (by omega) hN2
  refine ⟨𝒯,G,hcard,hG,?_⟩
  intro te hte Z hZ hpass R hR j hj I S₀ S hl
  have hte' : te∈obsMesh T N := hET ▸ hte
  have ht₀ := fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te hte')
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  have hI : I.Inner := ⟨rfl,rfl⟩
  have ht : I.InTime T := by
    have hc := fdiff_canon_time T hlen0 hlen.2 te ht₀ j hj
    constructor
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.start
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.order
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.stop
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.length
  have ht' : I.InTime E.T := hET.symm ▸ ht
  have hTest := hAll te hte Z hZ hpass R j hj
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hL : 1≤logScale N := eib_L_ge_one hN2
  have hp0 : 0≤I.P := by unfold I Run.inner likelihoodScale; positivity
  have hlist' : I.IsList Z ((Cl+1)*logScale N^ml) m₁ S :=
    ⟨hl.target.closed,hl.target.avoid,hl.target.bounded,hl.target.speed,hl.target.missing.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hp0)⟩
  refine ⟨S,Finset.Subset.refl S,hlist',?_⟩
  intro back S'' hS'' _
  -- scales
  obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN2 (Or.inl hI)
  obtain ⟨he,_,_⟩ := price_core_range E hE hN2
  have hed : E.ε N≤I.d/16 := hcore N (by omega) hN2 E.β hE.beta I (Or.inl hI)
  have hf : 0<Step.dFlat N := by
    unfold Step.dFlat scd powScale; positivity
  have hfd : Step.dFlat N≤I.d := by
    rw [hI.2]
    unfold Step.dFlat
    refine mul_le_of_le_one_right (by unfold scd powScale; positivity) ?_
    unfold powScale
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hef : E.ε N≤Step.dFlat N/16 := by
    have h1 : E.ε N≤(N:ℝ)^(-(7/10):ℝ) := by
      unfold Env.ε coreRadius
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hE.beta.1])
    have h2 : (N:ℝ)^(-(7/10):ℝ)≤Step.dFlat N*(N:ℝ)^(-(3/10):ℝ) := by
      unfold Step.dFlat scd powScale
      rw [←Real.rpow_add hn,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    have h3 := mul_le_mul_of_nonneg_left (hsmall N (by omega)) hf.le
    exact (h1.trans (h2.trans h3)).trans_eq (by ring)
  have heh : E.ε N≤I.h := by
    rw [hI.1]
    unfold Env.ε coreRadius scH powScale
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta]; linarith [hE.beta.1])
  have hRpos : 0<dPlus I.h N := (far_square_scales I hN2 hI).1
  have hdR : I.d≤dPlus I.h N := ratio_d_le_near I hN2 (Or.inl hI)
  have heR : E.ε N≤dPlus I.h N := by linarith
  -- the lists
  set Λ := Cl*logScale N^ml with hΛd
  set L := logScale N with hLd
  set Λ1 := c1*L^ml with hΛ1d
  have hΛ : 0≤Λ := mul_nonneg hCl (by positivity)
  have hΛΛ1 : Λ≤Λ1 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hΛ1 : 1≤Λ1 := one_le_mul_of_one_le_of_one_le hc11 (one_le_pow₀ hL)
  have hΛ10 : 0≤Λ1 := by linarith
  have hS'S : S''⊆S₀ := hS''.trans hl.sub
  set z := Z (I.from' back) with hz
  have hP := (hl.prices back).1
  have hIP := (hl.prices back).2
  obtain ⟨s,hs,hs₂⟩ := hl.square back
  have hq : 0≤charge N := by unfold charge; positivity
  set T' : Fin N → ℝ := fun i => Cs*I.h^2*(∑ k∈S₀,squareKernel (stt_flat I (Step.dFlat N)) E Z back i k*(s i+s k)) with hT'
  set D : Fin N → ℝ := fun i => I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i with hDd
  have hflat : (stt_flat I (Step.dFlat N)).InTime E.T := ⟨ht'.start,ht'.order,ht'.stop,ht'.length⟩
  have hK0 (i k : Fin N) : 0≤squareKernel (stt_flat I (Step.dFlat N)) E Z back i k :=
    square_kernel_nonneg _ E Z hflat hh hf back i k
  have hs0 (i : Fin N) (hi : i∈S₀) : 0≤s i := (norm_nonneg _).trans (hs i hi I.a ⟨le_rfl,ht'.order⟩)
  have hT0 (i : Fin N) (hi : i∈S₀) : 0≤T' i := mul_nonneg (by positivity)
    (sum_nonneg fun k hk => mul_nonneg (hK0 i k) (add_nonneg (hs0 i hi) (hs0 k hk)))
  have hD0 (i : Fin N) : 0≤D i := by
    unfold D Step.miss
    exact sum_nonneg fun k _ => intervalIntegral.integral_nonneg ht'.order fun u _ => mul_nonneg hq (norm_nonneg _)
  set P := fun i j : Fin N => I.near E back (z i) (z j) with hPd
  set U := fun i j : Fin N => I.h*I.pb E back (z i) (z j)/I.pr E back (z i) (z j) with hUd
  set B := fun i j : Fin N => I.Bker E back (dPlus I.h N) (z i) (z j) with hBd
  obtain ⟨_,hBp,_⟩ := far_B_basic I E hE ht' hh (dPlus I.h N) hRpos back
  have hL0 : 0≤L := by linarith
  set Pn := fun i : Fin N => stt_extPn I E back S₀ z i with hPn
  set Rf := fun i : Fin N => stt_extRf I E back S₀ z i with hRf
  have hr (i j : Fin N) : E.ε N≤I.pr E back (z i) (z j) := stt_ext_pr_ge I E ht'.order back _ _
  have hr0 (i j : Fin N) : 0<I.pr E back (z i) (z j) := he.trans_le (hr i j)
  have hU0 (i j : Fin N) : 0≤U i j := div_nonneg (mul_nonneg hh.le (div_nonneg hq (mul_nonneg (hr0 i j).le
    (le_trans (div_nonneg (hr0 i j).le hh.le) (le_max_right _ _))))) (hr0 i j).le
  have hPn0 (i : Fin N) : 0≤Pn i := sum_nonneg fun j _ => hU0 i j
  have hRf0 (i : Fin N) : 0≤Rf i := sum_nonneg fun j _ => (hBp _ _).1
  have hcontρ (i j : Fin N) (R' : ℝ) (hR' : 0<R') (n : ℕ) : ContinuousOn
      (fun u => (max R' ‖(I.path E back u (z i)).1-(I.path E back u (z j)).1‖^n)⁻¹) (Icc I.a I.b) :=
    ((stt_dist_cont hE I ht' Z back i j R').pow n).inv₀ fun u _ => pow_ne_zero _ (lt_of_lt_of_le hR' (le_max_left _ _)).ne'
  have hN1 : 0≤powScale 1 N := Real.rpow_nonneg hn.le _
  have hsum : |stt_tExt χ N E Z I back S''|≤CH*powScale 1 N*(16*(∑ i∈S'',(T' i+D i)*Pn i)+
      I.h^2*(∑ i∈S'',(T' i+D i)*Rf i)) :=
    stt_ext_sum I E Z hE hZ ht' hh hd he heR hRpos hN2 hχ hf hfd Cs hCs (hsec E.ζ hE.cut _ _ he hf hef)
      hl.source back s hs hS'S hP.speed CH hCH (fun i j w hw B hB hwB => hHb E hE N (by omega) I ht' Z back i j w hw B hB hwB)
      (fun y y' hy hy' => (hdwell N (by omega) hN2 I (Or.inl hI) E hE ht' back y y' hy hy').1)
  -- the ingredients
  set Kb := 4*Λ1*(charge N/Step.dFlat N^3) with hKb
  have hq3f : 0≤charge N/Step.dFlat N^3 := div_nonneg hq (by positivity)
  have hKb0 : 0≤Kb := mul_nonneg (mul_nonneg (by norm_num) hΛ10) hq3f
  have hs2 : ∑ i∈S₀,s i^2≤Λ1*I.h := hs₂.trans (by rw [hI.1]; exact mul_le_mul_of_nonneg_right hΛΛ1 (by unfold scH powScale; positivity))
  have hrow (i : Fin N) (hi : i∈S₀) : ∑ j∈S₀,squareKernel (stt_flat I (Step.dFlat N)) E Z back i j≤Kb :=
    (stt_flat_row I E Z hE hZ ht' hh hd hf hfd hΛ hl.source back i hi).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛΛ1 (by norm_num)) hq3f)
  have hcol (j : Fin N) (hj : j∈S₀) : ∑ i∈S₀,squareKernel (stt_flat I (Step.dFlat N)) E Z back i j≤Kb :=
    (sum_congr rfl fun i _ => square_kernel_symm (stt_flat I (Step.dFlat N)) E Z back i j).le.trans (hrow j hj)
  have hT2 : ∑ i∈S₀,T' i^2≤(Cs*I.h^2)^2*(4*Kb^2*(Λ1*I.h)) := by
    have hsch := square_schur S₀ (squareKernel (stt_flat I (Step.dFlat N)) E Z back) hK0 Kb hKb0 hrow hcol s
    simp only [hT',mul_pow (Cs*I.h^2)]
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (hsch.trans (mul_le_mul_of_nonneg_left hs2 (mul_nonneg (by norm_num) (sq_nonneg _)))) (sq_nonneg _)
  have hdeg (i : Fin N) (hi : i∈S₀) : (((S₀.erase i).filter (P i)).card:ℝ)≤Λ1 := (hP.degree i hi).trans hΛΛ1
  have hOm1 : 1≤Omega (E.ε N) I.h N := by
    unfold Omega
    refine le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg (mul_nonneg (pow_nonneg hh.le _) (sq_nonneg _))
      (mul_nonneg (by unfold likelihoodScale; positivity) (pow_nonneg he.le _))) _)
  have hΩ0 : 0≤Omega (E.ε N) I.h N := zero_le_one.trans hOm1
  have hdeg (i : Fin N) (hi : i∈S₀) : (((S₀.erase i).filter (P i)).card:ℝ)≤Λ1 := (hP.degree i hi).trans hΛΛ1
  have hPΩ (i : Fin N) (hi : i∈S₀) : Pn i≤Λ1*Omega (E.ε N) I.h N := by
    have h1 : ∀ j∈(S₀.erase i).filter (P i),U i j≤Omega (E.ε N) I.h N := fun j hj => by
      obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
      exact hIP.omega i hi j (mem_of_mem_erase hj1) (ne_of_mem_erase hj1).symm hj2
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hdeg i hi) hΩ0
  have hP2 : ∑ i∈S₀,Pn i^2≤Λ1*(I.h^2*(3*L^2/E.ε N^2)*(Λ1*I.h)) :=
    stt_ext_near_sq I E ht'.order hh he heh hN2 back z S₀ Λ Λ1 hP hΛΛ1 hΛ10
  have hA : ∑ i∈S₀,T' i*Pn i≤4*Cs*Λ1^2*L*Kb*I.h^4/E.ε N := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt S₀ T' Pn).trans ?_
    rw [←Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
    have hR0 : 0≤4*Cs*Λ1^2*L*Kb*I.h^4/E.ε N := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hCs.le) (sq_nonneg _)) hL0) hKb0) (pow_nonneg hh.le _)) he.le
    rw [Real.sqrt_le_left hR0]
    refine (mul_le_mul hT2 hP2 (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg hΛ10 hh.le)))).trans ?_
    have h1 : 12*Λ1^3≤16*Λ1^4 := by
      have h2 : Λ1^3≤Λ1^4 := pow_le_pow_right₀ hΛ1 (by norm_num)
      have h3 : 0≤Λ1^3 := pow_nonneg hΛ10 _
      linarith
    set X := Cs^2*Kb^2*L^2*I.h^8/E.ε N^2 with hX
    have hX0 : 0≤X := by positivity
    refine le_of_eq_of_le (b:=12*Λ1^3*X) (by rw [hX]; ring) ?_
    exact (mul_le_mul_of_nonneg_right h1 hX0).trans_eq (by rw [hX]; ring)
  have hDsum : ∑ i∈S'',D i≤Λ1*(I.h*likelihoodScale N*(charge N/I.d^2+I.h)) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hD0 i)
      ((hl.missplus back).trans (mul_le_mul_of_nonneg_right hΛΛ1 ?_))
    · exact mem_filter.mpr ⟨hS'S hi,Or.inl (hS'' hi)⟩
    · exact mul_nonneg (mul_nonneg hh.le (by unfold likelihoodScale; positivity))
        (add_nonneg (div_nonneg hq (sq_nonneg _)) hh.le)
  have hTS (W : Fin N → ℝ) (hW : ∀ i, 0≤W i) : ∑ i∈S'',T' i*W i≤∑ i∈S₀,T' i*W i :=
    sum_le_sum_of_subset_of_nonneg hS'S fun i hi _ => mul_nonneg (hT0 i hi) (hW i)
  set Mh := I.h*likelihoodScale N*(charge N/I.d^2+I.h) with hMh
  have hMh0 : 0≤Mh := mul_nonneg (mul_nonneg hh.le (by unfold likelihoodScale; positivity))
    (add_nonneg (div_nonneg hq (sq_nonneg _)) hh.le)
  have hB : ∑ i∈S'',D i*Pn i≤Λ1*Omega (E.ε N) I.h N*(Λ1*Mh) := by
    have h1 : ∀ i∈S'',D i*Pn i≤(Λ1*Omega (E.ε N) I.h N)*D i := fun i hi =>
      (mul_le_mul_of_nonneg_left (hPΩ i (hS'S hi)) (hD0 i)).trans_eq (mul_comm _ _)
    refine (sum_le_sum h1).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left hDsum (mul_nonneg hΛ10 hΩ0)
  -- the far pairs
  have hTest' := (hTest back).1 S₀ (fun i hi=>fdiff_Bker_row I E Z hE ht' hh hd back S₀ Λ _ m₁ hl.source i hi)
  have hRf2 : ∑ i∈S₀,Rf i^2≤C₁*L^mf*N := hTest'
  have hsT : Real.sqrt (∑ i∈S₀,T' i^2)≤Cs*I.h^2*(2*Kb)*Real.sqrt (Λ1*I.h) := by
    have h0 : 0≤Cs*I.h^2*(2*Kb) := mul_nonneg (mul_nonneg hCs.le (sq_nonneg _)) (mul_nonneg (by norm_num) hKb0)
    refine (Real.sqrt_le_sqrt hT2).trans_eq ?_
    rw [show (Cs*I.h^2)^2*(4*Kb^2*(Λ1*I.h))=(Cs*I.h^2*(2*Kb))^2*(Λ1*I.h) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h0]
  have hC : ∑ i∈S₀,T' i*Rf i≤Cs*I.h^2*(2*Kb)*(Λ1*(1+C₁)*L^mf*Real.sqrt (I.h*N)) := by
    have h0 : 0≤Cs*I.h^2*(2*Kb) := mul_nonneg (mul_nonneg hCs.le (sq_nonneg _)) (mul_nonneg (by norm_num) hKb0)
    refine (Real.sum_mul_le_sqrt_mul_sqrt S₀ T' Rf).trans ?_
    refine (mul_le_mul hsT (Real.sqrt_le_sqrt hRf2) (Real.sqrt_nonneg _) (mul_nonneg h0 (Real.sqrt_nonneg _))).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h0
    have hLm : 1≤L^mf := one_le_pow₀ hL
    have h1 : 0≤C₁*L^mf := mul_nonneg hC₁.le (by positivity)
    have h2 : Real.sqrt (Λ1*I.h)*Real.sqrt (C₁*L^mf*N)=Real.sqrt (Λ1*(C₁*L^mf))*Real.sqrt (I.h*N) := by
      rw [←Real.sqrt_mul (mul_nonneg hΛ10 hh.le),←Real.sqrt_mul (mul_nonneg hΛ10 h1)]
      congr 1
      ring
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h3 : 0≤Λ1*(1+C₁)*L^mf := mul_nonneg (mul_nonneg hΛ10 (by linarith)) (by positivity)
    rw [Real.sqrt_le_left h3]
    have h4 : C₁*L^mf≤(1+C₁)*L^mf := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : (1:ℝ)≤(1+C₁)*L^mf := one_le_mul_of_one_le_of_one_le (by linarith) hLm
    calc Λ1*(C₁*L^mf)≤Λ1^2*((1+C₁)*L^mf)^2 :=
          mul_le_mul (le_self_pow₀ hΛ1 two_ne_zero) (h4.trans (le_self_pow₀ h5 two_ne_zero)) h1 (sq_nonneg _)
      _ = _ := by ring
  have hRfq (i : Fin N) (hi : i∈S₀) : Rf i≤Λ1*(charge N/I.d^3) := by
    have h1 : Rf i≤∑ j∈S₀.erase i,I.Bker E back I.d (z i) (z j) := by
      refine sum_le_sum fun j _ => ?_
      change I.Bker E back (dPlus I.h N) (z i) (z j)≤_
      unfold Step.Bker
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hq hh.le)
      refine intervalIntegral.integral_mono_on ht'.order ((hcontρ i j _ hRpos 3).intervalIntegrable_of_Icc ht'.order)
        ((hcontρ i j _ hd 3).intervalIntegrable_of_Icc ht'.order) fun u _ => ?_
      exact inv_anti₀ (pow_pos (hd.trans_le (le_max_left _ _)) 3)
        (pow_le_pow_left₀ (hd.le.trans (le_max_left _ _)) (max_le_max hdR le_rfl) 3)
    exact h1.trans ((fdiff_Bker_row I E Z hE ht' hh hd back S₀ Λ _ m₁ hl.source i hi).trans
      (mul_le_mul_of_nonneg_right hΛΛ1 (div_nonneg hq (pow_nonneg hd.le _))))
  have hDR : ∑ i∈S'',D i*Rf i≤Λ1*(charge N/I.d^3)*(Λ1*Mh) := by
    have h0 : 0≤Λ1*(charge N/I.d^3) := mul_nonneg hΛ10 (div_nonneg hq (pow_nonneg hd.le _))
    have h1 : ∀ i∈S'',D i*Rf i≤(Λ1*(charge N/I.d^3))*D i := fun i hi =>
      (mul_le_mul_of_nonneg_left (hRfq i (hS'S hi)) (hD0 i)).trans_eq (mul_comm _ _)
    refine (sum_le_sum h1).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left hDsum h0
  -- the scales
  obtain ⟨sa,sb,sc,sd⟩ := stt_ext_scales hE.beta (show 1≤N by omega)
  set e8 := (N:ℝ)^(-(800*eta)) with he8
  have he80 : 0≤e8 := Real.rpow_nonneg hn.le _
  have hp1 : 1≤likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hp0' : 0≤likelihoodScale N := by linarith
  have hHH : 0≤scH N := by unfold scH powScale; positivity
  set X := likelihoodScale N*scH N*e8 with hX
  have hX0 : 0≤X := mul_nonneg (mul_nonneg hp0' hHH) he80
  have hhH : I.h=scH N := hI.1
  have hdD : I.d=scd N := hI.2
  have hεε : E.ε N=coreRadius E.β N := rfl
  have hA' : ∑ i∈S₀,T' i*Pn i≤16*Cs*Λ1^3*L*X := by
    refine hA.trans ?_
    have e : 4*Cs*Λ1^2*L*Kb*I.h^4/E.ε N=16*Cs*Λ1^3*L*(charge N/Step.dFlat N^3*scH N^4/coreRadius E.β N) := by
      rw [hKb,hhH,hεε]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left sa (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCs.le) (pow_nonneg hΛ10 _)) hL0)
  have hB' : Λ1*Omega (E.ε N) I.h N*(Λ1*Mh)≤4*Λ1^2*X := by
    have e : Λ1*Omega (E.ε N) I.h N*(Λ1*Mh)=Λ1^2*(likelihoodScale N*scH N)*
        (Omega (coreRadius E.β N) (scH N) N*(charge N/scd N^2+scH N)) := by
      rw [hMh,hhH,hdD,hεε]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left sb (mul_nonneg (sq_nonneg _) (mul_nonneg hp0' hHH))).trans_eq ?_
    rw [hX]; ring
  have hC' : I.h^2*(∑ i∈S₀,T' i*Rf i)≤8*Cs*Λ1^2*(1+C₁)*L^mf*X := by
    refine (mul_le_mul_of_nonneg_left hC (sq_nonneg _)).trans ?_
    have h0 : 0≤8*Cs*Λ1^2*(1+C₁)*L^mf := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCs.le)
      (sq_nonneg _)) (by linarith)) (by positivity)
    have e : I.h^2*(Cs*I.h^2*(2*Kb)*(Λ1*(1+C₁)*L^mf*Real.sqrt (I.h*N)))=
        8*Cs*Λ1^2*(1+C₁)*L^mf*(scH N^4*(charge N/Step.dFlat N^3)*Real.sqrt (scH N*N)) := by
      rw [hKb,hhH]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (sc.trans ?_) h0
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hHH hp1) he80
  have hD' : I.h^2*(Λ1*(charge N/I.d^3)*(Λ1*Mh))≤2*Λ1^2*X := by
    have e : I.h^2*(Λ1*(charge N/I.d^3)*(Λ1*Mh))=Λ1^2*(likelihoodScale N*scH N)*
        (scH N^2*(charge N/scd N^3)*(charge N/scd N^2+scH N)) := by
      rw [hMh,hhH,hdD]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left sd (mul_nonneg (sq_nonneg _) (mul_nonneg hp0' hHH))).trans_eq ?_
    rw [hX]; ring
  have h16 : ∑ i∈S'',(T' i+D i)*Pn i≤16*Cs*Λ1^3*L*X+4*Λ1^2*X := by
    simp_rw [add_mul]
    rw [sum_add_distrib]
    exact add_le_add ((hTS Pn hPn0).trans hA') (hB.trans hB')
  have hfarS : I.h^2*(∑ i∈S'',(T' i+D i)*Rf i)≤8*Cs*Λ1^2*(1+C₁)*L^mf*X+2*Λ1^2*X := by
    have h1 : ∑ i∈S'',(T' i+D i)*Rf i≤(∑ i∈S₀,T' i*Rf i)+Λ1*(charge N/I.d^3)*(Λ1*Mh) := by
      simp_rw [add_mul]
      rw [sum_add_distrib]
      exact add_le_add (hTS Rf hRf0) hDR
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add hC' hD'
  -- collection
  have hLM : 1≤L^M := one_le_pow₀ hL
  have hΛ3 : Λ1^3*L≤c1^3*L^M := by
    have e : Λ1^3*L=c1^3*L^(3*ml+1) := by rw [hΛ1d]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) (pow_nonneg (by linarith) _)
  have hΛ2m : Λ1^2*L^mf≤c1^3*L^M := by
    have e : Λ1^2*L^mf=c1^2*L^(2*ml+mf) := by rw [hΛ1d]; ring
    rw [e]
    exact mul_le_mul (pow_le_pow_right₀ hc11 (by norm_num)) (pow_le_pow_right₀ hL (by omega))
      (by positivity) (pow_nonneg (by linarith) _)
  have hΛ2 : Λ1^2≤c1^3*L^M :=
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (n:=mf) hL)).trans hΛ2m
  have htot : |stt_tExt χ N E Z I back S''|≤powScale 1 N*(Ctot*L^M)*X := by
    refine hsum.trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h16 (by norm_num : (0:ℝ)≤16)) hfarS)
      (mul_nonneg hCH.le hN1)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hΛ3 (show 0≤16*(16*Cs)*X from mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (by norm_num) hCs.le)) hX0)
    have h2 := mul_le_mul_of_nonneg_left hΛ2 (show 0≤66*X from mul_nonneg (by norm_num) hX0)
    have h3 := mul_le_mul_of_nonneg_left hΛ2m (show 0≤8*Cs*(1+C₁)*X from
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCs.le) (by linarith)) hX0)
    have h4 : 16*(16*Cs*Λ1^3*L*X+4*Λ1^2*X)+(8*Cs*Λ1^2*(1+C₁)*L^mf*X+2*Λ1^2*X)≤
        (16*(16*Cs+4)*c1^3+8*Cs*(1+C₁)*c1^3+2*c1^3)*L^M*X := by
      refine le_of_eq_of_le (b:=16*(16*Cs)*X*(Λ1^3*L)+66*X*Λ1^2+8*Cs*(1+C₁)*X*(Λ1^2*L^mf)) (by ring) ?_
      refine (add_le_add (add_le_add h1 h2) h3).trans ?_
      have : 0≤c1^3*L^M*X := mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (by positivity)) hX0
      nlinarith
    refine (mul_le_mul_of_nonneg_left h4 (mul_nonneg hCH.le hN1)).trans_eq ?_
    rw [hCtot]; ring
  refine htot.trans ?_
  have h1 := hsm N (by omega)
  have e : powScale 1 N*((N:ℝ)^(600*eta))*e8≤(N:ℝ)^(-(100*eta)) := by
    unfold powScale
    rw [he8,←Real.rpow_add hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hN1) hX0
  refine h2.trans ?_
  have e2 : powScale 1 N*((N:ℝ)^(600*eta))*X=(powScale 1 N*((N:ℝ)^(600*eta))*e8)*(likelihoodScale N*scH N) := by
    rw [hX]; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_right e (mul_nonneg hp0' hHH)

end ChaosF.Proofs
