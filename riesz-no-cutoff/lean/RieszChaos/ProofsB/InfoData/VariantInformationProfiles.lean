module
public import RieszChaos.ProofsB.InfoData.VariantParameterFamilyJets
public import RieszChaos.ProofsB.InfoData.VariantProfileJets
public import RieszChaos.ProofsB.InfoData.VariantInitialLadder
public import RieszChaos.ProofsB.InfoData.VariantScoreBound
public import RieszChaos.ProofsB.InfoData.VariantOscillatoryScore
public import RieszChaos.ProofsB.InfoData.VariantScoreContinuity
public import RieszChaos.ProofsB.InfoData.VariantCompactDensity
public import RieszChaos.ProofsB.InfoData.VariantFlowPush

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter CoulombCutoff
open scoped ContDiff Topology NNReal

set_option maxHeartbeats 2500000 in
/-- Genuine variant solutions for the perturbation data, uniformly in
all population kernels and active parameters. The horizon is τ/L.
Phase regularity and all polynomial decay weights are uniform; the
third-order parameter log-jet uses the SAME solution family. -/
theorem w1_variant_information_profiles (M : ℕ) (hM : 6≤M) (C : ℕ→ℝ) (ε : ℝ) (hε : 0<ε) :
    ∃ τ R K U A c : ℝ,0<τ ∧ 0≤R ∧ 0≤K ∧ 0≤U ∧ U*τ≤ε ∧ 0≤A ∧ 0<c ∧
    ∀ L : ℝ,1≤L→∃ K_L : ℝ,1≤K_L ∧
      ∃ W : ℕ→ℕ→ℝ,(∀ j k,0≤W j k) ∧
      ∀ α ρ : ℝ,∀ χ : ℝ→ℝ,VariantTailCutoff χ→(1<α ∧ α≤2)→0≤ρ→
      ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      ∃ (f : ParameterSpace ell→ℝ→Phase→ℝ) (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase),
      (∀ η∈doubledParameterBox a ell,
        f η 0=w1PerturbDatum L B h η ∧
        IsVariantClassicalVlasovOn α ρ χ (τ/L) (f η) ∧
        IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField α ρ χ (f η))) (φ η) ∧
        (∀ t∈fixedTimeInterval (τ/L),∀ z,f η t z=w1PerturbDatum L B h η (φ η 0 t z)) ∧
        (∀ t z,0<f η t z) ∧ (∀ t,∫ z,f η t z=1) ∧
        (∀ t,ContDiff ℝ M (f η t)) ∧
        (∀ j≤M,∀ k t z,japaneseBracket z^k*‖iteratedFDeriv ℝ j (f η t) z‖≤W j k) ∧
        (∀ t x,‖variantRieszField α ρ χ (f η) t x‖≤R) ∧
        (∀ t,LipschitzWith (K*L).toNNReal (variantRieszField α ρ χ (f η) t)) ∧
        FixedBoundedLipschitzOn (τ/L) (velocityScore (f η)) ∧
        (∀ t∈fixedTimeInterval (τ/L),∀ z,
          ‖velocityScore (f η) t z-(L*Real.cos (L*(velocity z) 0)) •
            EuclideanSpace.single (0:Fin 3) (1:ℝ)‖≤U*(1+τ*L)) ∧
        (∀ t∈fixedTimeInterval (τ/L),∀ z,‖f η t z‖≤A*w1PhaseWeight z) ∧
        (∀ t∈fixedTimeInterval (τ/L),∀ z,‖z‖≤2*(5+R)+5→c≤f η t z) ∧
        (∀ t∈fixedTimeInterval (τ/L),MeasurePreserving (φ η t 0) (vlasovMeasure (f η) 0) (vlasovMeasure (f η) t)) ∧
        Continuous (fun p : ℝ×Phase=>φ η p.1 0 p.2) ∧
        Continuous (fun p : ℝ×Phase=>velocityScore (f η) p.1 p.2) ∧
        Continuous (fun p : ℝ×Pos=>variantRieszField α ρ χ (f η) p.1 p.2)) ∧
      ∀ t∈fixedTimeInterval (τ/L),W1ParameterLogJets (fun η=>f η t) a (K_L*(m:ℝ)^9) := by
  obtain ⟨τ₀,R,K,hτ₀,hR,hK,H⟩ := w1_variant_parameter_family_jets M C
  let K₀ := 1+R+K
  have hK₀ : 0<K₀ := by unfold K₀; linarith
  let U := (2+3*|C 1|)*Real.exp ((1+K₀)*τ₀)+(1+K₀)*Real.exp ((1+K₀)*τ₀)+K₀
  have hU : 0≤U := by unfold U; positivity
  let τ := min τ₀ (ε/(U+1))
  have hτ : 0<τ := lt_min hτ₀ (div_pos hε (by positivity))
  have hτle : τ≤τ₀ := min_le_left _ _
  have hε' : U*τ≤ε := by
    have H := (le_div_iff₀ (by positivity : 0<U+1)).mp (min_le_right τ₀ (ε/(U+1)))
    change τ*(U+1)≤ε at H
    nlinarith
  obtain ⟨A,c,hA,hc,Hcompact⟩ := w1_variant_compact_density M C (2*τ₀) R (2*(5+R)+5)
    (by positivity) hR (by positivity)
  refine ⟨τ,R,K,U,A,c,hτ,hR,hK,hU,hε',hA,hc,?_⟩
  intro L hL
  have hL0 : 0<L := zero_lt_one.trans_le hL
  let δ := 2*τ₀/L
  have hδ : 0<δ := by unfold δ; positivity
  have hT : 0<τ/L := div_pos hτ hL0
  have hTδ : τ/L<δ := by unfold δ; apply (div_lt_div_iff_of_pos_right hL0).2; linarith
  obtain ⟨K_L,hK_L,H'⟩ := H L hL
  have Hi (k : ℕ) := w1_variant_initial_ladder M C L k
  choose A hA HA using Hi
  obtain ⟨D,B₁,hD,hB₁,HP⟩ := w1_variant_profile_jets hδ.le hR (mul_nonneg hK hL0.le) (hA 10) M
  let W (j k : ℕ) := B₁^k*((j.factorial:ℝ)*A k*D^j)
  have hW (j k : ℕ) : 0≤W j k := by unfold W; exact mul_nonneg (pow_nonneg (zero_le_one.trans hB₁) k) (mul_nonneg (mul_nonneg (by positivity) (hA k)) (pow_nonneg (zero_le_one.trans hD) j))
  refine ⟨K_L,hK_L,W,hW,?_⟩
  intro α ρ χ hχ hα hρ m ell a B h Hinput
  obtain ⟨f,φ,F,φn,hF,hconv,hlog⟩ := H' α ρ χ hχ hα hρ m ell a B h Hinput
  refine ⟨f,φ,?_,fun t ht=>hlog t ⟨ht.1,ht.2.trans (div_le_div_of_nonneg_right hτle hL0.le)⟩⟩
  intro η hη
  have hη' := (w1_doubled_subset_reserve Hinput.a_pos ell).trans
    (w1_reserve_antitone Hinput.a_pos ell (show 0≤3 by omega)) hη
  obtain ⟨hfix,hφ,hmp,hφc,hfc,hpos,hmass,hE,hLip,hF0,hFs,hφn,hEn,hEd,hEK⟩ := hF η hη'
  let fin := w1PerturbDatum L B h η
  have hfin : ContDiff ℝ (M+1:ℕ) fin :=
    (w1_perturb_contDiff Hinput η L).of_le (by exact_mod_cast (show M+1≤M+10 by omega))
  have hconv' : TendstoUniformly (fun n (p : ℝ×Phase)=>φn η n 0 (clampLE δ p.1) p.2)
      (fun p=>φ η 0 (clampLE δ p.1) p.2) atTop :=
    hconv.comp (fun p : ℝ×Phase=>(⟨η,hη'⟩,p))
  obtain ⟨hψ,hψb,hfr,hfj,hfb⟩ := HP α ρ χ hχ hα hρ fin hfin
    (HA 10 m ell a B h Hinput η hη') (F η) (φn η) (φ η) (f η)
    hF0 hFs hφn hEn hEd hEK hfix hφ hE hconv'
  have hclamp (t : ℝ) (ht : t∈fixedTimeInterval (τ/L)) : clampLE δ t=t := by
    unfold clampLE
    rw [min_eq_right (ht.2.trans hTδ.le),max_eq_right (by linarith [ht.1])]
  have hdec (j : ℕ) (hj : j≤M) (k : ℕ) (t : ℝ) (z : Phase) :
      japaneseBracket z^k*‖iteratedFDeriv ℝ j (f η t) z‖≤W j k :=
    hfb j hj k (A k) (hA k) (fun i hi=>HA k m ell a B h Hinput η hη' i (by omega)) t z
  have hfr1 (t : ℝ) : ContDiff ℝ 1 (f η t) := (hfr t).of_le (by exact_mod_cast (show 1≤M by omega))
  have hDc : Continuous (fun p : ℝ×Phase=>fderiv ℝ (f η p.1) p.2) := by
    have HH := (continuousMultilinearCurryFin1 ℝ Phase ℝ).continuous.comp (hfj 1 (by omega))
    refine HH.congr (fun p=>?_ )
    apply ContinuousLinearMap.ext
    intro v
    simp only [Function.comp_apply,continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply]
    simp
  have hfb0 (t : ℝ) (z : Phase) : ‖f η t z‖≤W 0 10*w1PhaseWeight z := by
    unfold w1PhaseWeight
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (japaneseBracket_pos _) 10)).2
    rw [mul_comm]
    simpa only [norm_iteratedFDeriv_zero] using hdec 0 (by omega) 10 t z
  have hfb1 (t : ℝ) (z : Phase) : ‖fderiv ℝ (f η t) z‖≤W 1 10*w1PhaseWeight z := by
    unfold w1PhaseWeight
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (japaneseBracket_pos _) 10)).2
    rw [mul_comm,←norm_iteratedFDeriv_one]
    exact hdec 1 (by omega) 10 t z
  have hclass := w1_variant_classical_from_flow hχ hα hρ hT hTδ fin
    (hfin.of_le (by exact_mod_cast (show 1≤M+1 by omega))) (f η) (φ η)
    hfix hφ hfr1 hfc hDc (W 0 10) (W 1 10) (hW _ _) (hW _ _) hfb0 hfb1
  let ψ := fun t=>φ η 0 t
  have htrans : ∀ t∈fixedTimeInterval (τ/L),∀ z,f η t z=fin (ψ t z) := by
    intro t ht z
    rw [hfix,hclamp t ht]
  let B₀ := 2+|L|+3*C 1
  let A₀ := 6+L^2+3*C 2
  have hB₀ : 0≤B₀ := by unfold B₀; linarith [abs_nonneg L,Hinput.const_nonneg 1]
  have hA₀ : 0≤A₀ := by unfold A₀; nlinarith [sq_nonneg L,Hinput.const_nonneg 2]
  have hs := w1_variant_score_bound (g:=fin) (ψ:=ψ)
    (hfin.differentiable (by exact_mod_cast (show M+1≠0 by omega)))
    (w1_perturb_initial_mass Hinput η hη L).2.1 htrans
    hB₀ hA₀ (show 0≤D^2 by positivity) (w1_perturb_log_deriv Hinput η hη L)
    (w1_perturb_log_gradient_lipschitz Hinput η hη L)
    (fun t ht=>by simpa only [ψ,hclamp t ht] using (hψ t).of_le (by exact_mod_cast (show 2≤M by omega)))
    (fun t ht z=>by
      have hb1 := hψb 1 (by omega) (by omega) t z
      have hb2 := hψb 2 (by omega) (by omega) t z
      rw [hclamp t ht, norm_iteratedFDeriv_one] at hb1
      rw [hclamp t ht] at hb2
      exact ⟨hb1.trans (by nlinarith),hb2⟩)
  have hclip : ∀ t,f η (clampLE δ t)=f η t := by
    intro t
    funext z
    rw [hfix,hfix,clampLE_clampLE]
  have hFirst : W1VariantFirstClass δ (W 0 10) (W 1 10) (f η) :=
    ⟨fun t=>(hclip t).symm,hfc,fun t=>(hfr1 t).differentiable one_ne_zero,hDc,hfb0,hfb1⟩
  obtain ⟨C₁,hC₁,HF⟩ := w1_variant_first_class_field
  obtain ⟨hEc,hEd,hDE,_,_⟩ := HF α ρ χ hχ hα hρ δ (W 0 10) (W 1 10) (hW _ _) (hW _ _) (f η) hFirst
  have hscore := w1_variant_perturb_score_on_flow Hinput η hη L τ K₀ hL hτ hK₀ α ρ χ
    (f η) (φ η) hφ htrans hpos hEc hEd hDE
    (fun t x=>(hE t x).trans (by unfold K₀; linarith))
    (fun t x=>by
      have H := norm_fderiv_le_of_lipschitz ℝ (x₀:=x) (hLip t)
      rw [Real.coe_toNNReal _ (mul_nonneg hK hL0.le)] at H
      exact H.trans (mul_le_mul_of_nonneg_right (by unfold K₀; linarith) hL0.le))
  have hUle : (2+3*|C 1|)*Real.exp ((1+K₀)*τ)+(1+K₀)*Real.exp ((1+K₀)*τ)+K₀≤U := by
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτle (by positivity : 0≤1+K₀))
    unfold U
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) (mul_le_mul_of_nonneg_left he (by positivity))) le_rfl
  have hf0 : f η 0=fin := by
    funext z
    rw [hfix,clampLE_zero hδ.le,hφ.self]
  let g := fun t z=>fin (φ η 0 t z)
  obtain ⟨hgB,hgc⟩ := Hcompact L hL m ell a B h Hinput η hη
    (variantRieszField α ρ χ (f η)) (φ η) g hφ (fun t _ x=>hE t x) (fun _ _ _=>rfl)
  have htI (t : ℝ) (ht : t∈fixedTimeInterval (τ/L)) : t∈Icc (-(2*τ₀)) (2*τ₀) :=
    ⟨by linarith [ht.1],(ht.2.trans (div_le_self hτ.le hL)).trans (by linarith)⟩
  have hgf (t : ℝ) (ht : t∈fixedTimeInterval (τ/L)) : f η t=g t := funext fun z=>htrans t ht z
  have hpush (t : ℝ) (ht : t∈fixedTimeInterval (τ/L)) :
      MeasurePreserving (φ η t 0) (vlasovMeasure (f η) 0) (vlasovMeasure (f η) t) :=
    w1_variant_flow_push (K:=(K*L).toNNReal) hEc hLip hφ hmp (fun t _=>(hfr t).continuous.measurable)
      (fun t ht z=>by rw [hf0]; exact htrans t ht z) t ht
  have hsc := w1_variant_score_continuous (f η) (fun t=>(hfr1 t).differentiable one_ne_zero) hpos hfc hDc
  refine ⟨hf0,hclass,hφ,htrans,hpos,hmass,hfr,hdec,hE,hLip,hs,
    (fun t ht z=>(hscore t ht z).trans (mul_le_mul_of_nonneg_right hUle (by positivity))),?_ ,?_,hpush,?_,hsc,hEc⟩
  · intro t ht z
    rw [hgf t ht]
    exact hgB t (htI t ht) z
  · intro t ht z hz
    rw [hgf t ht]
    exact hgc t (htI t ht) z hz
  · exact hφc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

end RieszChaos.ProofsB
