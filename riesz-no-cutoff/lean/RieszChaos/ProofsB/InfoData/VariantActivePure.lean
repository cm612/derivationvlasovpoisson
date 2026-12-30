module
public import Mathlib.Data.Fintype.Sets
public import RieszChaos.ProofsB.InfoData.VariantActiveCaps

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Metric CoulombCutoff
open scoped NNReal ContDiff Classical

set_option maxHeartbeats 4000000 in
theorem w1_variant_active_pure {M N m : ℕ} {a T T' L R K U A c KL τ a' : ℝ}
    {W : ℕ  →  ℕ  →  ℝ} {α ρ : ℕ  →  ℝ} {χ : ℝ  →  ℝ} {B : Phase  →  ℝ} {C : ℕ  →  ℝ}
    (hM : 6 ≤ M) (hN : 2 ≤ N) (hm : 2 ≤ m)
    (ha' : 0 < a') (haa : a' < a)
    (hT' : 0 < T') (hTT : T' ≤ T)
    (hL : 0 < L) (hK : 0 ≤ K) (hR : 0 ≤ R) (hU : 0 ≤ U) (hA : 0 ≤ A) (hc : 0 < c) (hKL : 1 ≤ KL) (hτ : 0 ≤ τ)
    (hW : ∀ j k,0 ≤ W j k)
    (hχ : VariantTailCutoff χ) (hα : 1 < α N ∧ α N ≤ 2) (hρ : 0 ≤ ρ N)
    (H : W1PerturbInput M m (Fintype.card (tbCentres (5+R) m)) a C B (fun i=>bumpAt m (tbCen (5+R) m i)))
    (P : W1VariantActiveFamily M (Fintype.card (tbCentres (5+R) m)) m a T L R K U A c KL τ W α ρ χ B
      (fun i=>bumpAt m (tbCen (5+R) m i)))
    {t G : ℝ} (ht : t∈fixedTimeInterval T')
    (hEntry : ∀ η∈doubledParameterBox a' (Fintype.card (tbCentres (5+R) m)),G ≤ ∑ i∈tbCentres (5+R) m,∑ j∈tbCentres (5+R) m,
      (w1_variantEntry (variantDatumProfile (P.x η) N)
        (J_kernel (w1VariantPulledKernel (α N) (ρ N) χ (variantDatumProfile (P.x η) N) (P.Φ N η)) t) m i j)^2)
    (hsmall : let Q := w1VariantScoreCap L U τ*(w1VariantSpatialCap A*(4*Real.pi)+2+R)
      Q*Real.exp (Q*T')*t ≤ 1/2)
    (hrem : let B := w1VariantScoreCap L U τ
      let F := w1VariantSpatialCap A
      let Q := B*(F*(4*Real.pi)+2+R)
      let C₀ := (B*(1+R))^2*(F*(72*Real.pi)+2*(F*(4*Real.pi)+1)+1)
      let C4 := Real.sqrt (Real.sqrt (2*C₀^2*(F*(4*Real.pi)+2)))
      ((A+1)*tbW^2/64)^2 * (((C4*Real.exp (Q*T'))^2+2*C4*(C4*Real.exp (Q*T')))*t^2)^2 ≤ G/4) :
    ∀ η∈doubledParameterBox a' (Fintype.card (tbCentres (5+R) m)),
      let D : ParameterizedLaw (Fintype.card (tbCentres (5+R) m)) := ⟨fun ξ=>variantDatumProfile (P.x ξ) N 0,fun n s ξ=>variantDatumProfile (P.x ξ) n s⟩
      let cs := c*((1/2:ℝ)^3*tbW)^2*(c*tbW^2/4096)/4
      let Cs := 9*((A+1)*tbW^2/64)/4
      matrixSpectralBounds cs Cs (fisherInitial D a' η) ∧
      matrixSpectralBounds cs Cs (fisherTime D a' N t η) ∧
      G/4 ≤ posteriorFullHSSq D a' N t η := by
  classical
  let ell := Fintype.card (tbCentres (5+R) m)
  intro η hη
  have hsub : fixedTimeInterval T'⊆fixedTimeInterval T := Icc_subset_Icc le_rfl hTT
  have hbox := w1_variant_smaller_box_interior haa ell
  have hηA := interior_subset (hbox hη)
  have h0 : (0:ℝ)∈fixedTimeInterval T' := ⟨le_rfl,hT'.le⟩
  have hvalid (ξ : ParameterSpace ell) (hξ : ξ∈doubledParameterBox a ell) :=
    w1_variant_finite_datum_restrict hT' hTT (P.valid ξ hξ)
  have hgrad (ξ : ParameterSpace ell) (hξ : ξ∈doubledParameterBox a ell) (s : ℝ) (hs : s∈fixedTimeInterval T') :=
    w1_variant_phase_gradient_lipschitz _ (((hvalid ξ hξ).contDiff_time N hN s hs).of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (show 2 ≤ M by omega)))) (hW 2 0)
      (fun z=>by simpa using P.dec N hN ξ hξ 2 (by omega) 0 s z)
  have hfc (ξ : ParameterSpace ell) (hξ : ξ∈doubledParameterBox a ell) :
      Continuous (fun p : (fixedTimeInterval T')×Phase=>variantDatumProfile (P.x ξ) N p.1 p.2) := by
    exact ((hvalid ξ hξ).classical N hN).contDiffOn.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
      (fun p=>⟨p.1.property,mem_univ _⟩)
  have hdec (j : ℕ) (hj : j ≤ M) (s : ℝ) (z : Phase) :
      ‖iteratedFDeriv ℝ j (variantDatumProfile (P.x η) N s) z‖  ≤  W j 8*japaneseBracket z^(-(8:ℝ)) := by
    have H' := P.dec N hN η hηA j hj 8 s z
    rw [Real.rpow_neg (japaneseBracket_pos z).le]
    rw [Real.rpow_ofNat,←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (japaneseBracket_pos z) 8)).2
    rw [mul_comm]
    exact H'
  have hinit : ∀ i z,fisherScore (fun ξ=>variantDatumProfile (P.x ξ) N 0) a' η z i=
      bumpAt m (tbCen (5+R) m i) z-∫ p,bumpAt m (tbCen (5+R) m i) p*variantDatumProfile (P.x η) N 0 p := by
    have H' : W1PerturbInput M m ell a' C B (fun i=>bumpAt m (tbCen (5+R) m i)) :=
      ⟨H.M_ge,H.m_ge,ha',haa.le.trans H.a_small,H.const_nonneg,H.background_reg,H.bump_reg,H.background_bound,H.bumps_bound⟩
    have he (ξ : ParameterSpace ell) (hξ : ξ∈doubledParameterBox a' ell) :
        variantDatumProfile (P.x ξ) N 0=w1PerturbDatum L B (fun i=>bumpAt m (tbCen (5+R) m i)) ξ := by
      rw [(P.valid ξ (interior_subset (hbox hξ))).initial_eq N hN,P.initial ξ (interior_subset (hbox hξ))]
    intro i z
    have Hscore := infoGram_active_initial_score H' L η hη (w1_doubled_uniqueDiff ha' ell η hη) i z
    rw [he η hη]
    unfold fisherScore at Hscore ⊢
    have hEq : EqOn (fun ξ : ParameterSpace ell=>Real.log (variantDatumProfile (P.x ξ) N 0 z))
        (fun ξ=>Real.log (w1PerturbDatum L B (fun i=>bumpAt m (tbCen (5+R) m i)) ξ z)) (doubledParameterBox a' ell) :=
      fun ξ hξ=>congrArg (fun f : Phase→ℝ=>Real.log (f z)) (he ξ hξ)
    rw [fderivWithin_congr hEq (hEq hη)]
    exact Hscore
  obtain ⟨hemb,_⟩ := w1_variant_flow_embedding (P.fieldc N hN η hηA) (P.lip N hN η hηA) (P.flow N hN η hηA)
  have hB : 0 ≤ w1VariantScoreCap L U τ := by unfold w1VariantScoreCap; positivity
  refine w1_variant_actual_pure_certificate (M:=M) (N:=N) (m:=m) (R:=5+R) (T:=T') (t:=t)
    (a:=a') (A:=a) (D:=KL*(m:ℝ)^9) (H:=W 2 0) (C:=A) (B:=w1VariantScoreCap L U τ)
    (E:=R) (F:=w1VariantSpatialCap A) (Fg:=A+1) (f₀:=c) (D₀:=W 0 8) (D₁:=W 1 8)
    (α:=α) (ρ:=ρ) (χ:=χ) (Φ:=P.Φ N η) (G:=G) (by omega) hN (by omega) hT' ht ha' haa
    (show 0 ≤ KL*(m:ℝ)^9 by positivity) (hW 2 0) hA hB hR (w1_variant_spatial_cap_pos hA).le (by linarith : 0 ≤ 5+R)
    (by linarith : 0 < A+1) hc (hW 0 8) (hW 1 8) hχ hα hρ P.x η hη hvalid
    (fun ξ hξ s hs=>P.cap N hN ξ hξ s (hsub hs)) hgrad
    (fun ξ hξ s hs=>w1_variant_active_score_cap P hL hN hξ (hsub hs))
    (fun s hs=>P.jets N hN s (hsub hs)) hfc (P.scorec N hN) (P.fieldc N hN)
    (fun s hs=>w1_variant_spatial_cap_bound hA ((hvalid η hηA).classical N hN |>.spatialDensity_integrable s hs) (P.cap N hN η hηA s (hsub hs))) (fun s hs=>P.field N hN η hηA s)
    (fun s hs z=>by simpa only [norm_iteratedFDeriv_zero] using hdec 0 (by omega) s z)
    (fun s hs z=>by simpa only [norm_iteratedFDeriv_one] using hdec 1 (by omega) s z)
    (fun q hq=>w1_variant_phase_cap hA (P.cap N hN η hηA 0 (hsub h0)) q)
    (fun q hq=>P.low0 N hN η hηA q (by simpa using hq))
    (P.flow N hN η hηA) (P.flowc N hN η hηA) (fun s hs=>P.push N hN η hηA s (hsub hs))
    (fun s hs=>hemb s) hinit (hEntry η hη) hsmall hrem

end RieszChaos.ProofsB
