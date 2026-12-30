module
public import Mathlib.Data.Fintype.Sets
public import RieszChaos.ProofsB.InfoData.VariantActiveInformation
public import RieszChaos.ProofsB.InfoData.VariantCommonBlockAssembly
public import RieszChaos.ProofsB.InfoData.VariantUniformScales
public import RieszChaos.ProofsB.InfoData.VariantGridBackground

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric CoulombCutoff
open scoped Topology NNReal Classical

theorem w1_variant_spectral_upper_mono {ell : ℕ} {c C C' : ℝ} {H : Matrix (Fin ell) (Fin ell) ℝ}
    (h : matrixSpectralBounds c C H) (hC : C   ≤   C') : matrixSpectralBounds c C' H := by
  refine ⟨h.1,?_⟩
  intro v
  refine (h.2 v).trans ?_
  simp only [matrixQuad_smul_one]
  exact mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _=>sq_nonneg _)

set_option maxHeartbeats 5000000 in
-- One product law of dyadic perturbation blocks has the actual
-- information gap on every sufficiently large population.
theorem w1_variant_information_family (M : ℕ) (hM : 6   ≤   M) (χ : ℝ  →  ℝ) (hχ : VariantTailCutoff χ)
    (α ρ : ℕ  →  ℝ) (hα : ∀ N≥2,1 < α N ∧ α N   ≤   2) (hρ : ∀ N≥2,0   ≤   ρ N)
    (b Bpow : ℝ) (hb : 0 < b) (hBpow : 0 < Bpow)
    (hcut : ∀ N≥2,ρ N  ≤  (N:ℝ)^(-b)) (hexp : ∀ N≥2,2-α N  ≤  Bpow/Real.log (N:ℝ)) :
    W1VariantInformationFamily M α ρ χ := by
  classical
  obtain ⟨c₀,hc₀,j,hmesh⟩ := w1_variant_mesh_quarter M
  let m0 (k : ℕ) : ℕ := 2^(k+1)
  let m (N : ℕ) := m0 (j N)
  obtain ⟨C,hC,Hgrid⟩ := w1_variant_grid_background M hM m0 (fun k=>le_rfl)
  obtain ⟨θ,d,hθ,hθ',hd,HFrob⟩ := w1_variant_actual_frobenius b Bpow c₀ hb hBpow hc₀
  obtain ⟨τ,R,K,V,A,c,hτ,hR,hK,hV,hVτ,hA,hc,Hfamily⟩ := w1_variant_active_families M hM C (θ/16) (by positivity)
  obtain ⟨cG,hcG,Hcross⟩ := HFrob (θ/2) (1/32) (A+1) c (by positivity) (by linarith)
    (by norm_num) (by norm_num) (by linarith) hc
  obtain ⟨Qstab,hQstab,Hselect⟩ := w1_variant_common_selection
  obtain ⟨L₀,τ₁,hL₀,hτ₁,hττ,Hscale⟩ := w1_variant_uniform_scales hθ hθ' hτ hR hK hV hA hQstab (hC 1) hVτ
  let ell (k : ℕ) := Fintype.card (tbCentres (5+R) (m0 k))
  let a (k : ℕ) := (m0 k:ℝ)^(-(M+25:ℝ))
  let h (k : ℕ) (i : Fin (ell k)) := w1VariantGridBump (m0 k) (tbCen (5+R) (m0 k) i)
  have hm0 (k : ℕ) : 2   ≤   m0 k := by
    unfold m0
    rw [pow_succ]
    have H : 1  ≤  (2:ℕ)^k := one_le_pow₀ (by decide)
    omega
  have ha (k : ℕ) : 0 < a k := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m0 k by have:=hm0 k; omega)) _
  have hR' : 0  ≤  5+R := by linarith
  obtain ⟨hu,hcard,Hbg⟩ := Hgrid (5+R) hR'
  let Gcard := (2*(5+R)+5)^6
  let cs := c*((1/2:ℝ)^3*tbW)^2*(c*tbW^2/4096)/4
  let Cs := 9*((A+1)*tbW^2/64)/4
  let C' := max Gcard (Cs+cs/2)
  have hcs : 0 < cs := by unfold cs; have := tbW_pos; positivity
  have hGcard : 0 < Gcard := by unfold Gcard; positivity
  have hC' : 0 < C' := hGcard.trans_le (le_max_left _ _)
  let τout := τ₁/L₀
  let cI := cG/16
  refine ⟨τout,cs/2,C',cI,c₀,by positivity,by positivity,hC',by positivity,hc₀,?_⟩
  intro L hL
  let ℓ := L₀*L
  let T := τ₁/ℓ
  have heT : T=τout/L := by unfold T ℓ τout; rw [div_div]
  obtain ⟨hℓ,hT,hTU,hT1,hE,hlen,hslack1,hslack2,herr,hprop,hstab⟩ := Hscale L hL
  have hℓp : 0 < ℓ := zero_lt_one.trans_le hℓ
  let U := τ/ℓ
  obtain ⟨KL,hKL,W,hW,HF⟩ := Hfamily ℓ hℓ
  choose bg hbg hEq using Hbg
  have Hinput (k : ℕ) (p : (i : {i : ℕ // i≠k})  →  ParameterSpace (ell i.1)) :
      W1PerturbInput M (m0 k) (ell k) (a k) C (bg k p) (fun i=>h k i) := by
    simpa only [h,w1_variant_grid_bump_eq] using hbg k p
  have Hsum (k : ℕ) (p : (i : {i : ℕ // i≠k})  →  ParameterSpace (ell i.1)) :
      ∀ η∈doubledParameterBox (a k/2) (ell k),∀ z,
        w1VariantSeries (fun j=>a j/2) h (infoGram_patch_block k (p,η)) z=bg k p z+∑ i,η i*h k i z := by
    simpa only [h,w1_variant_grid_bump_eq] using hEq k p
  let P (k : ℕ) (p : (i : {i : ℕ // i≠k})  →  ParameterSpace (ell i.1)) :=
    Classical.choice (HF α ρ χ hχ hα hρ (m0 k) (ell k) (a k) (bg k p) (fun i=>h k i) (Hinput k p))
  obtain ⟨x,hvalid,hmeas,Hcert⟩ := w1_variant_common_block_assembly hT hTU hℓ hR hK hA hC hχ hα hρ Hselect hstab
    ell m0 a ha h hu bg Hinput Hsum P
  have hKLp : 0 < KL := zero_lt_one.trans_le hKL
  refine ⟨7*KL^3,ell,(fun k=>a k/4),j,m,x,by positivity,fun k=>by positivity [ha k],
    fun p hp=>heT ▸ hvalid p,fun N i=>hmeas N i.1 i.2,?_⟩
  let MLip := Real.exp ((1+K*ℓ)*T)
  have hcross := Hcross ℓ R (θ/8) MLip (T/2) T hℓp hR (by positivity) (by positivity) (by positivity)
    (by linarith) hT1 hlen hslack1 hslack2 herr α ρ m hα (fun N hN=>⟨hρ N hN,hcut N hN⟩) hexp
    (hmesh.mono fun N H=>⟨H.2.1,H.1⟩)
  let Bs := w1VariantScoreCap ℓ V τ
  let Fs := w1VariantSpatialCap A
  let Q := Bs*(Fs*(4*Real.pi)+2+R)
  let C₀ := (Bs*(1+R))^2*(Fs*(72*Real.pi)+2*(Fs*(4*Real.pi)+1)+1)
  let C4 := Real.sqrt (Real.sqrt (2*C₀^2*(Fs*(4*Real.pi)+2)))
  have hrem := w1_variant_active_remainder_eventually cG ℓ T Q C4 (A+1) hcG hℓp hT
  let e := (cs/2)^2
  have he : 0 < e := by unfold e; positivity
  have hmix := w1_variant_mixture_error_eventually Gcard (2*KL^2) hGcard.le (by positivity) m
    (hmesh.mono fun N H=>H.2.2.1) e he
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop)
  have hden : 0 < cG*ℓ^2*(T/2) := by positivity
  have hgap := hlog.eventually_ge_atTop (16*e/(cG*ℓ^2*(T/2)))
  filter_upwards [hmesh,hcross,hrem,hmix,hgap,eventually_ge_atTop (2:ℕ)] with N hmN hcrossN hremN hmixN hgapN hN
  obtain ⟨hmLog,hm2,hmCap,hmWidth⟩ := hmN
  refine ⟨hmLog,hm2,hmCap,(hcard (j N)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),hmWidth,?_⟩
  intro choice t ht
  have htT : t∈fixedMidTimeInterval T := heT.symm ▸ ht
  have ht0 : 0 < t := (by positivity : 0 < T/2).trans_le htT.1
  have ht' : t∈fixedTimeInterval T := ⟨ht0.le,htT.2⟩
  have hsub : fixedTimeInterval T⊆fixedTimeInterval U := Icc_subset_Icc le_rfl hTU
  have hlogN : 0  ≤  Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1  ≤  N by omega))
  have heG : e  ≤  cG*ℓ^2*t*Real.log (N:ℝ)/16 := by
    change 16*e/(cG*ℓ^2*(T/2))  ≤  Real.log (N:ℝ) at hgapN
    have H := (div_le_iff₀ hden).mp hgapN
    have H' := mul_le_mul_of_nonneg_right htT.1 (show 0  ≤  cG*ℓ^2*Real.log (N:ℝ) by positivity)
    nlinarith only [H,H']
  have hQ : 0  ≤  Q := by unfold Q Bs Fs w1VariantScoreCap; have := (w1_variant_spatial_cap_pos hA).le; positivity
  have hsmall : Q*Real.exp (Q*T)*t  ≤  1/2 :=
    (mul_le_mul_of_nonneg_left htT.2 (by positivity : 0  ≤  Q*Real.exp (Q*T))).trans hprop
  have hmlog : Real.log (m N:ℝ)  ≤  Real.log (N:ℝ) := by
    have hN1 : (1:ℝ)  ≤  N := by exact_mod_cast (show 1  ≤  N by omega)
    have hm1 : (0:ℝ) < m N := by exact_mod_cast (show 0 < m N from lt_of_lt_of_le (by decide : 0 < 2) hm2)
    apply (Real.log_le_log_iff hm1 (zero_lt_one.trans_le hN1)).2
    exact hmCap.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1:ℝ)/10000  ≤  1)).trans_eq (Real.rpow_one _))
  have hgain : cI*L^2*t*variantMinExponent (Real.log (m N:ℝ)) (α N) (ρ N)   ≤   cG*ℓ^2*t*Real.log (N:ℝ)/16 := by
    have H := (variantMinExponent_le_logm (Real.log (m N:ℝ)) (α N) (ρ N)).trans hmlog
    have hLℓ : L  ≤  ℓ := by dsimp [ℓ]; exact le_mul_of_one_le_left (zero_le_one.trans hL) hL₀
    unfold cI
    calc
      _  ≤  (cG/16)*L^2*t*Real.log (N:ℝ) := mul_le_mul_of_nonneg_left H (by positivity)
      _  ≤  _ := by
        have H' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hL) hLℓ 2)
          (show 0  ≤  cG*t*Real.log (N:ℝ)/16 by positivity)
        nlinarith only [H']
  have Hlocal (p : (i : {i : ℕ // i≠j N})  →  ParameterSpace (ell i.1)) :
      let D : ParameterizedLaw (ell (j N)) := ⟨fun η=>variantDatumProfile ((P (j N) p).x η) N 0,
        fun n s η=>fixedQ choice (variantDatumProfile ((P (j N) p).x η) N) n s⟩
      PosteriorDerivativeBounds D (a (j N)/4) N t (m N) (7*KL^3) ∧ PosteriorDensityAssumptions D (a (j N)/4) N t ∧
      FisherSpectralBounds D (a (j N)/4) N t (cs/2) C' ∧
      ∀ η∈doubledParameterBox (a (j N)/4) (ell (j N)),
        cI*L^2*t*variantMinExponent (Real.log (m N:ℝ)) (α N) (ρ N)  ≤  posteriorFullHSSq D (a (j N)/4) N t η := by
    let PP := P (j N) p
    have hinput : W1PerturbInput M (m N) _ (a (j N)) C (bg (j N) p) (fun i=>bumpAt (m N) (tbCen (5+R) (m N) i)) := by
      simpa only [h,m,w1_variant_grid_bump_eq] using Hinput (j N) p
    -- The active-family type has a definitionally equal bump coercion.
    change W1VariantActiveFamily M _ (m N) (a (j N)) U ℓ R K V A c KL τ W α ρ χ (bg (j N) p)
        (fun i=>bumpAt (m N) (tbCen (5+R) (m N) i)) at PP
    have hentry (η : ParameterSpace (ell (j N))) (hη : η∈doubledParameterBox (a (j N)/4) _) :
        cG*ℓ^2*t*Real.log (N:ℝ)  ≤  ∑ i∈tbCentres (5+R) (m N),∑ j∈tbCentres (5+R) (m N),
          (w1_variantEntry (variantDatumProfile (PP.x η) N)
            (J_kernel (w1VariantPulledKernel (α N) (ρ N) χ (variantDatumProfile (PP.x η) N) (PP.Φ N η)) t) (m N) i j)^2 := by
      have hηA : η∈doubledParameterBox (a (j N)) _ := fun i=>(hη i).trans (by linarith [ha (j N)])
      let f := variantDatumProfile (PP.x η) N
      have h0 : (0:ℝ)∈fixedTimeInterval U := hsub ⟨le_rfl,hT.le⟩
      letI : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_oneParticleMeasure_of_density
        ⟨(PP.valid η hηA).positive N hN 0 h0,((PP.valid η hηA).classical N hN).integrable 0 h0,(PP.valid η hηA).mass_one N hN 0 h0⟩
      obtain ⟨_,hLip⟩ := w1_variant_flow_embedding (PP.fieldc N hN η hηA) (PP.lip N hN η hηA) (PP.flow N hN η hηA)
      refine hcrossN hχ (PP.flow N hN η hηA) (PP.flowc N hN η hηA) (PP.scorec N hN η hηA) (PP.fieldc N hN η hηA)
        ?_ (fun s hs=>PP.push N hN η hηA s (hsub hs))
        (fun s hs=>((PP.valid η hηA).contDiff_time N hN s (hsub hs)).continuous.measurable)
        (fun s hs=>PP.field N hN η hηA s)
        (fun s hs z=>(w1_variant_active_normalized_score PP hℓp hN hηA (hsub hs) z).trans hE)
        (fun q _=>w1_variant_phase_cap hA (PP.cap N hN η hηA 0 h0) q)
        (fun s hs q hq=>PP.low N hN η hηA s (hsub hs) q (by simpa using hq)) t htT
      intro s hs z w
      simpa only [MLip,Real.coe_toNNReal _ (mul_nonneg hK hℓp.le)] using hLip T hT.le s hs z w
    have H := w1_variant_active_posterior hM hN hm2 (show 0 < a (j N)/4 by positivity [ha (j N)])
      (show a (j N)/4 < a (j N) by linarith [ha (j N)]) hT hTU hℓp hK hR hV hA hc hKL hτ.le hW hχ (hα N hN) (hρ N hN)
      hinput PP htT hentry hsmall (hremN t htT) he.le le_rfl heG (hmixN (hcard (j N))) choice
    refine ⟨H.1,H.2.1,?_,fun η hη=>hgain.trans (H.2.2.2 η hη)⟩
    intro η hη
    obtain ⟨H0,Ht⟩ := H.2.2.1 η hη
    exact ⟨w1_variant_spectral_upper_mono H0 (le_max_right _ _),w1_variant_spectral_upper_mono Ht (le_max_right _ _)⟩
  have Hlast := Hcert (j N) N hN choice ht' (cs/2) C' (7*KL^3)
    (cI*L^2*t*variantMinExponent (Real.log (m N:ℝ)) (α N) (ρ N)) Hlocal
  change Nonempty (W1VariantBlockCertificate (α:=α) (ρ:=ρ) (χ:=χ) (j N) (m N) M N (a (j N)/4) T t (cs/2) C' (7*KL^3)
    (cI*L^2*t*variantMinExponent (Real.log (m N:ℝ)) (α N) (ρ N)) choice x
    (Measure.infinitePi fun k : {k : ℕ // k≠j N}=>uniformParameterMeasure (a k.1/4) (ell k.1))) at Hlast
  rw [heT] at Hlast
  exact Hlast

/-- Exact frozen declaration, Part (ii) of prop:variant. -/
theorem w1_theorem_variant_finite
    (χ : ℝ   →   ℝ) (hχ : VariantTailCutoff χ)
    (α ρ : ℕ   →   ℝ)
    (hα_range : ∀ N : ℕ, 2   ≤   N   →   1 < α N ∧ α N   ≤   2)
    (hρ_nonneg : ∀ N : ℕ, 2   ≤   N   →   0   ≤   ρ N)
    (b B : ℝ) (hb : 0 < b) (hB : 0 < B)
    (hρ_bound : ∀ N : ℕ, 2   ≤   N   →   ρ N   ≤   (N : ℝ) ^ (-b))
    (hα_bound : ∀ N : ℕ, 2   ≤   N   →   2 - α N   ≤   B / Real.log (N : ℝ))
    (M : ℕ) (hM : 6   ≤   M) (P : ℝ) (hP : 1   ≤   P) :
    ∃ (T C : ℝ) (x : VariantDatumRaw) (N₀ : ℕ),
      0 < C ∧ IsFiniteVariantDatum M T α ρ χ x ∧ 2   ≤   N₀ ∧
      ∀ N : ℕ, N₀   ≤   N   →   ∀ choice : FixedQChoice,
        variantDatumEventSupProbability x T N choice (P * Real.log (N : ℝ))   ≤  
          C * (N : ℝ) ^ (-P) :=
  w1_variant_finite_of_effective_ensemble χ hχ α ρ hα_range hρ_nonneg b B hb hB hρ_bound hα_bound M hM P hP
    (w1_variant_effective_of_information (fun N hN=>(hα_range N hN).2) hρ_nonneg b B hb hB hρ_bound hα_bound
      (w1_variant_information_family M hM χ hχ α ρ hα_range hρ_nonneg b B hb hB hρ_bound hα_bound))
end RieszChaos.ProofsB
