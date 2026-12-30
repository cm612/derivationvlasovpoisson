module

public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryEnsemble
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryRegularTransfer
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryJoint

/-! # One finite-data ensemble and its smooth oscillatory approximations -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory CoulombCutoff RieszChaos.Proofs
open scoped Topology ContDiff RealInnerProductSpace

set_option maxHeartbeats 3800000 in
theorem fixed_oscillatory_ensemble_exists {M : ℕ} (hM : 6≤M)
    (Sflow : ∀ N : ℕ,ℝ → Config N → Config N) (hS : ∀ N,IsRieszParticleFlow 2 (Sflow N)) :
    ∃ τ₀ K B₀ F₀ f₀ : ℝ,0<τ₀ ∧ 0<K ∧ 0<B₀ ∧ 0<F₀ ∧ 0<f₀ ∧
    ∀ τ L : ℝ,0<τ→τ≤τ₀→1≤L→
      (8*Real.pi*K+2)*B₀*Real.exp ((1+K)*τ)*τ≤1/2 →
    ∃ S : ℝ,0≤S ∧
    ∀ m : ℕ→ℕ,(∀ j : ℕ, (2:ℕ)^(j+1) ≤ m j) →
    let R := 5+K
    ∃ (X : DenseGridParams R m→FixedDatumRaw) (Y : ℕ→DenseGridParams R m→FixedDatumRaw),
      Nonempty (FiniteOscillatoryEnsemble M (τ/L) R K (K*L) L (K*(L⁻¹+τ)) S F₀ f₀ m
        (fun j=>(m j:ℝ)^(-(M+25:ℝ))) Sflow X Y) := by
  classical
  let C := finiteGridBounds
  obtain ⟨τ₁,K₁,hτ₁,hK₁,H⟩ := fixed_oscillatory_parameter_phase_jets M C
  obtain ⟨C₀,hC₀,H₀⟩ := w1_perturb_initial_param (M:=M) C
  obtain ⟨u,F₀,hu,hF₀,HDen⟩ := fixed_finite_oscillatory_initial_density M C
  let τ₀ := min τ₁ 1
  let B₀ := 3+3*|C 1|
  let Q := (2+3*|C 1|+(1+K₁))*Real.exp (1+K₁)+K₁
  let K := K₁+Q
  let R := 5+K
  let f₀ := u*Real.exp (-(1+4*vlasovRadius 1 K (2*R+7)))
  have hτ₀ : 0<τ₀ := lt_min hτ₁ one_pos
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hK : 0<K := add_pos_of_pos_of_nonneg hK₁ hQ
  have hKle : K₁≤K := le_add_of_nonneg_right hQ
  refine ⟨τ₀,K,B₀,F₀,f₀,hτ₀,hK,by dsimp [B₀]; positivity,hF₀,by dsimp [f₀]; positivity,?_⟩
  intro τ L hτ hτ' hL hSmall
  have hL' : 0<L := zero_lt_one.trans_le hL
  let T := τ/L
  have hT : 0<T := div_pos hτ hL'
  have hτone : τ≤1 := hτ'.trans (min_le_right _ _)
  have hT₁ : T≤1 := (div_le_self hτ.le hL).trans hτone
  have hTT : T≤τ₁/L := div_le_div_of_nonneg_right (hτ'.trans (min_le_left _ _)) hL'.le
  have hsub : fixedTimeInterval T⊆fixedTimeInterval (τ₁/L) := Icc_subset_Icc_right hTT
  obtain ⟨Dp,Dz,hDp,hDz,HP⟩ := H L hL
  let r := Dz^2
  let Bg := 2+|L|+3*C 1
  let Ag := 6+L^2+3*C 2
  have hC d : 0≤C d := by dsimp [C,finiteGridBounds]; positivity [dense_grid_bump_bound_nonneg d]
  have hBg : 0≤Bg := by dsimp [Bg]; linarith [abs_nonneg L,hC 1]
  have hAg : 0≤Ag := by dsimp [Ag]; nlinarith [hC 2,sq_nonneg L]
  let S := Ag*r^2+Bg*r
  have hS₀ : 0≤S := by dsimp [S,r]; positivity
  refine ⟨S,hS₀,?_⟩
  intro m hm R'
  change ∃ X Y,Nonempty (FiniteOscillatoryEnsemble M T R K (K*L) L (K*(L⁻¹+τ)) S F₀ f₀ m _ Sflow X Y)
  let hm' (j : ℕ) : (2:ℕ) ≤ m j := (Nat.pow_le_pow_right (by norm_num) (show 1≤j+1 by omega)).trans (hm j)
  let a (j : ℕ) := (m j:ℝ)^(-(M+25:ℝ))
  let a₀ := (2:ℝ)^(-(M+25:ℝ))
  have ha (j : ℕ) : 0<a j := by
    unfold a
    positivity [show 0<(m j:ℝ) by exact_mod_cast (zero_lt_two.trans_le (hm' j))]
  let B (p : DenseGridParams R m) := finiteGridBackground R m hm' a p
  let b (n : ℕ) (p : DenseGridParams R m) := finiteGridTruncation R m hm' a p n
  obtain ⟨hB,hBact⟩ := finite_dyadic_background_input M hM R m hm
  obtain ⟨hb,hbact⟩ := fixed_finite_truncation_w1_input M hM R m hm
  obtain ⟨e,he,he0,hApp⟩ := finite_grid_truncation_bounds hM R m hm
  let g (w : Phase→ℝ) := w1PerturbDatum L w (fun _ _=>0) (0:ParameterSpace 0)
  have pin (m ell : ℕ) (a : ℝ) (w : Phase→ℝ) (h : Fin ell→Phase→ℝ)
      (hI : W1PerturbInput M m ell a C w h) :
      ∃ F : ParameterSpace ell→ℝ→Phase→ℝ,
      ∃ P : ∀ η∈doubledParameterBox a ell,FiniteOscillatoryChart T K L (w1PerturbDatum L w h η),
      (∀ η hη,(P η hη).f=F η) ∧
      (∀ η (hη : η∈doubledParameterBox a ell) t x,
        ‖rieszField 2 (P η hη).f t x‖≤K₁ ∧ ‖fderiv ℝ (rieszField 2 (P η hη).f t) x‖≤K₁*L) ∧
      (∀ t∈fixedTimeInterval T,W1ParameterLogJets (fun η=>F η t) a (Dp*(m:ℝ)^9)) ∧
      ∀ η (hη : η∈doubledParameterBox a ell),∀ t∈fixedTimeInterval T,
        ContDiff ℝ 2 ((P η hη).φ 0 t) ∧ ∀ z,
          ‖fderiv ℝ ((P η hη).φ 0 t) z‖≤r ∧ ‖iteratedFDeriv ℝ 2 ((P η hη).φ 0 t) z‖≤r := by
    obtain ⟨F,φ,hF,hJets,hPhase⟩ := HP m ell a w h hI
    let P (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) :
        FiniteOscillatoryChart T K L (w1PerturbDatum L w h η) := by
      obtain ⟨h0,hcl,hφ,hTr,hp,hM,hGc,hGd,hDG,hf⟩ := hF η hη
      exact ⟨F η,φ η,h0,w1_fixedClassical_restrict hT hTT hcl,hφ,fun t ht=>hTr t (hsub ht),
        hp,hM,hGc,hGd,hDG,fun t x=>⟨(hf t x).1.trans hKle,(hf t x).2.1.trans hKle,
          (hf t x).2.2.trans (mul_le_mul_of_nonneg_right hKle hL'.le)⟩⟩
    exact ⟨F,P,fun _ _=>rfl,fun η hη t x=>((hF η hη).2.2.2.2.2.2.2.2.2 t x).2,
      fun t ht=>hJets t (hsub ht),fun η hη t ht=>hPhase η hη t (hsub ht)⟩
  have zeroBox : (0:ParameterSpace 0)∈doubledParameterBox a₀ 0 := fun i=>Fin.elim0 i
  have hAnchor (w : Phase→ℝ) (hI : W1PerturbInput M 2 0 a₀ C w (fun _ _=>0)) :
      ∃ P : FiniteOscillatoryChart T K L (g w),
      (∀ t x,‖rieszField 2 P.f t x‖≤K₁ ∧ ‖fderiv ℝ (rieszField 2 P.f t) x‖≤K₁*L) ∧
      ∀ t∈fixedTimeInterval T,ContDiff ℝ 2 (P.φ 0 t) ∧
       ∀ z,‖fderiv ℝ (P.φ 0 t) z‖≤r ∧ ‖iteratedFDeriv ℝ 2 (P.φ 0 t) z‖≤r := by
    obtain ⟨_,P,_,hSharp,_,hP⟩ := pin 2 0 a₀ w (fun _ _=>0) hI
    exact ⟨P 0 zeroBox,hSharp 0 zeroBox,hP 0 zeroBox⟩
  let anchor (w : Phase→ℝ) (hI : W1PerturbInput M 2 0 a₀ C w (fun _ _=>0)) := (hAnchor w hI).choose
  let P (p : DenseGridParams R m) := anchor (B p) (hB p)
  let Q' (n : ℕ) (p : DenseGridParams R m) := anchor (b n p) (hb p n)
  let X (p : DenseGridParams R m) : FixedDatumRaw := (g (B p),(P p).f,Sflow)
  let Y (n : ℕ) (p : DenseGridParams R m) : FixedDatumRaw := (g (b n p),(Q' n p).f,Sflow)
  have hX p : IsFiniteFixedDatum M T (X p) := fixed_oscillatory_chart_datum (hB p) zeroBox hτ hL hK (P p) Sflow hS
  have hY n p : IsSmoothFixedDatum T (Y n p) := by
    have H' := fixed_oscillatory_chart_datum (hb p n) zeroBox hτ hL hK (Q' n p) Sflow hS
    exact fixed_oscillatory_smooth_upgrade H'.toFixedDatumCore hL (b n p) rfl
      (fixed_oscillatory_smooth_input (b n p)) (Q' n p).φ (Q' n p).characteristic (Q' n p).transport
      (Q' n p).positive (Q' n p).mass (Q' n p).fieldContinuous (Q' n p).fieldDifferentiable
      (Q' n p).fieldDerivativeContinuous ⟨K,hK,(Q' n p).caps⟩
  have hLog (w w' : Phase→ℝ)
      (hI : W1PerturbInput M 2 0 a₀ C w (fun _ _=>0)) (hI' : W1PerturbInput M 2 0 a₀ C w' (fun _ _=>0))
      (δ : ℝ) (hδ : 0≤δ) (hClose : ∀ z,|w z-w' z|≤δ) (t : ℝ) (ht : t∈fixedTimeInterval T) (z : Phase) :
      |Real.log ((anchor w hI).f t z)-Real.log ((anchor w' hI').f t z)|≤4*δ := by
    have HH := fixed_oscillatory_chart_stability hτ hK.le hL (show 0≤B₀ by dsimp [B₀]; positivity)
      (show 0≤2*δ by positivity) (anchor w hI) (anchor w' hI')
      (fixed_oscillatory_log_lip hI zeroBox hL)
      (fixed_bounded_background_log_modulus hI hI' hδ hClose) hSmall t ht z
    linarith
  have hYc (n : ℕ) (t : ℝ) (ht : t∈fixedTimeInterval T) : Continuous (fun p : DenseGridParams R m×Phase=>fixedDatumProfile (Y n p.1) t p.2) := by
    have hbC : Continuous (b n) := by
      change Continuous (fun p : DenseGridParams R m=>∑ j∈Finset.range n,
        denseClippedGridBlock R (m j) (by have := hm' j; omega) (a j) (p j))
      exact continuous_finsetSum _ (fun j _=>(dense_clipped_grid_block_continuous R (m j)
        (by have := hm' j; omega) (a j)).comp (continuous_apply j))
    apply fixed_oscillatory_joint (b n) hbC _ (fun p z=>(Q' n p).positive t z)
      (fun p=>(hY n p).contDiff_time t ht |>.continuous)
    intro p q z
    let δ := cbSmoothSeminorm 0 (b n p-b n q)
    have hClose (w : Phase) : |((b n p:CbSmoothProfile):Phase→ℝ) w-(b n q : Phase→ℝ) w|≤δ := by
      have HH := BoundedContinuousFunction.norm_coe_le_norm (dense_profile_jets (b n p) 0-dense_profile_jets (b n q) 0) w
      rw [dense_profile_jets_norm_sub] at HH
      change ‖dense_profile_jets (b n p) 0 w-dense_profile_jets (b n q) 0 w‖≤δ at HH
      have eq : iteratedFDeriv ℝ 0 (b n p : Phase→ℝ) w-iteratedFDeriv ℝ 0 (b n q : Phase→ℝ) w=
          iteratedFDeriv ℝ 0 ((b n p : Phase→ℝ)-(b n q : Phase→ℝ)) w := by
        rw [iteratedFDeriv_sub ((b n p).2.1.of_le (by simp)) ((b n q).2.1.of_le (by simp))]
        rfl
      rw [dense_profile_jets_apply,dense_profile_jets_apply,eq,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at HH
      exact HH
    exact hLog (b n p) (b n q) (hb p n) (hb q n) δ (cbSmoothSeminorm_nonneg _ _) hClose t ht z
  have hDiff (n : ℕ) (p : DenseGridParams R m) (t : ℝ) (ht : t∈fixedTimeInterval T) (z : Phase) :
      |Real.log (fixedDatumProfile (X p) t z)-Real.log (fixedDatumProfile (Y n p) t z)|≤4*e n :=
    hLog (B p) (b n p) (hB p) (hb p n) (e n) (he n) (hApp p n).2 t ht z
  have hUni ε (hε : 0<ε) : ∀ᶠ n in atTop,4*e n<ε :=
    ((show Tendsto (fun n=>4*e n) atTop (𝓝 0) by simpa using he0.const_mul (4:ℝ)).eventually (gt_mem_nhds hε))
  have hXc (t : ℝ) (ht : t∈fixedTimeInterval T) : Continuous (fun p : DenseGridParams R m×Phase=>fixedDatumProfile (X p.1) t p.2) := by
    let g₀ (p : DenseGridParams R m×Phase) := Real.log (fixedDatumProfile (X p.1) t p.2)
    let gₙ (n : ℕ) (p : DenseGridParams R m×Phase) := Real.log (fixedDatumProfile (Y n p.1) t p.2)
    have hCon : TendstoUniformly gₙ g₀ atTop := Metric.tendstoUniformly_iff.mpr (by
      intro ε hε
      filter_upwards [hUni ε hε] with n hn p
      rw [Real.dist_eq]
      exact (hDiff n p.1 t ht p.2).trans_lt hn)
    have hc := hCon.continuous ((Eventually.of_forall fun n=>(hYc n t ht).log
      (fun p=>((Q' n p.1).positive t p.2).ne')).frequently)
    exact (Real.continuous_exp.comp hc).congr (fun p=>Real.exp_log ((P p.1).positive t p.2))
  have eqActive {ell m : ℕ} {a : ℝ} (v : Phase→ℝ) (h : Fin ell→Phase→ℝ)
      (hI : W1PerturbInput M m ell a C v h)
      (w : ParameterSpace ell→Phase→ℝ)
      (hW : ∀ η,W1PerturbInput M 2 0 a₀ C (w η) (fun _ _=>0))
      (hEq : EqOn (w1PerturbDatum L v h) (fun η=>g (w η)) (doubledParameterBox a ell)) :
      ∀ N t choice,1≤N→t∈fixedTimeInterval T→
      PosteriorDerivativeBounds
        ⟨fun η=>(anchor (w η) (hW η)).f 0,fun n s η=>fixedQ choice (anchor (w η) (hW η)).f n s⟩
        a N t m (C₀+6*Dp^3) := by
    obtain ⟨F,A,hA,_,hJ,_⟩ := pin m ell a v h hI
    let V (η : ParameterSpace ell) := anchor (w η) (hW η)
    have hF₀ : EqOn (fun η=>F η 0) (w1PerturbDatum L v h) (doubledParameterBox a ell) :=
      fun η hη=>(congrFun (hA η hη).symm 0).trans (A η hη).initial
    have hd₀ := (infoGram_active_derivative_transfer _ _ hF₀ (H₀ L m ell a v h hI)).1
    have hc (t : ℝ) (ht : t∈fixedTimeInterval T) : EqOn (fun η=>(V η).f t) (fun η=>F η t) (doubledParameterBox a ell) := by
      intro η hη
      have hzero : ∀ z,|Real.log (w1PerturbDatum L v h η z)-Real.log (g (w η) z)|≤0 := by
        intro z
        rw [hEq hη]
        simp
      have He := fixed_oscillatory_chart_stability hτ hK.le hL (show 0≤B₀ by dsimp [B₀]; positivity)
        le_rfl (A η hη) (V η) (fixed_oscillatory_log_lip hI hη hL) hzero hSmall t ht
      funext z
      have hh := He z
      rw [mul_zero] at hh
      have he := abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
      have hh := congrArg Real.exp (sub_eq_zero.mp he)
      rw [Real.exp_log ((A η hη).positive t z),Real.exp_log ((V η).positive t z),hA η hη] at hh
      exact hh.symm
    exact fixed_oscillatory_regular_transfer hI.a_pos hDp hC₀.le F (fun η=>(V η).f)
      (fun η=>(V η).positive) hc hT.le hd₀ hJ
  refine ⟨X,Y,⟨⟨C₀+6*Dp^3,by positivity,hX,hY,fun _=>rfl,hXc,hYc,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro δ hδ
    filter_upwards [hUni δ hδ] with n hn
    exact fun p t ht z=>(hDiff n p t ht z).trans hn.le
  · intro j p N t choice hN ht
    obtain ⟨hI,he'⟩ := hBact j (fun l=>p l.1)
    exact eqActive _ _ hI (fun η=>B (finiteGridActive j p η)) (fun _=>hB _)
      (fun η hη=>by change _ = g (B (finiteGridActive j p η)); rw [fixed_finite_active_eq_patch]; exact he' L η hη) N t choice hN ht
  · intro j n p N t choice hj hN ht
    obtain ⟨hI,he'⟩ := hbact j n hj (fun l=>p l.1)
    exact eqActive _ _ hI (fun η=>b n (finiteGridActive j p η)) (fun _=>hb _ _)
      (fun η hη=>by change _ = g (b n (finiteGridActive j p η)); rw [fixed_finite_active_eq_patch]; exact he' L η hη) N t choice hN ht
  · intro j n p hj f η hη i z
    obtain ⟨hI,hEq⟩ := hbact j n hj (fun l=>p l.1)
    have hF ξ (hξ : ξ∈doubledParameterBox (a j) _) : f ξ=w1PerturbDatum L
        (b n (infoGram_patch_block j (fun l=>p l.1,0))) (fun i=>bumpAt (m j) (tbCen R (m j) i)) ξ := by
      change (Q' n (finiteGridActive j p ξ)).f 0=_
      rw [(Q' n _).initial,fixed_finite_active_eq_patch]
      exact (hEq L ξ hξ).symm
    have HH := infoGram_active_initial_score hI L η hη (w1_doubled_uniqueDiff (ha j) _ η hη) i z
    unfold fisherScore at HH ⊢
    rw [fderivWithin_congr (fun ξ hξ=>congrArg (fun v : Phase→ℝ=>Real.log (v z)) (hF ξ hξ))
      (congrArg (fun v : Phase→ℝ=>Real.log (v z)) (hF η hη)),hF η hη]
    exact HH
  · intro n p t ht x
    exact (Q' n p).caps t x
  · intro n p t ht z
    let P := Q' n p
    have hSharp := (hAnchor (b n p) (hb p n)).choose_spec.1
    have H := w1_perturb_score_on_flow (hb p n) 0 zeroBox L τ K₁ hL hτ hK₁ P.f P.φ
      P.characteristic P.transport P.positive P.fieldContinuous P.fieldDifferentiable P.fieldDerivativeContinuous
      (fun t x=>(hSharp t x).1) (fun t x=>(hSharp t x).2) t ht z
    change ‖L⁻¹ • velocityScore P.f t z-Real.cos (L*z.2 0) • infoGram_axis‖ ≤ _
    have E' : L⁻¹ • (velocityScore P.f t z-(L*Real.cos (L*z.2 0)) • infoGram_axis)=
        L⁻¹ • velocityScore P.f t z-Real.cos (L*z.2 0) • infoGram_axis := by
      rw [smul_sub,smul_smul,←mul_assoc,inv_mul_cancel₀ hL'.ne',one_mul]
    rw [←E',norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL'.le)]
    change ‖velocityScore P.f t z-(L*Real.cos (L*z.2 0)) • infoGram_axis‖≤_ at H
    have Hq : (2+3*|C 1|)*Real.exp ((1+K₁)*τ)+(1+K₁)*Real.exp ((1+K₁)*τ)+K₁ ≤ Q := by
      rw [←add_mul]
      dsimp [Q]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hK₁.le (sub_nonneg.mpr hτone)])) (by positivity)) le_rfl
    calc
      _ ≤ L⁻¹*(Q*(1+τ*L)) := mul_le_mul_of_nonneg_left (H.trans
        (mul_le_mul_of_nonneg_right Hq (by positivity))) (inv_nonneg.mpr hL'.le)
      _ = Q*(L⁻¹+τ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₁.le) (by positivity)
  · intro n p t ht z w
    let P := Q' n p
    have hph := (hAnchor (b n p) (hb p n)).choose_spec.2
    exact w1_transported_score_lipschitz
      ((w1_perturb_contDiff (hb p n) 0 L).differentiable (by norm_cast))
      (w1_perturb_initial_mass (hb p n) 0 zeroBox L).2.1 P.transport hBg hAg (by dsimp [r]; positivity)
      (w1_perturb_log_deriv (hb p n) 0 zeroBox L) (w1_perturb_log_gradient_lipschitz (hb p n) 0 zeroBox L)
      (fun s hs=>(hph s hs).1) (fun s hs=>(hph s hs).2) t ht z w
  · intro n p z
    have h := fixed_oscillatory_density_on hT.le hT₁ hK.le hu hF₀.le (R:=2*R+7) (Q' n p)
      (HDen (L:=L) (hb p n) 0 zeroBox)
    change (Q' n p).f 0 z≤F₀
    rw [(Q' n p).initial]
    exact h.1 z
  · intro n p t ht z hz
    exact (fixed_oscillatory_density_on hT.le hT₁ hK.le hu hF₀.le (Q' n p)
      (HDen (L:=L) (hb p n) 0 zeroBox)).2 t ht z hz

end RieszChaos.ProofsB
