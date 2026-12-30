module

public import RieszChaos.ProofsB.VarSup.PicardParameter
public import RieszChaos.ProofsB.VarSup.PicardOscillation
public import RieszChaos.ProofsB.VarSup.PicardFrameSmooth
public import RieszChaos.ProofsB.VarSup.PicardProfile

/-! # Common physical estimates for every admissible resampled block -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter CoulombCutoff


namespace VarSupPicard
open scoped ContDiff Topology NNReal

/-- A single solution with common bounds. The rapid decay assertion
only needs additional smoothness of its own initial value. -/
structure Estimates (α τ L R K U A c : ℝ) (M : ℕ) (W : ℕ → ℕ → ℝ)
    (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) : Prop where
  initial : f 0 = fin
  classical : ∀ T ∈ Ioc 0 (τ/L), IsClassicalVlasovOnInterval α (T-1) f
  flow : IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α f)) φ
  transport : ∀ t ∈ Icc 0 (τ/L), ∀ z, f t z = fin (φ 0 t z)
  pos : ∀ t z, 0 < f t z
  mass : ∀ t, (∫ z, f t z) = 1
  smooth : ∀ t, ContDiff ℝ M (f t)
  decay : ∀ j ≤ M, ∀ k t z, japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (f t) z‖ ≤ W j k
  field : ∀ t x, ‖rieszField α f t x‖ ≤ R
  lip : ∀ t, LipschitzWith (K*L).toNNReal (rieszField α f t)
  score : BoundedLipschitzOn (τ/L) (velocityScore f)
  osc : ∀ t ∈ Icc 0 (τ/L), ∀ z, ‖velocityScore f t z -
    (L*Real.cos (L*(velocity z) 0)) • EuclideanSpace.single (0:Fin 3) (1:ℝ)‖ ≤ U*(1+τ*L)
  weight : ∀ t ∈ Icc 0 (τ/L), ∀ z, ‖f t z‖ ≤ A*PhaseWeight z
  low : ∀ t ∈ Icc 0 (τ/L), ∀ z, ‖z‖ ≤ 27 → c ≤ f t z
  frame : ∀ T ∈ Ioc 0 (τ/L), IsVlasovFrame α (T-1) f φ
  scorec : Continuous (fun p : ℝ×Phase => velocityScore f p.1 p.2)
  fieldc : Continuous (fun p : ℝ×Pos => rieszField α f p.1 p.2)
  rapid : Rapid fin → RapidProfile f

set_option maxHeartbeats 680000 in
/-- Adaptation of the InfoData profile construction with an uncut kernel,
a lower bound on the full mesh region, and all smoothness orders on the
same clamped Picard family. -/
theorem uncut_information_profiles {α : ℝ} (hα : 2 < α ∧ α < 3) (M : ℕ) (hM : 6≤M) (C : ℕ→ℝ) (ε : ℝ) (hε : 0<ε) :
    ∃ τ R K U A c : ℝ,0<τ ∧ 0≤R ∧ 0≤K ∧ 0≤U ∧ U*τ≤ε ∧ 0≤A ∧ 0<c ∧
    ∀ L : ℝ,1≤L→∃ K_L : ℝ,1≤K_L ∧
      ∃ W : ℕ→ℕ→ℝ,(∀ j k,0≤W j k) ∧
      ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      PerturbInput M m ell a C B h →
      ∃ (f : ParameterSpace ell→ℝ→Phase→ℝ) (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase),
      (∀ η∈doubledParameterBox a ell,
        Estimates α τ L R K U A c M W (PerturbDatum L B h η) (f η) (φ η)) ∧
      ∀ t∈Icc (0:ℝ) (τ/L),VarSupLogJets (fun η=>f η t) a (K_L*(m:ℝ)^9) := by
  obtain ⟨τ₀,R,K,hτ₀,hR,hK,H⟩ := uncut_parameter_family_jets hα M C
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
  obtain ⟨A,c,hA,hc,Hcompact⟩ := uncut_compact_density M C (2*τ₀) R (27)
    (by positivity) hR (by positivity)
  refine ⟨τ,R,K,U,A,c,hτ,hR,hK,hU,hε',hA,hc,?_⟩
  intro L hL
  have hL0 : 0<L := zero_lt_one.trans_le hL
  let δ := 2*τ₀/L
  have hδ : 0<δ := by unfold δ; positivity
  have hT : 0<τ/L := div_pos hτ hL0
  have hTδ : τ/L<δ := by unfold δ; apply (div_lt_div_iff_of_pos_right hL0).2; linarith
  obtain ⟨K_L,hK_L,H'⟩ := H L hL
  have Hi (k : ℕ) := uncut_initial_ladder M C L k
  choose A hA HA using Hi
  obtain ⟨D,B₁,hD,hB₁,HP⟩ := uncut_profile_jets hα hδ.le hR (mul_nonneg hK hL0.le) (hA 10) M
  let W (j k : ℕ) := B₁^k*((j.factorial:ℝ)*A k*D^j)
  have hW (j k : ℕ) : 0≤W j k := by unfold W; exact mul_nonneg (pow_nonneg (zero_le_one.trans hB₁) k) (mul_nonneg (mul_nonneg (by positivity) (hA k)) (pow_nonneg (zero_le_one.trans hD) j))
  refine ⟨K_L,hK_L,W,hW,?_⟩
  intro m ell a B h Hinput
  obtain ⟨f,φ,F,φn,hF,hconv,hlog⟩ := H' m ell a B h Hinput
  refine ⟨f,φ,?_,fun t ht=>hlog t ⟨ht.1,ht.2.trans (div_le_div_of_nonneg_right hτle hL0.le)⟩⟩
  intro η hη
  have hη' := (doubled_subset_reserve Hinput.a_pos ell).trans
    (reserve_antitone Hinput.a_pos ell (show 0≤3 by omega)) hη
  obtain ⟨hfix,hφ,hmp,hφc,hfc,hpos,hmass,hE,hLip,hF0,hFs,hφn,hEn,hEdn,hEK⟩ := hF η hη'
  let fin := PerturbDatum L B h η
  have hfin : ContDiff ℝ (M+1:ℕ) fin :=
    (perturb_contDiff Hinput η L).of_le (by exact_mod_cast (show M+1≤M+10 by omega))
  have hconv' : TendstoUniformly (fun n (p : ℝ×Phase)=>φn η n 0 (clampLE δ p.1) p.2)
      (fun p=>φ η 0 (clampLE δ p.1) p.2) atTop :=
    hconv.comp (fun p : ℝ×Phase=>(⟨η,hη'⟩,p))
  obtain ⟨hψ,hψb,hfr,hfj,hfb⟩ := HP fin hfin
    (HA 10 m ell a B h Hinput η hη') (F η) (φn η) (φ η) (f η)
    hF0 hFs hφn hEn hEdn hEK hfix hφ hE hconv'
  have hclamp (t : ℝ) (ht : t∈Icc (0:ℝ) (τ/L)) : clampLE δ t=t := by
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
  have hfb0 (t : ℝ) (z : Phase) : ‖f η t z‖≤W 0 10*PhaseWeight z := by
    unfold PhaseWeight
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (japaneseBracket_pos _) 10)).2
    rw [mul_comm]
    simpa only [norm_iteratedFDeriv_zero] using hdec 0 (by omega) 10 t z
  have hfb1 (t : ℝ) (z : Phase) : ‖fderiv ℝ (f η t) z‖≤W 1 10*PhaseWeight z := by
    unfold PhaseWeight
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (japaneseBracket_pos _) 10)).2
    rw [mul_comm,←norm_iteratedFDeriv_one]
    exact hdec 1 (by omega) 10 t z
  have hclass (T : ℝ) (ht : T ∈ Ioc 0 (τ/L)) := uncut_classical_from_flow hα ht.1 (lt_of_le_of_lt ht.2 hTδ) fin
    (hfin.of_le (by exact_mod_cast (show 1≤M+1 by omega))) (f η) (φ η)
    hfix hφ hfr1 hfc hDc (W 0 10) (W 1 10) (hW _ _) (hW _ _) hfb0 hfb1
  let ψ := fun t=>φ η 0 t
  have htrans : ∀ t∈Icc (0:ℝ) (τ/L),∀ z,f η t z=fin (ψ t z) := by
    intro t ht z
    rw [hfix,hclamp t ht]
  let B₀ := 2+|L|+3*C 1
  let A₀ := 6+L^2+3*C 2
  have hB₀ : 0≤B₀ := by unfold B₀; linarith [abs_nonneg L,Hinput.const_nonneg 1]
  have hA₀ : 0≤A₀ := by unfold A₀; nlinarith [sq_nonneg L,Hinput.const_nonneg 2]
  have hs := uncut_score_bound (g:=fin) (ψ:=ψ)
    (hfin.differentiable (by exact_mod_cast (show M+1≠0 by omega)))
    (perturb_initial_mass Hinput η hη L).2.1 htrans
    hB₀ hA₀ (show 0≤D^2 by positivity) (perturb_log_deriv Hinput η hη L)
    (perturb_log_gradient_lipschitz Hinput η hη L)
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
  have hFirst : FirstClass δ (W 0 10) (W 1 10) (f η) :=
    ⟨fun t=>(hclip t).symm,hfc,fun t=>(hfr1 t).differentiable one_ne_zero,hDc,hfb0,hfb1⟩
  obtain ⟨C₁,hC₁,HF⟩ := uncut_first_class_field hα
  obtain ⟨hEc,hEd,hDE,_,_⟩ := HF δ (W 0 10) (W 1 10) (hW _ _) (hW _ _) (f η) hFirst
  have hscore := uncut_perturb_score_on_flow hα Hinput η hη L τ K₀ hL hτ hK₀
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
    (rieszField α (f η)) (φ η) g hφ (fun t _ x=>hE t x) (fun _ _ _=>rfl)
  have htI (t : ℝ) (ht : t∈Icc (0:ℝ) (τ/L)) : t∈Icc (-(2*τ₀)) (2*τ₀) :=
    ⟨by linarith [ht.1],(ht.2.trans (div_le_self hτ.le hL)).trans (by linarith)⟩
  have hgf (t : ℝ) (ht : t∈Icc (0:ℝ) (τ/L)) : f η t=g t := funext fun z=>htrans t ht z
  have hsc := uncut_score_continuous (f η) (fun t=>(hfr1 t).differentiable one_ne_zero) hpos hfc hDc
  refine ⟨hf0,hclass,hφ,htrans,hpos,hmass,hfr,hdec,hE,hLip,hs,
    (fun t ht z => (hscore t ht z).trans (mul_le_mul_of_nonneg_right hUle (by positivity))),
    ?_,?_,?_,hsc,hEc,?_⟩
  · intro t ht z
    rw [hgf t ht]
    exact hgB t (htI t ht) z
  · intro t ht z hz
    rw [hgf t ht]
    exact hgc t (htI t ht) z hz
  · intro T ht
    refine varSup_picard_frame_smooth (by linarith [ht.1]) hφ hmp hφc ?_
      (fun t _ => (hfr t).continuous.measurable) hLip hEc hEd hDE
    intro t htt z
    rw [hf0]
    exact htrans t ⟨htt.1,by linarith [htt.2,ht.2]⟩ z
  · intro hr
    exact uncut_profile_smooth hα hδ.le hR (mul_nonneg hK hL0.le) fin hr
      (F η) (φn η) (φ η) (f η) hF0 hFs hφn hEn hEdn hEK hfix hφ hE hconv'

end VarSupPicard
end RieszChaos.ProofsB
