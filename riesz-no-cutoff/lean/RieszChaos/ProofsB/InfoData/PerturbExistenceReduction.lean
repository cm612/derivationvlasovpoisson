module
public import RieszChaos.ProofsB.InfoData.PerturbScore
public import RieszChaos.ProofsB.InfoData.PerturbPhaseDecay
public import RieszChaos.Setting.ParticleFlow

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

/-- The precise outstanding phase-regularity input: propagation of
C^M, rapid decay, and the Lipschitz bound of the log-velocity gradient
for the classical solution selected by the quantitative local theory.
It is stated independently of the particle flow and posterior. -/
def W1PhaseBootstrap (M : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (L T : ℝ), 1 ≤ L → 0 < T →
  ∀ (m ell : ℕ) (a : ℝ) (B : Phase → ℝ) (h : Fin ell → Phase → ℝ),
    W1PerturbInput M m ell a C B h →
    ∀ η ∈ doubledParameterBox a ell,
    ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase),
      f 0 = w1PerturbDatum L B h η →
      IsFixedClassicalVlasovOn 2 T f →
      CoulombCutoff.IsVlasovCharacteristic 1 f φ →
      (∀ t ∈ fixedTimeInterval T, ∀ z,
        f t z = w1PerturbDatum L B h η (φ 0 t z)) →
      (∀ t z, 0 < f t z) →
      (∀ t, ∫ z, f t z = 1) →
      Continuous (fun p : ℝ × Pos=>CoulombCutoff.selfField 1 f p.1 p.2) →
      (∀ t, Differentiable ℝ (CoulombCutoff.selfField 1 f t)) →
      Continuous (fun p : ℝ × Pos=>fderiv ℝ (CoulombCutoff.selfField 1 f p.1) p.2) →
      (∃ K : ℝ, 0 < K ∧ ∀ t x,
        |spatialDensity f t x| ≤ K ∧ ‖rieszField 2 f t x‖ ≤ K ∧
        ‖fderiv ℝ (rieszField 2 f t) x‖ ≤ K*L) →
      (∀ t ∈ fixedTimeInterval T, ContDiff ℝ (M:ℕ∞) (f t)) ∧
      (∀ j ≤ M, ∀ k : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ fixedTimeInterval T,∀ z,
        japaneseBracket z^k*‖iteratedFDeriv ℝ j (f t) z‖≤R) ∧
      ∃ H : ℝ, 0 ≤ H ∧ ∀ t ∈ fixedTimeInterval T,∀ z z',
        ‖velocityScore f t z-velocityScore f t z'‖≤H*phaseDist z z'

theorem w1_position_dist_le (z z' : Phase) :
    ‖position z-position z'‖ ≤ phaseDist z z' := by
  unfold phaseDist phaseNorm position phaseNormSq
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by
    simp only [Prod.fst_sub,Prod.snd_sub]
    nlinarith [sq_nonneg ‖z.2-z'.2‖])

theorem w1_field_boundedLipschitz {f : ℝ → Phase → ℝ} {T L K : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hGd : ∀ t, Differentiable ℝ (CoulombCutoff.selfField 1 f t))
    (hE : ∀ t x, ‖rieszField 2 f t x‖ ≤ K)
    (hDE : ∀ t x, ‖fderiv ℝ (rieszField 2 f t) x‖ ≤ K*L) :
    FixedBoundedLipschitzOn T (fun t z => rieszField 2 f t (position z)) := by
  refine ⟨⟨K,hK,fun t _ z=>hE t _⟩,K*L,by positivity,?_⟩
  intro t _ z z'
  have hd : Differentiable ℝ (rieszField 2 f t) := by
    rw [w1_riesz_coulomb_field]
    exact hGd t
  exact (convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hd x) (fun x _ => hDE t x) (mem_univ _) (mem_univ _)).trans
      (mul_le_mul_of_nonneg_left (w1_position_dist_le z z') (by positivity))

/-- Conditional closure of the exact finite datum interface. The
sole remaining input is W1PhaseBootstrap, not the score comparison,
field control, particle flow, mass, positivity, or initial regularity. -/
theorem w1_perturb_existence_of_phase_bootstrap (M : ℕ) (C : ℕ → ℝ)
    (hboot : W1PhaseBootstrap M C) : W1PerturbExistence M C := by
  obtain ⟨τ,K,hτ,hK,hsol⟩ := w1_perturb_classical_global M C
  let R := (2+3*|C 1|)*Real.exp ((1+K)*τ)+(1+K)*Real.exp ((1+K)*τ)+K
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨τ,K+R,hτ,by positivity,?_⟩
  intro L hL m ell a B h H
  have hT : 0 < τ/L := div_pos hτ (zero_lt_one.trans_le hL)
  have hs : ∀ η : {η : ParameterSpace ell // η ∈ doubledParameterBox a ell},
      ∃ (f : ℝ→Phase→ℝ) (φ : ℝ→ℝ→Phase→Phase),
        f 0=w1PerturbDatum L B h η ∧ IsFixedClassicalVlasovOn 2 (τ/L) f ∧
        CoulombCutoff.IsVlasovCharacteristic 1 f φ ∧
        (∀ t∈fixedTimeInterval (τ/L),∀ z, f t z=w1PerturbDatum L B h η (φ 0 t z)) ∧
        (∀ t z,0<f t z) ∧ (∀ t,∫ z,f t z=1) ∧
        Continuous (fun p : ℝ×Pos=>CoulombCutoff.selfField 1 f p.1 p.2) ∧
        (∀ t,Differentiable ℝ (CoulombCutoff.selfField 1 f t)) ∧
        Continuous (fun p : ℝ×Pos=>fderiv ℝ (CoulombCutoff.selfField 1 f p.1) p.2) ∧
        ∀ t x,|spatialDensity f t x|≤K ∧ ‖rieszField 2 f t x‖≤K ∧
          ‖fderiv ℝ (rieszField 2 f t) x‖≤K*L :=
    fun η=>hsol L hL m ell a B h H η η.property
  classical
  choose f φ hs using hs
  let F (η : ParameterSpace ell) :=
    if hη : η ∈ doubledParameterBox a ell then f ⟨η,hη⟩ else fun _ _=>0
  have hl (η : ParameterSpace ell) (hη : η ∈ doubledParameterBox a ell) :
      F η = f ⟨η,hη⟩ := by simp [F,hη]
  choose S hS using fun N=>exists_rieszParticleFlow 2 (by norm_num [IsRieszExponent]) N
  refine ⟨F,S,?_,?_⟩
  · intro η hη
    rw [hl η hη]
    let ξ : {η : ParameterSpace ell // η ∈ doubledParameterBox a ell} := ⟨η,hη⟩
    obtain ⟨h0,hcl,hφ,ht,hpos,hmass,hGc,hGd,hDG,hfields⟩ := hs ξ
    obtain ⟨hcd,hdec,Hs,hHs,hLip⟩ := hboot L (τ/L) hL hT m ell a B h H η hη
      (f ξ) (φ ξ) h0 hcl hφ ht hpos hmass hGc hGd hDG ⟨K,hK,hfields⟩
    have hscore := w1_perturb_score_on_flow H η hη L τ K hL hτ hK
      (f ξ) (φ ξ) hφ ht hpos hGc hGd hDG
      (fun t x=>(hfields t x).2.1) (fun t x=>(hfields t x).2.2)
    refine ⟨⟨hT,h0,fun t _ z=>hpos t z,hcl,fun t _=>hmass t,
      w1_field_boundedLipschitz hK.le (zero_le_one.trans hL) hGd
        (fun t x=>(hfields t x).2.1) (fun t x=>(hfields t x).2.2),
      ⟨⟨R*(1+τ*L)+L,by positivity,?_⟩,Hs,hHs,hLip⟩,hS⟩,
      (w1_perturb_contDiff H η L).of_le (by exact_mod_cast (show M≤M+10 by omega)),
      hcd,hdec⟩
    intro t htime z
    have h := hscore t htime z
    let v := (L*Real.cos (L*(velocity z) 0)) • EuclideanSpace.single (0:Fin 3) (1:ℝ)
    have hv : ‖v‖ ≤ L := by
      unfold v
      simp only [norm_smul,PiLp.norm_single,Real.norm_eq_abs,abs_one,mul_one,abs_mul,
        abs_of_nonneg (zero_le_one.trans hL)]
      exact mul_le_of_le_one_right (zero_le_one.trans hL) (Real.abs_cos_le_one _)
    exact (norm_le_insert' (velocityScore (f ξ) t z) v).trans (by linarith [show ‖velocityScore (f ξ) t z-v‖ ≤ R*(1+τ*L) from h])
  · intro η hη t ht
    rw [hl η hη]
    let ξ : {η : ParameterSpace ell // η ∈ doubledParameterBox a ell} := ⟨η,hη⟩
    obtain ⟨h0,hcl,hφ,htrans,hpos,hmass,hGc,hGd,hDG,hfields⟩ := hs ξ
    have hscore := w1_perturb_score_on_flow H η hη L τ K hL hτ hK
      (f ξ) (φ ξ) hφ htrans hpos hGc hGd hDG
      (fun t x=>(hfields t x).2.1) (fun t x=>(hfields t x).2.2)
    exact ⟨fun x=>⟨(hfields t x).1.trans (le_add_of_nonneg_right hR),
      (hfields t x).2.1.trans (le_add_of_nonneg_right hR),
      (hfields t x).2.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR)
        (zero_le_one.trans hL))⟩,
      fun z=>(hscore t ht z).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hK.le) (by positivity))⟩

end RieszChaos.ProofsB
