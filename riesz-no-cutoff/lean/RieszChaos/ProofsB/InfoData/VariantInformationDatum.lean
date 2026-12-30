module
public import RieszChaos.ProofsB.InfoData.VariantInformationProfiles
public import RieszChaos.ProofsB.InfoData.VariantFiniteGrid

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter CoulombCutoff
open scoped ContDiff Topology NNReal

set_option maxHeartbeats 2000000 in
/-- The genuine finite-regularity variant data, sharing the same initial
density across all populations, with the actual parameter log jets of
all their profiles. The remaining information estimate is not assumed
here. -/
theorem w1_variant_information_datum (M : ℕ) (hM : 6≤M) (C : ℕ→ℝ) (ε : ℝ) (hε : 0<ε) :
    ∃ τ R K U A c : ℝ,0<τ ∧ 0≤R ∧ 0≤K ∧ 0≤U ∧ U*τ≤ε ∧ 0≤A ∧ 0<c ∧ ∀ L : ℝ,1≤L→∃ K_L : ℝ,1≤K_L ∧
    ∃ W : ℕ→ℕ→ℝ,(∀ j k,0≤W j k) ∧
    ∀ (α ρ : ℕ→ℝ) (χ : ℝ→ℝ),VariantTailCutoff χ→
      (∀ N≥2,1<α N ∧ α N≤2)→(∀ N≥2,0≤ρ N)→
    ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      ∃ (x : ParameterSpace ell→VariantDatumRaw) (Φ : ℕ→ParameterSpace ell→ℝ→ℝ→Phase→Phase),
      (∀ η∈doubledParameterBox a ell,variantDatumInitial (x η)=w1PerturbDatum L B h η ∧
        IsFiniteVariantDatum M (τ/L) α ρ χ (x η)) ∧
      (∀ N≥2,∀ η∈doubledParameterBox a ell,
        let g := variantDatumProfile (x η) N
        let φ := Φ N η
        IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField (α N) (ρ N) χ g)) φ ∧
        (∀ t∈fixedTimeInterval (τ/L),∀ z,g t z=w1PerturbDatum L B h η (φ 0 t z)) ∧
        (∀ t x,‖variantRieszField (α N) (ρ N) χ g t x‖≤R) ∧
        (∀ t,LipschitzWith (K*L).toNNReal (variantRieszField (α N) (ρ N) χ g t)) ∧
        (∀ t∈fixedTimeInterval (τ/L),∀ z,
          ‖velocityScore g t z-(L*Real.cos (L*(velocity z) 0)) • EuclideanSpace.single (0:Fin 3) (1:ℝ)‖≤U*(1+τ*L)) ∧
        (∀ t∈fixedTimeInterval (τ/L),∀ z,‖g t z‖≤A*w1PhaseWeight z) ∧
        (∀ j≤M,∀ k t z,japaneseBracket z^k*‖iteratedFDeriv ℝ j (g t) z‖≤W j k) ∧
        (∀ t∈fixedTimeInterval (τ/L),∀ z,‖z‖≤2*(5+R)+5→c≤g t z) ∧
        (∀ z,‖z‖≤2*(5+R)+7→c≤g 0 z) ∧
        (∀ t∈fixedTimeInterval (τ/L),MeasurePreserving (φ t 0) (vlasovMeasure g 0) (vlasovMeasure g t)) ∧
        Continuous (fun p : ℝ×Phase=>φ p.1 0 p.2) ∧
        Continuous (fun p : ℝ×Phase=>velocityScore g p.1 p.2) ∧
        Continuous (fun p : ℝ×Pos=>variantRieszField (α N) (ρ N) χ g p.1 p.2)) ∧
      ∀ N≥2,∀ t∈fixedTimeInterval (τ/L),
        W1ParameterLogJets (fun η=>variantDatumProfile (x η) N t) a (K_L*(m:ℝ)^9) := by
  obtain ⟨τ,R,K,U,A,c,hτ,hR,hK,hU,hUτ,hA,hc,H⟩ := w1_variant_information_profiles M hM C ε hε
  obtain ⟨A',c',hA',hc',Hcompact⟩ := w1_variant_compact_density M C 0 R (2*(5+R)+7) (by norm_num) hR (by positivity)
  refine ⟨τ,R,K,U,A,min c c',hτ,hR,hK,hU,hUτ,hA,lt_min hc hc',?_⟩
  intro L hL
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hT : 0<τ/L := div_pos hτ hL0
  obtain ⟨K_L,hK_L,W,hW,H'⟩ := H L hL
  refine ⟨K_L,hK_L,W,hW,?_⟩
  intro α ρ χ hχ hα hρ m ell a B h Hinput
  classical
  let I := {N : ℕ // 2≤N}
  have HF (N : I) := H' (α N) (ρ N) χ hχ (hα N N.property) (hρ N N.property)
    m ell a B h Hinput
  choose f φ hF hjets using HF
  have HS (N : I) := exists_variantRieszParticleFlow (α:=α N) (ρ:=ρ N)
    (show IsRieszExponent (α N) from ⟨(hα N N.property).1,(hα N N.property).2.trans_lt (by norm_num)⟩)
    hχ (hρ N N.property) N
  choose S hS using HS
  let prof (η : ParameterSpace ell) (N : ℕ) :=
    if he : 2≤N then f ⟨N,he⟩ η else fun _ _=>0
  let flow (N : ℕ) : ℝ→RieszChaos.Config N→RieszChaos.Config N :=
    if he : 2≤N then S ⟨N,he⟩ else fun _ z=>z
  let Φ' (N : ℕ) (η : ParameterSpace ell) : ℝ→ℝ→Phase→Phase :=
    if he : 2≤N then φ ⟨N,he⟩ η else fun _ _ z=>z
  let x (η : ParameterSpace ell) : VariantDatumRaw := (w1PerturbDatum L B h η,prof η,flow)
  have hf (η : ParameterSpace ell) (N : ℕ) (hN : 2≤N) :
      variantDatumProfile (x η) N=f ⟨N,hN⟩ η := by simp [variantDatumProfile,x,prof,hN]
  have hs (η : ParameterSpace ell) (N : ℕ) (hN : 2≤N) :
      variantDatumFlows (x η) N=S ⟨N,hN⟩ := by simp [variantDatumFlows,x,flow,hN]
  refine ⟨x,Φ',?_,?_,?_⟩
  · intro η hη
    refine ⟨rfl,?_⟩
    have hCore : IsVariantDatumCore (τ/L) α ρ χ (x η) := by
      refine ⟨hT,?_,?_,?_,?_,?_,?_,?_⟩
      · intro N hN
        rw [hf η N hN]
        exact (hF ⟨N,hN⟩ η hη).1
      · intro N hN t ht z
        rw [hf η N hN]
        exact (hF ⟨N,hN⟩ η hη).2.2.2.2.1 t z
      · intro N hN
        rw [hf η N hN]
        exact (hF ⟨N,hN⟩ η hη).2.1
      · intro N hN t ht
        rw [hf η N hN]
        exact (hF ⟨N,hN⟩ η hη).2.2.2.2.2.1 t
      · intro N hN
        simp only [hf η N hN]
        obtain ⟨_,_,_,_,_,_,_,_,hE,hLip,_,_,_,_,_,_,_,_⟩ := hF ⟨N,hN⟩ η hη
        refine ⟨⟨R,hR,fun t ht z=>hE t _⟩,⟨K*L,mul_nonneg hK hL0.le,?_⟩⟩
        intro t ht z w
        have hl := (hLip t).norm_sub_le (position z) (position w)
        rw [Real.coe_toNNReal _ (mul_nonneg hK hL0.le)] at hl
        refine hl.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK hL0.le))
        unfold phaseDist phaseNorm phaseNormSq position
        apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
        simp only [Prod.fst_sub]
        linarith [sq_nonneg ‖(z-w).2‖]
      · intro N hN
        rw [hf η N hN]
        obtain ⟨_,_,_,_,_,_,_,_,_,_,hscore,_,_,_,_,_,_,_⟩ := hF ⟨N,hN⟩ η hη
        exact hscore
      · intro N hN
        rw [hs η N hN]
        exact hS ⟨N,hN⟩
    refine ⟨hCore,(w1_perturb_contDiff Hinput η L).of_le (by exact_mod_cast (show M≤M+10 by omega)),?_,?_⟩
    · intro N hN t ht
      rw [hf η N hN]
      exact (hF ⟨N,hN⟩ η hη).2.2.2.2.2.2.1 t
    · intro j hj k
      refine ⟨W j k,hW j k,?_⟩
      intro N hN t ht z
      rw [hf η N hN]
      exact (hF ⟨N,hN⟩ η hη).2.2.2.2.2.2.2.1 j hj k t z
  · intro N hN η hη
    dsimp only
    rw [hf η N hN]
    have he : Φ' N η=φ ⟨N,hN⟩ η := by simp [Φ',hN]
    rw [he]
    obtain ⟨h0,hclass,hφ,htr,hpos,hmass,hfr,hdec,hE,hLip,hs,hosc,hcap,hlow,hpush,hφc,hsc,hEc⟩ := hF ⟨N,hN⟩ η hη
    have hinit : ∀ t∈Icc (-(0:ℝ)) 0,∀ z,f ⟨N,hN⟩ η t z=w1PerturbDatum L B h η (φ ⟨N,hN⟩ η 0 t z) := by
      intro t ht z
      have ht' : t=0 := by linarith [ht.1,ht.2]
      subst t
      rw [h0,hφ.self]
    obtain ⟨_,hc0⟩ := Hcompact L hL m ell a B h Hinput η hη _ _ _ hφ (fun t _ z=>hE t z) hinit
    refine ⟨hφ,htr,hE,hLip,hosc,hcap,hdec,?_,?_,hpush,hφc,hsc,hEc⟩
    · intro t ht z hz
      exact (min_le_left _ _).trans (hlow t ht z hz)
    · intro z hz
      exact (min_le_right _ _).trans (hc0 0 (by simp) z hz)
  · intro N hN t ht
    have he : (fun η=>variantDatumProfile (x η) N t)=(fun η=>f ⟨N,hN⟩ η t) :=
      funext fun η=>by rw [hf η N hN]
    rw [he]
    exact hjets ⟨N,hN⟩ t ht

end RieszChaos.ProofsB
