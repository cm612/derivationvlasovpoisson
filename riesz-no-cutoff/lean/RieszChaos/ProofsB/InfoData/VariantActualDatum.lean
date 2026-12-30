module
public import RieszChaos.ProofsB.InfoData.VariantCompleteFamily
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
theorem w1_variant_actual_datum (M : ℕ) (hM : 6≤M) (C : ℕ→ℝ) :
    ∃ τ : ℝ,0<τ ∧ ∀ L : ℝ,1≤L→∃ K_L : ℝ,1≤K_L ∧
    ∀ (α ρ : ℕ→ℝ) (χ : ℝ→ℝ),VariantTailCutoff χ→
      (∀ N≥2,1<α N ∧ α N≤2)→(∀ N≥2,0≤ρ N)→
    ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      ∃ x : ParameterSpace ell→VariantDatumRaw,
      (∀ η∈doubledParameterBox a ell,variantDatumInitial (x η)=w1PerturbDatum L B h η ∧
        IsFiniteVariantDatum M (τ/L) α ρ χ (x η)) ∧
      ∀ N≥2,∀ t∈fixedTimeInterval (τ/L),
        W1ParameterLogJets (fun η=>variantDatumProfile (x η) N t) a (K_L*(m:ℝ)^9) := by
  obtain ⟨τ,R,K,hτ,hR,hK,H⟩ := w1_variant_complete_family M hM C
  refine ⟨τ,hτ,?_⟩
  intro L hL
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hT : 0<τ/L := div_pos hτ hL0
  obtain ⟨K_L,hK_L,W,hW,H'⟩ := H L hL
  refine ⟨K_L,hK_L,?_⟩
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
  let x (η : ParameterSpace ell) : VariantDatumRaw := (w1PerturbDatum L B h η,prof η,flow)
  have hf (η : ParameterSpace ell) (N : ℕ) (hN : 2≤N) :
      variantDatumProfile (x η) N=f ⟨N,hN⟩ η := by simp [variantDatumProfile,x,prof,hN]
  have hs (η : ParameterSpace ell) (N : ℕ) (hN : 2≤N) :
      variantDatumFlows (x η) N=S ⟨N,hN⟩ := by simp [variantDatumFlows,x,flow,hN]
  refine ⟨x,?_,?_⟩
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
        obtain ⟨_,_,_,_,_,_,_,_,hE,hLip,_⟩ := hF ⟨N,hN⟩ η hη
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
        exact (hF ⟨N,hN⟩ η hη).2.2.2.2.2.2.2.2.2.2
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
  · intro N hN t ht
    have he : (fun η=>variantDatumProfile (x η) N t)=(fun η=>f ⟨N,hN⟩ η t) :=
      funext fun η=>by rw [hf η N hN]
    rw [he]
    exact hjets ⟨N,hN⟩ t ht

end RieszChaos.ProofsB
