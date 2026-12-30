module
public import RieszChaos.ProofsB.InfoData.VariantCommonStability
public import RieszChaos.ProofsB.InfoData.VariantDatumClamp
public import RieszChaos.ProofsB.InfoData.VariantJointFamilyContinuity

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped NNReal

noncomputable def w1VariantCommonInitial (L : ℝ) (u : BoundedContinuousFunction Phase ℝ) (z : Phase) : ℝ :=
  (Real.exp (-japaneseBracket z+Real.sin (L*(velocity z) 0)+u z)) /
    ∫ q : Phase,Real.exp (-japaneseBracket q+Real.sin (L*(velocity q) 0)+u q)

/-- A selected genuine finite profile of one point of the common
total bounded perturbation space. The constants are shared across
all active block descriptions. -/
structure W1VariantSelectedProfile (M : ℕ) (T L R K A B : ℝ)
    (α ρ : ℕ→ℝ) (χ : ℝ→ℝ) (u : BoundedContinuousFunction Phase ℝ) where
  x : VariantDatumRaw
  Φ : ℕ→ℝ→ℝ→Phase→Phase
  valid : IsFiniteVariantDatum M T α ρ χ x
  initial : variantDatumInitial x=w1VariantCommonInitial L u
  flow : ∀ N≥2,IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField (α N) (ρ N) χ (variantDatumProfile x N))) (Φ N)
  transport : ∀ N≥2,∀ t∈fixedTimeInterval T,∀ z,variantDatumProfile x N t z=variantDatumInitial x (Φ N 0 t z)
  fieldLip : ∀ N≥2,∀ t,LipschitzWith (K*L).toNNReal (variantRieszField (α N) (ρ N) χ (variantDatumProfile x N) t)
  fieldCap : ∀ N≥2,∀ t∈fixedTimeInterval T,∀ x',‖variantRieszField (α N) (ρ N) χ (variantDatumProfile x N) t x'‖≤R
  densityCap : ∀ N≥2,∀ t∈fixedTimeInterval T,∀ z,‖variantDatumProfile x N t z‖≤A*w1PhaseWeight z
  initialLogLip : ∀ z w,|Real.log (variantDatumInitial x z)-Real.log (variantDatumInitial x w)|≤B*‖z-w‖

/-- Different active-block constructions of genuine solutions of the
same initial datum agree on their common sufficiently short strip. -/
theorem w1_variant_selected_compare :
    ∃ Q : ℝ,0≤Q ∧
    ∀ (M : ℕ) (T L R K A B : ℝ) (α ρ : ℕ→ℝ) (χ : ℝ→ℝ),
      0≤T→0<L→0≤R→0≤K→0≤A→0≤B→VariantTailCutoff χ→
      (∀ N≥2,1<α N ∧ α N≤2)→(∀ N≥2,0≤ρ N)→
      Q*A*B*Real.exp ((1+K*L)*T)*T≤1/2→
      ∀ (u v : BoundedContinuousFunction Phase ℝ)
        (P : W1VariantSelectedProfile M T L R K A B α ρ χ u)
        (P' : W1VariantSelectedProfile M T L R K A B α ρ χ v),
      ∀ N≥2,∀ t∈fixedTimeInterval T,∀ z,
      |Real.log (variantDatumProfile P.x N t z)-Real.log (variantDatumProfile P'.x N t z)|≤4*‖u-v‖ := by
  obtain ⟨Q,hQ,H⟩ := w1_variant_nonlinear_stability
  refine ⟨Q,hQ,?_⟩
  intro M T L R K A B α ρ χ hT hL hR hK hA hB hχ hα hρ hsmall u v P P' N hN t ht z
  let K' : NNReal := max 1 (K*L).toNNReal
  have hK' : (K':ℝ)≤1+K*L := by
    unfold K'
    rw [NNReal.coe_max,NNReal.coe_one,Real.coe_toNNReal _ (mul_nonneg hK hL.le)]
    exact max_le (by linarith [mul_nonneg hK hL.le]) (by linarith)
  have hs : Q*A*B*Real.exp ((K':ℝ)*T)*T≤1/2 := by
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK' hT)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hT).trans hsmall
  have hP : ∀ z,|Real.log (variantDatumInitial P.x z)-Real.log (variantDatumInitial P'.x z)|≤2*‖u-v‖ := by
    rw [P.initial,P'.initial]
    exact w1_variant_initial_log_continuity L u v
  have H' := H (α N) (ρ N) χ hχ (hα N hN) (hρ N hN) T R A B (2*‖u-v‖)
    hT hR hA hB (by positivity) (variantDatumProfile P.x N) (variantDatumProfile P'.x N)
    (P.Φ N) (P'.Φ N) (variantDatumInitial P.x) (variantDatumInitial P'.x) K'
    (P.flow N hN) (P'.flow N hN) (lipschitzWith_vlasovField (P.fieldLip N hN))
    (fun t ht=>⟨(P.valid.contDiff_time N hN t ht).continuous,(P'.valid.contDiff_time N hN t ht).continuous⟩)
    (fun t ht z=>⟨P.valid.positive N hN t ht z,P'.valid.positive N hN t ht z⟩)
    (fun t ht z=>⟨P.densityCap N hN t ht z,P'.densityCap N hN t ht z⟩)
    (fun t ht z=>⟨P.transport N hN t ht z,P'.transport N hN t ht z⟩)
    (fun t ht x=>⟨P.fieldCap N hN t ht x,P'.fieldCap N hN t ht x⟩)
    P.initialLogLip hP hs
  exact (H'.2.2 t ht z).trans_eq (by ring)

end RieszChaos.ProofsB
