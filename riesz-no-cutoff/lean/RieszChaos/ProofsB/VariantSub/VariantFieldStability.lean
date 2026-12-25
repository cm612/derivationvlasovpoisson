module

public import RieszChaos.ProofsB.VariantSub.WeightedVariantKernel

/-! # Uniform field stability in the phase weight -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
theorem variant_weighted_field_stability :
    ∃ C : ℝ,0≤C ∧
      ∀ {α ρ : ℝ} {χ : ℝ→ℝ},VariantTailCutoff χ→1<α→α≤2→0≤ρ→
      ∀ (f g : Phase→ℝ) (hf : Continuous f) (hg : Continuous g)
        {F G D : ℝ},0≤F→0≤G→0≤D→
        (∀ z,‖f z‖≤F*(japaneseBracket z^10)⁻¹) →
        (∀ z,‖g z‖≤G*(japaneseBracket z^10)⁻¹) →
        (∀ z,‖f z-g z‖≤D*(japaneseBracket z^10)⁻¹) →
        ∀ x : Pos,‖variantRieszField α ρ χ (fun _=>f) 0 x-
          variantRieszField α ρ χ (fun _=>g) 0 x‖≤C*D := by
  obtain ⟨K,hK,hKer⟩ := variant_weighted_kernel_integral
  let I := ∫ v : Pos,w1PosWeight v
  have hI : 0≤I := integral_nonneg w1_pos_weight_nonneg
  refine ⟨256*I*K,by positivity,?_⟩
  intro α ρ χ hχ hα hα₂ hρ f g hf hg F G D hF hG hD hfb hgb hdb x
  obtain ⟨hKm,hKB⟩ := hKer hχ hα hα₂ hρ
  let A (p : Phase→ℝ) (x : Pos) := ∫ v : Pos,p (x,v)
  have hCont (p : Phase→ℝ) (hp : Continuous p) {R : ℝ} (hR : 0≤R)
      (hpb : ∀ z,‖p z‖≤R*(japaneseBracket z^10)⁻¹) : Continuous (A p) := by
    apply continuous_of_dominated (bound:=fun v=>256*R*w1PosWeight v)
    · exact fun y=>(hp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro x
      exact ae_of_all _ fun v=> (hpb (x,v)).trans (by
        have h := mul_le_mul_of_nonneg_left (w1_phase_weight_product x v) hR
        calc
          _ ≤ _ := h
          _ = 256*R*w1PosWeight x*w1PosWeight v := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (by positivity) (w1_pos_weight_le_one x)) (w1_pos_weight_nonneg _))
    · exact w1_pos_weight_integrable.const_mul _
    · exact ae_of_all _ fun v=>hp.comp (continuous_id.prodMk continuous_const)
  have hRho (p : Phase→ℝ) (hp : Continuous p) {R : ℝ} (hR : 0≤R)
      (hpb : ∀ z,‖p z‖≤R*(japaneseBracket z^10)⁻¹) (x : Pos) :
      Integrable (fun v : Pos=>p (x,v)) ∧ ‖A p x‖≤256*I*R*w1PosWeight x := by
    have hdom (v : Pos) : ‖p (x,v)‖≤(256*R*w1PosWeight x)*w1PosWeight v :=
      (hpb (x,v)).trans ((mul_le_mul_of_nonneg_left (w1_phase_weight_product x v) hR).trans_eq (by ring))
    have hi := w1_pos_weight_integrable.const_mul (256*R*w1PosWeight x)
    exact ⟨hi.mono' (hp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable (ae_of_all _ hdom),
      (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (ae_of_all _ fun _=>norm_nonneg _) hi (ae_of_all _ hdom)).trans_eq
        (by rw [integral_const_mul]; dsimp [I]; ring))⟩
  have hE (p : Phase→ℝ) (hp : Continuous p) {R : ℝ} (hR : 0≤R)
      (hpb : ∀ z,‖p z‖≤R*(japaneseBracket z^10)⁻¹) :
      Integrable (fun y : Pos=>A p (x-y) • variantKernel α ρ χ y) := by
    refine ((hKB x).1.const_mul (256*I*R)).mono'
      (((hCont p hp hR hpb).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
        hKm.aestronglyMeasurable) (ae_of_all _ fun y=>?_ )
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hRho p hp hR hpb (x-y)).2 (norm_nonneg _)).trans_eq (by ring)
  have hInt (p : Phase→ℝ) :
      variantRieszField α ρ χ (fun _=>p) 0 x =
        ∫ y : Pos,A p (x-y) • variantKernel α ρ χ y := by
    unfold variantRieszField
    rw [←integral_sub_left_eq_self (fun y : Pos=>spatialDensity (fun _=>p) 0 y • variantKernel α ρ χ (x-y)) volume x]
    simp only [sub_sub_cancel]
    rfl
  have hdEq (x : Pos) : A f x-A g x=A (fun z=>f z-g z) x := by
    unfold A
    exact (integral_sub (hRho f hf hF hfb x).1 (hRho g hg hG hgb x).1).symm
  rw [hInt f,hInt g,←integral_sub (hE f hf hF hfb) (hE g hg hG hgb)]
  simp_rw [←sub_smul,hdEq]
  calc
    _ ≤ ∫ y : Pos,‖A (fun z=>f z-g z) (x-y) • variantKernel α ρ χ y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Pos,(256*I*D)*(‖variantKernel α ρ χ y‖*w1PosWeight (x-y)) :=
      integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) ((hKB x).1.const_mul _)
        (ae_of_all _ fun y=>by
          change ‖A (fun z=>f z-g z) (x-y) • variantKernel α ρ χ y‖ ≤ _
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_right (hRho _ (hf.sub hg) hD hdb (x-y)).2 (norm_nonneg _)).trans_eq (by ring))
    _ ≤ _ := by
      rw [integral_const_mul]
      calc
        _ ≤ (256*I*D)*K := mul_le_mul_of_nonneg_left (hKB x).2 (by positivity)
        _ = _ := by ring

end RieszChaos.ProofsB
