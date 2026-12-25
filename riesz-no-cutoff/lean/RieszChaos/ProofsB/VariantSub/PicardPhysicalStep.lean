module

public import RieszChaos.ProofsB.VariantSub.PhysicalFieldJets
public import RieszChaos.ProofsB.VariantSub.ClampedForceFlow
public import RieszChaos.ProofsB.VariantSub.ShortFlowWeights

/-! # Invariance of the low-order weighted Picard class -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff
open scoped ContDiff NNReal

structure VariantPicardPhaseClass (B : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  c1 : ∀ t,ContDiff ℝ 1 (f t)
  value_cont : Continuous (fun q : ℝ×Phase=>f q.1 q.2)
  deriv_cont : Continuous (fun q : ℝ×Phase=>fderiv ℝ (f q.1) q.2)
  value_bound : ∀ t z,‖f t z‖  ≤  B*w1PhaseWeight z
  deriv_bound : ∀ t z,‖fderiv ℝ (f t) z‖  ≤  B*w1PhaseWeight z

set_option maxHeartbeats 1000000 in
theorem variant_picard_physical_step :
    ∃ C : ℝ,0 ≤ C ∧ ∀ {α ρ : ℝ} {χ : ℝ → ℝ},VariantTailCutoff χ → 1<α → α ≤ 2 → 0 ≤ ρ →
      ∀ {T B₀ : ℝ},0<T → T ≤ 1 → 0 ≤ B₀ →
      let B := 2*(21:ℝ)^10*B₀
      let R := C*B
      T*R ≤ 1 → Real.exp ((1+R)*T) ≤ 2 →
      ∀ (g : Phase → ℝ), ContDiff ℝ 1 g →
        (∀ z,‖g z‖ ≤ B₀*w1PhaseWeight z) →
        (∀ z,‖fderiv ℝ g z‖ ≤ B₀*w1PhaseWeight z) →
      ∀ f : ℝ → Phase → ℝ,VariantPicardPhaseClass B f →
      let E := variantRieszField α ρ χ f
      ∃ Φ,IsTimeDepFlow (CoulombCutoff.vlasovField E) Φ ∧
        (∀ t,ContDiff ℝ 1 (E t)) ∧
        (∀ t x,‖E t x‖ ≤ R ∧ ‖fderiv ℝ (E t) x‖ ≤ R) ∧
        Continuous (fun p : ℝ×Pos=>E p.1 p.2) ∧
        VariantPicardPhaseClass B (fun t z=>g (Φ 0 (clampLE T t) z)) := by
  obtain ⟨C,hC,H⟩ := variant_physical_field_jets 1
  refine ⟨C,hC,?_⟩
  intro α ρ χ hχ hα hα₂ hρ T B₀ hT hT₁ hB₀ B R hTR hExp g hg hg₀ hg₁ f hf E
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 0 ≤ R := mul_nonneg hC hB
  have hc (j : ℕ) (hj : j ≤ 1) :
      Continuous (fun q : ℝ×Phase=>iteratedFDeriv ℝ j (f q.1) q.2) := by
    interval_cases j
    · simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def] using
        ((continuousMultilinearCurryFin0 ℝ Phase ℝ).symm.continuous.comp hf.value_cont)
    · refine ((continuousMultilinearCurryFin1 ℝ Phase ℝ).symm.continuous.comp hf.deriv_cont).congr ?_
      intro p
      ext v
      simp only [Function.comp_apply,continuousMultilinearCurryFin1_symm_apply,iteratedFDeriv_one_apply]
  have hb (j : ℕ) (hj : j ≤ 1) (t : ℝ) (z : Phase) :
      japaneseBracket z^10*‖iteratedFDeriv ℝ j (f t) z‖ ≤ B := by
    have hh : 0<japaneseBracket z^10 := pow_pos (japaneseBracket_pos z) _
    rw [mul_comm,←le_div_iff₀ hh,div_eq_mul_inv]
    interval_cases j
    · simpa only [norm_iteratedFDeriv_zero,w1PhaseWeight] using hf.value_bound t z
    · simpa only [norm_iteratedFDeriv_one,w1PhaseWeight] using hf.deriv_bound t z
  obtain ⟨hE,hEc,hEb⟩ := H hχ hα hα₂ hρ f (fun _=>B) hf.c1 hc (fun _ _=>hB) hb
  have hEt : Continuous (fun p : ℝ×Pos=>E p.1 p.2) := by
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
      ((continuousMultilinearCurryFin0 ℝ Pos Pos).continuous.comp (hEc 0 (by omega)))
  have hER (t : ℝ) (x : Pos) : ‖E t x‖ ≤ R ∧ ‖fderiv ℝ (E t) x‖ ≤ R :=
    ⟨by simpa only [norm_iteratedFDeriv_zero] using hEb 0 (by omega) t x,
     by simpa only [norm_iteratedFDeriv_one] using hEb 1 le_rfl t x⟩
  let K : NNReal := ⟨R,hR⟩
  have hLip (t : ℝ) : LipschitzWith K (E t) := by
    apply lipschitzWith_of_nnNorm_fderiv_le ((hE t).differentiable one_ne_zero)
    intro x
    rw [←NNReal.coe_le_coe,coe_nnNorm]
    exact (hER t x).2
  have hV : Continuous (Function.uncurry (CoulombCutoff.vlasovField E)) :=
    continuous_snd.snd.prodMk (hEt.comp (continuous_fst.prodMk continuous_snd.fst))
  obtain ⟨Φ,hΦ⟩ := exists_flow_of_lipschitz_timedep hV (lipschitzWith_vlasovField hLip)
  obtain ⟨hΨ,hΨc,hΨb⟩ := variant_clamped_force_flow hT.le hR 1 le_rfl E hE hEc
    (fun j hj _ t x=>hEb j hj t x) hΦ
  let Ψ (t : ℝ) := Φ 0 (clampLE T t)
  have hΨ₀ : Continuous (fun p : ℝ×Phase=>Ψ p.1 p.2) := by
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
      ((continuousMultilinearCurryFin0 ℝ Phase Phase).continuous.comp (hΨc 0 (by omega)))
  have hΨ₁ : Continuous (fun p : ℝ×Phase=>fderiv ℝ (Ψ p.1) p.2) := by
    have H := (continuousMultilinearCurryFin1 ℝ Phase Phase).continuous.comp (hΨc 1 le_rfl)
    refine H.congr ?_
    intro p
    let e := continuousMultilinearCurryFin1 ℝ Phase Phase
    change e (iteratedFDeriv ℝ 1 (Ψ p.1) p.2)=_
    have hEq : iteratedFDeriv ℝ 1 (Ψ p.1) p.2=e.symm (fderiv ℝ (Ψ p.1) p.2) := by
      apply ContinuousMultilinearMap.ext
      intro v
      simp [e,iteratedFDeriv_one_apply]
    rw [hEq,e.apply_symm_apply]
  have hΨW (t : ℝ) (z : Phase) : w1PhaseWeight (Ψ t z) ≤ (21:ℝ)^10*w1PhaseWeight z :=
    variant_short_flow_weights hT.le hT₁ hR hTR (fun t _ x=>(hER t x).1) hΦ
      (clampLE T t) ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩ z
  have hD (t : ℝ) (z : Phase) :
      fderiv ℝ (fun z=>g (Ψ t z)) z=(fderiv ℝ g (Ψ t z)).comp (fderiv ℝ (Ψ t) z) :=
    fderiv_comp z (hg.differentiable one_ne_zero _) ((hΨ t).differentiable one_ne_zero _)
  refine ⟨Φ,hΦ,hE,hER,hEt,⟨fun t=>hg.comp (hΨ t),hg.continuous.comp hΨ₀,?_,?_,?_⟩⟩
  · change Continuous (fun p : ℝ×Phase=>fderiv ℝ (fun z=>g (Ψ p.1 z)) p.2)
    simp_rw [hD]
    exact Continuous.clm_comp ((hg.continuous_fderiv (by norm_num)).comp hΨ₀) hΨ₁
  · intro t z
    exact ((hg₀ _).trans (mul_le_mul_of_nonneg_left (hΨW t z) hB₀)).trans (by
      dsimp [B]; nlinarith [w1_phase_weight_slow.1 z])
  · intro t z
    change ‖fderiv ℝ (fun z=>g (Ψ t z)) z‖ ≤ _
    rw [hD]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h₂ : ‖fderiv ℝ (Ψ t) z‖ ≤ 2 := (hΨb t z).trans hExp
    exact (mul_le_mul ((hg₁ _).trans (mul_le_mul_of_nonneg_left (hΨW t z) hB₀)) h₂
      (norm_nonneg _) (by positivity [w1_phase_weight_slow.1 z])).trans_eq (by dsimp [B]; ring)

end RieszChaos.ProofsB
