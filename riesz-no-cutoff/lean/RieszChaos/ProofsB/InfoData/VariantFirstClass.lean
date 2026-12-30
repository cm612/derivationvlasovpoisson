module
public import RieszChaos.ProofsB.InfoData.VariantPhaseField
public import RieszChaos.ProofsB.InfoData.VariantSmallBracket
public import CoulombCutoff.Infra.VP.LocalIteration

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff NNReal

/-- A weighted C¹ Picard class, with time clamping but no derivatives
of the singular kernel in the definition. -/
structure W1VariantFirstClass (T A B : ℝ) (f : ℝ→Phase→ℝ) : Prop where
  clamp : ∀ t,f t=f (clampLE T t)
  cont : Continuous (fun p : ℝ×Phase=>f p.1 p.2)
  diff : ∀ t,Differentiable ℝ (f t)
  jet_cont : Continuous (fun p : ℝ×Phase=>fderiv ℝ (f p.1) p.2)
  zero_bound : ∀ t z,‖f t z‖≤A*w1PhaseWeight z
  first_bound : ∀ t z,‖fderiv ℝ (f t) z‖≤B*w1PhaseWeight z

/-- For a weighted C¹ density, the actual variant field is C¹
with time-continuous derivatives and uniform amplitude/Lipschitz
bounds independent of alpha and rho. -/
theorem w1_variant_first_class_field :
    ∃ C : ℝ,0≤C ∧ ∀ α ρ : ℝ,∀ χ : ℝ→ℝ,
      VariantTailCutoff χ→(1<α ∧ α≤2)→0≤ρ→∀ T A B : ℝ,0≤A→0≤B→
      ∀ f : ℝ→Phase→ℝ,W1VariantFirstClass T A B f →
      let E := variantRieszField α ρ χ f
      Continuous (Function.uncurry E) ∧ (∀ t,Differentiable ℝ (E t)) ∧
      Continuous (fun p : ℝ×Pos=>fderiv ℝ (E p.1) p.2) ∧
      (∀ t x,‖E t x‖≤C*A) ∧ ∀ t x,‖fderiv ℝ (E t) x‖≤C*B := by
  obtain ⟨C,hC,H⟩ := w1_variant_phase_field 1
  refine ⟨C,hC,?_⟩
  intro α ρ χ hχ hα hρ T A B hA hB f hf
  let a := fun j : ℕ=>if j=0 then A else B
  have hreg (t : ℝ) : ContDiff ℝ 1 (f t) := contDiff_one_iff_fderiv.mpr
    ⟨hf.diff t,(hf.jet_cont.comp (continuous_const.prodMk continuous_id))⟩
  have hcont (j : ℕ) (hj : j≤1) : Continuous (fun p : ℝ×Phase=>iteratedFDeriv ℝ j (f p.1) p.2) := by
    rcases Nat.eq_zero_or_pos j with rfl|hj0
    · exact ((continuousMultilinearCurryFin0 ℝ Phase ℝ).symm.continuous.comp hf.cont).congr
        (fun p=>by simp only [Function.comp_apply,iteratedFDeriv_zero_eq_comp])
    · have he : j=1 := by omega
      subst j
      exact ((continuousMultilinearCurryRightEquiv' ℝ 0 Phase ℝ).symm.continuous.comp
        ((continuousMultilinearCurryFin0 ℝ Phase (Phase→L[ℝ]ℝ)).symm.continuous.comp hf.jet_cont)).congr
        (fun p=>by simp only [Function.comp_apply,iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_zero_eq_comp])
  have hbound (j : ℕ) (hj : j≤1) (t : ℝ) (z : Phase) :
      japaneseBracket z^10*‖iteratedFDeriv ℝ j (f t) z‖≤a j := by
    have H' : ‖iteratedFDeriv ℝ j (f t) z‖≤a j*w1PhaseWeight z := by
      rcases Nat.eq_zero_or_pos j with rfl|hj0
      · simpa [a] using hf.zero_bound t z
      · have he : j=1 := by omega
        subst j
        simpa only [norm_iteratedFDeriv_one,a,show (1:ℕ)≠0 by omega,if_false] using hf.first_bound t z
    unfold w1PhaseWeight at H'
    rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos _) _),mul_comm] at H'
    exact H'
  obtain ⟨hc,hcc,hb⟩ := H α ρ χ hχ hα hρ f a hreg hcont
    (fun j _=>by by_cases he : j=0 <;> simp [a,he,hA,hB]) hbound
  refine ⟨?_,fun t=>(hc t).differentiable one_ne_zero,?_,?_,?_⟩
  · exact ((continuousMultilinearCurryFin0 ℝ Pos Pos).continuous.comp (hcc 0 (by norm_num))).congr
      (fun p=>by simp [Function.uncurry,iteratedFDeriv_zero_eq_comp])
  · have H' := (continuousMultilinearCurryRightEquiv' ℝ 0 Pos Pos).continuous.comp (hcc 1 le_rfl)
    exact ((continuousMultilinearCurryFin0 ℝ Pos (Pos→L[ℝ]Pos)).continuous.comp H').congr
      (fun p=>by simp only [Function.comp_apply,iteratedFDeriv_succ_eq_comp_right,
        LinearIsometryEquiv.apply_symm_apply,iteratedFDeriv_zero_eq_comp])
  · intro t x; simpa [a] using hb 0 (by norm_num) t x
  · intro t x; simpa [a,norm_iteratedFDeriv_one] using hb 1 le_rfl t x

end RieszChaos.ProofsB
