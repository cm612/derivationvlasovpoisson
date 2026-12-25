module

public import RieszChaos.ProofsB.VariantSub.PhysicalProfileChart
public import RieszChaos.ProofsB.Dense.InitialLogModulus

/-! # Stability across both kernel parameters and initial profiles -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter CoulombCutoff
open scoped ContDiff NNReal

def VariantChartStabilityBudget (C : ℝ) : Prop :=
    ∀ {T R B ε a r a' r' : ℝ} {χ : ℝ → ℝ} {g g' : Phase → ℝ}
      (hT : 0≤T) (hR : 0≤R) (hB : 0≤B) (hε : 0≤ε)
      (hχ : VariantTailCutoff χ) (ha : 1<a) (ha₂ : a≤2) (hr : 0≤r)
      (hg : Differentiable ℝ g) (hVal : ∀ z,‖g z‖ ≤ B*w1PhaseWeight z)
      (hDer : ∀ z,‖fderiv ℝ g z‖ ≤ B*w1PhaseWeight z)
      (P : VariantPhysicalProfile T R a r χ g)
      (Q : VariantPhysicalProfile T R a' r' χ g'),
      let M := Real.exp (max 1 R*T)*T
      M*C*(2*B+B*3^10)*(21:ℝ)^10 ≤ 1/2 →
      (∀ t x,‖variantRieszField a r χ (fun s z=>g (Q.picard.inverse 0 s z)) t x-
        variantRieszField a' r' χ Q.density t x‖ ≤ ε) →
      ∀ t z,‖P.picard.inverse 0 t z-Q.picard.inverse 0 t z‖ ≤ 2*M*ε

set_option maxHeartbeats 800000 in
theorem variant_chart_stability :
    ∃ C : ℝ,0≤C ∧ VariantChartStabilityBudget C := by
  obtain ⟨C,hC,H⟩ := variant_inverse_kernel_stability
  refine ⟨C,hC,?_⟩
  intro T R B ε a r a' r' χ g g' hT hR hB hε hχ ha ha₂ hr hg hVal hDer P Q M hSmall hErr t z
  let E := variantRieszField a r χ P.density
  let E₀ := variantRieszField a' r' χ Q.density
  let K : NNReal := ⟨R,hR⟩
  have hK : Real.toNNReal R=K := Real.toNNReal_of_nonneg hR
  have hL s : LipschitzWith K (E s) := by rw [←hK]; exact P.force_lip s
  have hL₀ s : LipschitzWith K (E₀ s) := by rw [←hK]; exact Q.force_lip s
  have hEqP : (fun s w=>P.characteristic 0 (clampLE T s) w)=P.picard.inverse 0 := by
    funext s w
    exact (P.inverse_eq s w).symm
  have hEqQ : (fun s w=>Q.characteristic 0 (clampLE T s) w)=Q.picard.inverse 0 := by
    funext s w
    exact (Q.inverse_eq s w).symm
  have hh := H hT hR hB hB (by norm_num : (0:ℝ) ≤ 21^10) hε hχ ha ha₂ hr hg hVal hDer
    P.characteristic Q.characteristic E₀
  have hCompare := hh hSmall
    (fun s=>(P.flow.continuous_joint (lipschitzWith_vlasovField hL)).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    (fun s=>(Q.flow.continuous_joint (lipschitzWith_vlasovField hL₀)).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    (by simpa only [←P.inverse_eq] using P.weight_bound)
    (by simpa only [←Q.inverse_eq] using Q.weight_bound)
    (by
      intro s x
      have he : variantRieszField a r χ (fun t z=>g (P.characteristic 0 (clampLE T t) z))=E :=
        congrArg (variantRieszField a r χ) (funext fun t=>funext fun z=>congrArg g (P.inverse_eq t z).symm)
      rw [he]
      exact ⟨P.force_bound s x,Q.force_bound s x⟩)
    (by simpa only [←P.inverse_eq, E, VariantPhysicalProfile.density] using hL)
    (by simpa only [←P.inverse_eq,VariantPhysicalProfile.density] using P.flow) Q.flow
    (by simpa only [←Q.inverse_eq,E₀] using hErr) t z
  simp only [←P.inverse_eq,←Q.inverse_eq,NNReal.coe_max,NNReal.coe_one] at hCompare
  exact hCompare

end RieszChaos.ProofsB
