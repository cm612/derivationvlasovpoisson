module
public import ChaosF.Section5.Proofs.LagKinetic
public import ChaosF.Section5.Proofs.FieldIntegralJets
public import ChaosF.Section3.Proofs.MeetProb

@[expose] public section
namespace ChaosF.Proofs
open Set CoulombCutoff RepulsiveChaos
open scoped NNReal

/-- Identify the rescaled solution with the actual characteristic on the
padded time window, with no bound on its launch mark or absolute velocity. -/
theorem lagReference_match {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hf : ChaosData T pad C c f)
    (hφ : ReferenceFlow T pad f φ) {t v : ℝ} (hv : 0<v) (hv1 : v≤1)
    (ht : t∈paddedWindow T pad) (hwin : ∀ σ∈Icc (0:ℝ) 1,t+v*σ∈Icc (-pad/2) (T+pad/2))
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψ : IsTimeDepFlow (lagKinetic (clampedField T pad f) t v) ψ)
    (z : Phase) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    ψ u 0 (v⁻¹ • z.1,z.2) =
      (v⁻¹ • (φ (t+v*u) t z).1,(φ (t+v*u) t z).2) := by
  let E₀ := clampedField T pad f
  let F := lagKinetic E₀ t v
  let γ := fun σ=>(v⁻¹ • (φ (t+v*σ) t z).1,(φ (t+v*σ) t z).2)
  let ζ := fun σ=>ψ σ 0 (v⁻¹ • z.1,z.2)
  obtain ⟨hE,hD,hB⟩ := clampedField_jets hf
  have hJ : Jet3 E₀ := ⟨hE,hD⟩
  let K : ℝ≥0 := ⟨1+C,by linarith [hf.C_pos]⟩
  have hLip (σ : ℝ) : LipschitzWith K (F σ) :=
    lipschitzWith_of_nnNorm_fderiv_le ((lagKinetic_jet3 E₀ hJ t v).first.first.diff σ)
      (fun x=>by exact_mod_cast (show ‖fderiv ℝ (F σ) x‖≤K by
        rw [← norm_iteratedFDeriv_one]
        exact lagKinetic_derivatives E₀ hJ C hf.C_pos.le (fun a n _ hn x=>hB a n hn x)
          t v σ hv.le hv1 1 (by norm_num) (by norm_num) x))
  have hd (σ : ℝ) (hσ : σ∈Icc (0:ℝ) 1) : HasDerivAt γ (F σ (γ σ)) σ := by
    have hw : t+v*σ ∈ paddedWindow T pad := by
      obtain ⟨ha,hb⟩ := hwin σ hσ
      exact ⟨by linarith [hf.pad_pos],by linarith [hf.pad_pos]⟩
    have htime : HasDerivAt (fun σ:ℝ=>t+v*σ) v σ := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id σ).const_mul v |>.const_add t)
    have h := (hφ.deriv t ht (t+v*σ) hw z).scomp σ htime
    have h1 := ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt σ h).const_smul v⁻¹
    have h2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt σ h
    convert h1.prodMk h2 using 1
    · rfl
    · change ((φ (t+v*σ) t z).2,v • E₀ (t+v*σ) (v • (v⁻¹ • (φ (t+v*σ) t z).1))) =
        (v⁻¹ • (v • (φ (t+v*σ) t z).2),v • RepulsiveChaos.E f (t+v*σ) (φ (t+v*σ) t z).1)
      rw [smul_smul, mul_inv_cancel₀ hv.ne',one_smul,smul_smul,inv_mul_cancel₀ hv.ne',one_smul]
      rw [show E₀ (t+v*σ) = RepulsiveChaos.E f (t+v*σ) from by
        unfold E₀ clampedField; rw [fieldClamp_eq (hwin σ hσ)]]
  have hd' (σ : ℝ) : HasDerivAt ζ (F σ (ζ σ)) σ := hψ.deriv 0 _ σ
  have h0 : γ 0 = ζ 0 := by
    simp [γ,ζ,hψ.self,hφ.self t ht]
  have hdist := dist_le_of_trajectories_ODE (v:=F) (K:=K) (f:=ζ) (g:=γ) (a:=0) (b:=u)
    (δ:=0) hLip (fun σ _=>(hd' σ).continuousAt.continuousWithinAt)
    (fun σ _=>(hd' σ).hasDerivWithinAt)
    (fun σ hs=>(hd σ ⟨hs.1,hs.2.trans hu.2⟩).continuousAt.continuousWithinAt)
    (fun σ hs=>(hd σ ⟨hs.1,hs.2.le.trans hu.2⟩).hasDerivWithinAt)
    (by rw [h0,dist_self]) u ⟨hu.1,le_rfl⟩
  rw [zero_mul] at hdist
  exact dist_le_zero.mp hdist

end ChaosF.Proofs
