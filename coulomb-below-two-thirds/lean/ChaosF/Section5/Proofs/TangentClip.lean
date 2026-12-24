module
public import ChaosF.Section5.Proofs.TangentFlowC3
public import ChaosF.Section5.Proofs.ParametricJets
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
namespace ChaosF.Proofs
open CoulombCutoff Set
open scoped NNReal ContDiff

/-- Smooth compactly supported clipping of the tangent variable: the
identity on a prescribed ball, globally bounded through order two. -/
theorem exists_smooth_tangent_clip {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (R : ℝ) (hR : 0 < R) :
    ∃ χ : X → X, ContDiff ℝ ∞ χ ∧ (∀ x, ‖x‖≤R → χ x=x) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n≤2, ∀ x, ‖iteratedFDeriv ℝ n χ x‖≤C := by
  let b : ContDiffBump (0:X) := ⟨R,R+1,hR,by linarith⟩
  let χ := fun x : X => b x • x
  have hχ : ContDiff ℝ ∞ χ := b.contDiff.smul contDiff_id
  have hs : HasCompactSupport χ := b.hasCompactSupport.smul_right
  refine ⟨χ,hχ,?_,hs.exists_bound_iteratedFDeriv hχ 2⟩
  intro x hx
  have hb : b x=1 := b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,dist_zero_right,b] using hx)
  simp [χ,hb]

section
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
noncomputable local instance clipTangentGroup : NormedAddCommGroup (TangentSpace E) := inferInstance
noncomputable local instance clipTangentSpace : NormedSpace ℝ (TangentSpace E) := inferInstance
noncomputable local instance clipTangentOperatorGroup : NormedAddCommGroup (TangentSpace E →L[ℝ] TangentSpace E) := inferInstance
noncomputable local instance clipTangentOperatorSpace : NormedSpace ℝ (TangentSpace E →L[ℝ] TangentSpace E) := inferInstance

lemma tangent_jet2 {F : ℝ → E → E} (hF : Jet2 F)
    (hDF : Jet2 (fun t=>fderiv ℝ (F t))) (χ : (E →L[ℝ] E) → (E →L[ℝ] E))
    (hχ : ContDiff ℝ 2 χ) :
    Jet2 (fun t (p : TangentSpace E) => (F t p.1,(fderiv ℝ (F t) p.1).comp (χ p.2))) := by
  let L₁ := ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)
  let L₂ := ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)
  have h1 := hF.pre L₁
  have h2 := (hDF.pre L₁).bilin ((Jet2.constParam hχ).pre L₂) (ContinuousLinearMap.compL ℝ E E E)
  convert (h1.post (ContinuousLinearMap.inl ℝ E (E →L[ℝ] E))).add
    (h2.post (ContinuousLinearMap.inr ℝ E (E →L[ℝ] E))) using 1
  funext t p
  simp [L₁,L₂,ContinuousLinearMap.compL_apply]

/-- Uniform first and second derivative constants for the clipped lift,
in terms only of the three derivative bounds of the base field and the
two derivative bounds of the clipping map. -/
theorem tangent_uniform_bounds {F : ℝ → E → E}
    (hF : Jet2 F) (hDF : Jet2 (fun t=>fderiv ℝ (F t)))
    (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hFb : ∀ t n, 1≤n → n≤3 → ∀ x,‖iteratedFDeriv ℝ n (F t) x‖≤K)
    (χ : (E →L[ℝ] E) → (E →L[ℝ] E)) (hχ : ContDiff ℝ 2 χ)
    (hχb : ∀ n≤2,∀ x,‖iteratedFDeriv ℝ n χ x‖≤M) :
    let G := fun t (p : TangentSpace E) => (F t p.1,(fderiv ℝ (F t) p.1).comp (χ p.2))
    ∀ t n, 1≤n → n≤2 → ∀ x, ‖iteratedFDeriv ℝ n (G t) x‖ ≤ K+4*K*M := by
  intro G t n hn hn2 x
  let L₁ := ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)
  let L₂ := ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)
  have hL₁ : ‖L₁‖ ≤ 1 := L₁.opNorm_le_bound zero_le_one fun p=>by simpa [L₁] using norm_fst_le p
  have hL₂ : ‖L₂‖ ≤ 1 := L₂.opNorm_le_bound zero_le_one fun p=>by simpa [L₂] using norm_snd_le p
  let A₁ := fun p : TangentSpace E => F t p.1
  let A₂ := fun p : TangentSpace E => fderiv ℝ (F t) p.1
  let A₃ := fun p : TangentSpace E => χ p.2
  let A₄ := fun p : TangentSpace E => (A₂ p).comp (A₃ p)
  have hAc₁ : ContDiff ℝ 2 A₁ := (hF.pre L₁).contDiff t
  have hAc₂ : ContDiff ℝ 2 A₂ := (hDF.pre L₁).contDiff t
  have hAc₃ : ContDiff ℝ 2 A₃ := hχ.comp L₂.contDiff
  have hAc₄ : ContDiff ℝ 2 A₄ := hAc₂.clm_comp hAc₃
  have hd (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] (f : E → W)
      (hf : ContDiff ℝ 2 f) (i : ℕ) (hi : i≤2) :
      ‖iteratedFDeriv ℝ i (fun p : TangentSpace E=>f p.1) x‖ ≤ ‖iteratedFDeriv ℝ i f x.1‖ := by
    rw [show (fun p : TangentSpace E=>f p.1)=f ∘ L₁ from rfl,
      L₁.iteratedFDeriv_comp_right hf x (by exact_mod_cast hi)]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL₁))
  have hb₁ : ‖iteratedFDeriv ℝ n A₁ x‖ ≤ K :=
    (hd E (F t) (hF.contDiff t) n hn2).trans (hFb t n hn (by omega) x.1)
  have hb₂ (i : ℕ) (hi : i≤2) : ‖iteratedFDeriv ℝ i A₂ x‖ ≤ K := by
    apply (hd _ (fderiv ℝ (F t)) (hDF.contDiff t) i hi).trans
    rw [norm_iteratedFDeriv_fderiv]
    exact hFb t (i+1) (by omega) (by omega) x.1
  have hb₃ (i : ℕ) (hi : i≤2) : ‖iteratedFDeriv ℝ i A₃ x‖ ≤ M := by
    rw [show A₃=χ ∘ L₂ from rfl,L₂.iteratedFDeriv_comp_right hχ x (by exact_mod_cast hi)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL₂)).trans (hχb i hi x.2)
  have hb₄ : ‖iteratedFDeriv ℝ n A₄ x‖ ≤ 4*K*M := by
    have hh := (ContinuousLinearMap.compL ℝ E E E).norm_iteratedFDeriv_le_of_bilinear_of_le_one
      hAc₂ hAc₃ x (n:=n) (by exact_mod_cast hn2) (ContinuousLinearMap.norm_compL_le ℝ E E E)
    apply hh.trans
    calc
      _ ≤ ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*K*M := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        gcongr
        · exact hb₂ i (by omega)
        · exact hb₃ (n-i) (by omega)
      _ = (2:ℝ)^n*K*M := by
        simp_rw [← Finset.sum_mul]
        rw [← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
      _ ≤ _ := by
        have hp : (2:ℝ)^n≤4 := by
          calc
            _ ≤ (2:ℝ)^2 := pow_le_pow_right₀ (by norm_num) hn2
            _ = _ := by norm_num
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hK) hM
  change ‖iteratedFDeriv ℝ n (fun p=> (A₁ p,A₄ p)) x‖ ≤ _
  rw [iteratedFDeriv_prodMk hAc₁.contDiffAt hAc₄.contDiffAt (by exact_mod_cast hn2),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le (hb₁.trans (by nlinarith [mul_nonneg hK hM])) (hb₄.trans (by linarith))

/-- Uniform C³ flow dependence for merely time-continuous spatial C³
fields, with bounded spatial derivatives through order three. This
extends the existing checked C² flow theorem using a clipped tangent lift. -/
theorem flow_C3_uniform (K : ℝ≥0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F : ℝ → E → E, Jet2 F → Jet2 (fun t=>fderiv ℝ (F t)) →
      (∀ t n,1≤n → n≤3 → ∀ x,‖iteratedFDeriv ℝ n (F t) x‖≤K) →
      ∀ φ : ℝ → ℝ → E → E, IsTimeDepFlow F φ → ∀ s r : ℝ, s≤r → r-s≤1 →
        ContDiff ℝ 3 (φ r s) ∧ ∀ n,1≤n → n≤3 → ∀ x, ‖iteratedFDeriv ℝ n (φ r s) x‖≤B := by
  obtain ⟨χ,hχ,hχeq,M,hM0,hM⟩ :=
    exists_smooth_tangent_clip (X:=E →L[ℝ] E) (Real.exp (K:ℝ)) (Real.exp_pos _)
  let L : ℝ≥0 := ⟨(K:ℝ)+4*(K:ℝ)*M,by positivity⟩
  let B := Real.exp (K:ℝ)+(K:ℝ)*Real.exp (3*K)+ (L:ℝ)*Real.exp (3*L)
  have hB : 0 ≤ B := by positivity
  refine ⟨B,hB,?_⟩
  intro F hF hDF hFb φ hφ s r hsr hr
  let G := fun t (p : TangentSpace E) => (F t p.1,(fderiv ℝ (F t) p.1).comp (χ p.2))
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  have hG : Jet2 G := tangent_jet2 hF hDF χ hχ2
  have hK1 (t : ℝ) (x : E) : ‖fderiv ℝ (F t) x‖ ≤ K := by
    rw [← norm_iteratedFDeriv_one]
    exact hFb t 1 (by norm_num) (by norm_num) x
  have hK2 (t : ℝ) (x : E) : ‖fderiv ℝ (fderiv ℝ (F t)) x‖ ≤ K := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hFb t 2 (by norm_num) (by norm_num) x
  have hGb := tangent_uniform_bounds hF hDF (K:ℝ) M K.2 hM0 hFb χ hχ2 hM
  have hL1 (t : ℝ) (x : TangentSpace E) : ‖fderiv ℝ (G t) x‖ ≤ L := by
    rw [← norm_iteratedFDeriv_one]
    exact hGb t 1 (by norm_num) (by norm_num) x
  have hL2 (t : ℝ) (x : TangentSpace E) : ‖fderiv ℝ (fderiv ℝ (G t)) x‖ ≤ L := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hGb t 2 (by norm_num) (by norm_num) x
  have hGagree (t : ℝ) (x : E) (J : E →L[ℝ] E) (hJ : ‖J‖≤Real.exp (K:ℝ)) :
      G t (x,J)=(F t x,(fderiv ℝ (F t) x).comp J) := by simp [G,hχeq J hJ]
  have hC3 := flow_C3_via_tangent hF.first.joint hF.first.diff hF.first.derivative hK1 hφ
    hG.first.joint hG.contDiff hG.first.derivative hG.second.derivative hL1 hL2 hGagree s r hsr hr
  have hC2 := flow_contDiff_two hF.first.joint hF.contDiff hF.first.derivative hF.second.derivative hK1 hK2 hφ r s
  refine ⟨hC3.1,?_⟩
  intro n hn hn3 x
  have habs : |r-s|≤1 := by rwa [abs_of_nonneg (sub_nonneg.mpr hsr)]
  have hsc (k : ℝ≥0) : (k:ℝ) * |r-s| *Real.exp (3*k * |r-s|) ≤ (k:ℝ)*Real.exp (3*k) := by
    calc
      _ ≤ (k:ℝ)*1*Real.exp (3*k*1) := by gcongr
      _ = _ := by ring
  interval_cases n
  · rw [norm_iteratedFDeriv_one]
    have he : Real.exp ((K:ℝ)*|r-s|) ≤ Real.exp (K:ℝ) := Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left habs (show 0 ≤ (K:ℝ) by positivity)])
    exact ((hC2.2 x).1.trans he).trans (by dsimp [B]; linarith [show 0 ≤ (K:ℝ)*Real.exp (3*K) by positivity,show 0 ≤ (L:ℝ)*Real.exp (3*L) by positivity])
  · exact ((hC2.2 x).2.trans (hsc K)).trans (by dsimp [B]; linarith [show 0 ≤ (K:ℝ)*Real.exp (3*K) by positivity,show 0 ≤ (L:ℝ)*Real.exp (3*L) by positivity,Real.exp_nonneg (K:ℝ)])
  · exact ((hC3.2 x).trans (hsc L)).trans (by dsimp [B]; linarith [show 0 ≤ (K:ℝ)*Real.exp (3*K) by positivity,show 0 ≤ (L:ℝ)*Real.exp (3*L) by positivity,Real.exp_nonneg (K:ℝ)])

end
end ChaosF.Proofs
