module
public import CoulombCutoff.Infra.VP.BoundsParts.FlowTools
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! A higher-variation reduction: C³ dependence of a base flow follows
from C² dependence of a globally regularised tangent flow, provided the
regularisation agrees with the true tangent field in the Gronwall ball.
Construction of the regularised field and application to the scaled
reference characteristics are separate. -/

@[expose] public section
namespace ChaosF.Proofs
open CoulombCutoff Set
open scoped NNReal

/-- Exact affine-composition estimate without an artificial bound on the
zeroth derivative of the outer map (important for unbounded positions). -/
theorem norm_iteratedFDeriv_affine_le {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (g : Y → Z) (L : X →L[ℝ] Y) (b : Y) (n : ℕ) (hg : ContDiff ℝ n g) (x : X) :
    ‖iteratedFDeriv ℝ n (fun x => g (L x+b)) x‖ ≤
      ‖iteratedFDeriv ℝ n g (L x+b)‖*‖L‖^n := by
  have hgc : ContDiff ℝ n (fun y=>g (y+b)) := hg.comp (contDiff_id.add contDiff_const)
  have he := L.iteratedFDeriv_comp_right hgc x (i:=n) le_rfl
  change iteratedFDeriv ℝ n (fun x=>g (L x+b)) x =
    (iteratedFDeriv ℝ n (fun y=>g (y+b)) (L x)).compContinuousLinearMap (fun _=>L) at he
  rw [he,iteratedFDeriv_comp_add_right]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq (by simp)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev TangentSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × (E →L[ℝ] E)
noncomputable local instance tangentGroup : NormedAddCommGroup (TangentSpace E) := inferInstance
noncomputable local instance tangentSpace : NormedSpace ℝ (TangentSpace E) := inferInstance
noncomputable local instance tangentOperatorGroup : NormedAddCommGroup (TangentSpace E →L[ℝ] TangentSpace E) := inferInstance
noncomputable local instance tangentOperatorSpace : NormedSpace ℝ (TangentSpace E →L[ℝ] TangentSpace E) := inferInstance

/-- Identify the true first variation with the tangent coordinate of a
regularised flow on a unit forward time interval. -/
theorem tangent_flow_matches {K L : ℝ≥0} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ×E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K)
    {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    {G : ℝ → (TangentSpace E) → (TangentSpace E)}
    (hGlip : ∀ t,LipschitzWith L (G t))
    (hGagree : ∀ t x J, ‖J‖ ≤ Real.exp (K:ℝ) →
      G t (x,J) = (F t x,(fderiv ℝ (F t) x).comp J))
    {ψ : ℝ → ℝ → (TangentSpace E) → (TangentSpace E)}
    (hψ : IsTimeDepFlow G ψ)
    (s r : ℝ) (hsr : s ≤ r) (hr : r-s ≤ 1) (x : E) :
    ψ r s (x,ContinuousLinearMap.id ℝ E) = (φ r s x,fderiv ℝ (φ r s) x) := by
  let γ := fun u => (φ u s x,fderiv ℝ (φ u s) x)
  let ζ := fun u => ψ u s (x,ContinuousLinearMap.id ℝ E)
  have hd (u : ℝ) (hu : u ∈ Icc s r) : HasDerivAt γ (G u (γ u)) u := by
    have hJ := norm_flow_fderiv_le_of_continuous hFc hFd hDF hK hφ u s x
    have habs : |u-s| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
    have hJ' : ‖fderiv ℝ (φ u s) x‖ ≤ Real.exp (K:ℝ) := hJ.trans (Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left habs (show 0 ≤ (K:ℝ) by positivity)]))
    rw [show γ u=(φ u s x,fderiv ℝ (φ u s) x) from rfl,hGagree _ _ _ hJ']
    exact (hφ.deriv s x u).prodMk (flow_fderiv_hasDerivAt_of_continuous hFc hFd hDF hK hφ s x u)
  have hd' (u : ℝ) : HasDerivAt ζ (G u (ζ u)) u := hψ.deriv s _ u
  have h0 : γ s = ζ s := by simp [γ,ζ,hφ.self,hψ.self,flow_fderiv_self hφ]
  have hdist := dist_le_of_trajectories_ODE (v:=G) (K:=L) (f:=ζ) (g:=γ) (a:=s) (b:=r)
    (δ:=0) hGlip (fun u _=>(hd' u).continuousAt.continuousWithinAt) (fun u _=>(hd' u).hasDerivWithinAt)
    (fun u hu=>(hd u hu).continuousAt.continuousWithinAt) (fun u hu=>(hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (by rw [h0,dist_self]) r ⟨hsr,le_rfl⟩
  rw [zero_mul] at hdist
  exact dist_le_zero.mp hdist

/-- Once the regularised tangent field has the checked C² hypotheses,
the original flow is C³. Uses no unproved high-order ODE theorem. -/
theorem flow_C3_via_tangent {K L L₂ : ℝ≥0} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ×E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K)
    {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    {G : ℝ → (TangentSpace E) → (TangentSpace E)}
    (hGc : Continuous (Function.uncurry G))
    (hG2 : ∀ t, ContDiff ℝ 2 (G t))
    (hDG : Continuous fun p : ℝ × TangentSpace E => fderiv ℝ (G p.1) p.2)
    (hD2G : Continuous fun p : ℝ × TangentSpace E => fderiv ℝ (fderiv ℝ (G p.1)) p.2)
    (hL : ∀ t x,‖fderiv ℝ (G t) x‖ ≤ L)
    (hL₂ : ∀ t x,‖fderiv ℝ (fderiv ℝ (G t)) x‖ ≤ L₂)
    (hGagree : ∀ t x J, ‖J‖ ≤ Real.exp (K:ℝ) →
      G t (x,J) = (F t x,(fderiv ℝ (F t) x).comp J))
    (s r : ℝ) (hsr : s ≤ r) (hr : r-s ≤ 1) :
    ContDiff ℝ 3 (φ r s) ∧
      ∀ x, ‖iteratedFDeriv ℝ 3 (φ r s) x‖ ≤ L₂ * |r-s| *Real.exp (3*L * |r-s|) := by
  have hGlip (t : ℝ) : LipschitzWith L (G t) :=
    lipschitzWith_of_nnNorm_fderiv_le ((hG2 t).differentiable (by norm_num))
      (fun x=>by exact_mod_cast hL t x)
  obtain ⟨ψ,hψ⟩ := exists_flow_of_lipschitz_timedep hGc hGlip
  have hψbound := flow_contDiff_two hGc hG2 hDG hD2G hL hL₂ hψ r s
  have hψ2 := hψbound.1
  have hmatch : fderiv ℝ (φ r s) = fun x => (ψ r s (x,ContinuousLinearMap.id ℝ E)).2 := by
    funext x
    rw [tangent_flow_matches hFc hFd hDF hK hφ hGlip hGagree hψ s r hsr hr x]
  have hFD := (flow_fderiv_continuous_bound hFc hFd hDF hK hφ r s).1
  constructor
  · rw [show (3:WithTop ℕ∞)=2+1 by norm_num,contDiff_succ_iff_fderiv]
    refine ⟨hFD,by simp,?_⟩
    rw [hmatch]
    exact (hψ2.comp (contDiff_id.prodMk contDiff_const)).snd
  · intro x
    let S := ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)
    let A := ContinuousLinearMap.inl ℝ E (E →L[ℝ] E)
    let b : TangentSpace E := (0,ContinuousLinearMap.id ℝ E)
    have hS : ‖S‖ ≤ 1 :=
      S.opNorm_le_bound zero_le_one fun p=>by simpa [S] using norm_snd_le p
    have hA : ‖A‖ ≤ 1 :=
      A.opNorm_le_bound zero_le_one fun p=>by simp [A,Prod.norm_def]
    have hEq : fderiv ℝ (φ r s) = S ∘ (fun x=>ψ r s (A x+b)) := by
      rw [hmatch]
      funext x
      simp [S,A,b,Function.comp_apply]
    have hcomp : ContDiff ℝ 2 (fun x=>ψ r s (A x+b)) :=
      hψ2.comp (A.contDiff.add contDiff_const)
    rw [← norm_iteratedFDeriv_fderiv,hEq]
    calc
      _ ≤ ‖S‖ * ‖iteratedFDeriv ℝ 2 (fun x=>ψ r s (A x+b)) x‖ :=
        S.norm_iteratedFDeriv_comp_left hcomp.contDiffAt (by norm_num)
      _ ≤ ‖S‖*(‖iteratedFDeriv ℝ 2 (ψ r s) (A x+b)‖*‖A‖^2) :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_affine_le _ A b 2 hψ2 x) (norm_nonneg S)
      _ ≤ _ := by
        have hB := (hψbound.2 (A x+b)).2
        have hA2 : ‖A‖^2 ≤ 1 := by nlinarith [norm_nonneg A]
        calc
          _ ≤ 1*(‖iteratedFDeriv ℝ 2 (ψ r s) (A x+b)‖*1) := by gcongr
          _ ≤ _ := by simpa using hB

end
end ChaosF.Proofs
