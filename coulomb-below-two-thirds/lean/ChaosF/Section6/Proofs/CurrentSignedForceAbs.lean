module
public import ChaosF.Section6.Proofs.FrozenMeanAbsoluteDensity
public import ChaosF.Section7.Proofs.SignedIncrNormalizedDerivative

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory ChaosF.S6 ChaosF.S7

/-- Absolute force moments need only the normalized first derivative,
and are uniform in all frozen translations of the right centre. -/
theorem current_signed_force_abs :
    ∃ K : ℝ,0<K ∧ ∀ {F : Pred} {N : ℕ} {Bs : ℕ→ℝ},
      Cutoff F.E.ζ → 0<F.E.ε N → F.E.ε N≤scRho N →
      IsSmoothed Bs (F.E.K N) (scRho N) F.Kt → 0<scRf N →
      ∀ (X : Pos→Pos) (b : Pos→ℝ) (M : ℝ),0≤M →
      (∀ x∈ball (0:Pos) 3,DifferentiableAt ℝ X x) →
      (∀ x∈ball (0:Pos) 3,‖fderiv ℝ X x+scRf N • ContinuousLinearMap.id ℝ Pos‖≤scRf N/16) →
      (∀ x,0≤b x) → (∀ x∈ball (0:Pos) 3,b x≤M) → (∀ x,1<‖x‖→b x=0) →
      ∀ y δ : Pos,
      (∫ x,b x*‖fineK F.E F.Kt N (X x+δ-y)‖)≤
        (4*Real.pi*(2+max 0 (Bs 0)))*scRho N*(K*M)*scRf N^(-(3:ℝ)) := by
  obtain ⟨K,hK,habs⟩ := frozen_mean_absolute_density
  refine ⟨K,hK,?_⟩
  intro F N Bs hcut he heρ hsm hr X b M hM hXd hXn hb hMb hb₀ y δ
  let φ := frozenNormalize (scRf N) X
  let a := X 0+δ-y
  let G : Pos→ℝ := fun x=>‖fineK F.E F.Kt N x‖
  have hφn (x : Pos) (hx : x∈ball (0:Pos) 3) : ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖≤1/8 := by
    have h := hXn x hx
    rw [signed_incr_normalize_derivative X _ hr x (hXd x hx)] at h
    change scRf N*‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖≤scRf N/16 at h
    have h' : scRf N*‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖≤scRf N*(1/16:ℝ) := h.trans_eq (by ring)
    exact (le_of_mul_le_mul_left h' hr).trans (by norm_num)
  have hφd (x : Pos) (hx : x∈ball (0:Pos) 3) : DifferentiableAt ℝ φ x := by
    change DifferentiableAt ℝ (fun y=> (-(scRf N))⁻¹ • (X y-X 0)) x
    exact ((hXd x hx).sub_const (X 0)).const_smul (-(scRf N))⁻¹
  obtain ⟨hi,_,hmass,_⟩ := frozen_fine_mean_kernel hcut he heρ hsm
  have heq : (∫ x,b x*G (X x+δ-y))=(∫ x,b x*G (a-scRf N • φ x)) := by
    apply integral_congr_ae
    refine ae_of_all _ fun x=>?_ 
    change b x*G (X x+δ-y)=b x*G (a-scRf N • φ x)
    have hx : X x=X 0+(-scRf N) • φ x := frozen_normalize_unnormalize _ hr.ne' X x
    congr 2
    rw [hx,neg_smul]
    unfold a
    abel
  change (∫ x,b x*G (X x+δ-y))≤_
  rw [heq]
  refine (habs φ b M hM (frozen_normalize_zero _ _) hφd hφn hb hMb hb₀ a _ hr G
    (fun _=>norm_nonneg _) hi.norm).trans ?_
  exact (mul_le_mul_of_nonneg_left hmass (by positivity : 0≤K*M*scRf N^(-(3:ℝ)))).trans_eq (by ring)

end ChaosF.Proofs
