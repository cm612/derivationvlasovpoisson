module
public import ChaosF.Section6.Proofs.FrozenMeanActualCancel
public import ChaosF.Section6.Proofs.FrozenMeanNormalizeBounds
public import ChaosF.Section6.Proofs.FrozenMeanTangentBounds

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory ChaosF.S6
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- A frozen translation is absorbed in the centre of the spatial
cancellation. Only the unshifted Vlasov position map and its affine
tangent need regularity; no derivative of the frozen shift in the
offset is taken. This is the current-interval eighth-moment estimate. -/
theorem current_signed_frozen_force_mean (M : ℝ) (hM : 2≤M) :
    ∃ K : ℝ,0≤K ∧ ∀ {F : Pred} {N : ℕ} {Bs : ℕ→ℝ},
      Cutoff F.E.ζ → 0<F.E.ε N → F.E.ε N≤scRho N →
      IsSmoothed Bs (F.E.K N) (scRho N) F.Kt → 0<scRf N →
      ∀ (X : Pos→Pos) (b : Pos→ℝ) (H : ℝ),0≤H →
      ContDiffOn ℝ 2 X (ball (0:Pos) 3) →
      (∀ x∈ball (0:Pos) 3,‖iteratedFDeriv ℝ 2 X x‖≤H*scRf N^2) →
      ‖fderiv ℝ X 0+scRf N • ContinuousLinearMap.id ℝ Pos‖≤scRf N/16 →
      9*H*scRf N≤1/16 →
      ContDiffOn ℝ ∞ₛ b (ball (0:Pos) 3) →
      (∀ x,1<‖x‖→b x=0) →
      (∀ x∈ball (0:Pos) 3,∀ j≤8,‖iteratedFDeriv ℝ j b x‖≤M) →
      ∀ y δ : Pos,
      ‖∫ x,b x • fineK F.E F.Kt N (X x+δ-y)‖≤
        (4*Real.pi*(2+max 0 (Bs 0)))*scRho N*K*scRf N^(-(3:ℝ))*
          ((scRho N/scRf N)^8+9*H*scRf N) := by
  obtain ⟨K,hK,hcancel⟩ := frozen_actual_spatial_cancel M (by linarith)
  refine ⟨K,hK,?_⟩
  intro F N Bs hcut he heρ hsm hr X b H hH hX h₂ hL hη hb hb₀ hbJ y δ
  let r := scRf N
  let L := fderiv ℝ X 0
  let W : Pos→Pos := fun x=>X 0+L x
  let η := 9*H*r
  have hη0 : 0≤η := by unfold η; positivity
  have hWd (x : Pos) : HasFDerivAt W L x := L.hasFDerivAt.const_add _
  have hW' : fderiv ℝ W=fun _=>L := funext (fun x=>(hWd x).fderiv)
  have hX' (x : Pos) (hx : x∈ball (0:Pos) 3) : DifferentiableAt ℝ X x :=
    (hX.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  have hW : ContDiff ℝ ∞ₛ W := contDiff_const.add L.contDiff
  have hLnorm : ‖L‖≤2*r := by
    have h := norm_add_le (L+r • ContinuousLinearMap.id ℝ Pos) (-(r • ContinuousLinearMap.id ℝ Pos))
    rw [add_neg_cancel_right,norm_neg,norm_smul,Real.norm_of_nonneg hr.le,ContinuousLinearMap.norm_id,mul_one] at h
    linarith
  have h0 : X 0=W 0 := by simp [W]
  have hV (x : Pos) (hx : x∈ball (0:Pos) 3) : ‖X x-W x‖≤r*η := by
    have h := (frozen_tangent_errors (fun _ : ℝ=>X) 0 r H hH hX h₂ x hx).1
    change ‖X x-W x‖≤9*H*r^2 at h
    exact h.trans_eq (by unfold η; ring)
  have hD (x : Pos) (hx : x∈ball (0:Pos) 3) : ‖fderiv ℝ X x-fderiv ℝ W x‖≤r*η := by
    have h := (frozen_tangent_errors (fun _ : ℝ=>X) 0 r H hH hX h₂ x hx).2
    change ‖fderiv ℝ X x-fderiv ℝ W x‖≤3*H*r^2 at h
    exact h.trans (by unfold η; nlinarith only [mul_nonneg hH (sq_nonneg r)])
  have hWJ (x : Pos) (_ : x∈ball (0:Pos) 3) (j : ℕ) (hj : 1≤j) (_ : j≤9) :
      ‖iteratedFDeriv ℝ j W x‖≤r*M := by
    by_cases hj1 : j=1
    · subst j
      rw [norm_iteratedFDeriv_one,hW']
      exact hLnorm.trans (by nlinarith only [mul_le_mul_of_nonneg_left hM hr.le])
    · obtain ⟨k,hk⟩ : ∃ k : ℕ,j=k+1 := ⟨j-1,by omega⟩
      rw [hk,←norm_iteratedFDeriv_fderiv,hW',iteratedFDeriv_const_of_ne (by omega : k≠0)]
      simp only [Pi.zero_apply,norm_zero]
      positivity
  obtain ⟨hφ,hψ,hφn,hψn,hclose,hclose',hψJ⟩ :=
    frozen_normalize_bounds r M η hr hη X W h0 hX' hW.contDiffOn
      (fun x _=>by rw [hW']; exact hL) hV hD hWJ
  have hEq (x : Pos) : X x+δ-y=X x-(y-δ) := by abel
  simp only [hEq]
  exact hcancel hcut he heρ hsm hr X W b η (y-δ) hη0 hφ hψ hb hb₀ hφn hψn hclose hclose' hψJ hbJ

end ChaosF.Proofs
