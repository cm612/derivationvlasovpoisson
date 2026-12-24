module
public import ChaosF.Section6.Proofs.FrozenMeanPushCertificate
public import ChaosF.Section6.Proofs.FrozenMeanSpatialCancel
public import ChaosF.Section6.Proofs.FrozenMeanModel

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- At any fixed time and fixed right offset, the uniform normalized
map certificate gives the signed spatial bound.  This theorem consumes
only the actual left position and its affine surrogate. -/
theorem frozen_actual_spatial_cancel (M : ℝ) (hM : 1≤M) :
    ∃ K : ℝ, 0≤K ∧ ∀ {F : Pred} {N : ℕ} {Bs : ℕ → ℝ},
      Cutoff F.E.ζ → 0 < F.E.ε N → F.E.ε N ≤ scRho N →
      IsSmoothed Bs (F.E.K N) (scRho N) F.Kt → 0 < scRf N →
      ∀ (Z W : Pos → Pos) (b : Pos → ℝ) (η : ℝ) (y : Pos),
      0≤η →
      let φ := frozenNormalize (scRf N) Z
      let ψ := frozenNormalize (scRf N) W
      (∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ φ x) →
      ContDiffOn ℝ ∞ₛ ψ (ball (0:Pos) 3) →
      ContDiffOn ℝ ∞ₛ b (ball (0:Pos) 3) →
      (∀ x, 1<‖x‖ → b x=0) →
      (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
      (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
      (∀ x∈ball (0:Pos) 3, dist (φ x) (ψ x) ≤ η) →
      (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ φ x-fderiv ℝ ψ x‖ ≤ η) →
      (∀ x∈ball (0:Pos) 3, ∀ j, 1≤j → j≤9 → ‖iteratedFDeriv ℝ j ψ x‖≤M) →
      (∀ x∈ball (0:Pos) 3, ∀ j≤8, ‖iteratedFDeriv ℝ j b x‖≤M) →
      ‖∫ x, b x • fineK F.E F.Kt N (Z x-y)‖ ≤
        (4*Real.pi*(2+max 0 (Bs 0)))*scRho N*K*scRf N^(-(3:ℝ))*
          ((scRho N/scRf N)^8+η) := by
  obtain ⟨K,hK,hcert⟩ := frozen_push_certificate M hM
  refine ⟨K,hK,?_⟩
  intro F N Bs hζ he heρ hsm hR Z W b η y hη φ ψ hφ hψ hb hb₀ hφn hψn hclose hclose' hψj hbj
  let a := Z 0-y
  let D : Pos → Pos := fun x => fineK F.E F.Kt N (a-scRf N • x)
  obtain ⟨d,e,hd,hd8,heB,heq⟩ := hcert φ ψ b η hη
    (frozen_normalize_zero (scRf N) Z) (frozen_normalize_zero (scRf N) W)
    hφ hψ hb hb₀ hφn hψn hclose hclose' hψj hbj
  have heq' : (∫ x, b x • fineK F.E F.Kt N (Z x-y)) = ∫ x, b x • D (φ x) := by
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    have hpos := frozen_normalize_unnormalize (scRf N) hR.ne' Z x
    change Z x = Z 0 + (-scRf N) • φ x at hpos
    simp only [D,a,hpos,neg_smul,sub_eq_add_neg]
    rw [add_right_comm]
  rw [heq',heq D]
  exact frozen_normalized_spatial_cancel hζ he heρ hsm hR a K η d e hd hd8 heB

end ChaosF.S6
