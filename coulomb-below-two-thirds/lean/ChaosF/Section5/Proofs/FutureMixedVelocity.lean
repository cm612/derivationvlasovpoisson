module
public import ChaosF.Section5.Proofs.FutureMatrixHitCap

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S3

/-- If a close future hit occurs, the relative speed throughout the
short future interval is controlled by the initial relative speed cap. -/
theorem future_mixed_velocity {E : Env} {pad Cf cf t₀ τ r w : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad)
    (hτ : 0≤τ) (hr : 0≤r) (hw : 0<w) (hrw : r≤w)
    (hW : ∀ t∈Icc 0 τ,t₀+t∈paddedWindow E.T pad)
    (hsmall₁ : Cf*τ≤1/16) (hsmall₂ : Cf*τ^2≤1/16)
    (x y : Phase) (s : ℝ) (hs : s∈Icc 0 τ)
    (hHit : ‖(ref E.φ t₀ s x).1-(ref E.φ t₀ s y).1‖≤r)
    (hvel : ‖x.2-y.2‖≤w) :
    ∀ t∈Icc 0 τ,‖(ref E.φ t₀ t x).2-(ref E.φ t₀ t y).2‖≤2*w := by
  let X := fun t=> (ref E.φ t₀ t x).1-(ref E.φ t₀ t y).1
  let V := fun t=> (ref E.φ t₀ t x).2-(ref E.φ t₀ t y).2
  let F := fun t=>RepulsiveChaos.E E.f (t₀+t) (ref E.φ t₀ t x).1-RepulsiveChaos.E E.f (t₀+t) (ref E.φ t₀ t y).1
  have hV0 : V 0=x.2-y.2 := by unfold V; simp only [ref,add_zero,hE.flow.self t₀ ht₀ x,hE.flow.self t₀ ht₀ y]
  have hXd (t : ℝ) (ht : t∈Icc 0 τ) : HasDerivAt X (V t) t :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (sp_ref_deriv E.T pad E.f E.φ hE.flow t₀ t ht₀ (hW t ht) x)).sub
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (sp_ref_deriv E.T pad E.f E.φ hE.flow t₀ t ht₀ (hW t ht) y))
  have hVd (t : ℝ) (ht : t∈Icc 0 τ) : HasDerivAt V (F t) t :=
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (sp_ref_deriv E.T pad E.f E.φ hE.flow t₀ t ht₀ (hW t ht) x)).sub
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (sp_ref_deriv E.T pad E.f E.φ hE.flow t₀ t ht₀ (hW t ht) y))
  have hFb (t : ℝ) (ht : t∈Icc 0 τ) : ‖F t‖≤Cf*‖X t‖ :=
    sp_E_lip E.T pad Cf cf E.f hE.data (t₀+t) (hW t ht) _ _
  have hstab := future_matrix_speed (X:=X) (V:=V) (F:=F) (a:=0) (b:=τ) (o:=0) (t:=s)
    Cf r w ⟨le_rfl,hτ⟩ hs hE.data.C_pos.le (by simpa only [sub_zero] using hsmall₁)
    (by simpa only [sub_zero] using hsmall₂) hr hw hrw hXd hVd hFb hHit (by rw [hV0]; exact hvel)
  intro t ht
  change ‖V t‖≤2*w
  have hh := norm_sub_norm_le (V t) (V 0)
  rw [← hV0] at hvel
  linarith [hstab t ht,hvel]
end ChaosF.Proofs
