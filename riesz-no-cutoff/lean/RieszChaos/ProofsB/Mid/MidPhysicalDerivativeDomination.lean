module

public import RieszChaos.ProofsB.Mid.MidPhysicalShellRows
public import RieszChaos.ProofsB.Mid.MidRawVelocityDerivativeRight

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000

/-- Scalar norm of the physical first-mark derivative. -/
noncomputable def midRawDerivNorm (α : ℝ) (χ : ℝ→ℝ) (B c ν : ℝ)
    (Φ : ℝ→ℝ→Phase→Phase) (r s : ℝ) (p z : Phase) : ℝ :=
  ‖fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ r s (p.1,w) z) p.2‖

/-- Exact domination by the already checked physical scalar weights,
for either orientation of the fixed mark. -/
theorem mid_physical_derivative_domination {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ D : ℝ,0≤D ∧ ∀ s∈profileTimeInterval T,∀ u : ℝ,0≤u→u≤1→s+u≤T+1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ p z : Phase,
      let R1 := midPhysicalSpatialWeight α Φ (s+u) s c B p z
      let R2 := midPhysicalVelocityWeight α Φ (s+u) s c B ν p z
      midRawDerivNorm α χ B c ν Φ (s+u) s z p≤D*u*R1+D/ν*R2 ∧
      midRawDerivNorm α χ B c ν Φ (s+u) s p z≤D*u*R1+D/ν*R2 := by
  obtain ⟨D,hD,H⟩ := mid_raw_velocity_derivative_left hα hbase hframe hχ
  refine ⟨D,hD,?_⟩
  intro s hs u hu hu1 hT c B ν hc hcB hν p z R1 R2
  let Y := ‖relPos Φ (s+u) s z p‖
  let W := ‖relVel Φ (s+u) s z p‖
  have hY : ‖relPos Φ (s+u) s p z‖=Y := by unfold Y relPos; exact norm_sub_rev _ _
  have hW : ‖relVel Φ (s+u) s p z‖=W := by unfold W relVel; exact norm_sub_rev _ _
  have h1 := H s hs u hu hu1 hT c B ν hc hcB hν z.1 z.2 p
  have h2 := H s hs u hu hu1 hT c B ν hc hcB hν p.1 p.2 z
  change midRawDerivNorm α χ B c ν Φ (s+u) s z p ≤
      (if c≤Y ∧ Y≤2*B then D*u*Y^(-(1+α)) else 0)+
      (if c≤Y ∧ Y≤2*B ∧ ν≤W ∧ W≤2*ν then D/ν*Y^(-α) else 0) at h1
  change midRawDerivNorm α χ B c ν Φ (s+u) s p z ≤
      (if c≤‖relPos Φ (s+u) s p z‖ ∧ ‖relPos Φ (s+u) s p z‖≤2*B then
        D*u*‖relPos Φ (s+u) s p z‖^(-(1+α)) else 0)+
      (if c≤‖relPos Φ (s+u) s p z‖ ∧ ‖relPos Φ (s+u) s p z‖≤2*B ∧ ν≤‖relVel Φ (s+u) s p z‖ ∧ ‖relVel Φ (s+u) s p z‖≤2*ν then
        D/ν*‖relPos Φ (s+u) s p z‖^(-α) else 0) at h2
  rw [hY,hW] at h2
  have he : D*u*R1+D/ν*R2=
    (if c≤Y ∧ Y≤2*B then D*u*Y^(-(1+α)) else 0)+
    (if c≤Y ∧ Y≤2*B ∧ ν≤W ∧ W≤2*ν then D/ν*Y^(-α) else 0) := by
    change D*u*(if c≤Y ∧ Y≤2*B then Y^(-(1+α)) else 0)+D/ν*(if c≤Y ∧ Y≤2*B ∧ ν≤W ∧ W≤2*ν then Y^(-α) else 0)=_
    split_ifs <;> ring
  rw [he]
  exact ⟨h1,h2⟩

end RieszChaos.ProofsB
