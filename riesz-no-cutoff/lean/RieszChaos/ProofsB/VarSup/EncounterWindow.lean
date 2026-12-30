module

public import RieszChaos.ProofsB.VarSup.EncounterVelocity
public import RieszChaos.ProofsB.VarSup.EncounterFlow

/-! # Common crossing geometry and hypotheses on a short observation interval -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

/-- The frequency and velocity balls are chosen before the observation
window, independently of the population, parameters and mesh size. -/
structure VarSupDirections where
  θ : ℝ
  δ : ℝ
  L : ℝ
  v : Pos
  v' : Pos
  e : Pos
  w : Pos
  hθ : 0 < θ
  hsmall : θ ≤ 1/100000000
  hδ : 0 < δ
  hd : δ ≤ θ/16
  hL : 1 ≤ L
  he : ‖e‖ = 1
  hw : ‖w‖ = 2
  hor : inner ℝ e w = 0
  he₁ : e = EuclideanSpace.single 0 (1 : ℝ)
  hv : ‖v‖ ≤ 2
  hv' : ‖v'‖ ≤ 2
  hdiff : ‖v-v'-w‖ ≤ θ/4
  hcos : ∀ u : Pos, ‖u-v‖ ≤ 4*δ → |Real.cos (L*u 0)-1| ≤ θ/4
  hcos' : ∀ u : Pos, ‖u-v'‖ ≤ 4*δ → |Real.cos (L*u 0)+1| ≤ θ/4

theorem varSup_directions (L₀ : ℝ) :
    ∃ d : VarSupDirections, L₀ ≤ d.L ∧ d.θ = 1/100000000 := by
  obtain ⟨L,δ,v,v',e,w,h₀,hL,hδ,hd,he,hw,hor,he₁,hv,hv',hw',hc,hc'⟩ :=
    varSup_encounter_velocity (θ := 1/100000000) (by norm_num) (by norm_num) L₀
  exact ⟨⟨_,δ,L,v,v',e,w,by norm_num,le_rfl,hδ,hd,hL,he,hw,hor,he₁,hv,hv',hw',hc,hc'⟩,h₀,rfl⟩

/-- Only local characteristic information is used. In particular there is
no lower bound on the lifetime of the profile. -/
structure VarSupWindow (d : VarSupDirections) (α t E S B c F : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) : Prop where
  ht : t ∈ Ioc 0 1
  hE : 0 ≤ E
  hS : 0 ≤ S
  hB : 1 ≤ B
  hc : 0 < c
  hF : 0 < F
  hEt : E*t ≤ d.δ
  hcost : t * (2*S*E) ≤ d.L/8192
  prob : ∀ s ∈ Icc 0 t, IsProbabilityMeasure (vlasovMeasure f s)
  meas : ∀ s ∈ Icc 0 t, Measurable (f s)
  low : ∀ s ∈ Icc 0 t, ∀ z : Phase, ‖z‖ ≤ 4 → c ≤ f s z
  high : ∀ z, f 0 z ≤ F
  id : ∀ z, Φ 0 0 z = z
  push : ∀ s ∈ Icc 0 t, MeasurePreserving (Φ s 0) (vlasovMeasure f 0) (vlasovMeasure f s)
  deriv : ∀ z, ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun u => Φ u 0 z)
    (vlasovField α f s (Φ s 0 z)) (Icc 0 t) s
  lip : ∀ s ∈ Icc 0 t, ∀ x y, dist (Φ s 0 x) (Φ s 0 y) ≤ B * dist x y
  field : ∀ s ∈ Icc 0 t, ∀ x, ‖rieszField α f s x‖ ≤ E
  score : ∀ s ∈ Icc 0 t, ∀ z, ‖velocityScore f s z‖ ≤ S
  osc : ∀ s ∈ Icc 0 t, ∀ z : Phase,
    ‖d.L⁻¹ • velocityScore f s z - Real.cos (d.L*z.2 0) • d.e‖ ≤ d.θ/4
  fieldc : ∀ z, ContinuousOn (fun s => rieszField α f s (Φ s 0 z).1) (Icc 0 t)
  scorec : ∀ z, ContinuousOn (fun s => velocityScore f s (Φ s 0 z)) (Icc 0 t)

variable {d : VarSupDirections} {α t E S B c F : ℝ}
  {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

theorem VarSupDirections.hδ1 (d : VarSupDirections) : d.δ ≤ 1 := by
  linarith [d.hd,d.hsmall]

theorem VarSupWindow.back (H : VarSupWindow d α t E S B c F f Φ)
    {σ : ℝ} (hσ : σ ∈ Icc 0 t) (z : Phase) (hz : ‖Φ σ 0 z‖ ≤ 4) : ‖z‖ ≤ 10 := by
  have h0 : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,H.ht.1.le⟩
  obtain ⟨hv,hx⟩ := varSup_encounter_flow (X := fun s => Φ s 0) H.deriv H.hE H.field h0 hσ z
  rw [H.id] at hv hx
  rw [Prod.norm_def, max_le_iff] at hz ⊢
  have hs : |0-σ| ≤ 1 := by rw [zero_sub,abs_neg,abs_of_nonneg hσ.1]; exact hσ.2.trans H.ht.2
  have hEt := H.hEt.trans d.hδ1
  have hdx := hx.trans ((mul_le_mul hEt hs (abs_nonneg _) zero_le_one).trans (by norm_num : (1:ℝ)*1 ≤ 1))
  have hshift : ‖(0-σ) • (Φ σ 0 z).2‖ ≤ 4 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hs hz.2 (norm_nonneg _) zero_le_one).trans (by norm_num)
  constructor
  · have ha := norm_add_le (Φ σ 0 z).1 ((0-σ) • (Φ σ 0 z).2)
    linarith [norm_sub_norm_le z.1 ((Φ σ 0 z).1 + (0-σ) • (Φ σ 0 z).2),hz.1]
  · linarith [norm_sub_norm_le z.2 (Φ σ 0 z).2,hz.2]

end RieszChaos.ProofsB
