module

public import ChaosF.Final.Proofs.TheSco2
public import ChaosF.Final.Proofs.TheJoint

/-! # Thermal score, S2 machinery: variation of the characteristics along the clamped window

The characteristics `φ s t` with `s, t ∈ [-3/4, 7/4]` are the flow `ψ` of the clamped Vlasov field
(`TheSetup`: `IsVlasovCharacteristic.eq_of_clampedFlow`). The clamped field is `C¹` with bounded
`z`-derivative, so the variation equation of `ψ` applies (`flow_fderiv_hasDerivAt_of_continuous`).
Lemmas: `tsc_flow` (the flow), `tsc_fbound` (uniform bound of the derivative of the field),
`tsc_Ederiv` (chain rule for `E` along a path), `tsc_Aderiv` (variation equation applied to a vector). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- The clamped flow `ψ` agrees with the characteristics on the window `[-3/4, 7/4]`. -/
theorem tsc_flow {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ) :
    ∃ ψ : ℝ → ℝ → Phase → Phase,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4))) ψ ∧
      ∀ s ∈ Icc (-3 / 4 : ℝ) (7 / 4), ∀ t ∈ Icc (-3 / 4 : ℝ) (7 / 4), φ s t = ψ s t := by
  obtain ⟨ψ, hψ, -⟩ := hS.sol.exists_clampedFlow (a := -3 / 4) (b := 7 / 4) (by norm_num)
  exact ⟨ψ, hψ, fun s hs t ht => hS.char.eq_of_clampedFlow hS.sol hψ hs ht⟩

/-- Uniform bound of the `z`-derivative of the clamped field, from the joint regularity of `E`. -/
theorem tsc_fbound {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ) :
    ∃ K : NNReal, ∀ (t : ℝ) (x : Phase),
      ‖fderiv ℝ (CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4)) t) x‖ ≤ K := by
  obtain ⟨c, hc, hJ⟩ := the_joint hS 1 le_rfl
  obtain ⟨hEC, hb⟩ := ex_joint_field hc hJ
  obtain ⟨C, hC⟩ := hb (-3 / 4) (7 / 4) (by norm_num) (by norm_num)
  have hinr : ‖ContinuousLinearMap.inr ℝ ℝ Pos‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    simp [Prod.norm_def]
  have hG : ∀ (τ : ℝ) (x : Pos),
      ‖fderiv ℝ (CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4) τ) x‖ ≤ |C| := by
    intro τ x
    have hτ : max (-3 / 4 : ℝ) (min (7 / 4) τ) ∈ Icc (-3 / 4 : ℝ) (7 / 4) :=
      CoulombCutoff.clamp_mem_Icc (by norm_num) τ
    change ‖fderiv ℝ (E f (max (-3 / 4 : ℝ) (min (7 / 4) τ))) x‖ ≤ |C|
    set τ' := max (-3 / 4 : ℝ) (min (7 / 4) τ) with hτ'
    have hmem : (τ', x) ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos) :=
      ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, mem_univ x⟩
    have hdiffU : DifferentiableAt ℝ (fun p : ℝ × Pos => E f p.1 p.2) (τ', x) :=
      (hEC.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)
    have hCU : ‖fderiv ℝ (fun p : ℝ × Pos => E f p.1 p.2) (τ', x)‖ ≤ C := by
      have h := hC 1 le_rfl τ' hτ x
      rw [norm_iteratedFDeriv_one] at h
      exact h
    have hfd : HasFDerivAt (fun y : Pos => E f τ' y)
        ((fderiv ℝ (fun p : ℝ × Pos => E f p.1 p.2) (τ', x)).comp (ContinuousLinearMap.inr ℝ ℝ Pos)) x := by
      have h1 := hdiffU.hasFDerivAt.comp x ((hasFDerivAt_const τ' x).prodMk (hasFDerivAt_id x))
      have h2 : HasFDerivAt (fun y : Pos => (τ', y)) (ContinuousLinearMap.inr ℝ ℝ Pos) x :=
        ((hasFDerivAt_const τ' x).prodMk (hasFDerivAt_id x)).congr_fderiv (by ext <;> simp)
      have h3 := hdiffU.hasFDerivAt.comp x h2
      exact h3
    rw [hfd.fderiv]
    calc ‖(fderiv ℝ (fun p : ℝ × Pos => E f p.1 p.2) (τ', x)).comp (ContinuousLinearMap.inr ℝ ℝ Pos)‖
        ≤ ‖fderiv ℝ (fun p : ℝ × Pos => E f p.1 p.2) (τ', x)‖ * ‖ContinuousLinearMap.inr ℝ ℝ Pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * 1 := mul_le_mul hCU hinr (norm_nonneg _) ((norm_nonneg _).trans hCU)
      _ ≤ |C| := by rw [mul_one]; exact le_abs_self C
  refine ⟨⟨1 + |C|, by positivity⟩, fun t x => ?_⟩
  change _ ≤ 1 + |C|
  refine (CoulombCutoff.norm_fderiv_vlasovField_le (hS.sol.differentiable_clampedSelfField (a := -3 / 4) (b := 7 / 4) t) x).trans ?_
  linarith [hG t x.1, abs_nonneg C]

/-- Chain rule for `τ ↦ E τ (p τ)` at a point of the open time interval `(-1, 2)`. -/
theorem tsc_Ederiv {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 2) {p : ℝ → Pos} {x' : Pos} (hp : HasDerivAt p x' r) :
    HasDerivAt (fun τ => E f τ (p τ))
      (deriv (fun τ => E f τ (p r)) r + fderiv ℝ (E f r) (p r) x') r := by
  obtain ⟨c, hc, hJ⟩ := the_joint hS 1 le_rfl
  obtain ⟨hEC, -⟩ := ex_joint_field hc hJ
  have hmem : (r, p r) ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos) := ⟨hr, mem_univ _⟩
  set U := fun q : ℝ × Pos => E f q.1 q.2 with hU
  have hdiffU : DifferentiableAt ℝ U (r, p r) :=
    (hEC.differentiableOn (by norm_num)).differentiableAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)
  set L := fderiv ℝ U (r, p r) with hL
  have hpath : HasDerivAt (fun τ : ℝ => (τ, p τ)) ((1 : ℝ), x') r :=
    (hasDerivAt_id r).prodMk hp
  have h1 := HasFDerivAt.comp_hasDerivAt r hdiffU.hasFDerivAt hpath
  have h2p : HasDerivAt (fun τ : ℝ => (τ, p r)) ((1 : ℝ), (0 : Pos)) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r (p r))
  have h2 := HasFDerivAt.comp_hasDerivAt r hdiffU.hasFDerivAt h2p
  have hinrd : HasFDerivAt (fun y : Pos => (r, y)) (ContinuousLinearMap.inr ℝ ℝ Pos) (p r) :=
    ((hasFDerivAt_const r (p r)).prodMk (hasFDerivAt_id (p r))).congr_fderiv (by ext <;> simp)
  have h3 : HasFDerivAt (fun y : Pos => E f r y) (L.comp (ContinuousLinearMap.inr ℝ ℝ Pos)) (p r) :=
    HasFDerivAt.comp (p r) hdiffU.hasFDerivAt hinrd
  have e1 : L (1, x') = L (1, 0) + L.comp (ContinuousLinearMap.inr ℝ ℝ Pos) x' := by
    rw [ContinuousLinearMap.comp_apply, ← map_add]
    congr 1
    ext <;> simp
  have hd : deriv (fun τ => E f τ (p r)) r = L (1, 0) := h2.deriv
  rw [hd, h3.fderiv, ← e1]
  exact h1

/-- Variation equation applied to a fixed vector: `d/dr (D_w ψ_{r,t}(w) ξ) = ∇F_r(ψ_{r,t} w) (D_w ψ_{r,t}(w) ξ)`. -/
theorem tsc_Aderiv {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψ : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4))) ψ)
    (t : ℝ) (w ξ : Phase) (r : ℝ) :
    HasDerivAt (fun r' => fderiv ℝ (fun u => ψ r' t u) w ξ)
      (fderiv ℝ (CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-3 / 4) (7 / 4)) r) (ψ r t w)
        (fderiv ℝ (fun u => ψ r t u) w ξ)) r := by
  obtain ⟨K, hK⟩ := tsc_fbound hS
  have h1 := CoulombCutoff.flow_fderiv_hasDerivAt_of_continuous
    (hS.sol.continuous_vlasovField_clamped (a := -3 / 4) (b := 7 / 4))
    (fun τ => hS.sol.differentiable_vlasovField_clamped (a := -3 / 4) (b := 7 / 4) τ)
    (hS.sol.continuous_fderiv_vlasovField_clamped (a := -3 / 4) (b := 7 / 4)) hK hψ t w r
  have h2 := h1.clm_apply (hasDerivAt_const r ξ)
  convert h2 using 1
  simp

end ChaosF.Proofs
