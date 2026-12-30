module

public import RieszChaos.ProofsB.S5.Counterexample.CounterexampleFinal
public import RieszChaos.ProofsB.StrongProfile.Dilation.SPDilationCore
public import RieszChaos.ProofsB.S5.Base.S5IndependentBase

/-!
# Dilations of translated-Gaussian Riesz--Vlasov flows

Phase-space dilation, its continuous linear maps, the transformed Vlasov
field and the transformed global characteristic flow.  These are the
scaling ingredients for the upper-corner `hTs` counterexample.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace NNReal Real BigOperators ContDiff

namespace RieszChaos

open RieszChaos.I1 RieszChaos.ProofsB RieszChaos.ProofsB.S10 S5Counterexample

/-! ## Auxiliary change of variables -/

lemma integral_comp_smul_sub_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Pos → F) {μ : ℝ} (hμ : 0 < μ) (a : Pos) :
    (∫ y : Pos, h (μ • y - a)) = (μ ^ 3)⁻¹ • (∫ w : Pos, h w) := by
  let b : Pos := μ⁻¹ • a
  have hμb : μ • b = a := by
    dsimp [b]
    rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  have hfun : (fun y : Pos => h (μ • y - a)) =
      fun y => (fun z : Pos => h (μ • z)) (y - b) := by
    funext y
    rw [← hμb, ← smul_sub]
  rw [hfun]
  rw [MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun z : Pos => h (μ • z)) b]
  rw [MeasureTheory.Measure.integral_comp_smul (volume : Measure Pos) h μ]
  have hfin : Module.finrank ℝ Pos = 3 := by simp [Pos]
  rw [hfin]
  have hpos : (0 : ℝ) < μ ^ 3 := pow_pos hμ 3
  rw [abs_of_pos (inv_pos.mpr hpos)]

/-! ## Field of the dilated translated Gaussian -/

lemma rieszField_spDil_gaussFlowDensity {α μ : ℝ} (hμ : 0 < μ) (c : Pos) (t : ℝ) (x : Pos) :
    rieszField α (spDil α μ (gaussFlowDensity c)) t x =
      (μ ^ α) • gaussField α (μ • x - (spDilT α μ * t) • c) := by
  let C : ℝ := spDilA α μ * (spDilV α μ ^ 3)⁻¹
  let a : Pos := (spDilT α μ * t) • c
  have hdens : ∀ y : Pos,
      spatialDensity (spDil α μ (gaussFlowDensity c)) t y =
        C * gaussPos (μ • y - a) := by
    intro y
    rw [spatialDensity_spDil hμ]
    simp [C, a, spatialDensity_gaussFlowDensity]
  change (∫ y : Pos, spatialDensity (spDil α μ (gaussFlowDensity c)) t y •
      rieszKernel α (x - y)) = _
  simp_rw [hdens]
  have hsplit : ∀ y : Pos,
      (C * gaussPos (μ • y - a)) • rieszKernel α (x - y) =
        (C * μ ^ α) • (gaussPos (μ • y - a) • rieszKernel α (μ • x - μ • y)) := by
    intro y
    rw [rieszKernel_spatial_dil hμ x y, smul_smul, smul_smul]
    congr 1
    ring
  simp_rw [hsplit]
  rw [MeasureTheory.integral_smul]
  have hinner_int : (∫ y : Pos, gaussPos (μ • y - a) • rieszKernel α (μ • x - μ • y))
      = (μ ^ 3)⁻¹ • gaussField α (μ • x - a) := by
    have hinner : (fun y : Pos => gaussPos (μ • y - a) • rieszKernel α (μ • x - μ • y)) =
        fun y : Pos => (fun w : Pos => gaussPos w • rieszKernel α ((μ • x - a) - w)) (μ • y - a) := by
      funext y
      have hsub : μ • x - μ • y = (μ • x - a) - (μ • y - a) := by abel
      rw [hsub]
    rw [hinner]
    rw [integral_comp_smul_sub_pos (fun w : Pos => gaussPos w • rieszKernel α ((μ • x - a) - w)) hμ a]
    rfl
  rw [hinner_int]
  have hcoef : (C * μ ^ α) * (μ ^ 3)⁻¹ = μ ^ α := by
    have h3 : ((μ : ℝ) ^ 3)⁻¹ = μ ^ (-(3 : ℝ)) := by
      calc ((μ : ℝ) ^ 3)⁻¹ = (μ ^ ((3 : ℕ) : ℝ))⁻¹ := by rw [Real.rpow_natCast]
        _ = μ ^ (-(3 : ℝ)) := (Real.rpow_neg hμ.le (3 : ℝ)).symm
    rw [h3]
    have hα3 : μ ^ α * μ ^ (-(3 : ℝ)) = μ ^ (α - 3) := by
      rw [← Real.rpow_add hμ, show α + -(3 : ℝ) = α - 3 by ring]
    calc (C * μ ^ α) * μ ^ (-(3 : ℝ)) = C * (μ ^ α * μ ^ (-(3 : ℝ))) := by ring
      _ = C * μ ^ (α - 3) := by rw [hα3]
      _ = μ ^ α := spDilA_mul_field_mass hμ
  calc (C * μ ^ α) • ((μ ^ 3)⁻¹ • gaussField α (μ • x - a))
      = ((C * μ ^ α) * (μ ^ 3)⁻¹) • gaussField α (μ • x - a) := by rw [smul_smul]
    _ = μ ^ α • gaussField α (μ • x - a) := by rw [hcoef]

/-! ## Dilations of phase space -/

noncomputable def dilCLM (μ ν : ℝ) : Phase →L[ℝ] Phase :=
  ((μ : ℝ) • ContinuousLinearMap.fst ℝ Pos Pos).prod
    ((ν : ℝ) • ContinuousLinearMap.snd ℝ Pos Pos)

@[simp] lemma dilCLM_apply (μ ν : ℝ) (z : Phase) :
    dilCLM μ ν z = (μ • position z, ν • velocity z) := rfl

lemma dilCLM_inv_comp {μ ν : ℝ} (hμ : μ ≠ 0) (hν : ν ≠ 0) (z : Phase) :
    dilCLM μ⁻¹ ν⁻¹ (dilCLM μ ν z) = z := by
  ext
  · simp [dilCLM, smul_smul, inv_mul_cancel₀ hμ]
  · simp [dilCLM, smul_smul, inv_mul_cancel₀ hν]

lemma vlasovField_spDil_eq {α μ : ℝ} (hμ : 0 < μ) (c : Pos) (t : ℝ) (z : Phase) :
    dilCLM μ⁻¹ (spDilV α μ)⁻¹
        (spDilT α μ • vlasovField α (gaussFlowDensity c)
          (spDilT α μ * t) z) =
      vlasovField α (spDil α μ (gaussFlowDensity c)) t
        (dilCLM μ⁻¹ (spDilV α μ)⁻¹ z) := by
  let nu : ℝ := spDilV α μ
  let lam : ℝ := spDilT α μ
  have hnupos : 0 < nu := spDilV_pos hμ
  have hlampos : 0 < lam := spDilT_pos hμ
  have h1 : μ⁻¹ * lam = nu⁻¹ := by
    have hlamν : lam * nu = μ := spDilT_mul_spDilV hμ
    rw [← hlamν]
    field_simp [hlampos.ne', hnupos.ne']
  have h2 : nu⁻¹ * lam = μ ^ α := by
    have hνlam : nu * μ ^ α = lam := spDilV_mul_rpow hμ
    rw [← hνlam]
    field_simp [hnupos.ne']
  have hpos : μ • (μ⁻¹ • position z) = position z := by
    rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  apply Prod.ext
  · simp [dilCLM, vlasovField, position, velocity, smul_smul, h1, nu, lam]
  · simp only [dilCLM_apply, vlasovField, position, velocity, Prod.smul_fst, Prod.smul_snd,
      smul_smul]
    change ((spDilV α μ)⁻¹ * spDilT α μ) •
        rieszField α (gaussFlowDensity c) (spDilT α μ * t) (position z) =
      rieszField α (spDil α μ (gaussFlowDensity c)) t (μ⁻¹ • position z)
    rw [rieszField_spDil_gaussFlowDensity hμ c t (μ⁻¹ • position z)]
    simp only [hpos]
    rw [← rieszField_gaussFlowDensity α c (spDilT α μ * t) (position z)]
    have h2' : (spDilV α μ)⁻¹ * spDilT α μ = μ ^ α := by
      simpa [nu, lam] using h2
    rw [h2']

/-! ## The dilated flow -/

lemma dilCLM_comp_inv {μ ν : ℝ} (hμ : μ ≠ 0) (hν : ν ≠ 0) (z : Phase) :
    dilCLM μ ν (dilCLM μ⁻¹ ν⁻¹ z) = z := by
  ext
  · simp [dilCLM, smul_smul, mul_inv_cancel₀ hμ]
  · simp [dilCLM, smul_smul, mul_inv_cancel₀ hν]

noncomputable def dilFlow (α μ : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (t s : ℝ) (z : Phase) : Phase :=
  dilCLM μ⁻¹ (spDilV α μ)⁻¹
    (Φ (spDilT α μ * t) (spDilT α μ * s) (dilCLM μ (spDilV α μ) z))

lemma dilFlow_self {α μ : ℝ} (hμ : 0 < μ) {Φ : ℝ → ℝ → Phase → Phase}
    (hself : ∀ t : ℝ, ∀ x : Phase, Φ t t x = x) (s : ℝ) (z : Phase) :
    dilFlow α μ Φ s s z = z := by
  unfold dilFlow
  rw [hself]
  exact dilCLM_inv_comp hμ.ne' (spDilV_pos hμ).ne' z

lemma dilFlow_comp {α μ : ℝ} (hμ : 0 < μ) {Φ : ℝ → ℝ → Phase → Phase}
    (hcomp : ∀ r s t : ℝ, ∀ x : Phase, Φ r t x = Φ r s (Φ s t x))
    (r s t : ℝ) (x : Phase) :
    dilFlow α μ Φ r t x = dilFlow α μ Φ r s (dilFlow α μ Φ s t x) := by
  unfold dilFlow
  have hinv : ∀ y : Phase,
      dilCLM μ (spDilV α μ) (dilCLM μ⁻¹ (spDilV α μ)⁻¹ y) = y :=
    fun y => dilCLM_comp_inv hμ.ne' (spDilV_pos hμ).ne' y
  rw [hinv]
  rw [← hcomp (spDilT α μ * r) (spDilT α μ * s) (spDilT α μ * t)
    (dilCLM μ (spDilV α μ) x)]

lemma dilFlow_deriv {α μ : ℝ} (hμ : 0 < μ) (c : Pos)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦflow : CoulombCutoff.IsTimeDepFlow
      (fun t z => vlasovField α (gaussFlowDensity c) t z) Φ)
    (t s : ℝ) (z : Phase) :
    HasDerivAt (fun r : ℝ => dilFlow α μ Φ r s z)
      (vlasovField α (spDil α μ (gaussFlowDensity c)) t
        (dilFlow α μ Φ t s z)) t := by
  let nu : ℝ := spDilV α μ
  let lam : ℝ := spDilT α μ
  let y : Phase := Φ (lam * t) (lam * s) (dilCLM μ nu z)
  have hder0 : HasDerivAt (fun r : ℝ => Φ r (lam * s) (dilCLM μ nu z))
      (vlasovField α (gaussFlowDensity c) (lam * t) y) (lam * t) := by
    simpa [y, nu, lam] using hΦflow.deriv (lam * s) (dilCLM μ nu z) (lam * t)
  have hscale : HasDerivAt (fun r : ℝ => lam * r) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  have hyder : HasDerivAt
      (fun r : ℝ => Φ (lam * r) (lam * s) (dilCLM μ nu z))
      (lam • vlasovField α (gaussFlowDensity c) (lam * t) y) t := by
    have h := hder0.scomp t hscale
    simpa [Function.comp_def, y, lam] using h
  have hlin : HasFDerivAt (dilCLM μ⁻¹ nu⁻¹) (dilCLM μ⁻¹ nu⁻¹) y :=
    ContinuousLinearMap.hasFDerivAt _
  have hL := hlin.comp_hasDerivAt t hyder
  have hval := vlasovField_spDil_eq (α := α) hμ c t y
  have hL' : HasDerivAt (fun r : ℝ => dilCLM μ⁻¹ nu⁻¹
      (Φ (lam * r) (lam * s) (dilCLM μ nu z)))
      ((dilCLM μ⁻¹ nu⁻¹)
        (lam • vlasovField α (gaussFlowDensity c) (lam * t) y)) t := by
    simpa [Function.comp_def] using hL
  have hfun : (fun r : ℝ => dilCLM μ⁻¹ nu⁻¹
      (Φ (lam * r) (lam * s) (dilCLM μ nu z))) =
      fun r : ℝ => dilFlow α μ Φ r s z := by
    funext r
    simp [dilFlow, nu, lam]
  rw [hfun] at hL'
  have hderiv' : (dilCLM μ⁻¹ nu⁻¹)
      (lam • vlasovField α (gaussFlowDensity c) (lam * t) y) =
      vlasovField α (spDil α μ (gaussFlowDensity c)) t
        (dilFlow α μ Φ t s z) := by
    have h := vlasovField_spDil_eq (α := α) hμ c t y
    simpa [nu, lam, y, dilFlow] using h
  rwa [hderiv'] at hL'

noncomputable def dilMapCLM (α μ : ℝ) : (ℝ × Phase) →L[ℝ] (ℝ × Phase) :=
  ((spDilT α μ) • ContinuousLinearMap.fst ℝ ℝ Phase).prod
    ((dilCLM μ (spDilV α μ)).comp (ContinuousLinearMap.snd ℝ ℝ Phase))

lemma dilMapCLM_apply (α μ : ℝ) (p : ℝ × Phase) :
    dilMapCLM α μ p = (spDilT α μ * p.1, dilCLM μ (spDilV α μ) p.2) := by
  simp [dilMapCLM, dilCLM]

lemma dilFlow_contDiff_final {α μ : ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hcont : ∀ σ : ℝ, ContDiff ℝ 1 (fun p : ℝ × Phase => Φ p.1 σ p.2))
    (s : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × Phase => dilFlow α μ Φ p.1 s p.2) := by
  let A : (ℝ × Phase) →L[ℝ] (ℝ × Phase) := dilMapCLM α μ
  have h1 : ContDiff ℝ 1 (fun p : ℝ × Phase => Φ p.1 (spDilT α μ * s) p.2) :=
    hcont (spDilT α μ * s)
  have h2 : ContDiff ℝ 1 (fun p : ℝ × Phase =>
      Φ (A p).1 (spDilT α μ * s) (A p).2) := h1.comp A.contDiff
  have h3 := (dilCLM μ⁻¹ (spDilV α μ)⁻¹).contDiff.comp h2
  convert h3 using 1
  funext p
  simp [dilFlow, A, dilMapCLM, dilCLM]

lemma dilFlow_contDiff_initial {α μ : ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hcont : ∀ σ : ℝ, ContDiff ℝ 1 (fun p : ℝ × Phase => Φ σ p.1 p.2))
    (s : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × Phase => dilFlow α μ Φ s p.1 p.2) := by
  let A : (ℝ × Phase) →L[ℝ] (ℝ × Phase) := dilMapCLM α μ
  have h1 : ContDiff ℝ 1 (fun p : ℝ × Phase =>
      Φ (spDilT α μ * s) p.1 p.2) := hcont (spDilT α μ * s)
  have h2 : ContDiff ℝ 1 (fun p : ℝ × Phase =>
      Φ (spDilT α μ * s) (A p).1 (A p).2) := h1.comp A.contDiff
  have h3 := (dilCLM μ⁻¹ (spDilV α μ)⁻¹).contDiff.comp h2
  convert h3 using 1
  funext p
  simp [dilFlow, A, dilMapCLM, dilCLM]



end RieszChaos
