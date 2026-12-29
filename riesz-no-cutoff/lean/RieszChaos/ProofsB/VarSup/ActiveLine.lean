module

public import RieszChaos.ProofsB.VarSup.ActiveFamily
public import RieszChaos.ProofsB.VarSup.ScoreRestrict
public import RieszChaos.ProofsB.VarSup.ScoreDirection

@[expose] public section

open Set

namespace RieszChaos.ProofsB

set_option maxHeartbeats 150000 in
/-- Restrict the active family to a coordinate line through the parameter point and identify
its initial line score with the corresponding Fisher score at every profile time. -/
theorem varSup_regular_line {α κ L H E S c F D a : ℝ} {d : VarSupDirections} {m : ℕ}
    {g : ParameterSpace (varSupDim m) → ℝ → Phase → ℝ}
    (phys : ∀ η ∈ doubledParameterBox (2*a) _, VarSupPhysical α κ L H E S c F d (g η))
    (vel : ∀ t ∈ profileTimeInterval κ, ∀ z, ContinuousOn
      (fun η => velocityScore (g η) t z) (doubledParameterBox (2*a) _))
    (jets : ∀ t ∈ profileTimeInterval κ, VarSupLogJets (fun η => g η t) (2*a) (D*(m:ℝ)^9))
    (ha : 0 < a) (hD : 0 ≤ D) (hH : 0 ≤ H) (hS : 0 ≤ S)
    {η : ParameterSpace (varSupDim m)} (hη : η ∈ doubledParameterBox a (varSupDim m))
    (i : Fin (varSupDim m)) :
    ∃ r : ℝ, ∃ q u : ℝ → ℝ → Phase → ℝ,
      VarSupScoreLine α κ H S (D * (m : ℝ)^9) r q u ∧ q 0 = g η ∧
        ∀ t ∈ profileTimeInterval κ, ∀ z, u 0 t z = fisherScore (fun ξ => g ξ t) a η z i := by
  let v := EuclideanSpace.single i (1 : ℝ)
  let q (b : ℝ) := g (η + b • v)
  let u (b t : ℝ) (z : Phase) :=
    fderiv ℝ (fun ξ => Real.log (g ξ t z)) (η + b • v) v
  have ha' : 0 < 2 * a := by positivity
  have hlt : a < 2 * a := by linarith
  have hQ : 0 ≤ D * (m : ℝ)^9 := by positivity
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  obtain ⟨r, hr, hLine⟩ := varSup_parameter_line ha hlt hη v
  have hIn (b : ℝ) (hb : b ∈ Ioo (-r) r) :
      η + b • v ∈ doubledParameterBox (2 * a) (varSupDim m) :=
    interior_subset (hLine b (Ioo_subset_Icc_self hb))
  have hPhys (b : ℝ) (hb : b ∈ Ioo (-r) r) := phys _ (hIn b hb)
  have hq0 : q 0 = g η := by simp [q]
  refine ⟨r, q, u, ?_, hq0, ?_⟩
  · refine {
      hr := hr
      hH := hH
      hS := hS
      hQ := hQ
      classical := fun b hb => (hPhys b hb).classical
      pos := fun b hb => (hPhys b hb).ctrl.pos
      mass := fun b hb => (hPhys b hb).mass
      decay := fun b hb => (hPhys b hb).ctrl.decay
      score := fun b hb => (hPhys b hb).ctrl.score
      scorec := fun b hb => (hPhys b hb).ctrl.scorec
      fieldc := fun b hb => (hPhys b hb).ctrl.fieldc
      vel := ?_
      deriv := ?_
      bound := ?_
      cont := ?_ }
    · intro t ht z
      have hPath : Continuous (fun b : ℝ => η + b • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact ((vel t ht z).comp hPath.continuousOn hIn).continuousAt
        (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr, hr⟩))
    · intro b hb t ht z
      exact (varSup_log_direction ha' hQ (jets t ht) η v hr hLine z).1 b (Ioo_subset_Icc_self hb)
    · intro b hb t ht z
      obtain ⟨hDeriv, hBound⟩ := varSup_log_direction ha' hQ (jets t ht) η v hr hLine z
      have hmem := Ioo_subset_Icc_self hb
      simpa only [(hDeriv b hmem).deriv, hv, mul_one] using hBound b hmem
    · intro b hb
      let ξ := η + b • v
      let line (s : ℝ) := ξ + s • v
      have hPath : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
      have hOpen : IsOpen (line ⁻¹' interior (doubledParameterBox (2 * a) (varSupDim m))) :=
        isOpen_interior.preimage hPath
      have hZero : (0 : ℝ) ∈ line ⁻¹' interior (doubledParameterBox (2 * a) (varSupDim m)) := by
        simpa [line, ξ] using hLine b (Ioo_subset_Icc_self hb)
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hZero)
      have hSeg (s : ℝ) (hs : s ∈ Icc (-(ε / 2)) (ε / 2)) :
          ξ + s • v ∈ interior (doubledParameterBox (2 * a) (varSupDim m)) := by
        apply hBall
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact (abs_le.mpr hs).trans_lt (by linarith)
      have hc (p : ParameterSpace (varSupDim m)) (hp : p ∈ doubledParameterBox (2 * a) _) :
          Continuous (fun x : (profileTimeInterval κ) × Phase => g p x.1 x.2) :=
        (phys p hp).classical.contDiffOn.continuousOn.comp_continuous
          ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
          (fun x => ⟨x.1.property, mem_univ _⟩)
      have hCont := varSup_directional_score_continuous ha' hQ g ξ v (by positivity : 0 < ε / 2)
        hSeg (fun p hp => (phys p hp).ctrl.pos) hc jets
      rw [continuousOn_iff_continuous_domRestrict]
      exact hCont.comp (((continuous_fst.comp continuous_subtypeVal).subtype_mk
        (fun x : profileTimeInterval κ ×ˢ (univ : Set Phase) => x.property.1)).prodMk
          (continuous_snd.comp continuous_subtypeVal))
  · intro t ht z
    simpa only [u, zero_smul, add_zero] using
      (varSup_fisher_score_ordinary ha hlt (jets t ht) hη z i).symm

set_option maxHeartbeats 150000 in
/-- Restrict the active family to a coordinate line through the parameter point and identify
its initial line score with the corresponding Fisher score at every profile time. -/
theorem varSup_active_line {α κ L H E S c F D a : ℝ} {d : VarSupDirections} {m : ℕ}
    {g : ParameterSpace (varSupDim m) → ℝ → Phase → ℝ}
    (h : VarSupActiveFamily α κ L H E S c F D d m a g)
    (ha : 0 < a) (hD : 0 ≤ D) (hH : 0 ≤ H) (hS : 0 ≤ S)
    {η : ParameterSpace (varSupDim m)} (hη : η ∈ doubledParameterBox a (varSupDim m))
    (i : Fin (varSupDim m)) :
    ∃ r : ℝ, ∃ q u : ℝ → ℝ → Phase → ℝ,
      VarSupScoreLine α κ H S (D * (m : ℝ)^9) r q u ∧ q 0 = g η ∧
        ∀ t ∈ profileTimeInterval κ, ∀ z, u 0 t z = fisherScore (fun ξ => g ξ t) a η z i :=
  varSup_regular_line h.phys h.vel h.jets ha hD hH hS hη i

end RieszChaos.ProofsB
