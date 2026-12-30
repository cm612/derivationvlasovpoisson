module

public import RieszChaos.ProofsB.VarSup.ActiveLine
public import RieszChaos.ProofsB.VarSup.ScoreTransport

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

set_option maxHeartbeats 100000 in
private theorem score_transport_of_base_eq {α κ L H E S Q r : ℝ}
    {q u : ℝ → ℝ → Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hα : 2 < α ∧ α < 3) (hκ : 0 < κ + 1) (h : VarSupScoreLine α κ H S Q r q u)
    (hq : q 0 = f) (hf : VarSupLocal α κ L H E S f)
    (U : LinearisedPropagatorData α κ f) (v : Lp ℝ 2 (vlasovMeasure f 0))
    (hv : (v : Phase → ℝ) =ᵐ[vlasovMeasure f 0] u 0 0) :
    ∀ t ∈ profileTimeInterval κ, (U.Ufam t 0 v : Phase → ℝ) =ᵐ[vlasovMeasure f 0]
      fun z => u 0 t (U.Φ t 0 z) := by
  subst f
  exact varSup_score_transport hα hκ h hf U v hv

set_option maxHeartbeats 150000 in
/-- The initial and evolved Fisher matrices are the Gram matrices of the centred grid bumps
and their linearised evolutions in the initial measure. -/
theorem varSup_active_gram {α κ L H E S c F D a : ℝ} {d : VarSupDirections} {m : ℕ}
    {g : ParameterSpace (varSupDim m) → ℝ → Phase → ℝ}
    (hα : 2 < α ∧ α < 3) (hκ : 0 < κ + 1) (h : VarSupActiveFamily α κ L H E S c F D d m a g)
    (ha : 0 < a) (hD : 0 ≤ D) (hH : 0 ≤ H) (hS : 0 ≤ S)
    {η : ParameterSpace (varSupDim m)} (hη : η ∈ doubledParameterBox a (varSupDim m))
    [IsProbabilityMeasure (vlasovMeasure (g η) 0)] (U : LinearisedPropagatorData α κ (g η))
    {t : ℝ} (ht : t ∈ profileTimeInterval κ) :
    let v := varSupGridLp (vlasovMeasure (g η) 0) m
    fisherMatrix (fun ξ => g ξ 0) a η = varSupGram v ∧
      fisherMatrix (fun ξ => g ξ t) a η = varSupGram (fun i => U.Ufam t 0 (v i)) := by
  let μ := vlasovMeasure (g η) 0
  let v := varSupGridLp μ m
  have h0 : (0 : ℝ) ∈ profileTimeInterval κ := ⟨le_rfl, hκ.le⟩
  have hBig : η ∈ doubledParameterBox (2 * a) (varSupDim m) :=
    interior_subset (varSup_smaller_box_interior (by linarith : a < 2 * a) _ hη)
  have hf := h.phys η hBig
  have hMeas (s : ℝ) (hs : s ∈ profileTimeInterval κ) : Measurable (g η s) :=
    (hf.smooth s hs).continuous.measurable
  refine ⟨varSup_initial_gram_density (f := g η) (fun ξ => g ξ 0) a η
    (hMeas 0 h0) (hf.ctrl.pos 0 h0) rfl (h.initial η hη), ?_⟩
  have hScore (i : Fin (varSupDim m)) :
      Measurable (fun z => fisherScore (fun ξ => g ξ t) a η z i) ∧
      (U.Ufam t 0 (v i) : Phase → ℝ) =ᵐ[μ]
        fun z => fisherScore (fun ξ => g ξ t) a η (U.Φ t 0 z) i := by
    obtain ⟨r, q, u, hLine, hq, hu⟩ := varSup_active_line h ha hD hH hS hη i
    have hInit : (v i : Phase → ℝ) =ᵐ[μ] u 0 0 := by
      filter_upwards [varSup_bump_coe μ m (varSupSite m i)] with z hz
      change (v i : Phase → ℝ) z = _ at hz
      rw [hz, hu 0 h0 z, h.initial η hη i z,
        varSup_density_integral (fun w => (hf.ctrl.pos 0 h0 w).le) (hMeas 0 h0)]
      simp only [smul_eq_mul, mul_comm]
    refine ⟨?_, ?_⟩
    · rw [← funext (hu t ht)]
      exact (hLine.meas hLine.zero ht).2
    · filter_upwards [score_transport_of_base_eq hα hκ hLine hq hf.ctrl U (v i) hInit t ht] with z hz
      exact hz.trans (hu t ht (U.Φ t 0 z))
  exact varSup_time_gram U ht (hMeas t ht) (hf.ctrl.pos t ht) (fun ξ => g ξ t) a η rfl
    (fun i => (hScore i).1) (fun i => U.Ufam t 0 (v i)) (fun i => (hScore i).2)

end RieszChaos.ProofsB
