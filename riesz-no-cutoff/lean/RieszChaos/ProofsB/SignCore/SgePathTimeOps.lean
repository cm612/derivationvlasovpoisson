module

public import RieszChaos.ProofsB.SignCore.SgePathTimePair
public import RieszChaos.ProofsB.SignCore.SgePathKickDefs

@[expose] public section
open Set MeasureTheory
open scoped ContDiff Interval

namespace RieszChaos.ProofsB

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem SgePathTimeJets.smul {P : E → ℝ → F} {u : ℝ} {m : ℕ} {B : ℕ → ℝ}
    (h : SgePathTimeJets P m u B) (c : ℝ) :
    SgePathTimeJets (fun x r => c • P x r) m u (fun k => |c| * B k) := by
  refine ⟨fun r hr => (h.smooth r hr).const_smul c, ?_, ?_⟩
  · intro j hj x
    refine ((h.time j hj x).const_smul c).congr ?_
    intro r hr
    exact iteratedFDeriv_const_smul_apply' ((h.smooth r hr).of_le (by exact_mod_cast hj)).contDiffAt
  · intro j hj r hr x
    rw [iteratedFDeriv_const_smul_apply' ((h.smooth r hr).of_le (by exact_mod_cast hj)).contDiffAt,
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.bound j hj r hr x) (abs_nonneg _)

theorem SgePathTimeJets.prod {P : E → ℝ → F} {Q : E → ℝ → G}
    {u : ℝ} {m : ℕ} {B C : ℕ → ℝ} (h : SgePathTimeJets P m u B) (h' : SgePathTimeJets Q m u C) :
    SgePathTimeJets (fun x r => (P x r, Q x r)) m u (fun k => max (B k) (C k)) := by
  refine ⟨fun r hr => (h.smooth r hr).prodMk (h'.smooth r hr), ?_, ?_⟩
  · intro j hj x
    have hprod := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => E) F G).continuous
    refine (hprod.comp_continuousOn ((h.time j hj x).prodMk (h'.time j hj x))).congr ?_
    intro r hr
    exact iteratedFDeriv_prodMk (h.smooth r hr).contDiffAt (h'.smooth r hr).contDiffAt
      (by exact_mod_cast hj)
  · intro j hj r hr x
    rw [iteratedFDeriv_prodMk (h.smooth r hr).contDiffAt (h'.smooth r hr).contDiffAt (by exact_mod_cast hj),
      ContinuousMultilinearMap.opNorm_prod]
    exact max_le_max (h.bound j hj r hr x) (h'.bound j hj r hr x)

/-- The force contribution has bounded time jets at all offsets. -/
theorem sge_path_kick_jets {P : E → ℝ → Pos} {b h u : ℝ} {m : ℕ} {B : ℕ → ℝ}
    (hu : 0 ≤ u) (hB : ∀ j ≤ m, 0 ≤ B j) (hP : SgePathTimeJets P m u B) :
    SgePathTimeJets (fun x r => sgePathKick b h r (P x)) m u
      (fun j => max (|b⁻¹| * (B j * u * u)) (|h/b| * (B j * u))) := by
  have h₁ := sge_path_timeJets_primitive hu hB hP
  have h₂ := sge_path_timeJets_primitive hu (fun j hj => mul_nonneg (hB j hj) hu) h₁
  exact (h₂.smul b⁻¹).prod (h₁.smul (h/b))

#print axioms SgePathTimeJets.smul
#print axioms SgePathTimeJets.prod
#print axioms sge_path_kick_jets

end RieszChaos.ProofsB
