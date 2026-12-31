module
public import RieszChaos.ProofsB.SignCore.SgePathPrimitive
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- Path regularity sufficient to compose with a bounded smooth force.
Zeroth-order path values may grow with the initial marks. -/
structure SgePathTimeReg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → ℝ → F) (m : ℕ) (u R : ℝ) : Prop where
  smooth : ∀ r ∈ Icc 0 u, ContDiff ℝ (m : ℕ∞) (fun y => P y r)
  time : ∀ j ≤ m, ∀ y : E, ContinuousOn
    (fun r => iteratedFDeriv ℝ j (fun y' => P y' r) y) (Icc 0 u)
  bound : ∀ j, 1 ≤ j → j ≤ m → ∀ r ∈ Icc 0 u, ∀ y : E,
    ‖iteratedFDeriv ℝ j (fun y' => P y' r) y‖ ≤ R ^ j

theorem SgePathTimeReg.fixedMark {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : E → ℝ → F} {m : ℕ} {u R : ℝ}
    (hP : SgePathTimeReg P m u R) (x : E) : ContinuousOn (P x) (Icc 0 u) := by
  have hc := (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn
    (hP.time 0 (Nat.zero_le _) x)
  refine hc.congr (fun r _ => ?_)
  change P x r = (continuousMultilinearCurryFin0 ℝ E F)
    (iteratedFDeriv ℝ 0 (fun y => P y r) x)
  rw [iteratedFDeriv_zero_eq_comp]
  simp

/-- Composition with a smooth force whose derivatives, including order zero,
are globally bounded. Only positive derivatives of the input path need bounds. -/
theorem sge_path_time_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : E → ℝ → F} {m : ℕ} {u R K : ℝ} (hP : SgePathTimeReg P m u R)
    {g : F → G} (hg : ContDiff ℝ (m : ℕ∞) g)
    (hK : ∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ K) :
    SgePathTimeJets (fun y r => g (P y r)) m u (fun j => j.factorial * K * R^j) := by
  refine ⟨fun r hr => hg.comp (hP.smooth r hr), ?_, ?_⟩
  · intro j hj x
    have H (p : OrderedFinpartition j) : ContinuousOn
        (fun r => p.compAlongOrderedFinpartition (iteratedFDeriv ℝ p.length g (P x r))
          (fun i => iteratedFDeriv ℝ (p.partSize i) (fun y => P y r) x)) (Icc 0 u) := by
      have hgo := hg.continuous_iteratedFDeriv (m := p.length)
        (by exact_mod_cast p.length_le.trans hj)
      have ho := hgo.comp_continuousOn (hP.fixedMark x)
      have hi : ContinuousOn
          (fun r => fun i : Fin p.length => iteratedFDeriv ℝ (p.partSize i) (fun y => P y r) x)
          (Icc 0 u) :=
        continuousOn_pi.mpr (fun i => hP.time (p.partSize i) ((p.partSize_le i).trans hj) x)
      have hL := (p.compAlongOrderedFinpartitionL ℝ E F G).continuous.comp_continuousOn ho
      simpa only [Function.comp_apply, OrderedFinpartition.compAlongOrderedFinpartitionL_apply] using hL.eval hi
    refine (continuousOn_finsetSum Finset.univ (fun p _ => H p)).congr ?_
    intro r hr
    change iteratedFDeriv ℝ j (g ∘ fun y => P y r) x = _
    rw [iteratedFDeriv_comp hg.contDiffAt (hP.smooth r hr).contDiffAt (by exact_mod_cast hj)]
    rfl
  · intro j hj r hr x
    exact norm_iteratedFDeriv_comp_le hg (hP.smooth r hr) (by exact_mod_cast hj) x
      (fun k hk => hK k (hk.trans hj) _) (fun k hk hkj => hP.bound k hk (hkj.trans hj) r hr x)

#print axioms SgePathTimeReg.fixedMark
#print axioms sge_path_time_comp

end RieszChaos.ProofsB
