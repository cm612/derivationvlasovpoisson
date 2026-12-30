module

public import RieszChaos.ProofsB.VarSup.PicardSelection
public import RieszChaos.ProofsB.VarSup.PicardPhysicalBounds
public import RieszChaos.ProofsB.VarSup.PicardWideMeas
public import RieszChaos.ProofsB.VarSup.ActiveInformation
public import RieszChaos.ProofsB.VarSup.PicardContinuity

/-! # The selected profiles satisfy the uniform slice hypotheses -/

@[expose] public section

namespace RieszChaos.ProofsB.VarSupPicard

open Set Function

theorem Selection.slices {α D : ℝ} (s : Selection α D) :
    VarSupSlices α (s.T - 1) (s.K * s.d.L) (s.W 0 8) s.R (2 * s.d.L) s.c (s.A + 1)
      s.J D s.d s.j₀ s.f := by
  refine ⟨s.initial, ?_⟩
  intro j hj p hp
  dsimp only
  let B := doubledParameterBox (2 * varSupAmplitude D j) (varSupEll j)
  let f := fun η : ParameterSpace (varSupEll j) => s.f (update p j η)
  have hwide (η : ParameterSpace (varSupEll j)) (hη : η ∈ B) :
      VarSupWide D (update p j η) := varSup_update_wide hp j hη
  have hphys (η : ParameterSpace (varSupEll j)) (hη : η ∈ B) :=
    (s.est _ (hwide η hη)).physical s.hT s.hK s.hA s.hW s.small
  obtain ⟨g, ψ, hg, hjets⟩ := s.block j hj p (varSup_prior_wide hp)
  have htime : profileTimeInterval (s.T - 1) = Icc 0 s.T := by
    unfold profileTimeInterval
    rw [sub_add_cancel]
  have heq (t : ℝ) (ht : t ∈ profileTimeInterval (s.T - 1))
      (η : ParameterSpace (varSupEll j)) (hη : η ∈ B) : f η t = g η t := by
    funext z
    have hclose := s.compare (update p j η) (hwide η hη) _ (g η) (ψ η) (hg η hη)
      0 le_rfl (fun _ => by simp) t (htime ▸ ht) z
    have hlog : Real.log (f η t z) = Real.log (g η t z) := by
      change |Real.log (f η t z) - Real.log (g η t z)| ≤ 2 * 0 at hclose
      have h := abs_le.mp hclose
      linarith
    calc
      f η t z = Real.exp (Real.log (f η t z)) :=
        (Real.exp_log ((s.est _ (hwide η hη)).pos t z)).symm
      _ = g η t z := by rw [hlog, Real.exp_log ((hg η hη).pos t z)]
  have hjet (t : ℝ) (ht : t ∈ profileTimeInterval (s.T - 1)) :
      VarSupLogJets (fun η => f η t) (2 * varSupAmplitude D j) (s.J * ((2 ^ j : ℕ) : ℝ) ^ 9) := by
    intro z
    obtain ⟨hc, hd⟩ := hjets t (htime ▸ ht) z
    have hEqLog : EqOn (fun η => Real.log (f η t z)) (fun η => Real.log (g η t z)) B :=
      fun η hη => congrArg (fun F : Phase → ℝ => Real.log (F z)) (heq t ht η hη)
    refine ⟨hc.congr hEqLog, fun n hn hn3 η hη => ?_⟩
    rw [iteratedFDerivWithin_congr hEqLog hη n]
    exact hd n hn hn3 η hη
  refine ⟨hphys, ?_, hjet⟩
  intro t ht z
  refine varSup_velocity_param_continuous (A := s.W 2 0) (g := f)
    (fun η hη => (s.est _ (hwide η hη)).pos t)
    (fun η hη => ((s.est _ (hwide η hη)).smooth t).of_le (by norm_num))
    (fun η hη y => ?_) (hjet t ht) z
  simpa only [pow_zero, one_mul] using (s.est _ (hwide η hη)).decay 2 (by omega) 0 t y

end RieszChaos.ProofsB.VarSupPicard
