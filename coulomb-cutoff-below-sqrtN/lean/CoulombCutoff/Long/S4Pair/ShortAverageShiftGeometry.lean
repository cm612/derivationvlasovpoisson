module

public import CoulombCutoff.Long.S4Pair.Defs
public import CoulombCutoff.Long.S3Shift.InverseAux
public import CoulombCutoff.Long.S2Law.ParametersAux

/-! Transfer the shifted occupation and the short characteristic visit. -/

@[expose] public section

namespace CoulombCutoff

open Set MeasureTheory

/-- Occupation persists at every close shifted mark, not only on the
nonmeasurable good-image witness used for the probability estimate. -/
theorem shortAvg_shifted_occupation {N : ℕ} (e : PairEnv)
    (hβ : e.β ≤ 14/25) (hN : 1 ≤ N)
    {Cb cc c₁ T t C₁ C₂ : ℝ} {tl : ℝ → Config N → Config N}
    (htl : e.IsShiftMap Cb cc c₁ T N tl) (ht : t ∈ Icc (0 : ℝ) T)
    (Z : Config N) (hocc : OccupationCondition e.β C₁ C₂ Z)
    (hnear : ∀ i, ‖tl t Z i - Z i‖ ≤ etaScale e.β N) :
    OccupationCondition e.β C₁ (729*C₂) (tl t Z) := by
  obtain ⟨hL0,hL1,-,-,hlogη,-⟩ := largecost_logs e.β e.κ hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hη0 : 0 < etaScale e.β N := by unfold etaScale cutoffScale; positivity
  have hη : etaScale e.β N = lScale N ^ (-(21*(1-e.β))) :=
    (Real.log_injOn_pos hη0 (Real.rpow_pos_of_pos hL0 _))
      (hlogη.trans (Real.log_rpow hL0 _).symm)
  have hsmall : etaScale e.β N ≤ lScale N ^ (-5 : ℝ) := by
    rw [hη]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  refine occupation_persist (fun i => ((htl t ht Z).2 i).1) (fun i => ?_) hocc
  exact ((norm_snd_le (tl t Z i - Z i)).trans (hnear i)).trans hsmall

/-- Change only the velocities: the relative orbit displacement is of
order window length times the velocity errors, for both time directions. -/
theorem shortAvg_relPos_of_vel_shift {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t L m η s : ℝ} (hL : 0 ≤ L) (hm : 0 ≤ m) (hLm : L*m^2 ≤ 1/4)
    (hLip : ∀ σ ∈ Icc (-m) m, ∀ x y : Pos,
      ‖selfField c.ω c.f (t+σ) x - selfField c.ω c.f (t+σ) y‖ ≤ L * ‖x-y‖)
    {z w z' w' : Phase} (hx : z.1 = w.1) (hx' : z'.1 = w'.1)
    (hv : ‖z.2-w.2‖ ≤ η) (hv' : ‖z'.2-w'.2‖ ≤ η) (hs : s ∈ Icc (-m) m) :
    ‖c.relPos t s z z' - c.relPos t s w w'‖ ≤ 4*m*η := by
  have h₁ : ‖(c.pathAt t s z).1 - (c.pathAt t s w).1‖ ≤ 2*m*‖z.2-w.2‖ := by
    have h := AvgCtx.pathAt_fst_sub_le hchar hL hm hLm hLip z.1 z.2 w.2 hs
    have hz : ((z.1,z.2) : Phase) = z := rfl
    have hw : ((z.1,w.2) : Phase) = w := by simpa only [hx]
    simpa only [hz,hw] using h
  have h₂ : ‖(c.pathAt t s z').1 - (c.pathAt t s w').1‖ ≤ 2*m*‖z'.2-w'.2‖ := by
    have h := AvgCtx.pathAt_fst_sub_le hchar hL hm hLm hLip z'.1 z'.2 w'.2 hs
    have hz : ((z'.1,z'.2) : Phase) = z' := rfl
    have hw : ((z'.1,w'.2) : Phase) = w' := by simpa only [hx']
    simpa only [hz,hw] using h
  unfold AvgCtx.relPos
  rw [show (c.pathAt t s z).1 - (c.pathAt t s z').1 -
      ((c.pathAt t s w).1 - (c.pathAt t s w').1) =
      ((c.pathAt t s z).1 - (c.pathAt t s w).1) -
      ((c.pathAt t s z').1 - (c.pathAt t s w').1) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
    (h₂.trans (mul_le_mul_of_nonneg_left hv' (by positivity)))).trans_eq (by ring))

end CoulombCutoff

