module

public import VPFPChaos.Setting.Particles
public import CoulombCutoff.Infra.Flow.GlobalSolution
public import CoulombCutoff.Infra.Flow.TimeDependent
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import VPFPChaos.Infra.ODE.OnePath

/-!
# The regularised flow

For a globally Lipschitz force `F : Config N → Fin N → Pos` that depends only on the positions
(the regularised force `forceReg` does), the regularised system

`X_i' = V_i + c (w_i(t) - w_i(0))`, `V_i' = F_i(X)`, `X_i(0) = z0_i.1`, `V_i(0) = z0_i.2`

is solved for all times `t ∈ ℝ` by the substitution `Y = V - noise`: with `Ξ_i = (X_i, Y_i)` the
field `Ξ_i' = (Y_i + noise_i(t), F_i(Ξ))` is globally Lipschitz in `Ξ` uniformly in `t` and
continuous in `(t, Ξ)`. Part A's global solutions and Gronwall bounds (`CoulombCutoff.Infra.Flow`)
give existence, uniqueness, causality, and Lipschitz dependence on `(z0, w)` in the sup norm.

Main declarations: `regSol`, `solODE`, `regSol_zero`, `regSol_position`, `regSol_velocity`,
`regSol_eq_of_noise_eq`, `regSol_dist_le`, `regPath`, `regPath_continuous`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Metric Set Filter Topology
open scoped NNReal

variable {N : ℕ}

/-- The noise increment `c • (w_i(t) - w_i(0))` of particle `i` at real time `t`. -/
noncomputable def noiseInc (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (t : ℝ) (i : Fin N) : Pos :=
  c • (noiseAt (w i) t - noiseAt (w i) 0)

/-- The field of the shifted system on `Config N`: `(Ξ_i)' = (Y_i + noise_i(t), F_i(Ξ))` for
`Ξ_i = (X_i, Y_i)`. -/
noncomputable def regField (c : ℝ) (F : Config N → Fin N → Pos) (w : Fin N → C(ℝ≥0, Pos))
    (t : ℝ) (Ξ : Config N) : Config N :=
  fun i => ((Ξ i).2 + noiseInc c w t i, F Ξ i)

/-- A solution `Ξ` of the shifted system from `z0` (a choice; it exists for a globally Lipschitz
force, see `solODE_spec`). -/
noncomputable def solODE (c : ℝ) (F : Config N → Fin N → Pos) (w : Fin N → C(ℝ≥0, Pos))
    (z0 : Config N) : ℝ → Config N :=
  Classical.epsilon fun y : ℝ → Config N =>
    y 0 = z0 ∧ ∀ t, HasDerivAt y (regField c F w t (y t)) t

/-- The regularised solution: positions `X(t)` and velocities `Y(t) + noise(t)`. -/
noncomputable def regSol (c : ℝ) (F : Config N → Fin N → Pos) (w : Fin N → C(ℝ≥0, Pos))
    (z0 : Config N) (t : ℝ) : Config N :=
  fun i => ((solODE c F w z0 t i).1, (solODE c F w z0 t i).2 + noiseInc c w t i)

theorem noiseAt_continuous (w : C(ℝ≥0, Pos)) : Continuous fun t : ℝ => noiseAt w t :=
  w.continuous.comp continuous_real_toNNReal

theorem noiseInc_continuous (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (i : Fin N) :
    Continuous fun t : ℝ => noiseInc c w t i := by
  unfold noiseInc
  exact ((noiseAt_continuous (w i)).sub continuous_const).const_smul c

theorem noiseInc_zero (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (i : Fin N) :
    noiseInc c w 0 i = 0 := by
  unfold noiseInc
  rw [sub_self, smul_zero]

/-- The shifted field is Lipschitz in the state with constant `1 + L`, uniformly in time. -/
theorem regField_dist_le {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (t : ℝ) (Ξ Ξ' : Config N) :
    dist (regField c F w t Ξ) (regField c F w t Ξ') ≤ (1 + L : ℝ) * dist Ξ Ξ' := by
  have hL : (0 : ℝ) ≤ (1 + L : ℝ) := by positivity
  refine (dist_pi_le_iff (mul_nonneg hL dist_nonneg)).2 (fun i => ?_)
  rw [Prod.dist_eq]
  have hd : (0 : ℝ) ≤ (L : ℝ) * dist Ξ Ξ' := mul_nonneg (NNReal.coe_nonneg L) dist_nonneg
  have hexp : (1 + L : ℝ) * dist Ξ Ξ' = dist Ξ Ξ' + (L : ℝ) * dist Ξ Ξ' := by ring
  refine max_le ?_ ?_
  · simp only [regField]
    rw [dist_add_right]
    have h1 : dist (Ξ i).2 (Ξ' i).2 ≤ dist (Ξ i) (Ξ' i) := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    have h2 : dist (Ξ i) (Ξ' i) ≤ dist Ξ Ξ' := dist_le_pi_dist _ _ i
    linarith
  · show dist (F Ξ i) (F Ξ' i) ≤ _
    have h3 : dist (F Ξ i) (F Ξ' i) ≤ dist (F Ξ) (F Ξ') := dist_le_pi_dist _ _ i
    have h4 : dist (F Ξ) (F Ξ') ≤ L * dist Ξ Ξ' := by
      have := hF.dist_le_mul Ξ Ξ'
      simpa using this
    have hd0 : (0 : ℝ) ≤ dist Ξ Ξ' := dist_nonneg
    linarith

theorem regField_lipschitz {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (t : ℝ) : LipschitzWith (1 + L) (regField c F w t) :=
  LipschitzWith.of_dist_le_mul fun Ξ Ξ' => by
    have := regField_dist_le hF c w t Ξ Ξ'
    simpa using this

theorem regField_continuous {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) :
    Continuous (Function.uncurry (regField c F w)) := by
  have hFc : Continuous F := hF.continuous
  refine continuous_pi fun i => ?_
  show Continuous fun p : ℝ × Config N =>
    (((p.2 i).2 + noiseInc c w p.1 i), F p.2 i)
  have h1 : Continuous fun p : ℝ × Config N => (p.2 i).2 :=
    continuous_snd.comp ((continuous_apply i).comp continuous_snd)
  have h2 : Continuous fun p : ℝ × Config N => noiseInc c w p.1 i :=
    (noiseInc_continuous c w i).comp continuous_fst
  have h3 : Continuous fun p : ℝ × Config N => F p.2 i :=
    (continuous_apply i).comp (hFc.comp continuous_snd)
  exact (h1.add h2).prodMk h3

/-- The shifted system has a global solution from every initial state. -/
theorem solODE_spec {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) :
    solODE c F w z0 0 = z0 ∧ ∀ t, HasDerivAt (solODE c F w z0) (regField c F w t (solODE c F w z0 t)) t := by
  have hex : ∃ y : ℝ → Config N, y 0 = z0 ∧ ∀ t, HasDerivAt y (regField c F w t (y t)) t := by
    obtain ⟨y, hy0, hy⟩ := exists_global_solution (E := Config N) (K := 1 + L)
      (F := regField c F w) (regField_continuous hF c w) (regField_lipschitz hF c w) 0 z0
    exact ⟨y, hy0, hy⟩
  exact Classical.epsilon_spec hex

theorem solODE_continuous {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) :
    Continuous (solODE c F w z0) :=
  continuous_iff_continuousAt.2 fun t => ((solODE_spec hF c w z0).2 t).continuousAt

theorem regSol_zero {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) : regSol c F w z0 0 = z0 := by
  funext i
  have h0 := (solODE_spec hF c w z0).1
  simp only [regSol, h0, noiseInc_zero, add_zero]

theorem regSol_continuous {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) : Continuous (regSol c F w z0) := by
  unfold regSol
  refine continuous_pi fun i => ?_
  have hi : Continuous fun s => solODE c F w z0 s i :=
    (continuous_apply i).comp (solODE_continuous hF c w z0)
  exact (continuous_fst.comp hi).prodMk ((continuous_snd.comp hi).add (noiseInc_continuous c w i))

/-- The position equation: `X_i(t) = X_i(0) + ∫_0^t V_i(s) ds`. -/
theorem regSol_position {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) (i : Fin N) (t : ℝ) :
    (regSol c F w z0 t i).1 = (z0 i).1 + ∫ s in (0 : ℝ)..t, (regSol c F w z0 s i).2 := by
  have hder : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r => (solODE c F w z0 r i).1) (regSol c F w z0 s i).2 s := by
    intro s _
    exact ((hasDerivAt_pi.1 ((solODE_spec hF c w z0).2 s) i)).fst
  have hcont : Continuous fun s => (regSol c F w z0 s i).2 :=
    continuous_snd.comp ((continuous_apply i).comp (regSol_continuous hF c w z0))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 t)]
  have h0 : (solODE c F w z0 0 i).1 = (z0 i).1 := by
    rw [(solODE_spec hF c w z0).1]
  simp only [regSol]
  rw [h0]
  abel

/-- Causality: the shifted solution on `[0,T]` depends only on the noise on `[0,T]`. -/
theorem solODE_eq_of_noise_eq {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w w' : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) {T : ℝ}
    (hw : ∀ i, ∀ s ∈ Icc (0 : ℝ) T, noiseAt (w i) s = noiseAt (w' i) s) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) T) : solODE c F w z0 s = solODE c F w' z0 s := by
  have hT : 0 ≤ T := hs.1.trans hs.2
  have hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ Ξ : Config N,
      regField c F w t Ξ = regField c F w' t Ξ := by
    intro t ht Ξ
    funext i
    have hn : noiseInc c w t i = noiseInc c w' t i := by
      unfold noiseInc
      rw [hw i t ht, hw i 0 ⟨le_rfl, hT⟩]
    simp only [regField, hn]
  have hgr := dist_le_of_approx_trajectories_ODE (v := regField c F w') (K := 1 + L)
    (f := solODE c F w z0) (g := solODE c F w' z0) (f' := fun t => regField c F w t (solODE c F w z0 t))
    (g' := fun t => regField c F w' t (solODE c F w' z0 t)) (εf := 0) (εg := 0) (δ := 0)
    (a := 0) (b := T) (fun t => regField_lipschitz hF c w' t)
    (solODE_continuous hF c w z0).continuousOn
    (fun t _ => ((solODE_spec hF c w z0).2 t).hasDerivWithinAt)
    (fun t ht => by
      rw [hfield t (Ico_subset_Icc_self ht)]
      simp)
    (solODE_continuous hF c w' z0).continuousOn
    (fun t _ => ((solODE_spec hF c w' z0).2 t).hasDerivWithinAt)
    (fun t _ => by simp)
    (by simp [(solODE_spec hF c w z0).1, (solODE_spec hF c w' z0).1])
  have h := hgr s ⟨hs.1, hs.2⟩
  simp only [sub_zero, add_zero, gronwallBound_ε0_δ0] at h
  exact (dist_le_zero.1 h) ▸ rfl

/-- The velocity equation: `V_i(t) = V_i(0) + ∫_0^t F_i(X(s)) ds + noise_i(t)`, for a force that
depends on positions only (`hpos`), as the regularised force does. -/
theorem regSol_velocity {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (hpos : ∀ z z' : Config N, (∀ j, (z j).1 = (z' j).1) → F z = F z')
    (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) (i : Fin N) (t : ℝ) :
    (regSol c F w z0 t i).2 =
      (z0 i).2 + (∫ s in (0 : ℝ)..t, F (regSol c F w z0 s) i) + noiseInc c w t i := by
  have hder : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r => (solODE c F w z0 r i).2) (F (regSol c F w z0 s) i) s := by
    intro s _
    have hFeq : F (solODE c F w z0 s) = F (regSol c F w z0 s) :=
      hpos _ _ (fun j => rfl)
    have h : HasDerivAt (fun r => (solODE c F w z0 r i).2)
        ((regField c F w s (solODE c F w z0 s) i).2) s :=
      (hasDerivAt_pi.1 ((solODE_spec hF c w z0).2 s) i).snd
    have h2 : (regField c F w s (solODE c F w z0 s) i).2 = F (regSol c F w z0 s) i := by
      show F (solODE c F w z0 s) i = _
      rw [hFeq]
    rw [h2] at h
    exact h
  have hcont : Continuous fun s => F (regSol c F w z0 s) i :=
    (continuous_apply i).comp (hF.continuous.comp (regSol_continuous hF c w z0))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (hcont.intervalIntegrable 0 t)]
  have h0 : (solODE c F w z0 0 i).2 = (z0 i).2 := by
    rw [(solODE_spec hF c w z0).1]
  simp only [regSol]
  rw [h0]
  abel

/-- The regularised noise field: changing the noise changes the field by at most the noise
discrepancy. -/
theorem regField_dist_noise {F : Config N → Fin N → Pos}
    (c : ℝ) (w w' : Fin N → C(ℝ≥0, Pos)) (t : ℝ) (Ξ : Config N) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ i, dist (noiseInc c w t i) (noiseInc c w' t i) ≤ D) :
    dist (regField c F w t Ξ) (regField c F w' t Ξ) ≤ D := by
  refine (dist_pi_le_iff hD0).2 (fun i => ?_)
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · show dist ((Ξ i).2 + noiseInc c w t i) ((Ξ i).2 + noiseInc c w' t i) ≤ D
    rw [dist_add_left]
    exact hD i
  · show dist (F Ξ i) (F Ξ i) ≤ D
    rw [dist_self]
    exact hD0

/-- `e^u - 1 ≤ u e^u` for `u ≥ 0`. -/
theorem exp_sub_one_le_mul_exp (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h1 := Real.add_one_le_exp (-u)
  have h2 : 0 < Real.exp u := Real.exp_pos u
  have h3 : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

/-- Closed form of the Gronwall bound: `gronwallBound δ K ε x ≤ (δ + ε x) e^{K x}`. -/
theorem gronwallBound_le_exp {δ K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x) := by
  unfold gronwallBound
  split_ifs with h
  · simp [h]
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm h)
    have he := exp_sub_one_le_mul_exp (K * x)
    have hKne : K ≠ 0 := h
    have key : ε / K * (Real.exp (K * x) - 1) ≤ ε * x * Real.exp (K * x) := by
      calc ε / K * (Real.exp (K * x) - 1)
          ≤ ε / K * (K * x * Real.exp (K * x)) :=
            mul_le_mul_of_nonneg_left he (div_nonneg hε hK)
        _ = ε * x * Real.exp (K * x) := by field_simp
    have expand : (δ + ε * x) * Real.exp (K * x) = δ * Real.exp (K * x) + ε * x * Real.exp (K * x) := by
      ring
    linarith

/-- Lipschitz dependence on the initial state and the noise, on the unit interval `[0,T]` of
times: the shifted solutions differ by at most the Gronwall bound with the noise discrepancy `D`
as the perturbation. -/
theorem solODE_dist_le {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w w' : Fin N → C(ℝ≥0, Pos)) (z0 z0' : Config N) {D T : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, dist (noiseInc c w t i) (noiseInc c w' t i) ≤ D)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    dist (solODE c F w z0 s) (solODE c F w' z0' s) ≤
      gronwallBound (dist z0 z0') ((1 + L : ℝ≥0) : ℝ) D s := by
  have hgr := dist_le_of_approx_trajectories_ODE (v := regField c F w) (K := 1 + L)
    (f := solODE c F w z0) (g := solODE c F w' z0')
    (f' := fun t => regField c F w t (solODE c F w z0 t))
    (g' := fun t => regField c F w' t (solODE c F w' z0' t))
    (εf := 0) (εg := D) (δ := dist z0 z0') (a := 0) (b := T)
    (fun t => regField_lipschitz hF c w t)
    (solODE_continuous hF c w z0).continuousOn
    (fun t _ => ((solODE_spec hF c w z0).2 t).hasDerivWithinAt)
    (fun t _ => by simp)
    (solODE_continuous hF c w' z0').continuousOn
    (fun t _ => ((solODE_spec hF c w' z0').2 t).hasDerivWithinAt)
    (fun t ht => by
      show dist (regField c F w' t (solODE c F w' z0' t))
        (regField c F w t (solODE c F w' z0' t)) ≤ D
      rw [dist_comm]
      exact regField_dist_noise c w w' t _ hD0 (fun i => hD i t (Ico_subset_Icc_self ht)))
    (le_of_eq (by rw [(solODE_spec hF c w z0).1, (solODE_spec hF c w' z0').1]))
  have h := hgr s ⟨hs.1, hs.2⟩
  simpa using h

/-- Closed form of `solODE_dist_le` on `[0,T]`. -/
theorem solODE_dist_le_exp {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w w' : Fin N → C(ℝ≥0, Pos)) (z0 z0' : Config N) {D T : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, dist (noiseInc c w t i) (noiseInc c w' t i) ≤ D)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    dist (solODE c F w z0 s) (solODE c F w' z0' s) ≤
      (dist z0 z0' + D * T) * Real.exp (((1 + L : ℝ≥0) : ℝ) * T) := by
  have hK : (0 : ℝ) ≤ ((1 + L : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hδ : 0 ≤ dist z0 z0' := dist_nonneg
  refine (solODE_dist_le hF c w w' z0 z0' hD0 hD hs).trans ?_
  refine (gronwallBound_le_exp hK hD0).trans ?_
  apply mul_le_mul
  · have := mul_le_mul_of_nonneg_left hs.2 hD0
    linarith
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hK)
  · exact Real.exp_nonneg _
  · exact add_nonneg hδ (mul_nonneg hD0 (le_trans hs.1 hs.2))

/-- Lipschitz dependence in the sup norm on `[0,T]` for the regularised solution `regSol`. -/
theorem regSol_dist_le {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w w' : Fin N → C(ℝ≥0, Pos)) (z0 z0' : Config N) {D T : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, dist (noiseInc c w t i) (noiseInc c w' t i) ≤ D)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    dist (regSol c F w z0 s) (regSol c F w' z0' s) ≤
      (dist z0 z0' + D * T) * Real.exp (((1 + L : ℝ≥0) : ℝ) * T) + D := by
  have hB := solODE_dist_le_exp hF c w w' z0 z0' hD0 hD hs
  have hT : 0 ≤ T := le_trans hs.1 hs.2
  have hB0 : 0 ≤ (dist z0 z0' + D * T) * Real.exp (((1 + L : ℝ≥0) : ℝ) * T) :=
    mul_nonneg (add_nonneg dist_nonneg (mul_nonneg hD0 hT)) (Real.exp_nonneg _)
  refine (dist_pi_le_iff (add_nonneg hB0 hD0)).2 (fun i => ?_)
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · have c1 : dist (solODE c F w z0 s i).1 (solODE c F w' z0' s i).1 ≤
        dist (solODE c F w z0 s) (solODE c F w' z0' s) := by
      refine le_trans ?_ (dist_le_pi_dist _ _ i)
      rw [Prod.dist_eq]; exact le_max_left _ _
    show dist (solODE c F w z0 s i).1 (solODE c F w' z0' s i).1 ≤ _
    linarith
  · have c2 : dist (solODE c F w z0 s i).2 (solODE c F w' z0' s i).2 ≤
        dist (solODE c F w z0 s) (solODE c F w' z0' s) := by
      refine le_trans ?_ (dist_le_pi_dist _ _ i)
      rw [Prod.dist_eq]; exact le_max_right _ _
    have hn : dist (noiseInc c w s i) (noiseInc c w' s i) ≤ D := hD i s hs
    show dist ((solODE c F w z0 s i).2 + noiseInc c w s i)
        ((solODE c F w' z0' s i).2 + noiseInc c w' s i) ≤ _
    refine (dist_add_add_le _ _ _ _).trans ?_
    linarith

theorem dist_sub_sub_le' {E : Type*} [NormedAddCommGroup E] (a b a' b' : E) :
    dist (a - b) (a' - b') ≤ dist a a' + dist b b' := by
  simp only [dist_eq_norm]
  have h : a - b - (a' - b') = (a - a') - (b - b') := by abel
  rw [h]
  exact norm_sub_le _ _

/-- The noise increments are close when the noises are close on `[0,T]`. -/
theorem noiseInc_dist_le (c : ℝ) (w w' : Fin N → C(ℝ≥0, Pos)) (i : Fin N) {T μ t : ℝ}
    (hμ : ∀ s ∈ Icc (0 : ℝ) T, dist (noiseAt (w i) s) (noiseAt (w' i) s) < μ)
    (ht : t ∈ Icc (0 : ℝ) T) : dist (noiseInc c w t i) (noiseInc c w' t i) ≤ 2 * |c| * μ := by
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  unfold noiseInc
  rw [dist_smul₀, Real.norm_eq_abs]
  have h1 := dist_sub_sub_le' (noiseAt (w i) t) (noiseAt (w i) 0)
    (noiseAt (w' i) t) (noiseAt (w' i) 0)
  have h2 := hμ t ht
  have h3 := hμ 0 h0T
  have h4 : dist (noiseAt (w i) t - noiseAt (w i) 0) (noiseAt (w' i) t - noiseAt (w' i) 0)
      ≤ 2 * μ := by linarith
  calc |c| * dist (noiseAt (w i) t - noiseAt (w i) 0) (noiseAt (w' i) t - noiseAt (w' i) 0)
      ≤ |c| * (2 * μ) := mul_le_mul_of_nonneg_left h4 (abs_nonneg c)
    _ = 2 * |c| * μ := by ring

/-- Compact-open neighbourhoods: close on `[0,T]` for `w'` near `w`. -/
theorem eventually_close_on (w : C(ℝ≥0, Pos)) (T : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ w' in 𝓝 w, ∀ s ∈ Icc (0 : ℝ) T, dist (noiseAt w' s) (noiseAt w s) < μ := by
  have hK : IsCompact (Icc (0 : ℝ≥0) T.toNNReal) := isCompact_Icc
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id : Tendsto (fun w' : C(ℝ≥0, Pos) => w') (𝓝 w) (𝓝 w))) _ hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h μ hμ] with w' hw' s hs
  rw [dist_comm]
  exact hw' _ ⟨zero_le, Real.toNNReal_le_toNNReal hs.2⟩

/-- The regularised solution as a path on `[0,T]`, with values in `Config N`. -/
noncomputable def regPath {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (T : ℝ) (z0 : Config N) (w : Fin N → C(ℝ≥0, Pos)) : C(Icc (0 : ℝ) T, Config N) :=
  ⟨fun t => regSol c F w z0 t.1, (regSol_continuous hF c w z0).comp continuous_subtypeVal⟩

/-- The Gronwall-type bound of `regSol_dist_le` with the noise discrepancy `2|c|μ`. -/
noncomputable def gBound (L : NNReal) (c T μ : ℝ) : ℝ :=
  (μ + 2 * |c| * μ * T) * Real.exp (((1 + L : ℝ≥0) : ℝ) * T) + 2 * |c| * μ

theorem gBound_continuous (L : NNReal) (c T : ℝ) : Continuous (gBound L c T) := by
  unfold gBound; fun_prop

theorem gBound_zero (L : NNReal) (c T : ℝ) : gBound L c T 0 = 0 := by
  simp [gBound]

theorem gBound_nonneg (L : NNReal) {c T μ : ℝ} (hμ : 0 ≤ μ) (hT : 0 ≤ T) :
    0 ≤ gBound L c T μ := by
  unfold gBound
  have h1 : 0 ≤ 2 * |c| * μ * T := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg c)) hμ) hT
  have h2 : 0 ≤ 2 * |c| * μ := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg c)) hμ
  exact add_nonneg (mul_nonneg (by linarith) (Real.exp_nonneg _)) h2

/-- Joint continuity of `(z0, w) ↦ regSol` on `[0,T]` in the sup norm of `C([0,T], Config N)`. -/
theorem regPath_continuous {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    Continuous fun p : Config N × (Fin N → C(ℝ≥0, Pos)) => regPath hF c T p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  unfold ContinuousAt
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  have hev0 : ∀ᶠ μ in 𝓝 (0 : ℝ), gBound L c T μ < ε :=
    ((gBound_continuous L c T).tendsto 0).eventually (gt_mem_nhds (by rw [gBound_zero]; exact hε))
  have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), gBound L c T μ < ε := nhdsWithin_le_nhds hev0
  obtain ⟨μ, hμlt, hμpos⟩ :=
    (hev.and (eventually_mem_nhdsWithin : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ ∈ Ioi (0 : ℝ))).exists
  have hμ0 : 0 < μ := hμpos
  have hz' : ∀ᶠ q in 𝓝 p, dist q.1 p.1 < μ :=
    Metric.tendsto_nhds.1 (continuous_fst.tendsto p) μ hμ0
  have hw' : ∀ᶠ q in 𝓝 p, ∀ i, ∀ s ∈ Icc (0 : ℝ) T,
      dist (noiseAt (q.2 i) s) (noiseAt (p.2 i) s) < μ := by
    have hi : ∀ i, ∀ᶠ w' in 𝓝 p.2, ∀ s ∈ Icc (0 : ℝ) T,
        dist (noiseAt (w' i) s) (noiseAt (p.2 i) s) < μ := fun i =>
      ((continuous_apply i).tendsto p.2).eventually (eventually_close_on (p.2 i) T hμ0)
    exact (continuous_snd.tendsto p).eventually (Filter.eventually_all.2 hi)
  filter_upwards [hz', hw'] with q hq1 hq2
  have hD0 : 0 ≤ 2 * |c| * μ := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg c)) hμ0.le
  have hD : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, dist (noiseInc c q.2 t i) (noiseInc c p.2 t i) ≤ 2 * |c| * μ :=
    fun i t ht => noiseInc_dist_le c q.2 p.2 i (hq2 i) ht
  refine lt_of_le_of_lt ?_ hμlt
  refine (ContinuousMap.dist_le (gBound_nonneg L hμ0.le hT)).2 (fun s => ?_)
  show dist (regSol c F q.2 q.1 s.1) (regSol c F p.2 p.1 s.1) ≤ gBound L c T μ
  have hb := regSol_dist_le hF c q.2 p.2 q.1 p.1 hD0 hD s.2
  refine hb.trans ?_
  unfold gBound
  have hmul : dist q.1 p.1 + 2 * |c| * μ * T ≤ μ + 2 * |c| * μ * T := by
    linarith [hq1.le]
  have := mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg (((1 + L : ℝ≥0) : ℝ) * T))
  linarith

/-- Uniqueness: any solution of the shifted system from `z0` agrees with `solODE` on `[0,∞)`. -/
theorem solODE_unique {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) {y : ℝ → Config N} (hy0 : y 0 = z0)
    (hy : ∀ t, HasDerivAt y (regField c F w t (y t)) t) {s : ℝ} (hs : 0 ≤ s) :
    y s = solODE c F w z0 s := by
  have hyc : ContinuousOn y (Icc 0 s) :=
    (continuous_iff_continuousAt.2 fun t => (hy t).continuousAt).continuousOn
  have hgr := dist_le_of_trajectories_ODE (v := regField c F w) (K := 1 + L) (f := y)
    (g := solODE c F w z0) (a := 0) (b := s) (δ := 0)
    (fun t => regField_lipschitz hF c w t) hyc
    (fun t _ => (hy t).hasDerivWithinAt)
    (solODE_continuous hF c w z0).continuousOn
    (fun t _ => ((solODE_spec hF c w z0).2 t).hasDerivWithinAt)
    (le_of_eq (by rw [hy0, (solODE_spec hF c w z0).1, dist_self]))
  have h := hgr s ⟨hs, le_rfl⟩
  simp only [zero_mul] at h
  exact dist_le_zero.1 h

/-- Causality for the regularised solution: equal noise on `[0,T]` gives equal `regSol` there. -/
theorem regSol_eq_of_noise_eq {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (w w' : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) {T : ℝ}
    (hw : ∀ i, ∀ r ∈ Icc (0 : ℝ) T, noiseAt (w i) r = noiseAt (w' i) r)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : regSol c F w z0 s = regSol c F w' z0 s := by
  funext i
  have h1 := solODE_eq_of_noise_eq hF c w w' z0 hw hs
  have hn : noiseInc c w s i = noiseInc c w' s i := by
    unfold noiseInc
    rw [hw i s hs, hw i 0 ⟨le_rfl, le_trans hs.1 hs.2⟩]
  refine Prod.ext ?_ ?_
  · show (solODE c F w z0 s i).1 = (solODE c F w' z0 s i).1
    rw [h1]
  · show (solODE c F w z0 s i).2 + noiseInc c w s i = (solODE c F w' z0 s i).2 + noiseInc c w' s i
    rw [h1, hn]

end VPFPChaos
