module

public import ThermalChaos.Final.Claims

/-! # Lifts of the moving profiles (helpers for `rem:motion`, TeX L203-210)

The lift of the moving reference path of a phase `z` is the reference lift translated by `(a(t), ȧ(t))`, with the lattice
correction of the wrapped initial point (zero in the trap). The lifted moving trajectory of a configuration `Z` is the
translate of the lifted trajectory of `Z`, with the same per-particle lattice correction at all times. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- The lattice correction of the wrapped point `x + b` of a phase `z`: `wrap(x + b) - (x + b)` (zero in the trap). -/
noncomputable def ext_k (g : Geometry) (b : Pos) (z : Phase g) : Pos :=
  (wrap g (z.1.val + b)).val - (z.1.val + b)

/-- The lift of the moving reference path of the phase `z` (TeX L207-210): the reference lift translated by
`(a(t), ȧ(t))`, with the lattice correction `ext_k` of the wrapped initial point. -/
noncomputable def ext_movingRef (g : Geometry) (s : Sign) (ρ : Position g → ℝ) (a a' : ℝ → Pos) (z : Phase g) :
    ℝ → LiftPhase :=
  fun t => ((refPath g s ρ z t).1 + a t + ext_k g (a 0) z, (refPath g s ρ z t).2 + a' t)

/-- The translated lift of a trajectory of `Z` is a trajectory of the moving configuration `shiftConfig (a 0) (a' 0) Z`
(the lattice correction is constant in time; `motion_lift_trajectory` gives the same statement for projections). -/
theorem ext_shift_traj (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a a' : ℝ → Pos) (ha : MotionProfile g a a')
    {N : ℕ} (Z : Config g N) (S : ℝ) (γ : ℝ → LiftConfig N)
    (hγ : TrajectoryOn g s (fun i => lift g (Z i)) S γ) :
    TrajectoryOn g s (fun i => lift g (shiftConfig g (a 0) (a' 0) Z i)) S
      (fun t i => ((γ t i).1 + a t + ext_k g (a 0) (Z i), (γ t i).2 + a' t)) := by
  have h := PathsProofs.motion_trajectory g s a a' ha N (fun i => lift g (Z i)) S γ hγ
  cases g with
  | trap w =>
    have e0 : (fun i => lift (Geometry.trap w) (shiftConfig (Geometry.trap w) (a 0) (a' 0) Z i)) =
        shiftLift (a 0) (a' 0) (fun i => lift (Geometry.trap w) (Z i)) := by
      funext i
      simp [shiftConfig, shiftPhase, lift, shiftLift, wrap]
    have e1 : (fun t i => ((γ t i).1 + a t + ext_k (Geometry.trap w) (a 0) (Z i), (γ t i).2 + a' t)) =
        (fun t => shiftLift (a t) (a' t) (γ t)) := by
      funext t i
      simp [ext_k, shiftLift, wrap]
    rw [e0, e1]
    exact h
  | torus =>
    let k := fun i : Fin N => wrapVec ((Z i).1.val + a 0) - ((Z i).1.val + a 0)
    have hk (i : Fin N) : k i ∈ lattice := by
      change k i ∈ latticeSub
      have hh : (Z i).1.val + a 0 - wrapVec ((Z i).1.val + a 0) ∈ latticeSub := (GreenProofs.ga_wrap _).2.1
      simpa [k, neg_sub] using latticeSub.neg_mem hh
    have hd := FlowProofs.fd_shift_trajectory s k hk _ S _ h
    have hZ : FlowProofs.fdShift k (shiftLift (a 0) (a' 0) (fun i => lift Geometry.torus (Z i))) =
        fun i => lift Geometry.torus (shiftConfig Geometry.torus (a 0) (a' 0) Z i) := by
      funext i
      apply Prod.ext
      · change (Z i).1.val + a 0 + k i = wrapVec ((Z i).1.val + a 0)
        unfold k
        abel
      · rfl
    rw [hZ] at hd
    have e1 : (fun t i => ((γ t i).1 + a t + ext_k Geometry.torus (a 0) (Z i), (γ t i).2 + a' t)) =
        (fun t => FlowProofs.fdShift k (shiftLift (a t) (a' t) (γ t))) := by
      funext t i
      rfl
    rw [e1]
    exact hd

/-- Cancellation of a common translation `c` and lattice correction `k` in a difference. -/
theorem ext_sub_cancel (x y c k : Pos) : x + c + k - (y + c + k) = x - y := by abel

/-- The lifted moving live path is the translate of the stationary one, on `[0,T]` (both alive). -/
theorem ext_live_shift (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a a' : ℝ → Pos) (ha : MotionProfile g a a')
    (N : ℕ) (hN : 2 ≤ N) (Z : Config g N) (T : ℝ) (hs : survives g s T Z) (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin N) :
    liveLift g s t (shiftConfig g (a 0) (a' 0) Z) i =
      ((liveLift g s t Z i).1 + a t + ext_k g (a 0) (Z i), (liveLift g s t Z i).2 + a' t) := by
  obtain ⟨hT0, S, hTS, γ, hγ⟩ := hs
  have hγt : liveLift g s t Z = γ t := StopProofs.liveLift_eq_traj g hg s N hN Z S γ hγ t ht.1 (lt_of_le_of_lt ht.2 hTS)
  have hδ := ext_shift_traj g hg s a a' ha Z S γ hγ
  have hlive := StopProofs.liveLift_eq_traj g hg s N hN (shiftConfig g (a 0) (a' 0) Z) S _ hδ t ht.1 (lt_of_le_of_lt ht.2 hTS)
  rw [hlive, hγt]

/-- The per-particle bounds of the lifted moving live path against the moving reference lift, with the stationary
integral `F i` of `empirical_lift_bound`. -/
theorem ext_pair_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ)
    (a a' : ℝ → Pos) (ha : MotionProfile g a a') (N : ℕ) (hN : 2 ≤ N) (Z : Config g N) (hs : survives g s T Z)
    (i : Fin N) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖(liveLift g s t (shiftConfig g (a 0) (a' 0) Z) i).2 - (ext_movingRef g s ρ a a' (Z i) t).2‖ ≤
        ∫ u in Icc 0 T, ‖particleAcceleration g s (liveLift g s u Z) i -
          E g s ρ (referenceFlow g s ρ u (Z i)).1.val‖ ∧
      ‖(liveLift g s t (shiftConfig g (a 0) (a' 0) Z) i).1 - (ext_movingRef g s ρ a a' (Z i) t).1‖ ≤
        t * ∫ u in Icc 0 T, ‖particleAcceleration g s (liveLift g s u Z) i -
          E g s ρ (referenceFlow g s ρ u (Z i)).1.val‖ := by
  have hh := PathsProofs.live_ref_double_bound g hg s β Cρ hβ hCρ ρ heq N T hT Z hs i t ht
  rw [ext_live_shift g hg s a a' ha N hN Z T hs t ht i]
  change ‖(liveLift g s t Z i).2 + a' t - ((referenceLift g s ρ t (lift g (Z i))).2 + a' t)‖ ≤ _ ∧
    ‖(liveLift g s t Z i).1 + a t + ext_k g (a 0) (Z i) - ((referenceLift g s ρ t (lift g (Z i))).1 + a t +
      ext_k g (a 0) (Z i))‖ ≤ _
  rw [ext_sub_cancel, add_sub_add_right_eq_sub]
  exact hh

/-- The sum of the stationary integrals is at most the path error (the step `hpath` of `empirical_lift_bound`). -/
theorem ext_sum_le_pathError (g : Geometry) (s : Sign) (ρ : Position g → ℝ) (T : ℝ) {N : ℕ} (Z : Config g N) :
    q N * ∑ i : Fin N, (∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
      E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖) ≤ pathError g s ρ T Z := by
  have hq : 0 ≤ q N := by unfold q; positivity
  unfold pathError
  apply mul_le_mul_of_nonneg_left _ hq
  apply Finset.sum_le_sum
  intro i _
  have hS : 0 ≤ sSup {r | ∃ t ∈ Icc 0 T, r = phaseDistance g (liveFlow g s t Z i) (referenceFlow g s ρ t (Z i))} := by
    apply Real.sSup_nonneg
    rintro r ⟨t, _, rfl⟩
    unfold phaseDistance
    exact add_nonneg ((GreenProofs.geometry_facts_proof).2.2.2.2.2.2.2.1 g _ _).1 (norm_nonneg _)
  exact le_add_of_nonneg_left hS

/-- Per particle: the Lipschitz functional of the moving live path against the moving reference lift. -/
theorem ext_pair_lip (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T L : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) (hL : 0 ≤ L) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ)
    (a a' : ℝ → Pos) (ha : MotionProfile g a a') (N : ℕ) (hN : 2 ≤ N) (Z : Config g N) (hs : survives g s T Z)
    (Φ : (ℝ → LiftPhase) → ℝ) (hΦ : PathBL T L Φ) (i : Fin N) :
    |Φ (livePath g s (shiftConfig g (a 0) (a' 0) Z) i) - Φ (ext_movingRef g s ρ a a' (Z i))| ≤
      L * (T + 1) * ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
        E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖ := by
  have hF0 : 0 ≤ ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
      E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖ := integral_nonneg fun t => norm_nonneg _
  have hD : pathDist T (livePath g s (shiftConfig g (a 0) (a' 0) Z) i) (ext_movingRef g s ρ a a' (Z i)) ≤
      ENNReal.ofReal ((T + 1) * ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
        E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖) := by
    unfold pathDist
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    apply ENNReal.ofReal_le_ofReal
    have hb := ext_pair_bound g hg s β Cρ T hβ hCρ hT ρ heq a a' ha N hN Z hs i t ht
    change ‖(liveLift g s t (shiftConfig g (a 0) (a' 0) Z) i).1 - (ext_movingRef g s ρ a a' (Z i) t).1‖ +
      ‖(liveLift g s t (shiftConfig g (a 0) (a' 0) Z) i).2 - (ext_movingRef g s ρ a a' (Z i) t).2‖ ≤ _
    nlinarith [hb.1, hb.2, ht.2, mul_le_mul_of_nonneg_right ht.2 hF0]
  have hh2 : ENNReal.ofReal |Φ (livePath g s (shiftConfig g (a 0) (a' 0) Z) i) - Φ (ext_movingRef g s ρ a a' (Z i))| ≤
      ENNReal.ofReal (L * (T + 1) * ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
        E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖) := by
    calc ENNReal.ofReal |Φ (livePath g s (shiftConfig g (a 0) (a' 0) Z) i) - Φ (ext_movingRef g s ρ a a' (Z i))|
        ≤ ENNReal.ofReal L * pathDist T (livePath g s (shiftConfig g (a 0) (a' 0) Z) i)
            (ext_movingRef g s ρ a a' (Z i)) := hΦ.2 _ _
      _ ≤ ENNReal.ofReal L * ENNReal.ofReal ((T + 1) * ∫ t in Icc 0 T, ‖particleAcceleration g s
            (liveLift g s t Z) i - E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖) := by gcongr
      _ = ENNReal.ofReal (L * (T + 1) * ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
            E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖) := by
          rw [← ENNReal.ofReal_mul hL]
          congr 1
          ring
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hL (by linarith)) hF0)).mp hh2

/-- **The moving lift bound**: the empirical sums of the moving live paths and of the moving reference lifts differ by at
most `L (T+1)` times the path error of the stationary configuration `Z` (equal to the moving one by
`moving_path_invariance`). -/
theorem ext_move_lift_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T L : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) (hL : 0 ≤ L) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ)
    (a a' : ℝ → Pos) (ha : MotionProfile g a a') (N : ℕ) (hN : 2 ≤ N) (Z : Config g N) (hs : survives g s T Z)
    (Φ : (ℝ → LiftPhase) → ℝ) (hΦ : PathBL T L Φ) :
    |q N * ∑ i, Φ (livePath g s (shiftConfig g (a 0) (a' 0) Z) i) -
        q N * ∑ i, Φ (ext_movingRef g s ρ a a' (Z i))| ≤ L * (T + 1) * pathError g s ρ T Z := by
  have hq : 0 ≤ q N := by unfold q; positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg hq, ← Finset.sum_sub_distrib]
  calc q N * |∑ i, (Φ (livePath g s (shiftConfig g (a 0) (a' 0) Z) i) - Φ (ext_movingRef g s ρ a a' (Z i)))|
      ≤ q N * (∑ i, |Φ (livePath g s (shiftConfig g (a 0) (a' 0) Z) i) - Φ (ext_movingRef g s ρ a a' (Z i))|) :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hq
    _ ≤ q N * (∑ i : Fin N, L * (T + 1) * ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
          E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          ext_pair_lip g hg s β Cρ T L hβ hCρ hT hL ρ heq a a' ha N hN Z hs Φ hΦ i) hq
    _ = L * (T + 1) * (q N * ∑ i : Fin N, ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
          E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ L * (T + 1) * pathError g s ρ T Z :=
        mul_le_mul_of_nonneg_left (ext_sum_le_pathError g s ρ T Z) (mul_nonneg hL (by linarith))

end ThermalChaos
