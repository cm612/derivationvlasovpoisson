module
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Infra.Flow.Lifetime
public import ThermalChaos.Infra.Green
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Path lengths along the live flow (ST-0 / ST-7 helper): `path_length` (plan), `pair_path_length`,
and the metric lemmas `dist_sub_le` (the distance depends on the difference, 1-Lipschitz) used by them. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem dist_le_norm_sub (g : Geometry) (x y : Pos) : distance g x y ≤ ‖x - y‖ :=
  ((GreenProofs.geometry_facts_proof).2.2.2.2.2.2.2.1 g x y).2.1

theorem dist_wrap_invariant (g : Geometry) (x y : Pos) :
    distance g (wrap g x).val (wrap g y).val = distance g x y :=
  (GreenProofs.geometry_facts_proof).2.2.2.2.2.2.2.2.2.2.2.1 g x y

theorem dist_continuous_pos (g : Geometry) : Continuous (fun p : Pos × Pos => distance g p.1 p.2) :=
  (GreenProofs.geometry_facts_proof).2.2.2.2.2.2.2.2.1 g

/-- The distance depends only on the difference, and is 1-Lipschitz in it. -/
theorem dist_sub_le (g : Geometry) (x y x' y' : Pos) :
    distance g x y ≤ distance g x' y' + ‖(x - y) - (x' - y')‖ := by
  cases g with
  | trap w =>
    unfold distance
    have : x - y = (x' - y') + ((x - y) - (x' - y')) := by abel
    calc ‖x - y‖ = ‖(x' - y') + ((x - y) - (x' - y'))‖ := by rw [← this]
      _ ≤ ‖x' - y'‖ + ‖(x - y) - (x' - y')‖ := norm_add_le _ _
  | torus =>
    have hS := (GreenProofs.geometry_facts_proof).2.2.2.2.2.2.1
    rw [hS x y, hS x' y']
    set a := x - y with ha
    set b := x' - y' with hb
    have hbdd : ∀ c : Pos, BddBelow {r : ℝ | ∃ k ∈ lattice, r = ‖c + k‖} :=
      fun c => ⟨0, fun r ⟨k, _, hr⟩ => hr ▸ norm_nonneg _⟩
    have hne : ({r : ℝ | ∃ k ∈ lattice, r = ‖b + k‖}).Nonempty :=
      ⟨‖b + 0‖, 0, fun i => ⟨0, by simp⟩, rfl⟩
    have hA : ∀ k ∈ lattice, sInf {r : ℝ | ∃ k ∈ lattice, r = ‖a + k‖} ≤ ‖a - b‖ + ‖b + k‖ := by
      intro k hk
      have h1 : sInf {r : ℝ | ∃ k ∈ lattice, r = ‖a + k‖} ≤ ‖a + k‖ :=
        csInf_le (hbdd a) ⟨k, hk, rfl⟩
      have h2 : a + k = (a - b) + (b + k) := by abel
      have h3 : ‖a + k‖ ≤ ‖a - b‖ + ‖b + k‖ := by
        rw [h2]; exact norm_add_le _ _
      linarith
    have hL : sInf {r : ℝ | ∃ k ∈ lattice, r = ‖a + k‖} - ‖a - b‖ ≤
        sInf {r : ℝ | ∃ k ∈ lattice, r = ‖b + k‖} := by
      apply le_csInf hne
      rintro r ⟨k, hk, rfl⟩
      linarith [hA k hk]
    linarith

/-- Fundamental theorem of calculus with norm bound for `Pos`-valued paths. -/
theorem ftc_norm_bound {p w : ℝ → Pos} {t1 t2 : ℝ} (h12 : t1 ≤ t2)
    (hp : ContinuousOn p (Icc t1 t2)) (hd : ∀ u ∈ Ioo t1 t2, HasDerivAt p (w u) u)
    (hw : ContinuousOn w (Icc t1 t2)) :
    ‖p t2 - p t1‖ ≤ ∫ u in Icc t1 t2, ‖w u‖ := by
  have hint : IntervalIntegrable w volume t1 t2 :=
    hw.intervalIntegrable_of_Icc h12
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12 hp hd hint
  rw [← hFTC]
  refine (intervalIntegral.norm_integral_le_integral_norm h12).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_of_le h12, integral_Icc_eq_integral_Ioc]

/-- Position of particle `i` along a trajectory has derivative the velocity (interior times). -/
theorem traj_pos_hasDeriv {N : ℕ} (g : Geometry) (s : Sign) (Z0 : LiftConfig N) (T : ℝ)
    (γ : ℝ → LiftConfig N) (hT : TrajectoryOn g s Z0 T γ) (i : Fin N) (u : ℝ) (hu : u ∈ Ioo 0 T) :
    HasDerivAt (fun t => (γ t i).1) (γ u i).2 u := by
  have h1 := ((hT.2.2.2 u ⟨hu.1.le, hu.2.le⟩).2).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have h2 := hasDerivAt_pi.1 h1 i
  have h3 := hasFDerivAt_fst.comp_hasDerivAt u h2
  exact h3

theorem traj_pos_continuousOn {N : ℕ} (g : Geometry) (s : Sign) (Z0 : LiftConfig N) (T : ℝ)
    (γ : ℝ → LiftConfig N) (hT : TrajectoryOn g s Z0 T γ) (i : Fin N) :
    ContinuousOn (fun t => (γ t i).1) (Icc 0 T) :=
  have hc : Continuous (fun L : LiftConfig N => (L i).1) := continuous_fst.comp (continuous_apply i)
  hc.comp_continuousOn hT.2.2.1

theorem traj_vel_continuousOn {N : ℕ} (g : Geometry) (s : Sign) (Z0 : LiftConfig N) (T : ℝ)
    (γ : ℝ → LiftConfig N) (hT : TrajectoryOn g s Z0 T γ) (i : Fin N) :
    ContinuousOn (fun t => (γ t i).2) (Icc 0 T) :=
  have hc : Continuous (fun L : LiftConfig N => (L i).2) := continuous_snd.comp (continuous_apply i)
  hc.comp_continuousOn hT.2.2.1

/-- Difference of two positions along a trajectory: increment bounded by the integral of the
velocity difference. -/
theorem traj_diff_bound {N : ℕ} (g : Geometry) (s : Sign) (Z0 : LiftConfig N) (T : ℝ)
    (γ : ℝ → LiftConfig N) (hT : TrajectoryOn g s Z0 T γ) (i j : Fin N) (t1 t2 : ℝ)
    (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ T) :
    ‖((γ t2 i).1 - (γ t2 j).1) - ((γ t1 i).1 - (γ t1 j).1)‖ ≤
      ∫ u in Icc t1 t2, ‖(γ u i).2 - (γ u j).2‖ := by
  have hsub : Icc t1 t2 ⊆ Icc 0 T := Icc_subset_Icc h1 h2
  refine ftc_norm_bound (p := fun t => (γ t i).1 - (γ t j).1)
    (w := fun u => (γ u i).2 - (γ u j).2) h12 ?_ ?_ ?_
  · exact ((traj_pos_continuousOn g s Z0 T γ hT i).sub
      (traj_pos_continuousOn g s Z0 T γ hT j)).mono hsub
  · intro u hu
    have hu' : u ∈ Ioo 0 T := ⟨lt_of_le_of_lt h1 hu.1, lt_of_lt_of_le hu.2 h2⟩
    exact (traj_pos_hasDeriv g s Z0 T γ hT i u hu').sub (traj_pos_hasDeriv g s Z0 T γ hT j u hu')
  · exact ((traj_vel_continuousOn g s Z0 T γ hT i).sub
      (traj_vel_continuousOn g s Z0 T γ hT j)).mono hsub

theorem traj_single_bound {N : ℕ} (g : Geometry) (s : Sign) (Z0 : LiftConfig N) (T : ℝ)
    (γ : ℝ → LiftConfig N) (hT : TrajectoryOn g s Z0 T γ) (i : Fin N) (t1 t2 : ℝ)
    (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ T) :
    ‖(γ t2 i).1 - (γ t1 i).1‖ ≤ ∫ u in Icc t1 t2, ‖(γ u i).2‖ := by
  have hsub : Icc t1 t2 ⊆ Icc 0 T := Icc_subset_Icc h1 h2
  refine ftc_norm_bound (p := fun t => (γ t i).1) (w := fun u => (γ u i).2) h12 ?_ ?_ ?_
  · exact (traj_pos_continuousOn g s Z0 T γ hT i).mono hsub
  · intro u hu
    exact traj_pos_hasDeriv g s Z0 T γ hT i u ⟨lt_of_le_of_lt h1 hu.1, lt_of_lt_of_le hu.2 h2⟩
  · exact (traj_vel_continuousOn g s Z0 T γ hT i).mono hsub

/-- Plan lemma `path_length`: the distance of particle `i` moves at most the integral of its speed. -/
theorem path_length (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (hN : 2 ≤ N) (Z : Config g N)
    (t₁ t₂ : ℝ) (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (hs : survives g s t₂ Z) (i : Fin N) :
    distance g ((liveFlow g s t₂ Z i).1).val ((liveFlow g s t₁ Z i).1).val ≤
      ∫ u in Icc t₁ t₂, ‖(liveFlow g s u Z i).2‖ := by
  rcases eq_or_lt_of_le h12 with h | h
  · subst h
    simp only [Icc_self, Measure.restrict_singleton]
    have := dist_le_norm_sub g ((liveFlow g s t₁ Z i).1).val ((liveFlow g s t₁ Z i).1).val
    simpa using this
  have hpos : 0 < t₂ := lt_of_le_of_lt h1 h
  have hT := FlowProofs.fb_trajectory_restrict g hg s N Z t₂ hpos hs
  have hb := traj_single_bound g s (FlowProofs.liftConfig g Z) t₂ (fun t => liveLift g s t Z) hT i
    t₁ t₂ h1 h12 le_rfl
  change distance g (wrap g (liveLift g s t₂ Z i).1).val (wrap g (liveLift g s t₁ Z i).1).val ≤ _
  rw [dist_wrap_invariant]
  exact (dist_le_norm_sub g _ _).trans hb

/-- The pair distance of a live state is the distance of the (unwrapped) live lift. -/
theorem pairDist_liveFlow_eq {N : ℕ} (g : Geometry) (s : Sign) (t : ℝ) (Z : Config g N) (i j : Fin N) :
    pairDist g (configPos (liveFlow g s t Z)) i j =
      distance g (liveLift g s t Z i).1 (liveLift g s t Z j).1 :=
  dist_wrap_invariant g (liveLift g s t Z i).1 (liveLift g s t Z j).1

/-- Plan-level helper: the pair distance moves at most the integral of the relative speed. -/
theorem pair_path_length (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (hN : 2 ≤ N)
    (Z : Config g N) (t₁ t₂ : ℝ) (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (hs : survives g s t₂ Z) (i j : Fin N) :
    |pairDist g (configPos (liveFlow g s t₂ Z)) i j - pairDist g (configPos (liveFlow g s t₁ Z)) i j| ≤
      ∫ u in Icc t₁ t₂, ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z j).2‖ := by
  rcases eq_or_lt_of_le h12 with h | h
  · subst h; simp
  have hpos : 0 < t₂ := lt_of_le_of_lt h1 h
  have hT := FlowProofs.fb_trajectory_restrict g hg s N Z t₂ hpos hs
  have hb : ‖(liveLift g s t₂ Z i).1 - (liveLift g s t₂ Z j).1 - ((liveLift g s t₁ Z i).1 - (liveLift g s t₁ Z j).1)‖ ≤
      ∫ u in Icc t₁ t₂, ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z j).2‖ :=
    traj_diff_bound g s (FlowProofs.liftConfig g Z) t₂ (fun t => liveLift g s t Z) hT i j
      t₁ t₂ h1 h12 le_rfl
  rw [pairDist_liveFlow_eq, pairDist_liveFlow_eq]
  have e1 := dist_sub_le g (liveLift g s t₂ Z i).1 (liveLift g s t₂ Z j).1
    (liveLift g s t₁ Z i).1 (liveLift g s t₁ Z j).1
  have e2 := dist_sub_le g (liveLift g s t₁ Z i).1 (liveLift g s t₁ Z j).1
    (liveLift g s t₂ Z i).1 (liveLift g s t₂ Z j).1
  have e2' := norm_sub_rev ((liveLift g s t₁ Z i).1 - (liveLift g s t₁ Z j).1)
    ((liveLift g s t₂ Z i).1 - (liveLift g s t₂ Z j).1)
  rw [abs_sub_le_iff]
  constructor
  · linarith [e1, hb]
  · linarith [e2, e2', hb]

/-- Continuity of the pair distance of the live flow on `[0, T]`. -/
theorem pairDist_liveFlow_continuousOn {N : ℕ} (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (Z : Config g N) (T : ℝ) (hT0 : 0 < T) (hs : survives g s T Z) (i j : Fin N) :
    ContinuousOn (fun u => pairDist g (configPos (liveFlow g s u Z)) i j) (Icc 0 T) := by
  have hT := FlowProofs.fb_trajectory_restrict g hg s N Z T hT0 hs
  have hp : ContinuousOn (fun u => ((liveLift g s u Z i).1, (liveLift g s u Z j).1)) (Icc 0 T) :=
    (traj_pos_continuousOn g s (FlowProofs.liftConfig g Z) T (fun t => liveLift g s t Z) hT i).prodMk
      (traj_pos_continuousOn g s (FlowProofs.liftConfig g Z) T (fun t => liveLift g s t Z) hT j)
  have hc : ContinuousOn (fun u => distance g (liveLift g s u Z i).1 (liveLift g s u Z j).1) (Icc 0 T) :=
    ContinuousOn.comp (g := fun p : Pos × Pos => distance g p.1 p.2)
      (f := fun u => ((liveLift g s u Z i).1, (liveLift g s u Z j).1))
      (dist_continuous_pos g).continuousOn hp (fun _ _ => Set.mem_univ _)
  exact hc.congr (fun u _ => pairDist_liveFlow_eq g s u Z i j)

theorem liveFlow_zero {N : ℕ} (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Z : Config g N)
    (hs : survives g s 0 Z) : liveFlow g s 0 Z = Z := by
  obtain ⟨_, S, hS, γ, hγ⟩ := hs
  have h0 : liveLift g s 0 Z = FlowProofs.liftConfig g Z := by
    rw [FlowProofs.liveLift_eq_liftFlow, FlowProofs.fb_liftFlow_eq g hg s (FlowProofs.liftConfig g Z) S γ hγ 0
      ⟨le_rfl, hγ.1.le⟩ ⟨le_rfl, S, hS, γ, hγ⟩, hγ.2.1]
    rfl
  change FlowProofs.projectConfig g (liveLift g s 0 Z) = Z
  rw [h0]
  exact FlowProofs.fd_project_lift g Z


end ThermalChaos.StopProofs
