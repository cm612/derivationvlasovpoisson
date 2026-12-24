module
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Infra.Flow
public import ThermalChaos.Infra.Flow.Energy
public import ThermalChaos.Infra.Green
public import ThermalChaos.Setting.Equilibrium.Regular
public import ThermalChaos.Infra.Flow.Regularized
public import ThermalChaos.Infra.Flow.Local
public import ThermalChaos.Infra.Torus.Bounds
public import ThermalChaos.Infra.Torus.Green

/-! Gate E2b, block A, ST-5.  Proofs `relForce_bound_proof` (A7a) and `relEnergy_deriv_proof` (A7b) of the
frozen statements `relForce_bound`, `relEnergy_deriv` (`Stop/Work.lean`), with their helpers. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The distance of two points is the norm of their relative vector. -/
theorem dist_eq_norm_relVec (g : Geometry) (x y : Pos) :
    distance g x y = ‖relVec g (x - y)‖ := by
  cases g <;> rfl

/-- Along a trajectory from `Z`, the live lift is the trajectory itself on `[0, S)`. -/
theorem liveLift_eq_traj (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (hN : 2 ≤ N)
    (Z : Config g N) (S : ℝ) (γ : ℝ → LiftConfig N)
    (hγ : TrajectoryOn g s (fun i => lift g (Z i)) S γ) (u : ℝ) (hu0 : 0 ≤ u) (huS : u < S) :
    liveLift g s u Z = γ u := by
  have hsv : survives g s u Z := ⟨hu0, S, huS, γ, hγ⟩
  have hc := Classical.choose_spec (Classical.choose_spec hsv.2).2
  have hlt := (Classical.choose_spec hsv.2).1
  unfold liveLift
  rw [dif_pos hsv]
  exact (local_particle_flow g hg s N hN).2.2.2 _ _ S _ γ hc hγ u
    ⟨hu0, le_min hlt.le huS.le⟩

/-- Near a point at relative distance `< 1/2` from the lattice the periodic relative vector is
affine: `relVec y = y - m` for `y` near `x` with a fixed integer shift `m`. -/
theorem relVec_affine (g : Geometry) (x : Pos) (hx : ‖relVec g x‖ < 1/2) :
    ∃ m : Pos, relVec g x = x - m ∧ ∀ᶠ y in 𝓝 x, relVec g y = y - m := by
  cases g with
  | trap ω =>
    refine ⟨0, by simp [relVec], ?_⟩
    exact Eventually.of_forall (fun y => by simp [relVec])
  | torus =>
    have hcomp : ‖nearRepresentative x‖ < 1/2 := hx
    have hk : ∀ k : Fin 3, ∀ᶠ y in 𝓝 x, ⌊y k + 1/2⌋ = ⌊x k + 1/2⌋ := by
      intro k
      have hk1 : |nearRepresentative x k| < 1/2 :=
        lt_of_le_of_lt (PiLp.norm_apply_le (nearRepresentative x) k) hcomp
      have hz : nearRepresentative x k = x k - (⌊x k + 1/2⌋ : ℝ) := rfl
      rw [hz, abs_lt] at hk1
      have hcont : Continuous (fun y : Pos => y k + 1/2) := by fun_prop
      have hmem := (hcont.tendsto x).eventually
        (Ioo_mem_nhds (a := (⌊x k + 1/2⌋ : ℝ)) (b := (⌊x k + 1/2⌋ : ℝ) + 1)
          (by linarith [hk1.1]) (by linarith [hk1.2]))
      filter_upwards [hmem] with y hy
      exact Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
    refine ⟨WithLp.toLp 2 (fun k : Fin 3 => (⌊x k + 1/2⌋ : ℝ)), ?_, ?_⟩
    · ext k
      change x k - (⌊x k + 1/2⌋ : ℝ) = x k - (⌊x k + 1/2⌋ : ℝ)
      rfl
    · filter_upwards [Filter.eventually_all.2 hk] with y hy
      ext k
      change y k - (⌊y k + 1/2⌋ : ℝ) = y k - (⌊x k + 1/2⌋ : ℝ)
      rw [hy k]

/-- A7b, `ė_ij = ½ w_ij · F_ij` along the live lift, for a close pair (so the periodic distance is
smooth).  One-sided derivative at every alive time `t ≥ 0`.  Here `N₀ = 5` (so that `2q < 1/2`).
Route: `liveLift = γ` on `[0,S)` (uniqueness of trajectories), the velocity difference `w` has
derivative `a_i - a_j`, the distance is `‖relVec(x_ij)‖ = ‖x_ij - m‖` near `t` (`relVec_affine`), and
`d/du (‖w‖²/4 - σq/r) = ½⟨w, a_i - a_j⟩ + σq⟨x,w⟩/r³ = ½⟨w, F⟩`. -/
theorem relEnergy_deriv_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (Z : Config g N) (t : ℝ), 0 ≤ t →
      survives g s t Z → ∀ i j : Fin N, i ≠ j →
        distance g (liveLift g s t Z i).1 (liveLift g s t Z j).1 ≤ 2 * q N →
        HasDerivWithinAt (fun u => liftEnergy g s (liveLift g s u Z) i j)
          ((1/2 : ℝ) * inner ℝ ((liveLift g s t Z i).2 - (liveLift g s t Z j).2)
            (relForce g s (liveLift g s t Z) i j)) (Ici t) t := by
  refine ⟨5, fun N hN5 hN2 Z t ht hs i j hij hd => ?_⟩
  obtain ⟨S, htS, γ, hγ⟩ := hs.2
  have hlive : ∀ u, 0 ≤ u → u < S → liveLift g s u Z = γ u :=
    fun u h0 h1 => liveLift_eq_traj g hg s N hN2 Z S γ hγ u h0 h1
  have hlt : liveLift g s t Z = γ t := hlive t ht htS
  obtain ⟨hdis, hder⟩ := hγ.2.2.2 t ⟨ht, htS.le⟩
  rw [hlt] at hd ⊢
  have hNr : (5 : ℝ) ≤ N := by exact_mod_cast hN5
  have hq : q N ≤ 1/5 := by
    unfold q
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hqpos : 0 < q N := by unfold q; positivity
  -- positions and velocities of the trajectory
  have hpos : ∀ k, HasDerivWithinAt (fun u => (γ u k).1) (γ t k).2 (Icc 0 S) t :=
    fun k => (hasDerivWithinAt_pi.mp hder k).fst
  have hvel : ∀ k, HasDerivWithinAt (fun u => (γ u k).2)
      (particleAcceleration g s (γ t) k) (Icc 0 S) t :=
    fun k => (hasDerivWithinAt_pi.mp hder k).snd
  have hnhd : Icc 0 S ∈ 𝓝[Ici t] t :=
    Filter.mem_of_superset (Ico_mem_nhdsGE htS) (fun u hu => ⟨ht.trans hu.1, hu.2.le⟩)
  have hP' : ∀ k, HasDerivWithinAt (fun u => (γ u k).1) (γ t k).2 (Ici t) t :=
    fun k => (hpos k).mono_of_mem_nhdsWithin hnhd
  have hV' : ∀ k, HasDerivWithinAt (fun u => (γ u k).2)
      (particleAcceleration g s (γ t) k) (Ici t) t :=
    fun k => (hvel k).mono_of_mem_nhdsWithin hnhd
  set P : ℝ → Pos := fun u => (γ u i).1 - (γ u j).1 with hPdef
  set W : ℝ → Pos := fun u => (γ u i).2 - (γ u j).2 with hWdef
  have hPd : HasDerivWithinAt P ((γ t i).2 - (γ t j).2) (Ici t) t := (hP' i).sub (hP' j)
  have hWd : HasDerivWithinAt W (particleAcceleration g s (γ t) i - particleAcceleration g s (γ t) j)
      (Ici t) t := (hV' i).sub (hV' j)
  -- the distance at time t
  have hRt : distance g (γ t i).1 (γ t j).1 = ‖relVec g (P t)‖ := by
    rw [dist_eq_norm_relVec]
  have hRtpos : 0 < distance g (γ t i).1 (γ t j).1 := by
    have h0 := ((geometry_facts).2.2.2.2.2.2.2.1 g (γ t i).1 (γ t j).1).1
    rcases lt_or_eq_of_le h0 with h | h
    · exact h
    · exfalso
      have hmem : (γ t i).1 - (γ t j).1 ∈ singularSet g :=
        ((geometry_facts).2.2.2.2.2.2.2.1 g (γ t i).1 (γ t j).1).2.2.1 h.symm
      exact hdis i j hij hmem
  -- affine structure of the distance near t
  have hxt : ‖relVec g (P t)‖ < 1/2 := by
    rw [← hRt]
    linarith [hd]
  obtain ⟨m, hm0, hmev⟩ := relVec_affine g (P t) hxt
  have hPcont : Tendsto P (𝓝[Ici t] t) (𝓝 (P t)) := hPd.continuousWithinAt
  have hPev : ∀ᶠ u in 𝓝[Ici t] t, relVec g (P u) = P u - m := hPcont.eventually hmev
  have hDist : ∀ᶠ u in 𝓝[Ici t] t, distance g (γ u i).1 (γ u j).1 = ‖P u - m‖ := by
    filter_upwards [hPev] with u hu
    rw [dist_eq_norm_relVec]
    show ‖relVec g (P u)‖ = ‖P u - m‖
    rw [hu]
  have hnorm_t : 0 < ‖P t - m‖ := by
    rw [← hm0, ← hRt]
    exact hRtpos
  have hDt : distance g (γ t i).1 (γ t j).1 = ‖P t - m‖ := by
    rw [hRt, hm0]
  have hQ : HasDerivWithinAt (fun u => ‖P u - m‖ ^ 2)
      (2 * inner ℝ (P t - m) ((γ t i).2 - (γ t j).2)) (Ici t) t :=
    (hPd.sub_const m).norm_sq
  have hsq := hQ.sqrt (pow_ne_zero 2 hnorm_t.ne')
  have hsqne : √(‖P t - m‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hdv := (hasDerivWithinAt_const t (Ici t) (s.val * q N)).div hsq hsqne
  have hW2 := (hWd.norm_sq).div_const 4
  have hG := hW2.sub hdv
  have hE : (fun u => liftEnergy g s (γ u) i j) =ᶠ[𝓝[Ici t] t]
      (fun u => ‖W u‖ ^ 2 / 4 - s.val * q N / √(‖P u - m‖ ^ 2)) := by
    filter_upwards [hDist] with u hu
    unfold liftEnergy
    rw [hu, Real.sqrt_sq (norm_nonneg _)]
  have hEt : liftEnergy g s (γ t) i j = ‖W t‖ ^ 2 / 4 - s.val * q N / √(‖P t - m‖ ^ 2) := by
    unfold liftEnergy
    rw [hDt, Real.sqrt_sq (norm_nonneg _)]
  have hE1 := hG.congr_of_eventuallyEq hE hEt
  have hEL : (fun u => liftEnergy g s (liveLift g s u Z) i j) =ᶠ[𝓝[Ici t] t]
      (fun u => liftEnergy g s (γ u) i j) := by
    have hI : ∀ᶠ u in 𝓝[Ici t] t, u ∈ Ico t S := Ico_mem_nhdsGE htS
    filter_upwards [hI] with u hu
    rw [hlive u (ht.trans hu.1) hu.2]
  have hE2 := hE1.congr_of_eventuallyEq hEL (by simp only [hlt])
  refine hE2.congr_deriv ?_
  unfold relForce
  rw [inner_add_right, real_inner_smul_right, hDt]
  have hv : relVec g ((γ t i).1 - (γ t j).1) = P t - m := hm0
  rw [hv, show (γ t i).2 - (γ t j).2 = W t from rfl]
  have ha : √(‖P t - m‖ ^ 2) = ‖P t - m‖ := Real.sqrt_sq (norm_nonneg _)
  rw [ha, real_inner_comm (W t) (P t - m)]
  have hn : ‖P t - m‖ ≠ 0 := hnorm_t.ne'
  field_simp
  ring

/-! ### Near-field gradient of the Green function and the force bound (A7a) -/

theorem dist_sub_zero (g : Geometry) (x y : Pos) : distance g (x - y) 0 = distance g x y := by
  rw [dist_eq_norm_relVec, dist_eq_norm_relVec, sub_zero]

/-- The gradient of the (even) Green function is odd off the singular set. -/
theorem green_grad_odd (g : Geometry) (hg : ValidGeometry g) (x : Pos) (hx : x ∉ singularSet g) :
    gradient (green g) (-x) = -gradient (green g) x := by
  obtain ⟨C, -, -, hGc, heven, -, -⟩ := green_bounds g hg
  have hopen : IsOpen (singularSet g)ᶜ := (FlowProofs.fa_singular_closed g).isOpen_compl
  have hdiff : ∀ y, y ∉ singularSet g → DifferentiableAt ℝ (green g) y := fun y hy =>
    ((hGc.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by simp))
  have hneg : -x ∉ singularSet g := by
    cases g with
    | torus =>
      intro h
      apply hx
      intro i
      obtain ⟨n, hn⟩ := h i
      exact ⟨-n, by simp only [PiLp.neg_apply] at hn; push_cast; linarith⟩
    | trap ω =>
      intro h
      apply hx
      simpa [singularSet] using h
  have hcomp : HasFDerivAt (fun z => green g (-z))
      ((fderiv ℝ (green g) (-x)).comp (-ContinuousLinearMap.id ℝ Pos)) x := by
    have h1 := (hdiff (-x) hneg).hasFDerivAt
    have h2 : HasFDerivAt (fun z : Pos => -z) (-ContinuousLinearMap.id ℝ Pos) x :=
      (hasFDerivAt_id x).neg
    exact h1.comp x h2
  have h3 : HasFDerivAt (green g) ((fderiv ℝ (green g) (-x)).comp (-ContinuousLinearMap.id ℝ Pos)) x :=
    hcomp.congr_of_eventuallyEq (Eventually.of_forall (fun z => (heven z).symm))
  have hfd : fderiv ℝ (green g) x = -fderiv ℝ (green g) (-x) := by
    rw [h3.fderiv]
    ext v
    simp
  unfold gradient
  rw [hfd, map_neg, neg_neg]

/-- Near-field gradient: `∇G(x) + (r³)⁻¹ relVec x` is bounded for `0 < r ≤ R` (`r = distance x 0`). -/
theorem grad_green_near (g : Geometry) (hg : ValidGeometry g) :
    ∃ M R : ℝ, 0 < R ∧ ∀ x : Pos, x ∉ singularSet g → distance g x 0 ≤ R →
      ‖gradient (green g) x + (distance g x 0 ^ 3)⁻¹ • relVec g x‖ ≤ M := by
  cases g with
  | trap ω =>
    refine ⟨0, 1, one_pos, fun x hx _ => ?_⟩
    have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact Set.mem_singleton 0)
    have hgr : gradient (green (.trap ω)) x = -(‖x‖⁻¹ ^ 3) • x := GreenProofs.gc_invRadius_gradient hx0
    have hd : distance (.trap ω) x 0 = ‖x‖ := by simp [distance]
    have hrel : relVec (.trap ω) x = x := rfl
    rw [hgr, hd, hrel, inv_pow, neg_smul, neg_add_cancel, norm_zero]
  | torus =>
    obtain ⟨hspec, -⟩ := torusGreen_facts
    obtain ⟨R, hR0, hR1, h, hh, hnear⟩ := hspec.singular
    have hgh : Continuous (gradient h) := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp (hh.continuous_fderiv (by norm_num))
    obtain ⟨Mh, hMh⟩ := (isCompact_closedBall (0 : Pos) (R/2)).exists_bound_of_continuousOn
      hgh.continuousOn
    refine ⟨Mh, R/2, by linarith, fun x hx hdx => ?_⟩
    have hxy := (GreenProofs.gc_nearRep x).1
    have hd : distance .torus x 0 = ‖nearRepresentative x‖ := by
      unfold distance; rw [sub_zero]
    have hy_norm : ‖nearRepresentative x‖ ≤ R/2 := by rw [← hd]; exact hdx
    have hy0 : nearRepresentative x ≠ 0 := by
      intro h0
      apply hx
      have hh0 := hxy
      rw [h0, sub_zero] at hh0
      exact hh0
    have hpos : 0 < ‖nearRepresentative x‖ := norm_pos_iff.2 hy0
    have hlt : ‖nearRepresentative x‖ < R := by linarith
    have hperiod : gradient torusGreen x = gradient torusGreen (nearRepresentative x) := by
      have := GreenProofs.gc_gradient_periodic hspec.periodic (nearRepresentative x)
        (x - nearRepresentative x) hxy
      have e : nearRepresentative x + (x - nearRepresentative x) = x := by abel
      rw [e] at this
      exact this
    have hev : torusGreen =ᶠ[𝓝 (nearRepresentative x)] fun z => invRadius z + h z := by
      have hopen : ∀ᶠ z in 𝓝 (nearRepresentative x), 0 < ‖z‖ ∧ ‖z‖ < R := by
        have h1 := (continuous_norm.tendsto (nearRepresentative x)).eventually (Ioi_mem_nhds hpos)
        have h2 := (continuous_norm.tendsto (nearRepresentative x)).eventually (Iio_mem_nhds hlt)
        filter_upwards [h1, h2] with z hz1 hz2
        exact ⟨hz1, hz2⟩
      filter_upwards [hopen] with z hz
      exact hnear z hz.1 hz.2
    have hdi : DifferentiableAt ℝ invRadius (nearRepresentative x) :=
      (GreenProofs.gc_invRadius_smooth.contDiffAt
        (isOpen_compl_singleton.mem_nhds hy0)).differentiableAt (by norm_num)
    have hdh : DifferentiableAt ℝ h (nearRepresentative x) :=
      (hh.differentiable (by simp)) _
    have hgrad : gradient torusGreen (nearRepresentative x) =
        gradient invRadius (nearRepresentative x) + gradient h (nearRepresentative x) := by
      have hsum : fderiv ℝ (fun z => invRadius z + h z) (nearRepresentative x) =
          fderiv ℝ invRadius (nearRepresentative x) + fderiv ℝ h (nearRepresentative x) :=
        fderiv_add hdi hdh
      unfold gradient
      rw [hev.fderiv_eq, hsum, map_add]
    have hinv := GreenProofs.gc_invRadius_gradient hy0
    have hfin : gradient torusGreen x + ((distance .torus x 0) ^ 3)⁻¹ • relVec .torus x =
        gradient h (nearRepresentative x) := by
      change gradient torusGreen x + ((distance .torus x 0) ^ 3)⁻¹ • nearRepresentative x = _
      rw [hperiod, hgrad, hinv, hd, inv_pow, neg_smul]
      abel
    show ‖gradient torusGreen x + ((distance .torus x 0) ^ 3)⁻¹ • relVec .torus x‖ ≤ Mh
    rw [hfin]
    exact hMh _ (mem_closedBall_zero_iff.2 hy_norm)

/-- `∇W` is Lipschitz in the distance (trap: `∇W = ω² x`; torus: `W = 0`). -/
theorem gradW_dist (g : Geometry) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Pos, ‖gradient (W g) x - gradient (W g) y‖ ≤ L * distance g x y := by
  cases g with
  | torus =>
    refine ⟨0, le_refl _, fun x y => ?_⟩
    have hW0 : W .torus = fun _ => (0:ℝ) := rfl
    rw [hW0]
    simp [gradient]
  | trap ω =>
    refine ⟨ω ^ 2, sq_nonneg ω, fun x y => ?_⟩
    rw [FlowProofs.fd_trap_gradient, FlowProofs.fd_trap_gradient, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (sq_nonneg ω)]
    exact le_of_eq rfl

/-- Splitting a sum over `l ≠ i` at the partner `j`. -/
theorem sum_ne_split {N : ℕ} {E : Type*} [AddCommGroup E] (i j : Fin N) (hij : i ≠ j) (f : Fin N → E) :
    ∑ l ∈ Finset.univ.filter (fun l => l ≠ i), f l =
      f j + ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j), f l := by
  have hmem : j ∈ Finset.univ.filter (fun l => l ≠ i) := by simp [hij.symm]
  rw [← Finset.add_sum_erase _ f hmem]
  congr 2
  ext l
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- A7a (TeX L608-609): bound on the non-singular part of the relative force for a close pair. -/
theorem relForce_bound_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Y : LiftConfig N, distinct g Y →
      ∀ i j : Fin N, i ≠ j → distance g (Y i).1 (Y j).1 ≤ 2 * q N →
        ‖relForce g s Y i j‖ ≤ C * (1 + q N * ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
          (distance g (Y i).1 (Y l).1 ^ (-2 : ℝ) + distance g (Y j).1 (Y l).1 ^ (-2 : ℝ))) := by
  obtain ⟨M, R, hR, hnf⟩ := grad_green_near g hg
  obtain ⟨CG, hCG, -, -, -, hgb, -⟩ := green_bounds g hg
  obtain ⟨L, hL0, hL⟩ := gradW_dist g
  have hsabs : |s.val| = 1 := by cases s <;> simp [Sign.val]
  refine ⟨L + 2 * |M| + 3 * CG, by have := abs_nonneg M; linarith,
    ⌈2 / R⌉₊ + 5, fun N hN hN2 Y hY i j hij hd => ?_⟩
  have hN5 : (5 : ℝ) ≤ N := by exact_mod_cast (by omega : 5 ≤ N)
  have hq_def : q N = (N : ℝ)⁻¹ := rfl
  have hqN : q N * N = 1 := by
    rw [hq_def]; field_simp
  have hqpos : 0 < q N := by rw [hq_def]; positivity
  have hq1 : q N ≤ 1 / 5 := by nlinarith
  have hdR2 : 2 * q N ≤ R := by
    have h1 : 2 / R ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈2 / R⌉₊ ≤ N))
    have h2 : 2 ≤ (N : ℝ) * R := (div_le_iff₀ hR).1 h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hqpos.le]
  have hdle1 : distance g (Y i).1 (Y j).1 ≤ 1 := by linarith
  -- the Green gradient bound per pair
  have hgl : ∀ k l : Fin N, k ≠ l → ‖gradient (green g) ((Y k).1 - (Y l).1)‖ ≤
      CG * (1 + distance g (Y k).1 (Y l).1 ^ (-2 : ℝ)) := by
    intro k l hkl
    have := (hgb _ (hY k l hkl)).2.2.1
    rwa [dist_sub_zero] at this
  -- the force identity
  have hsplit_i : ∑ l ∈ Finset.univ.filter (fun l => l ≠ i), gradient (green g) ((Y i).1 - (Y l).1) =
      gradient (green g) ((Y i).1 - (Y j).1) + ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
        gradient (green g) ((Y i).1 - (Y l).1) :=
    sum_ne_split i j hij (fun l => gradient (green g) ((Y i).1 - (Y l).1))
  have hsplit_j : ∑ l ∈ Finset.univ.filter (fun l => l ≠ j), gradient (green g) ((Y j).1 - (Y l).1) =
      gradient (green g) ((Y j).1 - (Y i).1) + ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
        gradient (green g) ((Y j).1 - (Y l).1) := by
    have h := sum_ne_split j i hij.symm (fun l => gradient (green g) ((Y j).1 - (Y l).1))
    have hcomm : Finset.univ.filter (fun l => l ≠ j ∧ l ≠ i) =
        Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j) := by
      ext l; simp [and_comm]
    rw [hcomm] at h
    exact h
  have hodd : gradient (green g) ((Y j).1 - (Y i).1) =
      -gradient (green g) ((Y i).1 - (Y j).1) := by
    rw [← neg_sub]
    exact green_grad_odd g hg _ (hY i j hij)
  have hF : relForce g s Y i j =
      -(gradient (W g) (Y i).1 - gradient (W g) (Y j).1) +
        (2 * s.val * q N) • (gradient (green g) ((Y i).1 - (Y j).1) +
          ((distance g (Y i).1 (Y j).1) ^ 3)⁻¹ • relVec g ((Y i).1 - (Y j).1)) +
      (s.val * q N) • (∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
          gradient (green g) ((Y i).1 - (Y l).1) -
        ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j), gradient (green g) ((Y j).1 - (Y l).1)) := by
    unfold relForce particleAcceleration
    rw [hsplit_i, hsplit_j, hodd, div_eq_mul_inv, mul_smul]
    module
  rw [hF]
  have hdist_nonneg : ∀ x y : Pos, 0 ≤ distance g x y :=
    fun x y => ((geometry_facts).2.2.2.2.2.2.2.1 g x y).1
  set F := Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j) with hFdef
  have hV : ‖gradient (green g) ((Y i).1 - (Y j).1) +
      ((distance g (Y i).1 (Y j).1) ^ 3)⁻¹ • relVec g ((Y i).1 - (Y j).1)‖ ≤ |M| := by
    have h := hnf ((Y i).1 - (Y j).1) (hY i j hij) (by rw [dist_sub_zero]; linarith)
    rw [dist_sub_zero] at h
    exact h.trans (le_abs_self M)
  have hWb : ‖gradient (W g) (Y i).1 - gradient (W g) (Y j).1‖ ≤ L := by
    refine (hL _ _).trans ?_
    exact mul_le_of_le_one_right hL0 hdle1
  have hFi : ‖∑ l ∈ F, gradient (green g) ((Y i).1 - (Y l).1)‖ ≤
      ∑ l ∈ F, CG * (1 + distance g (Y i).1 (Y l).1 ^ (-2 : ℝ)) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => hgl i l (Finset.mem_filter.1 hl).2.1.symm)
  have hFj : ‖∑ l ∈ F, gradient (green g) ((Y j).1 - (Y l).1)‖ ≤
      ∑ l ∈ F, CG * (1 + distance g (Y j).1 (Y l).1 ^ (-2 : ℝ)) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => hgl j l (Finset.mem_filter.1 hl).2.2.symm)
  have hcard : (F.card : ℝ) ≤ N := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun l => l ≠ i ∧ l ≠ j)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hsumeq : ∑ l ∈ F, CG * (1 + distance g (Y i).1 (Y l).1 ^ (-2 : ℝ)) +
      ∑ l ∈ F, CG * (1 + distance g (Y j).1 (Y l).1 ^ (-2 : ℝ)) =
      2 * CG * F.card + CG * ∑ l ∈ F, (distance g (Y i).1 (Y l).1 ^ (-2 : ℝ) +
        distance g (Y j).1 (Y l).1 ^ (-2 : ℝ)) := by
    have e : ∀ l ∈ F, CG * (1 + distance g (Y i).1 (Y l).1 ^ (-2 : ℝ)) +
        CG * (1 + distance g (Y j).1 (Y l).1 ^ (-2 : ℝ)) =
        2 * CG + CG * (distance g (Y i).1 (Y l).1 ^ (-2 : ℝ) +
          distance g (Y j).1 (Y l).1 ^ (-2 : ℝ)) := fun l _ => by ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.mul_sum]
    ring
  have hX : 0 ≤ q N * ∑ l ∈ F, (distance g (Y i).1 (Y l).1 ^ (-2 : ℝ) +
      distance g (Y j).1 (Y l).1 ^ (-2 : ℝ)) := by
    apply mul_nonneg hqpos.le
    apply Finset.sum_nonneg
    intro l _
    exact add_nonneg (Real.rpow_nonneg (hdist_nonneg _ _) _) (Real.rpow_nonneg (hdist_nonneg _ _) _)
  have hc2 : |2 * s.val * q N| = 2 * q N := by
    rw [abs_mul, abs_mul, hsabs, abs_two, abs_of_pos hqpos]
    ring
  have hcF : |s.val * q N| = q N := by
    rw [abs_mul, hsabs, one_mul, abs_of_pos hqpos]
  have hA : ‖-(gradient (W g) (Y i).1 - gradient (W g) (Y j).1)‖ ≤ L := by
    rw [norm_neg]; exact hWb
  have hB : ‖(2 * s.val * q N) • (gradient (green g) ((Y i).1 - (Y j).1) +
      ((distance g (Y i).1 (Y j).1) ^ 3)⁻¹ • relVec g ((Y i).1 - (Y j).1))‖ ≤ 2 * q N * |M| := by
    rw [norm_smul, Real.norm_eq_abs, hc2]
    exact mul_le_mul_of_nonneg_left (hV.trans (le_refl _)) (by positivity)
  have hC : ‖(s.val * q N) • (∑ l ∈ F, gradient (green g) ((Y i).1 - (Y l).1) -
      ∑ l ∈ F, gradient (green g) ((Y j).1 - (Y l).1))‖ ≤
      q N * (∑ l ∈ F, CG * (1 + distance g (Y i).1 (Y l).1 ^ (-2 : ℝ)) +
        ∑ l ∈ F, CG * (1 + distance g (Y j).1 (Y l).1 ^ (-2 : ℝ))) := by
    rw [norm_smul, Real.norm_eq_abs, hcF]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hFi hFj)) hqpos.le
  have hq_card : q N * (F.card : ℝ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hcard hqpos.le
    linarith [hqN]
  set A := -(gradient (W g) (Y i).1 - gradient (W g) (Y j).1) with hAdef
  set B := (2 * s.val * q N) • (gradient (green g) ((Y i).1 - (Y j).1) +
      ((distance g (Y i).1 (Y j).1) ^ 3)⁻¹ • relVec g ((Y i).1 - (Y j).1)) with hBdef
  set Cc := (s.val * q N) • (∑ l ∈ F, gradient (green g) ((Y i).1 - (Y l).1) -
      ∑ l ∈ F, gradient (green g) ((Y j).1 - (Y l).1)) with hCdef
  have htri : ‖A + B + Cc‖ ≤ ‖A‖ + ‖B‖ + ‖Cc‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [hsumeq] at hC
  have hqM : 2 * q N * |M| ≤ 2 * |M| := by
    have := abs_nonneg M
    nlinarith
  have hqc : q N * (2 * CG * F.card) ≤ 2 * CG := by nlinarith
  have hfinal1 : ‖A‖ + ‖B‖ + ‖Cc‖ ≤ L + 2 * |M| + 2 * CG + CG * (q N * ∑ l ∈ F, (distance g (Y i).1 (Y l).1 ^ (-2 : ℝ) +
      distance g (Y j).1 (Y l).1 ^ (-2 : ℝ))) := by
    have hXX : q N * (CG * ∑ l ∈ F, (distance g (Y i).1 (Y l).1 ^ (-2 : ℝ) +
        distance g (Y j).1 (Y l).1 ^ (-2 : ℝ))) = CG * (q N * ∑ l ∈ F, (distance g (Y i).1 (Y l).1 ^ (-2 : ℝ) +
        distance g (Y j).1 (Y l).1 ^ (-2 : ℝ))) := by ring
    nlinarith [hA, hB, hC, hqM, hqc, hXX]
  refine htri.trans (hfinal1.trans ?_)
  have hCG3 : CG ≤ 3 * CG := by linarith
  have hLM : 0 ≤ L + 2 * |M| := by have := abs_nonneg M; linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hCG3) hX, mul_nonneg hCG.le hX, abs_nonneg M]

end ThermalChaos.StopProofs
