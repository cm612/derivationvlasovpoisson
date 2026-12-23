module

public import VPFPChaos.Hierarchy.Stop

/-!
# FrameShift: the change of frame of the regularised process (S5, blueprint `frame_shift`)

For the whole space (`I.geom = .whole`) the regularised process started from the transformed datum
`thetaInit (z_0, Y, B_0)` is, pathwise, the process of the original datum shifted by `(-X_1(0) + Y + t B_0,
+B_0)` (blueprint `frame_shift`, paper `eq:frame`). The proof: the shifted candidate solves the same
integral equations (the force depends on differences only, the noise cancels), and the difference of
two solutions of the integral equations with a Lipschitz force vanishes by Gronwall on `[0, t]`.

Deviation from the blueprint: `frame_shift` takes the hypothesis `hK : RegKernel I ρ Kt` (the force
must be Lipschitz for uniqueness; every use of the blueprint has it).
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open CoulombCutoff MeasureTheory ProbabilityTheory Metric Set Filter Topology VPFPChaos.Dynkin
open scoped NNReal ENNReal
open Classical

/-- Uniqueness for two paths satisfying the same integral equations with a Lipschitz force
(Gronwall on `[0, t]`): the distance `E x = dist (A x) (B x)` satisfies `E ≤ (1 + L) ∫_0^x E`. -/
theorem frame_pathwise {N : ℕ} {Kt : Pos → Pos} {L : NNReal} (hL : LipschitzWith L (forceKt Kt N))
    {A B : ℝ≥0 → Config N} (hA : Continuous A) (hB : Continuous B)
    (hpos : ∀ (t : ℝ≥0) (i : Fin N), (A t i).1 - (B t i).1 =
      ∫ u in (0 : ℝ)..(t : ℝ), ((A u.toNNReal i).2 - (B u.toNNReal i).2))
    (hvel : ∀ (t : ℝ≥0) (i : Fin N), (A t i).2 - (B t i).2 =
      ∫ u in (0 : ℝ)..(t : ℝ), (forceKt Kt N (A u.toNNReal) i - forceKt Kt N (B u.toNNReal) i))
    (t : ℝ≥0) : A t = B t := by
  have hLnn : (0 : ℝ) ≤ L := L.2
  set E : ℝ → ℝ := fun x => dist (A x.toNNReal) (B x.toNNReal) with hE_def
  have hEc : Continuous E := (hA.dist hB).comp continuous_real_toNNReal
  have hEnn : ∀ x, 0 ≤ E x := fun x => dist_nonneg
  set F : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, E u with hF_def
  have hFd : ∀ x, HasDerivAt F (E x) x := fun x => (hEc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hF0 : ∀ x, 0 ≤ x → 0 ≤ F x := fun x hx =>
    intervalIntegral.integral_nonneg hx (fun u _ => hEnn u)
  have hcoordS : ∀ (u : ℝ) (i : Fin N), dist (A u.toNNReal i).2 (B u.toNNReal i).2 ≤ E u := by
    intro u i
    refine le_trans ?_ (dist_le_pi_dist (A u.toNNReal) (B u.toNNReal) i)
    rw [Prod.dist_eq]
    exact le_max_right _ _
  have hfS : ∀ (u : ℝ) (i : Fin N),
      dist (forceKt Kt N (A u.toNNReal) i) (forceKt Kt N (B u.toNNReal) i) ≤ (L : ℝ) * E u := by
    intro u i
    refine le_trans (dist_le_pi_dist _ _ i) ?_
    exact hL.dist_le_mul _ _
  have hpos' : ∀ x : ℝ, 0 ≤ x → ∀ i : Fin N, (A x.toNNReal i).1 - (B x.toNNReal i).1 =
      ∫ u in (0 : ℝ)..x, ((A u.toNNReal i).2 - (B u.toNNReal i).2) := by
    intro x hx i
    have h := hpos x.toNNReal i
    rwa [Real.coe_toNNReal x hx] at h
  have hvel' : ∀ x : ℝ, 0 ≤ x → ∀ i : Fin N, (A x.toNNReal i).2 - (B x.toNNReal i).2 =
      ∫ u in (0 : ℝ)..x, (forceKt Kt N (A u.toNNReal) i - forceKt Kt N (B u.toNNReal) i) := by
    intro x hx i
    have h := hvel x.toNNReal i
    rwa [Real.coe_toNNReal x hx] at h
  have hpd : ∀ x : ℝ, 0 ≤ x → ∀ i : Fin N, dist (A x.toNNReal i).1 (B x.toNNReal i).1 ≤ F x := by
    intro x hx i
    rw [dist_eq_norm, hpos' x hx i]
    refine intervalIntegral.norm_integral_le_of_norm_le hx
      (Filter.Eventually.of_forall fun u _ => ?_) (hEc.intervalIntegrable 0 x)
    rw [← dist_eq_norm]
    exact hcoordS u i
  have hvd : ∀ x : ℝ, 0 ≤ x → ∀ i : Fin N, dist (A x.toNNReal i).2 (B x.toNNReal i).2 ≤
      (L : ℝ) * F x := by
    intro x hx i
    rw [dist_eq_norm, hvel' x hx i]
    calc ‖∫ u in (0 : ℝ)..x, (forceKt Kt N (A u.toNNReal) i - forceKt Kt N (B u.toNNReal) i)‖
        ≤ ∫ u in (0 : ℝ)..x, (L : ℝ) * E u :=
          intervalIntegral.norm_integral_le_of_norm_le hx
            (Filter.Eventually.of_forall fun u _ => by
              rw [← dist_eq_norm]
              exact hfS u i)
            ((hEc.const_mul (L : ℝ)).intervalIntegrable 0 x)
      _ = (L : ℝ) * F x := intervalIntegral.integral_const_mul _ _
  have hkey : ∀ x : ℝ, 0 ≤ x → E x ≤ (1 + (L : ℝ)) * F x := by
    intro x hx
    have hFx := hF0 x hx
    show dist (A x.toNNReal) (B x.toNNReal) ≤ (1 + (L : ℝ)) * F x
    rw [dist_pi_le_iff (mul_nonneg (by linarith) hFx)]
    intro i
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · have := hpd x hx i
      nlinarith [mul_nonneg hLnn hFx]
    · have := hvd x hx i
      nlinarith [mul_nonneg hLnn hFx]
  -- Gronwall on `[0, T]` with `T = t`
  have hT : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
  have hF00 : F 0 = 0 := by
    show ∫ u in (0 : ℝ)..0, E u = 0
    exact intervalIntegral.integral_same
  have hFz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := F) (f' := E) (K := 1 + (L : ℝ)) (a := 0) (b := (t : ℝ))
    (fun x _ => (hFd x).continuousAt.continuousWithinAt)
    (fun x _ => (hFd x).hasDerivWithinAt) hF00
    (fun x hx => by
      rw [Real.norm_of_nonneg (hEnn x), Real.norm_of_nonneg (hF0 x hx.1)]
      exact hkey x hx.1)
  have hFt : F (t : ℝ) = 0 := hFz (t : ℝ) ⟨hT, le_rfl⟩
  have hEt : E (t : ℝ) ≤ 0 := by
    have := hkey (t : ℝ) hT
    rw [hFt, mul_zero] at this
    exact this
  have hdist : dist (A t) (B t) = 0 := by
    have h1 : E (t : ℝ) = dist (A t) (B t) := by
      show dist (A (t : ℝ).toNNReal) (B (t : ℝ).toNNReal) = _
      rw [Real.toNNReal_coe]
    have h2 := hEnn (t : ℝ)
    linarith
  exact dist_eq_zero.1 hdist

/-- On `thetaInit` for the whole space the first particle is the reference particle. -/
theorem thetaInit_whole {N : ℕ} [NeZero N] (I : Interaction) (hG : I.geom = .whole)
    (z : Config N) (Y B : Pos) :
    thetaInit I N z Y B = fun i => ((z i).1 - (z 0).1 + Y, (z i).2 + B) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hz : (⟨0, hN⟩ : Fin N) = 0 := Fin.ext (by simp)
  unfold thetaInit
  rw [if_neg (by simp [hG]), dif_pos hN, hz]

/-- The force depends on position differences only. -/
theorem forceKt_shift {N : ℕ} (Kt : Pos → Pos) (z : Config N) (k : Pos) (w : Fin N → Pos)
    (i : Fin N) :
    forceKt Kt N (fun j => ((z j).1 + k, w j)) i = forceKt Kt N z i := by
  unfold forceKt
  simp only [add_sub_add_right_eq_sub]

/-- **S5 (frame change, blueprint `frame_shift`).** For the whole space, the regularised process
started from the transformed datum is, almost surely and for all times, the shifted process of the
original datum: `X_i'(t) = X_i(t) - X_1(0) + Y + t B_0`, `V_i'(t) = V_i(t) + B_0`.
Deviation: the hypothesis `hK : RegKernel I ρ Kt` (Lipschitz force) is added. -/
theorem frame_shift {U' : Type} [MeasurableSpace U'] {I : Interaction} {N : ℕ} [NeZero N]
    (hG : I.geom = .whole) {Kt : Pos → Pos} {ρ : ℝ} (hK : RegKernel I ρ Kt)
    (z0 : U' → Config N) (Y B : U' → Pos) {ν' : Measure U'} {W : Measure C(ℝ≥0, Pos)}
    {Zr0 Zr1 : ℝ≥0 → Samp U' N → Config N} (h0 : IsRegProcess Kt z0 I.σ ν' W Zr0)
    (h1 : IsRegProcess Kt (fun u => thetaInit I N (z0 u) (Y u) (B u)) I.σ ν' W Zr1) :
    ∀ᵐ p ∂(Pr ν' W), ∀ (t : ℝ≥0) (i : Fin N), Zr1 t p i =
      (((Zr0 t p i).1 - (z0 p.1 0).1 + Y p.1 + (t : ℝ) • B p.1), (Zr0 t p i).2 + B p.1) := by
  obtain ⟨L, hL⟩ := forceKt_lipschitz hK N
  filter_upwards [h0.position, h0.velocity, h1.position, h1.velocity] with p hp0 hv0 hp1 hv1
  -- the candidate solution, written with the reference point `Zr0 0 p 0`
  set k : ℝ≥0 → Pos := fun t => -(Zr0 0 p 0).1 + Y p.1 + (t : ℝ) • B p.1 with hk_def
  set Ξ : ℝ≥0 → Config N := fun t i => ((Zr0 t p i).1 + k t, (Zr0 t p i).2 + B p.1) with hΞ_def
  have hk : Continuous k :=
    continuous_const.add (NNReal.continuous_coe.smul continuous_const)
  have hΞc : Continuous Ξ := by
    refine continuous_pi fun i => Continuous.prodMk ?_ ?_
    · exact (continuous_fst.comp ((continuous_apply i).comp (h0.cont p))).add hk
    · exact (continuous_snd.comp ((continuous_apply i).comp (h0.cont p))).add continuous_const
  have hA0 : Zr1 0 p = Ξ 0 := by
    rw [h1.start p]
    show thetaInit I N (z0 p.1) (Y p.1) (B p.1) = Ξ 0
    rw [thetaInit_whole I hG]
    funext i
    simp only [hΞ_def, hk_def, h0.start p, zero_smul, add_zero, NNReal.coe_zero]
    refine Prod.ext ?_ ?_
    · simp only
      abel
    · rfl
  have hfs : ∀ (u : ℝ≥0) (i : Fin N), forceKt Kt N (Ξ u) i = forceKt Kt N (Zr0 u p) i :=
    fun u i => forceKt_shift Kt (Zr0 u p) (k u) (fun j => (Zr0 u p j).2 + B p.1) i
  have hc0 : ∀ i : Fin N, Continuous fun u : ℝ => Zr0 u.toNNReal p i := fun i =>
    (continuous_apply i).comp ((h0.cont p).comp continuous_real_toNNReal)
  have hc1 : ∀ i : Fin N, Continuous fun u : ℝ => Zr1 u.toNNReal p i := fun i =>
    (continuous_apply i).comp ((h1.cont p).comp continuous_real_toNNReal)
  have hall : ∀ t : ℝ≥0, Zr1 t p = Ξ t := by
    refine fun t => frame_pathwise hL (h1.cont p) hΞc ?_ ?_ t
    · intro t i
      show (Zr1 t p i).1 - (Ξ t i).1 =
        ∫ u in (0 : ℝ)..(t : ℝ), ((Zr1 u.toNNReal p i).2 - (Ξ u.toNNReal i).2)
      have hI : ∫ u in (0 : ℝ)..(t : ℝ), (Ξ u.toNNReal i).2 =
          (∫ u in (0 : ℝ)..(t : ℝ), (Zr0 u.toNNReal p i).2) + (t : ℝ) • B p.1 := by
        have e : ∀ u : ℝ, (Ξ u.toNNReal i).2 = (Zr0 u.toNNReal p i).2 + B p.1 := fun u => rfl
        have hz : IntervalIntegrable (fun u : ℝ => (Zr0 u.toNNReal p i).2) volume 0 (t : ℝ) :=
          (continuous_snd.comp (hc0 i)).intervalIntegrable _ _
        have hb : IntervalIntegrable (fun _ : ℝ => B p.1) volume 0 (t : ℝ) :=
          continuous_const.intervalIntegrable _ _
        simp only [e]
        rw [intervalIntegral.integral_add hz hb, intervalIntegral.integral_const, sub_zero]
      have hint1 : IntervalIntegrable (fun u : ℝ => (Zr1 u.toNNReal p i).2) volume 0 (t : ℝ) :=
        (continuous_snd.comp (hc1 i)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun u : ℝ => (Ξ u.toNNReal i).2) volume 0 (t : ℝ) :=
        ((continuous_snd.comp (hc0 i)).add continuous_const).intervalIntegrable _ _
      have hp1' := hp1 t i
      have hp0' := hp0 t i
      have hkt : k t = k 0 + (t : ℝ) • B p.1 := by
        simp only [hk_def, NNReal.coe_zero, zero_smul, add_zero]
      have hΞ1 : (Ξ t i).1 = (Zr0 t p i).1 + k t := rfl
      have hΞ0 : (Ξ 0 i).1 = (Zr0 0 p i).1 + k 0 := rfl
      have hA00 : (Zr1 0 p i).1 = (Ξ 0 i).1 := by rw [hA0]
      rw [intervalIntegral.integral_sub hint1 hint2, hI, hp1', hΞ1, hp0', hkt, hA00, hΞ0]
      abel
    · intro t i
      show (Zr1 t p i).2 - (Ξ t i).2 =
        ∫ u in (0 : ℝ)..(t : ℝ), (forceKt Kt N (Zr1 u.toNNReal p) i -
          forceKt Kt N (Ξ u.toNNReal) i)
      have hfc1 : Continuous fun u : ℝ => forceKt Kt N (Zr1 u.toNNReal p) i :=
        (continuous_apply i).comp (hL.continuous.comp ((h1.cont p).comp continuous_real_toNNReal))
      have hfc0 : Continuous fun u : ℝ => forceKt Kt N (Zr0 u.toNNReal p) i :=
        (continuous_apply i).comp (hL.continuous.comp ((h0.cont p).comp continuous_real_toNNReal))
      simp only [hfs]
      rw [intervalIntegral.integral_sub (hfc1.intervalIntegrable _ _) (hfc0.intervalIntegrable _ _)]
      have hv1' := hv1 t i
      have hv0' := hv0 t i
      have hA02 : (Zr1 0 p i).2 = (Zr0 0 p i).2 + B p.1 := by rw [hA0]
      rw [show (Ξ t i).2 = (Zr0 t p i).2 + B p.1 from rfl, hv1', hv0', hA02]
      abel
  intro t i
  have h := congrFun (hall t) i
  rw [h]
  simp only [hΞ_def, hk_def, h0.start p]
  refine Prod.ext ?_ rfl
  simp only
  abel

end VPFPChaos.Hierarchy

end
