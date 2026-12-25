module

public import ChaosF.Section3.Proofs.CpTime
public import ChaosF.Section3.Proofs.CpTransB
public import ChaosF.Section3.Proofs.CpTest
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! # Part F, Section 3: the fundamental theorem of calculus for one label and one slab of
`cp_balance` (FILE CpBalB1, prefix `cp_`)

For a fixed slab `m` and a trajectory `u ↦ (x u, v u)` with `x' = v` and `v' = a`, the function
`u ↦ s² Σ_{e ∈ 𝒞 m} cp_Term (u, X e u, V e u) (x u, v u)` (no time indicator) has derivative
`cp_Dg + fderiv (velocity) · a` at every interior point of the slab. The transport part is
identified with `cp_Dg` by uniqueness of the derivative along the characteristic
(`cp_g_char_hasDerivAt`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The single box term as a function of the curve point `((u, X, V), (x, v))`. -/
noncomputable def cp_Psi (ε U a w σ : ℝ) (e : cp_Lat) (pz : (ℝ × Pos × Pos) × Phase) : ℝ :=
  cp_Term ε U a w σ e pz.1 pz.2

/-- The slab sum of one slab `m` without time indicator. -/
noncomputable def cp_slabF (ε U s w a σ : ℝ) (C : Finset cp_Lat) (X V : cp_Lat → ℝ → Pos)
    (u : ℝ) (x v : Pos) : ℝ :=
  s ^ 2 * ∑ e ∈ C, cp_Psi ε U a w σ e ((u, X e u, V e u), (x, v))

/-- The derivative of one slab along a trajectory: transport part plus velocity part. -/
noncomputable def cp_slabD (ε U s w : ℝ) (m : ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X V Xd Vd : ℕ → cp_Lat → ℝ → Pos) (u : ℝ) (x v acc : Pos) : ℝ :=
  cp_Dg ε U s w {m} σ σ' a 𝒞 X V (fun k e => Xd k e u) (fun k e => Vd k e u) u x v
    + fderiv ℝ (fun y => cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u x y) v acc

lemma cp_Psi_smooth {ε U : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (a w σ : ℝ) (e : cp_Lat) :
    ContDiff ℝ (⊤ : ℕ∞) (cp_Psi ε U a w σ e) :=
  cp_Term_smooth hε hU a w σ e

/-- Chain rule along a curve `u ↦ (q u, z u)`. -/
lemma cp_chain_curve {ε U : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (a w σ : ℝ) (e : cp_Lat)
    {q : ℝ → ℝ × Pos × Pos} {z : ℝ → Phase} {u0 : ℝ} {dq : ℝ × Pos × Pos} {dz : Phase}
    (hq : HasDerivAt q dq u0) (hz : HasDerivAt z dz u0) :
    HasDerivAt (fun u => cp_Psi ε U a w σ e (q u, z u))
      (fderiv ℝ (cp_Psi ε U a w σ e) (q u0, z u0) (dq, dz)) u0 := by
  have hd : HasFDerivAt (cp_Psi ε U a w σ e) (fderiv ℝ (cp_Psi ε U a w σ e) (q u0, z u0))
      (q u0, z u0) :=
    ((cp_Psi_smooth hε hU a w σ e).differentiable (by simp)).differentiableAt.hasFDerivAt
  exact hd.comp_hasDerivAt u0 (hq.prodMk hz)

/-- The velocity derivative of one box term, at fixed position and time. -/
lemma cp_Psi_vel_diff {ε U : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (a w σ : ℝ) (e : cp_Lat)
    (q0 : ℝ × Pos × Pos) (x0 : Pos) :
    Differentiable ℝ (fun y : Pos => cp_Psi ε U a w σ e (q0, (x0, y))) := by
  have h1 := (cp_Psi_smooth hε hU a w σ e).differentiable (by simp)
  have h2 : Differentiable ℝ (fun y : Pos => ((q0, (x0, y)) : (ℝ × Pos × Pos) × Phase)) :=
    (differentiable_const _).prodMk ((differentiable_const _).prodMk differentiable_id)
  exact h1.comp h2

/-- The velocity derivative of one box term is the derivative along the velocity in the
direction `(0, (0, a))`. -/
lemma cp_fderiv_z {ε U : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (a w σ : ℝ) (e : cp_Lat)
    (q0 : ℝ × Pos × Pos) (x0 v0 a0 : Pos) :
    fderiv ℝ (cp_Psi ε U a w σ e) (q0, (x0, v0)) (0, (0, a0))
      = fderiv ℝ (fun y => cp_Psi ε U a w σ e (q0, (x0, y))) v0 a0 := by
  have hf : HasDerivAt (fun u : ℝ => v0 + u • a0) a0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a0).const_add v0
  have hz : HasDerivAt (fun u : ℝ => (x0, v0 + u • a0)) ((0 : Pos), a0) 0 :=
    (hasDerivAt_const (0 : ℝ) x0).prodMk hf
  have h1 := cp_chain_curve hε hU a w σ e (q := fun _ => q0) (dq := 0)
    (hasDerivAt_const (0 : ℝ) q0) hz
  have hh : HasFDerivAt (fun y => cp_Psi ε U a w σ e (q0, (x0, y)))
      (fderiv ℝ (fun y => cp_Psi ε U a w σ e (q0, (x0, y))) v0) v0 :=
    ((cp_Psi_vel_diff hε hU a w σ e q0 x0) v0).hasFDerivAt
  have hh' : HasFDerivAt (fun y => cp_Psi ε U a w σ e (q0, (x0, y)))
      (fderiv ℝ (fun y => cp_Psi ε U a w σ e (q0, (x0, y))) v0) ((fun u : ℝ => v0 + u • a0) 0) := by
    simpa using hh
  have h2 : HasDerivAt ((fun y => cp_Psi ε U a w σ e (q0, (x0, y))) ∘ (fun u : ℝ => v0 + u • a0))
      (fderiv ℝ (fun y => cp_Psi ε U a w σ e (q0, (x0, y))) v0 a0) 0 :=
    hh'.comp_hasDerivAt (0 : ℝ) hf
  have h3 : HasDerivAt (fun u : ℝ => cp_Psi ε U a w σ e (q0, (x0, v0 + u • a0)))
      (fderiv ℝ (cp_Psi ε U a w σ e) (q0, (x0, v0)) (0, (0, a0))) 0 := by
    simpa using h1
  exact h3.unique h2

/-- The slab sum along a general curve `τ ↦ (T τ, X τ, V τ, x τ, v τ)`. -/
lemma cp_slabF_curve {ε U : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (s w a σ : ℝ) (C : Finset cp_Lat)
    (T : ℝ → ℝ) (Xc Vc : cp_Lat → ℝ → Pos) (Xd Vd : cp_Lat → Pos) (τ0 : ℝ) (x v : ℝ → Pos)
    (a0 : Pos) (hT : HasDerivAt T 1 τ0) (hX : ∀ e ∈ C, HasDerivAt (Xc e) (Xd e) τ0)
    (hV : ∀ e ∈ C, HasDerivAt (Vc e) (Vd e) τ0) (hx : HasDerivAt x (v τ0) τ0)
    (hv : HasDerivAt v a0 τ0) :
    HasDerivAt (fun τ => s ^ 2 * ∑ e ∈ C, cp_Psi ε U a w σ e ((T τ, Xc e τ, Vc e τ), (x τ, v τ)))
      (s ^ 2 * ∑ e ∈ C, fderiv ℝ (cp_Psi ε U a w σ e)
        ((T τ0, Xc e τ0, Vc e τ0), (x τ0, v τ0)) ((1, Xd e, Vd e), (v τ0, a0))) τ0 := by
  have hterm : ∀ e ∈ C, HasDerivAt (fun τ => cp_Psi ε U a w σ e ((T τ, Xc e τ, Vc e τ), (x τ, v τ)))
      (fderiv ℝ (cp_Psi ε U a w σ e) ((T τ0, Xc e τ0, Vc e τ0), (x τ0, v τ0))
        ((1, Xd e, Vd e), (v τ0, a0))) τ0 := fun e he =>
    cp_chain_curve hε hU a w σ e (hT.prodMk ((hX e he).prodMk (hV e he))) (hx.prodMk hv)
  exact (HasDerivAt.fun_sum (A := fun e τ => cp_Psi ε U a w σ e ((T τ, Xc e τ, Vc e τ), (x τ, v τ)))
    hterm).const_mul (s ^ 2)

/-- The velocity derivative of the slab sum, in the direction `(0, (0, a0))`. -/
lemma cp_slabF_fderiv_vel {ε U : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (s w a σ : ℝ) (C : Finset cp_Lat)
    (X V : cp_Lat → ℝ → Pos) (u : ℝ) (x v a0 : Pos) :
    fderiv ℝ (fun y => cp_slabF ε U s w a σ C X V u x y) v a0
      = s ^ 2 * ∑ e ∈ C, fderiv ℝ (cp_Psi ε U a w σ e) ((u, X e u, V e u), (x, v)) (0, (0, a0)) := by
  have hd : ∀ e ∈ C, HasFDerivAt (fun y => cp_Psi ε U a w σ e ((u, X e u, V e u), (x, y)))
      (fderiv ℝ (fun y => cp_Psi ε U a w σ e ((u, X e u, V e u), (x, y))) v) v := fun e _ =>
    ((cp_Psi_vel_diff hε hU a w σ e (u, X e u, V e u) x) v).hasFDerivAt
  have hF : HasFDerivAt (fun y => cp_slabF ε U s w a σ C X V u x y)
      (s ^ 2 • ∑ e ∈ C, fderiv ℝ (fun y => cp_Psi ε U a w σ e ((u, X e u, V e u), (x, y))) v) v :=
    (HasFDerivAt.fun_sum hd).const_mul (s ^ 2)
  rw [hF.fderiv]
  simp only [Finset.mul_sum]
  simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [cp_fderiv_z hε hU a w σ e _ x v a0]

lemma cp_g_single {ε U s w : ℝ} (m : ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X V : ℕ → cp_Lat → ℝ → Pos) (u : ℝ) (x v : Pos) (hu : u ∈ Ico (σ m) (σ' m)) :
    cp_g ε U s w {m} σ σ' a 𝒞 X V u x v
      = cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u x v := by
  unfold cp_g cp_slabF cp_Psi cp_Term cp_be
  rw [Finset.filter_singleton, if_pos hu]
  simp

/-- The transport part of the slab derivative is `cp_Dg` (uniqueness along the characteristic). -/
lemma cp_slab_dir_eq {ε U s w : ℝ} (hε : 0 < ε) (hU : 0 < U) (m : ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V Xd Vd : ℕ → cp_Lat → ℝ → Pos) (u0 : ℝ) (x0 v0 : Pos)
    (hu : u0 ∈ Ioo (σ m) (σ' m)) (hX : ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e u0) u0)
    (hV : ∀ e ∈ 𝒞 m, HasDerivAt (V m e) (Vd m e u0) u0) :
    s ^ 2 * ∑ e ∈ 𝒞 m, fderiv ℝ (cp_Psi ε U (a m) w (σ m) e)
        ((u0, X m e u0, V m e u0), (x0, v0)) ((1, Xd m e u0, Vd m e u0), (v0, 0))
      = cp_Dg ε U s w {m} σ σ' a 𝒞 X V (fun k e => Xd k e u0) (fun k e => Vd k e u0) u0 x0 v0 := by
  have hu' : ∀ k ∈ ({m} : Finset ℕ), u0 ≠ σ k ∧ u0 ≠ σ' k := by
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    exact ⟨ne_of_gt hu.1, ne_of_lt hu.2⟩
  have hB := cp_g_char_hasDerivAt (ε := ε) (U := U) (s := s) (w := w) hε hU {m} σ σ' a 𝒞 X V (fun k e => Xd k e u0)
    (fun k e => Vd k e u0) u0 x0 v0 hu'
    (fun k hk e he => by rw [Finset.mem_singleton] at hk; subst hk; exact hX e he)
    (fun k hk e he => by rw [Finset.mem_singleton] at hk; subst hk; exact hV e he)
  have hXτ : ∀ e ∈ 𝒞 m, HasDerivAt (fun τ : ℝ => X m e (u0 + τ)) (Xd m e u0) 0 := by
    intro e he
    have h0 : HasDerivAt (X m e) (Xd m e u0) (u0 + 0) := by rw [add_zero]; exact hX e he
    have h1 := h0.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add u0)
    convert h1 using 1 <;> first | rfl | simp
  have hVτ : ∀ e ∈ 𝒞 m, HasDerivAt (fun τ : ℝ => V m e (u0 + τ)) (Vd m e u0) 0 := by
    intro e he
    have h0 : HasDerivAt (V m e) (Vd m e u0) (u0 + 0) := by rw [add_zero]; exact hV e he
    have h1 := h0.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add u0)
    convert h1 using 1 <;> first | rfl | simp
  have hA := cp_slabF_curve hε hU.ne' s w (a m) (σ m) (𝒞 m) (fun τ => u0 + τ)
    (fun e τ => X m e (u0 + τ)) (fun e τ => V m e (u0 + τ)) (fun e => Xd m e u0)
    (fun e => Vd m e u0) 0
    (fun τ => x0 + τ • v0) (fun _ => v0) 0 ((hasDerivAt_id (0 : ℝ)).const_add u0) hXτ hVτ
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v0).const_add x0)
    (hasDerivAt_const (0 : ℝ) v0)
  simp only [add_zero, zero_smul] at hA
  have hc : Tendsto (fun τ : ℝ => u0 + τ) (𝓝 0) (𝓝 u0) := by
    have h : Tendsto (fun τ : ℝ => u0 + τ) (𝓝 0) (𝓝 (u0 + 0)) := tendsto_const_nhds.add tendsto_id
    rwa [add_zero] at h
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), u0 + τ ∈ Ico (σ m) (σ' m) :=
    hc.eventually (mem_of_superset (Ioo_mem_nhds hu.1 hu.2) Ioo_subset_Ico_self)
  have hB' := hB.congr_of_eventuallyEq (by
    filter_upwards [hev] with τ hτ
    exact (cp_g_single m σ σ' a 𝒞 X V (u0 + τ) (x0 + τ • v0) v0 hτ).symm)
  exact hA.unique hB'

/-- The velocity part of the slab derivative and the transport part, as one identity. -/
lemma cp_slab_hasDerivAt {ε U s w : ℝ} (hε : 0 < ε) (hU : 0 < U) (m : ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V Xd Vd : ℕ → cp_Lat → ℝ → Pos) (u0 : ℝ) (x v : ℝ → Pos)
    (a0 : Pos) (hu : u0 ∈ Ioo (σ m) (σ' m)) (hX : ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e u0) u0)
    (hV : ∀ e ∈ 𝒞 m, HasDerivAt (V m e) (Vd m e u0) u0) (hx : HasDerivAt x (v u0) u0)
    (hv : HasDerivAt v a0 u0) :
    HasDerivAt (fun u => cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u (x u) (v u))
      (cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u0 (x u0) (v u0) a0) u0 := by
  have hc := cp_slabF_curve hε hU.ne' s w (a m) (σ m) (𝒞 m) (fun u => u) (X m) (V m)
    (fun e => Xd m e u0) (fun e => Vd m e u0) u0 x v a0 (hasDerivAt_id' u0) hX hV hx hv
  have key : ∀ e ∈ 𝒞 m, fderiv ℝ (cp_Psi ε U (a m) w (σ m) e)
        ((u0, X m e u0, V m e u0), (x u0, v u0)) ((1, Xd m e u0, Vd m e u0), (v u0, a0))
      = fderiv ℝ (cp_Psi ε U (a m) w (σ m) e) ((u0, X m e u0, V m e u0), (x u0, v u0))
          ((1, Xd m e u0, Vd m e u0), (v u0, 0))
        + fderiv ℝ (cp_Psi ε U (a m) w (σ m) e) ((u0, X m e u0, V m e u0), (x u0, v u0))
          ((0 : ℝ × Pos × Pos), ((0 : Pos), a0)) := by
    intro e _
    rw [← ContinuousLinearMap.map_add]
    congr 1
    simp
  have hval : s ^ 2 * ∑ e ∈ 𝒞 m, fderiv ℝ (cp_Psi ε U (a m) w (σ m) e)
        ((u0, X m e u0, V m e u0), (x u0, v u0)) ((1, Xd m e u0, Vd m e u0), (v u0, a0))
      = cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u0 (x u0) (v u0) a0 := by
    unfold cp_slabD
    rw [cp_slabF_fderiv_vel hε hU.ne' s w (a m) (σ m) (𝒞 m) (X m) (V m) u0 (x u0) (v u0) a0,
      ← cp_slab_dir_eq hε hU m σ σ' a 𝒞 X V Xd Vd u0 (x u0) (v u0) hu hX hV,
      Finset.sum_congr rfl key, Finset.sum_add_distrib, mul_add]
  unfold cp_slabF
  rw [← hval]
  exact hc

/-- **FTC for one label and one slab**: the integral of the slab derivative over `[p, q] ⊆ [σ m, σ' m]`
is the difference of the slab sum at the endpoints. The integrability of the derivative is an
explicit hypothesis `hint`. -/
theorem cp_slab_ftc {ε U s w : ℝ} (hε : 0 < ε) (hU : 0 < U) (m : ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V Xd Vd : ℕ → cp_Lat → ℝ → Pos) (x v a0 : ℝ → Pos)
    (J : Finset ℝ) {p q : ℝ} (hpq : p ≤ q) (hp : σ m ≤ p) (hq : q ≤ σ' m)
    (hXc : ∀ e ∈ 𝒞 m, ContinuousOn (X m e) (Icc p q))
    (hVc : ∀ e ∈ 𝒞 m, ContinuousOn (V m e) (Icc p q))
    (hxc : ContinuousOn x (Icc p q)) (hvc : ContinuousOn v (Icc p q))
    (hXd : ∀ u ∈ Ioo p q, u ∉ J → ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e u) u)
    (hVd : ∀ u ∈ Ioo p q, u ∉ J → ∀ e ∈ 𝒞 m, HasDerivAt (V m e) (Vd m e u) u)
    (hxd : ∀ u ∈ Ioo p q, u ∉ J → HasDerivAt x (v u) u)
    (hvd : ∀ u ∈ Ioo p q, u ∉ J → HasDerivAt v (a0 u) u)
    (hint : IntervalIntegrable (fun u => cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u (x u) (v u) (a0 u))
      volume p q) :
    ∫ u in p..q, cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u (x u) (v u) (a0 u)
      = cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) q (x q) (v q)
        - cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) p (x p) (v p) := by
  have hF : ContinuousOn (fun u => cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u (x u) (v u))
      (Icc p q) := by
    unfold cp_slabF
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun e he => ?_)
    have hc : Continuous (cp_Psi ε U (a m) w (σ m) e) :=
      (cp_Psi_smooth hε hU.ne' (a m) w (σ m) e).continuous
    exact hc.comp_continuousOn ((continuousOn_id.prodMk ((hXc e he).prodMk (hVc e he))).prodMk
      (hxc.prodMk hvc))
  refine integral_eq_of_hasDerivAt_off_countable_of_le _ _ hpq (J.countable_toSet) hF ?_ hint
  intro u hu'
  have hu1 : u ∈ Ioo (σ m) (σ' m) := ⟨lt_of_le_of_lt hp hu'.1.1, lt_of_lt_of_le hu'.1.2 hq⟩
  exact cp_slab_hasDerivAt hε hU m σ σ' a 𝒞 X V Xd Vd u x v (a0 u) hu1 (hXd u hu'.1 hu'.2)
    (hVd u hu'.1 hu'.2) (hxd u hu'.1 hu'.2) (hvd u hu'.1 hu'.2)

end ChaosF.Proofs
