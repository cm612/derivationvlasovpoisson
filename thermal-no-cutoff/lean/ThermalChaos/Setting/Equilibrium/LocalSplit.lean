module

public import ThermalChaos.Setting.Equilibrium.Potential
public import ThermalChaos.Infra.Smooth.Mfun

/-! Part E, block EC: local splitting of the Green function, plan EC4 (`ec_local_split`)
in `harness/blueprint/lean/EquilibriumProofs.lean`. -/

@[expose] public section
namespace ThermalChaos.EquilibriumProofs

open MeasureTheory Set Filter Topology ThermalChaos.GreenProofs

/-- Cut-off profile: `1` on `[0, 1/32]`, `0` on `[1/16, ∞)`. -/
noncomputable def ls_chi (r : ℝ) : ℝ := 1 - Real.smoothTransition (32 * r - 1)

/-- Singular kernel `χ(‖z‖) / ‖z‖`. -/
noncomputable def ls_N (z : Pos) : ℝ := ls_chi ‖z‖ * ‖z‖⁻¹

/-- The inverse radius `1 / ‖x‖`. -/
noncomputable def ls_inv (x : Pos) : ℝ := ‖x‖⁻¹

/-- Regular part of the trap Green function, `(1 − χ(‖x‖)) / ‖x‖`. -/
noncomputable def ls_trapGs (x : Pos) : ℝ := (1 - ls_chi ‖x‖) * ‖x‖⁻¹

theorem ls_mem_lattice_iff {x : Pos} : x ∈ lattice ↔ ∀ i, ∃ n : ℤ, x i = (n : ℝ) := Iff.rfl

theorem ls_chi_contDiff : ContDiff ℝ (⊤ : ℕ∞) ls_chi := by
  unfold ls_chi
  exact contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem ls_chi_mem (r : ℝ) : 0 ≤ ls_chi r ∧ ls_chi r ≤ 1 := by
  unfold ls_chi
  have h1 := Real.smoothTransition.le_one (32 * r - 1)
  have h2 := Real.smoothTransition.nonneg (32 * r - 1)
  constructor <;> linarith

theorem ls_chi_one {r : ℝ} (hr : r ≤ 1 / 32) : ls_chi r = 1 := by
  unfold ls_chi
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem ls_chi_zero {r : ℝ} (hr : 1 / 16 ≤ r) : ls_chi r = 0 := by
  unfold ls_chi
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem ls_N_zero {z : Pos} (hz : 1 / 16 ≤ ‖z‖) : ls_N z = 0 := by
  unfold ls_N
  rw [ls_chi_zero hz, zero_mul]

theorem ls_N_contDiffAt {z : Pos} (hz : z ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) ls_N z := by
  unfold ls_N
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Pos => ‖w‖) z := contDiffAt_norm ℝ hz
  exact ((ls_chi_contDiff.contDiffAt).comp z hn).mul (hn.inv (norm_ne_zero_iff.2 hz))

theorem ls_inv_contDiffAt {x : Pos} (hx : x ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) ls_inv x := by
  unfold ls_inv
  exact (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)

theorem ls_intVec_norm {k : Fin 3 → ℤ} (hk : k ≠ 0) : 1 ≤ ‖intVec k‖ := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hk (funext h)
  have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by
    have : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
    exact_mod_cast this
  have h2 := PiLp.norm_apply_le (intVec k) i
  have h3 : ‖intVec k i‖ = |(k i : ℝ)| := by simp [intVec, Real.norm_eq_abs]
  linarith

theorem ls_lattice_add {x k : Pos} (hx : x ∈ lattice) (hk : k ∈ lattice) : x + k ∈ lattice := by
  intro i
  obtain ⟨n, hn⟩ := (ls_mem_lattice_iff.1 hx) i
  obtain ⟨m, hm⟩ := (ls_mem_lattice_iff.1 hk) i
  exact ⟨n + m, by rw [PiLp.add_apply, hn, hm]; push_cast; ring⟩

theorem ls_lattice_sub {x k : Pos} (hx : x ∈ lattice) (hk : k ∈ lattice) : x - k ∈ lattice := by
  intro i
  obtain ⟨n, hn⟩ := (ls_mem_lattice_iff.1 hx) i
  obtain ⟨m, hm⟩ := (ls_mem_lattice_iff.1 hk) i
  exact ⟨n - m, by rw [PiLp.sub_apply, hn, hm]; push_cast; ring⟩

/-- Two lattice points at distance `< 1/2` coincide. -/
theorem ls_lattice_near {x x0 : Pos} (hx : x ∈ lattice) (hx0 : x0 ∈ lattice)
    (hd : ‖x - x0‖ < 1 / 2) : x = x0 := by
  have hz : ∀ i, x i - x0 i = 0 := by
    intro i
    obtain ⟨n, hn⟩ := (ls_mem_lattice_iff.1 hx) i
    obtain ⟨m, hm⟩ := (ls_mem_lattice_iff.1 hx0) i
    have hint : x i - x0 i = ((n - m : ℤ) : ℝ) := by push_cast; rw [hn, hm]
    have hb : |x i - x0 i| < 1 / 2 := by
      have := PiLp.norm_apply_le (x - x0) i
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
      linarith
    rw [hint] at hb ⊢
    have h1 : |(n - m : ℤ)| < 1 := by
      have h' : |((n - m : ℤ) : ℝ)| < 1 := by linarith
      rw [← Int.cast_abs] at h'
      exact_mod_cast h'
    have h2 := abs_lt.1 h1
    have h3 : n - m = 0 := by omega
    rw [h3]
    simp
  ext i
  linarith [hz i]

/-- Finite-sum localisation of the periodisation of `ls_N` near any point. -/
theorem ls_per_local (x0 : Pos) : ∃ S : Finset (Fin 3 → ℤ), ∀ x ∈ Metric.ball x0 (1 / 2),
    per ls_N x = ∑ k ∈ S, ls_N (x - intVec k) := by
  set S : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset (fun i => Finset.Icc (⌊x0 i⌋ - 1) (⌊x0 i⌋ + 2)) with hS
  refine ⟨S, fun x hx => ?_⟩
  unfold per
  apply tsum_eq_sum
  intro k hk
  apply ls_N_zero
  have hxd : ‖x - x0‖ < 1 / 2 := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hx
  have hcoord : ∃ i, k i < ⌊x0 i⌋ - 1 ∨ ⌊x0 i⌋ + 2 < k i := by
    by_contra hcon
    push_neg at hcon
    apply hk
    rw [hS, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    exact ⟨(hcon i).1, (hcon i).2⟩
  obtain ⟨i, hi⟩ := hcoord
  have hfl := Int.floor_le (x0 i)
  have hfl2 := Int.lt_floor_add_one (x0 i)
  have hd : |x i - x0 i| < 1 / 2 := by
    have := PiLp.norm_apply_le (x - x0) i
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
    linarith
  obtain ⟨h1, h2⟩ := abs_lt.1 hd
  have hc : ‖(x - intVec k) i‖ ≤ ‖x - intVec k‖ := PiLp.norm_apply_le _ i
  have hc2 : ‖(x - intVec k) i‖ = |x i - (k i : ℝ)| := by
    simp [intVec, Real.norm_eq_abs]
  rw [hc2] at hc
  have h3 : (3 / 2 : ℝ) ≤ |x i - (k i : ℝ)| := by
    rcases hi with hi | hi
    · have : (k i : ℝ) ≤ (⌊x0 i⌋ : ℝ) - 2 := by
        exact_mod_cast (by omega : k i ≤ ⌊x0 i⌋ - 2)
      exact le_abs.2 (Or.inl (by linarith))
    · have : (⌊x0 i⌋ : ℝ) + 3 ≤ (k i : ℝ) := by
        exact_mod_cast (by omega : ⌊x0 i⌋ + 3 ≤ k i)
      exact le_abs.2 (Or.inr (by linarith))
  linarith

/-- `per ls_N` is smooth away from the lattice. -/
theorem ls_per_contDiffAt {x0 : Pos} (hx0 : x0 ∉ lattice) :
    ContDiffAt ℝ (⊤ : ℕ∞) (per ls_N) x0 := by
  obtain ⟨S, hloc⟩ := ls_per_local x0
  have hterm : ∀ k ∈ S, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => ls_N (x - intVec k)) x0 := by
    intro k _
    have hne : x0 - intVec k ≠ 0 := by
      intro h
      apply hx0
      have hx : x0 = intVec k := sub_eq_zero.1 h
      rw [hx]
      exact (ls_mem_lattice_iff).2 fun i => ⟨k i, by simp [intVec]⟩
    exact ContDiffAt.comp x0 (ls_N_contDiffAt hne)
      (contDiff_id.sub contDiff_const).contDiffAt
  have hsum := ContDiffAt.sum (f := fun k x => ls_N (x - intVec k)) hterm
  exact hsum.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 (by norm_num)) fun x hx => hloc x hx)

/-- For `‖z‖ < 1/32` only the zero term of the periodisation survives. -/
theorem ls_per_single {z : Pos} (hz : ‖z‖ < 1 / 32) : per ls_N z = ls_N z := by
  have h0 : intVec (0 : Fin 3 → ℤ) = 0 := by
    ext i
    simp [intVec]
  have hsingle : ∀ k : Fin 3 → ℤ, k ≠ 0 → ls_N (z - intVec k) = 0 := by
    intro k hk
    apply ls_N_zero
    have h1 := ls_intVec_norm hk
    have h2 := norm_sub_norm_le (intVec k) z
    rw [norm_sub_rev] at h2
    linarith
  unfold per
  rw [tsum_eq_single (0 : Fin 3 → ℤ) (fun k hk => hsingle k hk), h0, sub_zero]

theorem ls_torus_split : ∃ Gs : Pos → ℝ, ContDiff ℝ (⊤ : ℕ∞) Gs ∧ Periodic Gs ∧
    ∀ x, x ∉ lattice → torusGreen x = Gs x + per ls_N x := by
  obtain ⟨R, hR0, hRh, h, hhc, hsing⟩ := gb_torusGreen_spec.singular
  classical
  obtain ⟨Gs, hGs⟩ : ∃ Gs : Pos → ℝ,
      Gs = fun x => if x ∈ lattice then h 0 else torusGreen x - per ls_N x := ⟨_, rfl⟩
  have hGs_out : ∀ x, x ∉ lattice → Gs x = torusGreen x - per ls_N x := by
    intro x hx
    rw [hGs]
    simp only [if_neg hx]
  have hGs_in : ∀ x, x ∈ lattice → Gs x = h 0 := by
    intro x hx
    rw [hGs]
    simp only [if_pos hx]
  have hper : Periodic Gs := by
    intro x k hk
    by_cases hx : x ∈ lattice
    · rw [hGs_in x hx, hGs_in (x + k) (ls_lattice_add hx hk)]
    · have hxk : x + k ∉ lattice := fun hc => hx (by
        have := ls_lattice_sub hc hk
        simpa using this)
      rw [hGs_out x hx, hGs_out (x + k) hxk, gb_torusGreen_spec.periodic x k hk,
        gfp_per_periodic ls_N x k hk]
  have hcont : ContDiff ℝ (⊤ : ℕ∞) Gs := by
    rw [contDiff_iff_contDiffAt]
    intro x0
    by_cases hx0 : x0 ∈ lattice
    · have hEq : Gs =ᶠ[𝓝 x0] fun x => h (x - x0) := by
        have hball : Metric.ball x0 (min R (1 / 32)) ∈ 𝓝 x0 :=
          Metric.ball_mem_nhds x0 (lt_min hR0 (by norm_num))
        filter_upwards [hball] with x hx
        have hxd : ‖x - x0‖ < min R (1 / 32) := by
          rw [← dist_eq_norm]; exact Metric.mem_ball.1 hx
        have hxR : ‖x - x0‖ < R := lt_of_lt_of_le hxd (min_le_left _ _)
        have hx32 : ‖x - x0‖ < 1 / 32 := lt_of_lt_of_le hxd (min_le_right _ _)
        show Gs x = h (x - x0)
        by_cases hxl : x ∈ lattice
        · have hxx0 : x = x0 := ls_lattice_near hxl hx0 (by linarith)
          rw [hxx0, sub_self, hGs_in x0 hx0]
        · have hz0 : x - x0 ≠ 0 := by
            intro hz
            exact hxl (by rw [sub_eq_zero.1 hz]; exact hx0)
          rw [hGs_out x hxl]
          have hTx : torusGreen x = torusGreen (x - x0) := by
            conv_lhs => rw [← sub_add_cancel x x0]
            exact gb_torusGreen_spec.periodic (x - x0) x0 hx0
          have hPx : per ls_N x = ls_N (x - x0) := by
            conv_lhs => rw [← sub_add_cancel x x0]
            rw [gfp_per_periodic ls_N (x - x0) x0 hx0]
            exact ls_per_single hx32
          have hHz := hsing (x - x0) (norm_pos_iff.2 hz0) hxR
          rw [hTx, hPx, hHz]
          unfold invRadius ls_N
          rw [ls_chi_one hx32.le]
          ring
      exact (hhc.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hEq
    · have hopen : (lattice)ᶜ ∈ 𝓝 x0 := eb_lattice_closed.isOpen_compl.mem_nhds hx0
      have hEq : Gs =ᶠ[𝓝 x0] fun x => torusGreen x - per ls_N x := by
        filter_upwards [hopen] with x hx
        exact hGs_out x hx
      have hT : ContDiffAt ℝ (⊤ : ℕ∞) torusGreen x0 :=
        gb_torusGreen_spec.smooth.contDiffAt hopen
      exact (hT.sub (ls_per_contDiffAt hx0)).congr_of_eventuallyEq hEq
  refine ⟨Gs, hcont, hper, ?_⟩
  intro x hx
  rw [hGs_out x hx]
  ring

theorem ls_trapGs_contDiff : ContDiff ℝ (⊤ : ℕ∞) ls_trapGs := by
  rw [contDiff_iff_contDiffAt]
  intro x0
  by_cases hx0 : x0 = 0
  · subst hx0
    have hEq : ls_trapGs =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Pos) (by norm_num : (0 : ℝ) < 1 / 32)] with x hx
      have hx' : ‖x‖ < 1 / 32 := mem_ball_zero_iff.1 hx
      unfold ls_trapGs
      rw [ls_chi_one hx'.le]
      ring
    exact contDiffAt_const.congr_of_eventuallyEq hEq
  · have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Pos => ‖w‖) x0 := contDiffAt_norm ℝ hx0
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => 1 - ls_chi ‖x‖) x0 :=
      contDiffAt_const.sub (ls_chi_contDiff.contDiffAt.comp x0 hn)
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Pos => ‖x‖⁻¹) x0 :=
      hn.inv (norm_ne_zero_iff.2 hx0)
    unfold ls_trapGs
    exact h1.mul h2

/-- Scaling identity for `1/‖·‖`: the `n`-th derivative is homogeneous of degree `-1-n`. -/
theorem ls_scale (n : ℕ) {s : ℝ} (hs : 0 < s) (y : Pos) (hy : y ≠ 0) :
    ‖iteratedFDeriv ℝ n ls_inv (s • y)‖ * s ^ (n + 1) = ‖iteratedFDeriv ℝ n ls_inv y‖ := by
  set L : Pos →L[ℝ] Pos := s • ContinuousLinearMap.id ℝ Pos with hLdef
  have hL : ∀ z, L z = s • z := fun z => by simp [hLdef]
  have hsy : s • y ≠ 0 := smul_ne_zero hs.ne' hy
  have hLy : L y ∈ ({0}ᶜ : Set Pos) := by rw [hL]; exact hsy
  have hT : L ⁻¹' ({0}ᶜ : Set Pos) = ({0}ᶜ : Set Pos) := by
    ext z
    simp [hL, hs.ne']
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) ls_inv ({0}ᶜ : Set Pos) :=
    fun x hx => (ls_inv_contDiffAt hx).contDiffWithinAt
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right L hf
    isOpen_compl_singleton.uniqueDiffOn
    (by rw [hT]; exact isOpen_compl_singleton.uniqueDiffOn)
    hLy (i := n) (by simp)
  rw [hT] at hcomp
  have e1 : iteratedFDerivWithin ℝ n ls_inv ({0}ᶜ : Set Pos) (L y) =
      iteratedFDeriv ℝ n ls_inv (L y) :=
    (iteratedFDerivWithin_of_isOpen n isOpen_compl_singleton) hLy
  have hyS : y ∈ ({0}ᶜ : Set Pos) := hy
  have e2 : iteratedFDerivWithin ℝ n (ls_inv ∘ L) ({0}ᶜ : Set Pos) y =
      iteratedFDeriv ℝ n (ls_inv ∘ L) y :=
    (iteratedFDerivWithin_of_isOpen n isOpen_compl_singleton) hyS
  have hcomp' : iteratedFDeriv ℝ n (ls_inv ∘ L) y =
      (iteratedFDeriv ℝ n ls_inv (L y)).compContinuousLinearMap fun _ => L := by
    rw [← e2, ← e1]
    exact hcomp
  have hfun : ls_inv ∘ L = fun z => s⁻¹ • ls_inv z := by
    funext z
    simp only [Function.comp_apply, hL, ls_inv, norm_smul, Real.norm_of_nonneg hs.le,
      smul_eq_mul, mul_inv]
  have hA : iteratedFDeriv ℝ n (ls_inv ∘ L) y = s⁻¹ • iteratedFDeriv ℝ n ls_inv y := by
    rw [hfun]
    exact iteratedFDeriv_const_smul_apply' (a := s⁻¹) ((ls_inv_contDiffAt hy).of_le (by simp))
  have hB : (iteratedFDeriv ℝ n ls_inv (L y)).compContinuousLinearMap (fun _ => L) =
      s ^ n • iteratedFDeriv ℝ n ls_inv (s • y) := by
    rw [hL y]
    ext v
    have := (iteratedFDeriv ℝ n ls_inv (s • y)).map_smul_univ (fun _ : Fin n => s) v
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL,
      ContinuousMultilinearMap.smul_apply]
    exact this
  have key : s⁻¹ • iteratedFDeriv ℝ n ls_inv y = s ^ n • iteratedFDeriv ℝ n ls_inv (s • y) := by
    rw [← hA, hcomp', hB]
  have hnorm := congrArg norm key
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
    Real.norm_of_nonneg (pow_nonneg hs.le n)] at hnorm
  have h1 : s * (s⁻¹ * ‖iteratedFDeriv ℝ n ls_inv y‖) = ‖iteratedFDeriv ℝ n ls_inv y‖ := by
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  calc ‖iteratedFDeriv ℝ n ls_inv (s • y)‖ * s ^ (n + 1)
      = s * (s ^ n * ‖iteratedFDeriv ℝ n ls_inv (s • y)‖) := by ring
    _ = s * (s⁻¹ * ‖iteratedFDeriv ℝ n ls_inv y‖) := by rw [hnorm]
    _ = ‖iteratedFDeriv ℝ n ls_inv y‖ := h1

/-- The homogeneous bound `‖D^n(1/‖·‖)(x)‖ ‖x‖^{n+1} ≤ C`. -/
theorem ls_inv_iter_bound (n : ℕ) : ∃ C : ℝ, ∀ x : Pos, x ≠ 0 →
    ‖iteratedFDeriv ℝ n ls_inv x‖ * ‖x‖ ^ (n + 1) ≤ C := by
  have hcont : ContinuousOn (fun z => iteratedFDeriv ℝ n ls_inv z)
      (Metric.sphere (0 : Pos) 1) := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at hy
      norm_num at hy
    exact ((ls_inv_contDiffAt hy0).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Pos) 1).exists_bound_of_continuousOn hcont
  refine ⟨C, fun x hx => ?_⟩
  have hspos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hy : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hspos.le), inv_mul_cancel₀ hspos.ne']
  have hyS : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Pos) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact hy
  have hxeq : ‖x‖ • (‖x‖⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
  have key := ls_scale n hspos (‖x‖⁻¹ • x) (smul_ne_zero (inv_ne_zero hspos.ne') hx)
  rw [hxeq] at key
  rw [key]
  exact hC _ hyS

/-- Bounded derivatives of the trap regular part. -/
theorem ls_trapGs_bound (n : ℕ) : ∃ K : ℝ, ∀ x : Pos, ‖iteratedFDeriv ℝ n ls_trapGs x‖ ≤ K := by
  have hc : Continuous fun x => iteratedFDeriv ℝ n ls_trapGs x :=
    ls_trapGs_contDiff.continuous_iteratedFDeriv (m := n) (by simp)
  obtain ⟨C1, hC1⟩ :=
    (isCompact_closedBall (0 : Pos) (1 / 16)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨C2, hC2⟩ := ls_inv_iter_bound n
  refine ⟨max C1 (C2 * 16 ^ (n + 1)), fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 1 / 16
  · exact (hC1 x (mem_closedBall_zero_iff.2 hx)).trans (le_max_left _ _)
  · push_neg at hx
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, norm_zero] at hx
      norm_num at hx
    have heq : ls_trapGs =ᶠ[𝓝 x] ls_inv := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      unfold ls_trapGs ls_inv
      rw [ls_chi_zero hy.le]
      ring
    have hD : iteratedFDeriv ℝ n ls_trapGs x = iteratedFDeriv ℝ n ls_inv x :=
      (heq.iteratedFDeriv ℝ n).eq_of_nhds
    rw [hD]
    have h2 := hC2 x hx0
    have h16x : 1 ≤ (16 * ‖x‖) ^ (n + 1) := one_le_pow₀ (by linarith)
    have hD0 := norm_nonneg (iteratedFDeriv ℝ n ls_inv x)
    refine le_trans ?_ (le_max_right _ _)
    calc ‖iteratedFDeriv ℝ n ls_inv x‖
        ≤ ‖iteratedFDeriv ℝ n ls_inv x‖ * (16 * ‖x‖) ^ (n + 1) :=
          le_mul_of_one_le_right hD0 h16x
      _ = 16 ^ (n + 1) * (‖iteratedFDeriv ℝ n ls_inv x‖ * ‖x‖ ^ (n + 1)) := by
          rw [mul_pow]; ring
      _ ≤ 16 ^ (n + 1) * C2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C2 * 16 ^ (n + 1) := by ring

/-- EC4 (`ec_local_split`). Local splitting `green = Gs + χ(|·|)/|·|` (torus: periodised). -/
theorem ec_local_split (g : Geometry) (hg : ValidGeometry g) :
    ∃ (χ : ℝ → ℝ) (Gs : Pos → ℝ), ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r, r ≤ 1 / 32 → χ r = 1) ∧ (∀ r, 1 / 16 ≤ r → χ r = 0) ∧
      ContDiff ℝ (⊤ : ℕ∞) Gs ∧ (∀ n : ℕ, ∃ K : ℝ, ∀ x, ‖iteratedFDeriv ℝ n Gs x‖ ≤ K) ∧
      ∀ x, x ∉ singularSet g → green g x = Gs x + (match g with
        | .torus => ∑' k : Fin 3 → ℤ, (fun z : Pos => χ ‖z‖ * ‖z‖⁻¹) (x - WithLp.toLp 2 (fun i => (k i : ℝ)))
        | .trap _ => χ ‖x‖ * ‖x‖⁻¹) := by
  cases g with
  | torus =>
    obtain ⟨Gs, hGc, hGp, hGs⟩ := ls_torus_split
    refine ⟨ls_chi, Gs, ls_chi_contDiff, fun r => ls_chi_mem r, fun r hr => ls_chi_one hr,
      fun r hr => ls_chi_zero hr, hGc, fun n => gfp_iter_bdd_periodic hGc hGp n, ?_⟩
    intro x hx
    have hx' : x ∉ lattice := hx
    show torusGreen x = Gs x + ∑' k : Fin 3 → ℤ,
      (fun z : Pos => ls_chi ‖z‖ * ‖z‖⁻¹) (x - WithLp.toLp 2 (fun i => (k i : ℝ)))
    rw [hGs x hx']
    rfl
  | trap ω =>
    refine ⟨ls_chi, ls_trapGs, ls_chi_contDiff, fun r => ls_chi_mem r, fun r hr => ls_chi_one hr,
      fun r hr => ls_chi_zero hr, ls_trapGs_contDiff, fun n => ls_trapGs_bound n, ?_⟩
    intro x _
    show invRadius x = ls_trapGs x + ls_chi ‖x‖ * ‖x‖⁻¹
    unfold invRadius ls_trapGs
    ring

end ThermalChaos.EquilibriumProofs
