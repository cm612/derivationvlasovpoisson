module

public import VPFPChaos.Tracking.S1.Basic
public import VPFPChaos.Infra.ODE.Uniqueness
public import VPFPChaos.Infra.ODE.RegKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Block S1: energy conservation at `ν = 0`

For a collision-free solution of the deterministic (`ν = 0`) tracking system, the energy
`N⁻¹ ∑ |V_i|² + 2 N⁻² ∑_{i<j} |X_i - X_j|⁻¹` is constant in time.  The derivative is
computed from the integral equations; the kinetic and potential contributions cancel
because `K(x) = x/|x|³ = -∇(|x|⁻¹)` and `K(-x) = -K(x)`.

The result is `trkS1_nuZeroEnergy`, the energy-conservation conjunct of `trkS1All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- `kC` is odd. -/
theorem kC_neg (x : Pos) : kC (-x) = -kC x := by
  simp [kC, norm_neg]

/-- Derivative of `t ↦ ‖d t‖⁻¹` when `d` is differentiable and nonzero. -/
theorem hasDerivAt_norm_inv_comp {d : ℝ → Pos} {d' : Pos} {t : ℝ}
    (hd : HasDerivAt d d' t) (hne : d t ≠ 0) :
    HasDerivAt (fun s => ‖d s‖⁻¹) (- inner ℝ (kC (d t)) d') t := by
  have h := (hasFDerivAt_norm_inv hne).comp_hasDerivAt t hd
  have h' : HasDerivAt (fun s => ‖d s‖⁻¹)
      ((InnerProductSpace.toDual ℝ Pos (-(‖d t‖⁻¹ ^ 3) • d t)) d') t := h
  convert h' using 1
  have hkx : -(‖d t‖⁻¹ ^ 3) • d t = -kC (d t) := by
    rw [kC, ← neg_smul, inv_pow]
  rw [InnerProductSpace.toDual_apply_apply, hkx, inner_neg_left]

/-- Splitting an ordered sum over off-diagonal pairs into unordered pairs. -/
private theorem sum_erase_eq_sum_lt_add {N : ℕ} (F : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j)
      = ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (F i j + F j i) := by
  classical
  have hsplit : ∀ i : Fin N,
      (∑ j ∈ Finset.univ.erase i, F i j)
        = (∑ j : Fin N, if i < j then F i j else 0)
          + (∑ j : Fin N, if j < i then F i j else 0) := by
    intro i
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hunion : (Finset.univ.erase i : Finset (Fin N)) =
        (Finset.univ.filter (fun j : Fin N => i < j)) ∪
          (Finset.univ.filter (fun j : Fin N => j < i)) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and,
        Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        rcases lt_or_gt_of_ne (Ne.symm hj) with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact h.ne'
        · exact h.ne
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin N => i < j))
        (Finset.univ.filter (fun j : Fin N => j < i)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact lt_asymm hj1 hj2
    rw [hunion, Finset.sum_union hdisj]
  simp_rw [hsplit, Finset.sum_add_distrib]
  let A : ℝ := ∑ i : Fin N, ∑ j : Fin N, if i < j then F i j else 0
  let B : ℝ := ∑ i : Fin N, ∑ j : Fin N, if j < i then F i j else 0
  change A + B = _
  have hA : A = ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), F i j := by
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.sum_filter (s := Finset.univ) (p := fun j : Fin N => i < j)
      (f := fun j => F i j)).symm
  have hB : B = ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), F j i := by
    calc
      B = ∑ j : Fin N, ∑ i : Fin N, if j < i then F i j else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ i : Fin N, ∑ j : Fin N, if i < j then F j i else 0 := rfl
      _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), F j i := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.sum_filter (s := Finset.univ) (p := fun j : Fin N => i < j)
          (f := fun j => F j i)).symm
  rw [hA, hB, ← Finset.sum_add_distrib]

/-- The derivative of the kinetic plus potential energy along any configuration `z` vanishes. -/
theorem energy_derivative_algebra (N : ℕ) [NeZero N] (z : Config N) :
    (N : ℝ)⁻¹ * (∑ i : Fin N, 2 * inner ℝ (z i).2 (forceC N z i))
      + 2 * ((N : ℝ) ^ 2)⁻¹ *
          (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            -inner ℝ (kC ((z i).1 - (z j).1)) ((z i).2 - (z j).2)) = 0 := by
  classical
  let F : Fin N → Fin N → ℝ :=
    fun i j => inner ℝ (z i).2 (kC ((z i).1 - (z j).1))
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hkin : (N : ℝ)⁻¹ * (∑ i : Fin N, 2 * inner ℝ (z i).2 (forceC N z i))
      = 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j := by
    have hterm (i : Fin N) :
        inner ℝ (z i).2 (forceC N z i)
          = (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, F i j := by
      unfold forceC
      rw [real_inner_smul_right, inner_sum]
    calc
      (N : ℝ)⁻¹ * (∑ i : Fin N, 2 * inner ℝ (z i).2 (forceC N z i))
          = (N : ℝ)⁻¹ * (∑ i : Fin N, 2 * ((N : ℝ)⁻¹ *
              ∑ j ∈ Finset.univ.erase i, F i j)) := by
            simp_rw [hterm]
      _ = (N : ℝ)⁻¹ * (2 * (N : ℝ)⁻¹ * ∑ i : Fin N,
              ∑ j ∈ Finset.univ.erase i, F i j) := by
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N,
              ∑ j ∈ Finset.univ.erase i, F i j := by
            field_simp [hN]
  have hpair : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        -inner ℝ (kC ((z i).1 - (z j).1)) ((z i).2 - (z j).2))
      = - ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (F i j + F j i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F]
    have hii : (z j).1 - (z i).1 = -((z i).1 - (z j).1) := by abel
    have hji : kC ((z j).1 - (z i).1) = -kC ((z i).1 - (z j).1) := by
      rw [hii, kC_neg]
    rw [hji, inner_neg_right, inner_sub_right]
    rw [real_inner_comm (z i).2 (kC ((z i).1 - (z j).1))]
    rw [real_inner_comm (z j).2 (kC ((z i).1 - (z j).1))]
    ring
  rw [hkin, hpair, sum_erase_eq_sum_lt_add F]
  ring

/-- On the collision-free set, the Part C force `forceC` is continuous along the path. -/
private theorem forceC_continuousOn_of_isSol_zero {N : ℕ} {T : ℝ} {z0 : Config N}
    {w : Noise N} {Z : ℝ → Config N} (hZ : IsSol 0 T z0 w Z) (i : Fin N) :
    ContinuousOn (fun s => forceC N (Z s) i) (Icc (0 : ℝ) T) := by
  let I0 : Interaction := wholeI 1 one_pos
  have hF : ContinuousOn (fun s => force I0 N (Z s) i) (Icc (0 : ℝ) T) := by
    refine (continuous_apply i).comp_continuousOn
      ((force_contDiffOn I0 N).continuousOn.comp hZ.continuousOn ?_)
    intro s hs a b hab
    simp only [I0, wholeI, wholeInteraction, Geometry.periods, mem_singleton_iff]
    exact sub_ne_zero.mpr (hZ.noCollision s hs a b hab)
  refine hF.congr fun s _ => ?_
  exact forceC_eq_wholeI 1 one_pos N (Z s) i

/-- Component derivatives of a `ν = 0` solution at an interior time. -/
private theorem isSol_zero_derivs {N : ℕ} {T : ℝ} {z0 : Config N}
    {w : Noise N} {Z : ℝ → Config N} (hZ : IsSol 0 T z0 w Z)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (i : Fin N) :
    HasDerivAt (fun s => (Z s i).1) ((Z t i).2) t ∧
      HasDerivAt (fun s => (Z s i).2) (forceC N (Z t) i) t := by
  have htI : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  have hcontV : ContinuousOn (fun s => (Z s i).2) (Icc (0 : ℝ) T) :=
    continuous_snd.comp_continuousOn ((continuous_apply i).comp_continuousOn hZ.continuousOn)
  have hcontF : ContinuousOn (fun s => forceC N (Z s) i) (Icc (0 : ℝ) T) :=
    forceC_continuousOn_of_isSol_zero hZ i
  have hpos : ∀ s ∈ Icc (0 : ℝ) T,
      (Z s i).1 = (z0 i).1 + ∫ u in (0 : ℝ)..s, (Z u i).2 := fun s hs => hZ.position s hs i
  have hvel : ∀ s ∈ Icc (0 : ℝ) T,
      (Z s i).2 = (z0 i).2 + ∫ u in (0 : ℝ)..s, forceC N (Z u) i := by
    intro s hs
    have h := hZ.velocity s hs i
    simpa using h
  have hXw : HasDerivWithinAt (fun s => (Z s i).1) ((Z t i).2) (Icc (0 : ℝ) T) t :=
    (hasDerivWithinAt_integral_Icc hcontV htI).const_add (z0 i).1 |>.congr
      (fun s hs => hpos s hs) (hpos t htI)
  have hVw : HasDerivWithinAt (fun s => (Z s i).2) (forceC N (Z t) i) (Icc (0 : ℝ) T) t :=
    (hasDerivWithinAt_integral_Icc hcontF htI).const_add (z0 i).2 |>.congr
      (fun s hs => hvel s hs) (hvel t htI)
  have hnhds : Icc (0 : ℝ) T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  exact ⟨hXw.hasDerivAt hnhds, hVw.hasDerivAt hnhds⟩

/-- The energy has derivative zero at every interior time of a `ν = 0` solution. -/
private theorem energy_hasDerivAt_zero {N : ℕ} [NeZero N] {T : ℝ} {z0 : Config N}
    {w : Noise N} {Z : ℝ → Config N} (hZ : IsSol 0 T z0 w Z)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun s => trkS1_energy N (Z s)) 0 t := by
  have htI : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  have hderivs (i : Fin N) := isSol_zero_derivs hZ ht i
  have hX (i : Fin N) : HasDerivAt (fun s => (Z s i).1) ((Z t i).2) t := (hderivs i).1
  have hV (i : Fin N) : HasDerivAt (fun s => (Z s i).2) (forceC N (Z t) i) t := (hderivs i).2
  have hkin_i (i : Fin N) :
      HasDerivAt (fun s => ‖(Z s i).2‖ ^ 2)
        (2 * inner ℝ (Z t i).2 (forceC N (Z t) i)) t := by
    simpa using (hV i).norm_sq
  have hpair_ij (i j : Fin N) (hij : i < j) :
      HasDerivAt (fun s => ‖(Z s i).1 - (Z s j).1‖⁻¹)
        (- inner ℝ (kC ((Z t i).1 - (Z t j).1)) ((Z t i).2 - (Z t j).2)) t := by
    have hd : HasDerivAt (fun s => (Z s i).1 - (Z s j).1)
        ((Z t i).2 - (Z t j).2) t := (hX i).sub (hX j)
    have hne : (Z t i).1 - (Z t j).1 ≠ 0 :=
      sub_ne_zero.mpr (hZ.noCollision t htI i j hij.ne)
    exact hasDerivAt_norm_inv_comp hd hne
  have hkin : HasDerivAt (fun s => (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(Z s i).2‖ ^ 2)
      ((N : ℝ)⁻¹ * ∑ i : Fin N, 2 * inner ℝ (Z t i).2 (forceC N (Z t) i)) t :=
    (HasDerivAt.fun_sum fun i _ => hkin_i i).const_mul _
  have hpair_i (i : Fin N) :
      HasDerivAt (fun s => ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ‖(Z s i).1 - (Z s j).1‖⁻¹)
        (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          - inner ℝ (kC ((Z t i).1 - (Z t j).1)) ((Z t i).2 - (Z t j).2)) t := by
    refine HasDerivAt.fun_sum ?_
    intro j hj
    exact hpair_ij i j (Finset.mem_filter.mp hj).2
  have hpair : HasDerivAt (fun s => 2 * ((N : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ‖(Z s i).1 - (Z s j).1‖⁻¹)
      (2 * ((N : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          - inner ℝ (kC ((Z t i).1 - (Z t j).1)) ((Z t i).2 - (Z t j).2)) t :=
    (HasDerivAt.fun_sum fun i _ => hpair_i i).const_mul _
  have hsum := hkin.add hpair
  have hfun : (fun s => trkS1_energy N (Z s)) =
      fun s => (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(Z s i).2‖ ^ 2
        + 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N,
            ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
              ‖(Z s i).1 - (Z s j).1‖⁻¹ := by
    funext s
    rfl
  rw [hfun]
  rw [energy_derivative_algebra N (Z t)] at hsum
  exact hsum

/-- The energy is continuous on `[0,T]` along a `ν = 0` solution. -/
private theorem energy_continuousOn {N : ℕ} {T : ℝ} {z0 : Config N}
    {w : Noise N} {Z : ℝ → Config N} (hZ : IsSol 0 T z0 w Z) :
    ContinuousOn (fun s => trkS1_energy N (Z s)) (Icc (0 : ℝ) T) := by
  have hcontZ : ContinuousOn Z (Icc (0 : ℝ) T) := hZ.continuousOn
  have hcontX (i : Fin N) : ContinuousOn (fun s => (Z s i).1) (Icc (0 : ℝ) T) :=
    continuous_fst.comp_continuousOn ((continuous_apply i).comp_continuousOn hcontZ)
  have hcontV (i : Fin N) : ContinuousOn (fun s => (Z s i).2) (Icc (0 : ℝ) T) :=
    continuous_snd.comp_continuousOn ((continuous_apply i).comp_continuousOn hcontZ)
  have hkin_cont : ContinuousOn (fun s => ∑ i : Fin N, ‖(Z s i).2‖ ^ 2) (Icc (0 : ℝ) T) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (continuous_norm.comp_continuousOn (hcontV i)).pow 2
  have hpair_cont : ContinuousOn (fun s => ∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ‖(Z s i).1 - (Z s j).1‖⁻¹) (Icc (0 : ℝ) T) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine continuousOn_finsetSum _ fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hdiff_cont : ContinuousOn (fun s => (Z s i).1 - (Z s j).1) (Icc (0 : ℝ) T) :=
      (hcontX i).sub (hcontX j)
    have hnorm_cont : ContinuousOn (fun s => ‖(Z s i).1 - (Z s j).1‖) (Icc (0 : ℝ) T) :=
      continuous_norm.comp_continuousOn hdiff_cont
    exact hnorm_cont.inv₀ fun t ht =>
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hZ.noCollision t ht i j hij.ne))
  have h := ((hkin_cont.const_mul ((N : ℝ)⁻¹)).add
    (hpair_cont.const_mul (2 * ((N : ℝ) ^ 2)⁻¹)))
  refine h.congr fun s _ => ?_
  rfl

/-- **Block S1 energy conservation at `ν = 0`.** -/
theorem nuZeroEnergy_proof : trkS1_nuZeroEnergy := by
  intro N hN T hT z0 w Z hZ t ht
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have ht0 : t = 0 := by simpa using ht
    subst ht0
    rfl
  · have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
    have hcont : ContinuousOn (fun s => trkS1_energy N (Z s)) (Icc (0 : ℝ) T) :=
      energy_continuousOn hZ
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) T,
        HasDerivAt (fun s => trkS1_energy N (Z s)) 0 x := fun x hx =>
      energy_hasDerivAt_zero hZ hx
    rcases eq_or_lt_of_le ht.1 with ht0 | htpos
    · simp [← ht0]
    · have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl ht.2
      have hcont_t : ContinuousOn (fun s => trkS1_energy N (Z s)) (Icc (0 : ℝ) t) :=
        hcont.mono hsub
      have hderiv_t : ∀ x ∈ Ioo (0 : ℝ) t,
          HasDerivAt (fun s => trkS1_energy N (Z s)) 0 x := fun x hx =>
        hderiv x ⟨hx.1, hx.2.trans_le ht.2⟩
      have hint : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 t :=
        intervalIntegrable_const
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htpos.le hcont_t hderiv_t hint
      simp at h
      linarith

end VPFPChaos.Tracking.S1
