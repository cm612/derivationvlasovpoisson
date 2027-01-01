module

public import VPFPChaos.Tracking.F1.ScaledBasic
public import VPFPChaos.Tracking.S1.Energy
public import VPFPChaos.Infra.ODE.Uniqueness
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Block F1: energy conservation at `ν = 0` for the `1/N`-scaled subsystem

For a collision-free `ν = 0` solution of `trkF1_IsSolN N 0` on `n` particles, the
truncated energy
`N⁻¹ ∑ |V_i|² + 2 N⁻² ∑_{i<j} |X_i - X_j|⁻¹`
is constant in time.  This mirrors `VPFPChaos.Tracking.S1.Energy` with the particle count
`n` separated from the force scale `N`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The real-valued F1 energy of an `n`-particle configuration with scale `N`. -/
noncomputable def trkF1_energyReal (N : ℕ) {n : ℕ} (z : Config n) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin n, ‖(z i).2‖ ^ 2
    + 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          ‖(z i).1 - (z j).1‖⁻¹

/-- The F1 energy is nonnegative. -/
theorem trkF1_energyReal_nonneg (N : ℕ) {n : ℕ} (z : Config n) :
    0 ≤ trkF1_energyReal N z := by
  unfold trkF1_energyReal
  refine add_nonneg ?_ ?_
  · refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) ?_
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · refine mul_nonneg ?_ ?_
    · have : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
      positivity
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        inv_nonneg.mpr (norm_nonneg _)

/-- On the collision-free set, the `ℝ≥0∞`-valued F1 energy is the `ofReal` of its real
counterpart. -/
theorem trkF1_energy_eq_ofReal (N : ℕ) (hN : 0 < N) {n : ℕ} {Z : ℝ → Config n} {t : ℝ}
    (hsep : ∀ i j : Fin n, i ≠ j → ‖(Z t i).1 - (Z t j).1‖ ≠ 0) :
    trkF1_energy N Z t = ENNReal.ofReal (trkF1_energyReal N (Z t)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  unfold trkF1_energy trkF1_energyReal
  have hinv : ∀ i j : Fin n, i ≠ j →
      trkF1_invLen ((Z t i).1 - (Z t j).1)
        = ENNReal.ofReal ‖(Z t i).1 - (Z t j).1‖⁻¹ := by
    intro i j hij
    unfold trkF1_invLen
    rw [ite_eq_right (hsep i j hij)]
  have hpairterm : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        trkF1_invLen ((Z t i).1 - (Z t j).1))
      = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        ENNReal.ofReal ‖(Z t i).1 - (Z t j).1‖⁻¹ := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    exact hinv i j (Finset.mem_filter.mp hj).2.ne
  rw [hpairterm]
  have hNsq : ((N : ℝ≥0∞) ^ 2)⁻¹ = ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [ENNReal.ofReal_pow hNr.le 2, ENNReal.ofReal_natCast]
  have hpairs : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        ENNReal.ofReal ‖(Z t i).1 - (Z t j).1‖⁻¹)
      = ENNReal.ofReal (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          ‖(Z t i).1 - (Z t j).1‖⁻¹) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
      inv_nonneg.mpr (norm_nonneg _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => inv_nonneg.mpr (norm_nonneg _))]
  have hcoef : (2 : ℝ≥0∞) * ((N : ℝ≥0∞) ^ 2)⁻¹
      = ENNReal.ofReal (2 * ((N : ℝ) ^ 2)⁻¹) := by
    rw [hNsq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  rw [hcoef, hpairs, ← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Splitting an ordered sum over off-diagonal pairs into unordered pairs. -/
private theorem trkF1_sum_erase_eq_sum_lt_add {n : ℕ} (F : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j)
      = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (F i j + F j i) := by
  classical
  have hsplit : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.erase i, F i j)
        = (∑ j : Fin n, if i < j then F i j else 0)
          + (∑ j : Fin n, if j < i then F i j else 0) := by
    intro i
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hunion : (Finset.univ.erase i : Finset (Fin n)) =
        (Finset.univ.filter (fun j : Fin n => i < j)) ∪
          (Finset.univ.filter (fun j : Fin n => j < i)) := by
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
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => i < j))
        (Finset.univ.filter (fun j : Fin n => j < i)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact lt_asymm hj1 hj2
    rw [hunion, Finset.sum_union hdisj]
  simp_rw [hsplit, Finset.sum_add_distrib]
  let A : ℝ := ∑ i : Fin n, ∑ j : Fin n, if i < j then F i j else 0
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin n, if j < i then F i j else 0
  change A + B = _
  have hA : A = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), F i j := by
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.sum_filter (s := Finset.univ) (p := fun j : Fin n => i < j)
      (f := fun j => F i j)).symm
  have hB : B = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), F j i := by
    calc
      B = ∑ j : Fin n, ∑ i : Fin n, if j < i then F i j else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ j : Fin n, if i < j then F j i else 0 := rfl
      _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), F j i := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.sum_filter (s := Finset.univ) (p := fun j : Fin n => i < j)
          (f := fun j => F j i)).symm
  rw [hA, hB, ← Finset.sum_add_distrib]

/-- The derivative of the kinetic plus potential F1 energy along any configuration
vanishes, for the `1/N`-scaled force on `n` particles. -/
theorem trkF1_energy_derivative_algebra (N : ℕ) (hN : 0 < N) {n : ℕ} (z : Config n) :
    (N : ℝ)⁻¹ * (∑ i : Fin n, 2 * inner ℝ (z i).2 (trkF1_forceN N z i))
      + 2 * ((N : ℝ) ^ 2)⁻¹ *
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            -inner ℝ (kC ((z i).1 - (z j).1)) ((z i).2 - (z j).2)) = 0 := by
  classical
  let F : Fin n → Fin n → ℝ :=
    fun i j => inner ℝ (z i).2 (kC ((z i).1 - (z j).1))
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  have hkin : (N : ℝ)⁻¹ * (∑ i : Fin n, 2 * inner ℝ (z i).2 (trkF1_forceN N z i))
      = 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j := by
    have hterm (i : Fin n) :
        inner ℝ (z i).2 (trkF1_forceN N z i)
          = (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, F i j := by
      unfold trkF1_forceN
      rw [real_inner_smul_right, inner_sum]
    calc
      (N : ℝ)⁻¹ * (∑ i : Fin n, 2 * inner ℝ (z i).2 (trkF1_forceN N z i))
          = (N : ℝ)⁻¹ * (∑ i : Fin n, 2 * ((N : ℝ)⁻¹ *
              ∑ j ∈ Finset.univ.erase i, F i j)) := by
            simp_rw [hterm]
      _ = (N : ℝ)⁻¹ * (2 * (N : ℝ)⁻¹ * ∑ i : Fin n,
              ∑ j ∈ Finset.univ.erase i, F i j) := by
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
              ∑ j ∈ Finset.univ.erase i, F i j := by
            field_simp [hNr]
  have hpair : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        -inner ℝ (kC ((z i).1 - (z j).1)) ((z i).2 - (z j).2))
      = - ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (F i j + F j i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F]
    have hii : (z j).1 - (z i).1 = -((z i).1 - (z j).1) := by abel
    have hji : kC ((z j).1 - (z i).1) = -kC ((z i).1 - (z j).1) := by
      rw [hii, VPFPChaos.Tracking.S1.kC_neg]
    rw [hji, inner_neg_right, inner_sub_right]
    rw [real_inner_comm (z i).2 (kC ((z i).1 - (z j).1))]
    rw [real_inner_comm (z j).2 (kC ((z i).1 - (z j).1))]
    ring
  rw [hkin, hpair, trkF1_sum_erase_eq_sum_lt_add F]
  ring


/-- On the collision-free set, the scaled force `trkF1_forceN N` is continuous along a
`ν = 0` solution. -/
private theorem trkF1_forceN_continuousOn_of_isSolN_zero {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {T : ℝ} {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hZ : trkF1_IsSolN N 0 T z0 w Z) (i : Fin n) :
    ContinuousOn (fun s => trkF1_forceN N (Z s) i) (Icc (0 : ℝ) T) := by
  let I := trkF1_scaledI N n hN hn 1 one_pos
  have hF : ContinuousOn (fun s => force I n (Z s) i) (Icc (0 : ℝ) T) := by
    refine (continuous_apply i).comp_continuousOn
      ((force_contDiffOn I n).continuousOn.comp hZ.continuousOn ?_)
    intro s hs a b hab
    rw [show I.geom = Geometry.whole from rfl]
    simp only [Geometry.periods, mem_singleton_iff]
    exact sub_ne_zero.mpr (hZ.noCollision s hs a b hab)
  refine hF.congr fun s _ => ?_
  exact (trkF1_scaledI_force N n hN hn 1 one_pos (Z s) i).symm

/-- Component derivatives of a `ν = 0` `1/N`-scaled solution at an interior time. -/
private theorem trkF1_isSolN_zero_derivs {N n : ℕ} (hN : 0 < N) (hn : 0 < n) {T : ℝ}
    {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hZ : trkF1_IsSolN N 0 T z0 w Z) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (i : Fin n) :
    HasDerivAt (fun s => (Z s i).1) ((Z t i).2) t ∧
      HasDerivAt (fun s => (Z s i).2) (trkF1_forceN N (Z t) i) t := by
  have htI : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  have hcontV : ContinuousOn (fun s => (Z s i).2) (Icc (0 : ℝ) T) :=
    continuous_snd.comp_continuousOn ((continuous_apply i).comp_continuousOn hZ.continuousOn)
  have hcontF : ContinuousOn (fun s => trkF1_forceN N (Z s) i) (Icc (0 : ℝ) T) :=
    trkF1_forceN_continuousOn_of_isSolN_zero hN hn hZ i
  have hpos : ∀ s ∈ Icc (0 : ℝ) T,
      (Z s i).1 = (z0 i).1 + ∫ u in (0 : ℝ)..s, (Z u i).2 := fun s hs => hZ.position s hs i
  have hvel : ∀ s ∈ Icc (0 : ℝ) T,
      (Z s i).2 = (z0 i).2 + ∫ u in (0 : ℝ)..s, trkF1_forceN N (Z u) i := by
    intro s hs
    have h := hZ.velocity s hs i
    simpa using h
  have hXw : HasDerivWithinAt (fun s => (Z s i).1) ((Z t i).2) (Icc (0 : ℝ) T) t :=
    (hasDerivWithinAt_integral_Icc hcontV htI).const_add (z0 i).1 |>.congr
      (fun s hs => hpos s hs) (hpos t htI)
  have hVw : HasDerivWithinAt (fun s => (Z s i).2) (trkF1_forceN N (Z t) i) (Icc (0 : ℝ) T) t :=
    (hasDerivWithinAt_integral_Icc hcontF htI).const_add (z0 i).2 |>.congr
      (fun s hs => hvel s hs) (hvel t htI)
  have hnhds : Icc (0 : ℝ) T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  exact ⟨hXw.hasDerivAt hnhds, hVw.hasDerivAt hnhds⟩

/-- The real F1 energy has derivative zero at every interior time of a `ν = 0` solution. -/
private theorem trkF1_energyReal_hasDerivAt_zero {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {T : ℝ} {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hZ : trkF1_IsSolN N 0 T z0 w Z) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun s => trkF1_energyReal N (Z s)) 0 t := by
  have htI : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  have hderivs (i : Fin n) := trkF1_isSolN_zero_derivs hN hn hZ ht i
  have hX (i : Fin n) : HasDerivAt (fun s => (Z s i).1) ((Z t i).2) t := (hderivs i).1
  have hV (i : Fin n) : HasDerivAt (fun s => (Z s i).2) (trkF1_forceN N (Z t) i) t :=
    (hderivs i).2
  have hkin_i (i : Fin n) :
      HasDerivAt (fun s => ‖(Z s i).2‖ ^ 2)
        (2 * inner ℝ (Z t i).2 (trkF1_forceN N (Z t) i)) t := by
    simpa using (hV i).norm_sq
  have hpair_ij (i j : Fin n) (hij : i < j) :
      HasDerivAt (fun s => ‖(Z s i).1 - (Z s j).1‖⁻¹)
        (- inner ℝ (kC ((Z t i).1 - (Z t j).1)) ((Z t i).2 - (Z t j).2)) t := by
    have hd : HasDerivAt (fun s => (Z s i).1 - (Z s j).1)
        ((Z t i).2 - (Z t j).2) t := (hX i).sub (hX j)
    have hne : (Z t i).1 - (Z t j).1 ≠ 0 :=
      sub_ne_zero.mpr (hZ.noCollision t htI i j hij.ne)
    exact VPFPChaos.Tracking.S1.hasDerivAt_norm_inv_comp hd hne
  have hkin : HasDerivAt (fun s => (N : ℝ)⁻¹ * ∑ i : Fin n, ‖(Z s i).2‖ ^ 2)
      ((N : ℝ)⁻¹ * ∑ i : Fin n, 2 * inner ℝ (Z t i).2 (trkF1_forceN N (Z t) i)) t :=
    (HasDerivAt.fun_sum fun i _ => hkin_i i).const_mul _
  have hpair_i (i : Fin n) :
      HasDerivAt (fun s => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          ‖(Z s i).1 - (Z s j).1‖⁻¹)
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          - inner ℝ (kC ((Z t i).1 - (Z t j).1)) ((Z t i).2 - (Z t j).2)) t := by
    refine HasDerivAt.fun_sum ?_
    intro j hj
    exact hpair_ij i j (Finset.mem_filter.mp hj).2
  have hpair : HasDerivAt (fun s => 2 * ((N : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          ‖(Z s i).1 - (Z s j).1‖⁻¹)
      (2 * ((N : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          - inner ℝ (kC ((Z t i).1 - (Z t j).1)) ((Z t i).2 - (Z t j).2)) t :=
    (HasDerivAt.fun_sum fun i _ => hpair_i i).const_mul _
  have hsum := hkin.add hpair
  have hfun : (fun s => trkF1_energyReal N (Z s)) =
      fun s => (N : ℝ)⁻¹ * ∑ i : Fin n, ‖(Z s i).2‖ ^ 2
        + 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              ‖(Z s i).1 - (Z s j).1‖⁻¹ := by
    funext s
    rfl
  rw [hfun]
  rw [trkF1_energy_derivative_algebra N hN (Z t)] at hsum
  exact hsum

/-- The real F1 energy is continuous on `[0,T]` along a `ν = 0` solution. -/
private theorem trkF1_energyReal_continuousOn {N n : ℕ} {T : ℝ} {z0 : Config n} {w : Noise n}
    {Z : ℝ → Config n} (hZ : trkF1_IsSolN N 0 T z0 w Z) :
    ContinuousOn (fun s => trkF1_energyReal N (Z s)) (Icc (0 : ℝ) T) := by
  have hcontZ : ContinuousOn Z (Icc (0 : ℝ) T) := hZ.continuousOn
  have hcontX (i : Fin n) : ContinuousOn (fun s => (Z s i).1) (Icc (0 : ℝ) T) :=
    continuous_fst.comp_continuousOn ((continuous_apply i).comp_continuousOn hcontZ)
  have hcontV (i : Fin n) : ContinuousOn (fun s => (Z s i).2) (Icc (0 : ℝ) T) :=
    continuous_snd.comp_continuousOn ((continuous_apply i).comp_continuousOn hcontZ)
  have hkin_cont : ContinuousOn (fun s => ∑ i : Fin n, ‖(Z s i).2‖ ^ 2) (Icc (0 : ℝ) T) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (continuous_norm.comp_continuousOn (hcontV i)).pow 2
  have hpair_cont : ContinuousOn (fun s => ∑ i : Fin n,
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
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

/-- **Block F1, `ν = 0` energy conservation for the `1/N`-scaled subsystem.** On `n ≥ 1`
particles with scale `N ≥ 1`, every solution of `trkF1_IsSolN N 0` conserves the truncated
energy `trkF1_energyReal N` on `[0,T]`. -/
theorem trkF1_nuZeroEnergy {N n : ℕ} (hN : 0 < N) (hn : 0 < n) {T : ℝ} (hT : 0 ≤ T)
    {z0 : Config n} {w : Noise n} {Z : ℝ → Config n} (hZ : trkF1_IsSolN N 0 T z0 w Z) :
    ∀ t ∈ Icc (0 : ℝ) T, trkF1_energyReal N (Z t) = trkF1_energyReal N (Z 0) := by
  intro t ht
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have ht0 : t = 0 := by simpa using ht
    subst ht0
    rfl
  · have hcont : ContinuousOn (fun s => trkF1_energyReal N (Z s)) (Icc (0 : ℝ) T) :=
      trkF1_energyReal_continuousOn hZ
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) T,
        HasDerivAt (fun s => trkF1_energyReal N (Z s)) 0 x := fun x hx =>
      trkF1_energyReal_hasDerivAt_zero hN hn hZ hx
    rcases eq_or_lt_of_le ht.1 with ht0 | htpos
    · simp [← ht0]
    · have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl ht.2
      have hcont_t : ContinuousOn (fun s => trkF1_energyReal N (Z s)) (Icc (0 : ℝ) t) :=
        hcont.mono hsub
      have hderiv_t : ∀ x ∈ Ioo (0 : ℝ) t,
          HasDerivAt (fun s => trkF1_energyReal N (Z s)) 0 x := fun x hx =>
        hderiv x ⟨hx.1, hx.2.trans_le ht.2⟩
      have hint : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 t :=
        intervalIntegrable_const
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htpos.le hcont_t hderiv_t hint
      simp at h
      linarith

end VPFPChaos.Tracking.F1
