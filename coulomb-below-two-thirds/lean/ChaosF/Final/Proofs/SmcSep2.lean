module

public import ChaosF.Final.Proofs.SmcDefs
public import ChaosF.Final.Proofs.FinMain

/-! # Part F, `smc_sep_compl`, step (2): deterministic speed and distance bounds on `[0,T]`.

On `goodInitial`, the speed of each particle grows at most at the rate `8 N^2` (the force bound `fin_core_bound`), and the
distance of two particles is Lipschitz in time with constant `2 V` once all speeds on `[0,T]` are `<= V`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- A pair force bounded by `B` gives a particle force bounded by `B`. -/
lemma smc_force_le {N : ℕ} (hN : 1 ≤ N) (K : Pos → Pos) (B : ℝ) (hB : ∀ x, ‖K x‖ ≤ B) (Z : Config N) (i : Fin N) :
    ‖CoulombCutoff.particleForce K Z i‖ ≤ B := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  unfold CoulombCutoff.particleForce
  rw [norm_smul, norm_inv, Real.norm_natCast]
  have hsum : ‖∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1)‖ ≤ (N : ℝ) * B := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hB _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      have h := Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact_mod_cast h
    exact mul_le_mul_of_nonneg_right hc hB0
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1)‖
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * B) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hNpos.le)
    _ = B := by field_simp

/-- The trajectory of a good datum solves the Newton system, and starts at the datum. -/
lemma smc_flow_hasDeriv {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (Z : Config N) (hZ : Z ∈ goodInitial ζ β) :
    particleFlow ζ β 0 Z = Z ∧ ∀ t, HasDerivAt (fun u => particleFlow ζ β u Z)
      (CoulombCutoff.particleField (coreForce ζ (coreRadius β N)) (particleFlow ζ β t Z)) t := by
  obtain ⟨h0, -, hd⟩ := Classical.choose_spec hZ
  have hfl : ∀ t, particleFlow ζ β t Z = Classical.choose hZ t := fun t => by
    unfold particleFlow
    rw [dif_pos hZ]
  have hfun : (fun u => particleFlow ζ β u Z) = Classical.choose hZ := funext hfl
  refine ⟨by rw [hfl, h0], fun t => ?_⟩
  rw [hfun, hfl t]
  exact hd t

/-- Components: the position of particle `i` has derivative its velocity, the velocity has derivative its force. -/
lemma smc_comp_deriv {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (Z : Config N) (hZ : Z ∈ goodInitial ζ β) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun u => (particleFlow ζ β u Z i).1) (particleFlow ζ β t Z i).2 t ∧
    HasDerivAt (fun u => (particleFlow ζ β u Z i).2)
      (CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β t Z) i) t := by
  have h : HasDerivAt (fun u => particleFlow ζ β u Z i)
      ((particleFlow ζ β t Z i).2, CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β t Z) i) t :=
    (hasDerivAt_pi.1 ((smc_flow_hasDeriv ζ β Z hZ).2 t)) i
  have hfst : HasFDerivAt (Prod.fst : Phase → Pos) (ContinuousLinearMap.fst ℝ Pos Pos) (particleFlow ζ β t Z i) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : Phase → Pos) (ContinuousLinearMap.snd ℝ Pos Pos) (particleFlow ζ β t Z i) :=
    hasFDerivAt_snd
  have c1 := hfst.comp_hasDerivAt t h
  have c2 := hsnd.comp_hasDerivAt t h
  exact ⟨c1, c2⟩

/-- The speed on `[0,t]` grows at most linearly: `|v_i(t)| <= |v_i(0)| + 8 N^2 |t|`. -/
lemma smc_speed_global {N : ℕ} (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (hN : 2 ≤ N)
    (Z : Config N) (hZ : Z ∈ goodInitial ζ β) (i : Fin N) (t : ℝ) :
    ‖(particleFlow ζ β t Z i).2‖ ≤ ‖(Z i).2‖ + 8 * (N : ℝ) ^ 2 * |t| := by
  have hB : ∀ x : Pos, ‖coreForce ζ (coreRadius β N) x‖ ≤ 8 * (N : ℝ) ^ 2 := fin_core_bound ζ hζ hβ hN
  have hf : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (fun u => (particleFlow ζ β u Z i).2)
      (CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β x Z) i) univ x :=
    fun x _ => ((smc_comp_deriv ζ β Z hZ i x).2).hasDerivWithinAt
  have hbd : ∀ x ∈ (univ : Set ℝ), ‖CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β x Z) i‖
      ≤ 8 * (N : ℝ) ^ 2 := fun x _ => smc_force_le (by omega) _ _ hB _ i
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hbd convex_univ (mem_univ (0 : ℝ)) (mem_univ t)
  have h0 : particleFlow ζ β 0 Z = Z := (smc_flow_hasDeriv ζ β Z hZ).1
  rw [h0, sub_zero, Real.norm_eq_abs] at key
  have := norm_sub_norm_le (particleFlow ζ β t Z i).2 (Z i).2
  linarith

/-- The position of one particle is `V`-Lipschitz on `[0,T]` when its speed is `<= V` there. -/
lemma smc_pos_lip {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (Z : Config N) (hZ : Z ∈ goodInitial ζ β) (i : Fin N)
    (T V : ℝ) (hV : ∀ u ∈ Icc 0 T, ‖(particleFlow ζ β u Z i).2‖ ≤ V) (u w : ℝ) (hu : u ∈ Icc 0 T)
    (hw : w ∈ Icc 0 T) :
    ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β w Z i).1‖ ≤ V * ‖u - w‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => (particleFlow ζ β x Z i).1) (f' := fun x => (particleFlow ζ β x Z i).2) (s := Icc 0 T)
    (fun x _ => (smc_comp_deriv ζ β Z hZ i x).1.hasDerivWithinAt) hV (convex_Icc 0 T) hw hu

/-- The distance of two particles is `2V`-Lipschitz on `[0,T]` when all speeds there are `<= V`. -/
lemma smc_dist_lip {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (Z : Config N) (hZ : Z ∈ goodInitial ζ β) (i j : Fin N)
    (T V : ℝ) (hVi : ∀ u ∈ Icc 0 T, ‖(particleFlow ζ β u Z i).2‖ ≤ V)
    (hVj : ∀ u ∈ Icc 0 T, ‖(particleFlow ζ β u Z j).2‖ ≤ V) (u w : ℝ) (hu : u ∈ Icc 0 T) (hw : w ∈ Icc 0 T) :
    |‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ -
        ‖(particleFlow ζ β w Z i).1 - (particleFlow ζ β w Z j).1‖| ≤ 2 * V * ‖u - w‖ := by
  calc |‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1‖ -
        ‖(particleFlow ζ β w Z i).1 - (particleFlow ζ β w Z j).1‖|
      ≤ ‖((particleFlow ζ β u Z i).1 - (particleFlow ζ β u Z j).1) -
          ((particleFlow ζ β w Z i).1 - (particleFlow ζ β w Z j).1)‖ := abs_norm_sub_norm_le _ _
    _ = ‖((particleFlow ζ β u Z i).1 - (particleFlow ζ β w Z i).1) -
          ((particleFlow ζ β u Z j).1 - (particleFlow ζ β w Z j).1)‖ := by congr 1; abel
    _ ≤ ‖(particleFlow ζ β u Z i).1 - (particleFlow ζ β w Z i).1‖ +
          ‖(particleFlow ζ β u Z j).1 - (particleFlow ζ β w Z j).1‖ := norm_sub_le _ _
    _ ≤ V * ‖u - w‖ + V * ‖u - w‖ :=
          add_le_add (smc_pos_lip ζ β Z hZ i T V hVi u w hu hw) (smc_pos_lip ζ β Z hZ j T V hVj u w hu hw)
    _ = 2 * V * ‖u - w‖ := by ring

end ChaosF
