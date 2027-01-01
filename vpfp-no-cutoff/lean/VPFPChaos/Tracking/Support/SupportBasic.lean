module

public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.A1.PotentialGradient
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Support library for H2--H4: shared kernel, energy and time-scale facts

This file collects neutral, block-independent facts about the H3/H4 Newton potential
defect `g`, the energy `𝔥_k`, the spatial weight `𝒲_k`, and the time scale `λ` of
`trkH4_lamODE`.  All declarations carry the `trkSupport_` prefix.  They are intended
to be imported by the H3/H4 projection and comparison proofs without depending on a
particular proof file of those blocks.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Support

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-! ## The mollifier and Newton defect `g` of H3/H4 agree with A1 -/

/-- The H3 mollifier predicate is the A1 mollifier predicate. -/
lemma trkSupport_trkA1_Mollifier_of_trkH3 {φ : Pos → ℝ}
    (hφ : Interface.trkH3_Mollifier φ) : Interface.trkA1_Mollifier φ :=
  ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩

/-- The H4 mollifier predicate is the A1 mollifier predicate. -/
lemma trkSupport_trkA1_Mollifier_of_trkH4 {φ : Pos → ℝ}
    (hφ : Interface.trkH4_Mollifier φ) : Interface.trkA1_Mollifier φ :=
  ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩

/-- The H3 Newton defect `g` is the A1 Newton defect. -/
lemma trkSupport_trkH3_g_eq_trkA1 (φ : Pos → ℝ) (a : ℝ) (x : Pos) :
    Interface.trkH3_g φ a x = Interface.trkA1_g φ a x := by
  unfold Interface.trkH3_g Interface.trkA1_g Interface.trkH3_phi2 Interface.trkA1_phi2
    Interface.trkH3_phiA Interface.trkA1_phiA
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  ring

/-- The H4 Newton defect `g` is the H3 Newton defect. -/
lemma trkSupport_trkH4_g_eq_trkH3 (φ : Pos → ℝ) (a : ℝ) (x : Pos) :
    Interface.trkH4_g φ a x = Interface.trkH3_g φ a x := by
  unfold Interface.trkH4_g Interface.trkH3_g Interface.trkH4_phi2 Interface.trkH3_phi2
    Interface.trkH4_phiA Interface.trkH3_phiA
  rfl

/-- The H4 Newton defect `g` is the A1 Newton defect. -/
lemma trkSupport_trkH4_g_eq_trkA1 (φ : Pos → ℝ) (a : ℝ) (x : Pos) :
    Interface.trkH4_g φ a x = Interface.trkA1_g φ a x :=
  (trkSupport_trkH4_g_eq_trkH3 φ a x).trans (trkSupport_trkH3_g_eq_trkA1 φ a x)

/-- Nonnegativity of the H3 Newton defect away from the origin, from A1. -/
lemma trkSupport_trkH3_g_nonneg {φ : Pos → ℝ} (hφ : Interface.trkH3_Mollifier φ)
    {a : ℝ} (ha : 0 < a) (x : Pos) (hx : x ≠ 0) :
    0 ≤ Interface.trkH3_g φ a x := by
  rw [trkSupport_trkH3_g_eq_trkA1]
  exact VPFPChaos.Tracking.A1.trkA1_g_nonneg
    (trkSupport_trkA1_Mollifier_of_trkH3 hφ) ha x hx

/-- Nonnegativity of the H4 Newton defect away from the origin, from A1. -/
lemma trkSupport_trkH4_g_nonneg {φ : Pos → ℝ} (hφ : Interface.trkH4_Mollifier φ)
    {a : ℝ} (ha : 0 < a) (x : Pos) (hx : x ≠ 0) :
    0 ≤ Interface.trkH4_g φ a x := by
  rw [trkSupport_trkH4_g_eq_trkA1]
  exact VPFPChaos.Tracking.A1.trkA1_g_nonneg
    (trkSupport_trkA1_Mollifier_of_trkH4 hφ) ha x hx

/-! ## The energy `𝔥_k` for an arbitrary kernel `g` -/

/-- The energy `𝔥_k = ∑ |v_i|² + (2/N) ∑_{i<j} g(x_i - x_j)` for an arbitrary kernel. -/
noncomputable def trkSupport_HkGen (g : Pos → ℝ) (N k : ℕ)
    (z : Fin k → Phase) : ℝ :=
  ∑ i : Fin k, ‖(z i).2‖ ^ 2
    + (2 / (N : ℝ)) * ∑ i : Fin k, ∑ j : Fin k,
        if i < j then g ((z i).1 - (z j).1) else 0

/-- `trkSupport_HkGen` for the H3 defect equals `trkH3_Hk`. -/
lemma trkSupport_HkGen_eq_trkH3 (φ : Pos → ℝ) (N k : ℕ) (z : Fin k → Phase) :
    trkSupport_HkGen (Interface.trkH3_g φ (Interface.trkH3_a N)) N k z =
      Interface.trkH3_Hk φ N k z := rfl

/-- `trkSupport_HkGen` for the H4 defect equals `trkH4_Hk`. -/
lemma trkSupport_HkGen_eq_trkH4 (φ : Pos → ℝ) (N k : ℕ) (z : Fin k → Phase) :
    trkSupport_HkGen (Interface.trkH4_g φ (Interface.trkH4_a N)) N k z =
      Interface.trkH4_Hk φ N k z := rfl

/-- The generic energy vanishes on the empty configuration. -/
lemma trkSupport_HkGen_zero (g : Pos → ℝ) (N : ℕ) (z : Fin 0 → Phase) :
    trkSupport_HkGen g N 0 z = 0 := by
  simp [trkSupport_HkGen]

/-- `2 / N` is nonnegative for every natural `N` (including `N = 0`). -/
lemma trkSupport_two_div_nat_nonneg (N : ℕ) : 0 ≤ 2 / (N : ℝ) := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [div_eq_mul_inv]
  exact mul_nonneg (by norm_num) (inv_nonneg.mpr hN)

/-- The energy dominates the kinetic energy when `g` is nonnegative on forward pairs. -/
lemma trkSupport_HkGen_ge_kinetic {g : Pos → ℝ} {N k : ℕ} {z : Fin k → Phase}
    (hg : ∀ i j : Fin k, i < j → 0 ≤ g ((z i).1 - (z j).1)) :
    (∑ i : Fin k, ‖(z i).2‖ ^ 2) ≤ trkSupport_HkGen g N k z := by
  unfold trkSupport_HkGen
  have hinner : ∀ i : Fin k,
      0 ≤ ∑ j : Fin k, if i < j then g ((z i).1 - (z j).1) else 0 := by
    intro i
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs with hij
    · exact hg i j hij
    · exact le_rfl
  have hsum : 0 ≤ (∑ i : Fin k, ∑ j : Fin k,
      if i < j then g ((z i).1 - (z j).1) else 0) :=
    Finset.sum_nonneg fun i _ => hinner i
  have hmul : 0 ≤ (2 / (N : ℝ)) * (∑ i : Fin k, ∑ j : Fin k,
      if i < j then g ((z i).1 - (z j).1) else 0) :=
    mul_nonneg (trkSupport_two_div_nat_nonneg N) hsum
  linarith


/-! ## Splitting `𝔥_{k+j}` along the coordinate split `Fin.append` -/

/-- Exact splitting of the generic energy along `Fin.append`. -/
lemma trkSupport_HkGen_append (g : Pos → ℝ) (N k j : ℕ)
    (z : Fin k → Phase) (y : Fin j → Phase) :
    trkSupport_HkGen g N (k + j) (Fin.append z y) =
      trkSupport_HkGen g N k z + trkSupport_HkGen g N j y
        + (2 / (N : ℝ)) * ∑ i : Fin k, ∑ l : Fin j,
            g ((z i).1 - (y l).1) := by
  unfold trkSupport_HkGen
  have hkin : (∑ i : Fin (k + j), ‖((Fin.append z y) i).2‖ ^ 2) =
      (∑ i : Fin k, ‖(z i).2‖ ^ 2) + (∑ l : Fin j, ‖(y l).2‖ ^ 2) := by
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  have hcc : ∀ i i' : Fin k,
      (Fin.castAdd j i < Fin.castAdd j i') ↔ i < i' := by
    intro i i'
    rw [Fin.lt_def, Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd]
  have hcn : ∀ i : Fin k, ∀ l : Fin j, Fin.castAdd j i < Fin.natAdd k l := by
    intro i l
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    have hi : (i : ℕ) < k := i.isLt
    omega
  have hnc : ∀ l : Fin j, ∀ i' : Fin k, ¬ (Fin.natAdd k l < Fin.castAdd j i') := by
    intro l i' h
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
    have hi : (i' : ℕ) < k := i'.isLt
    omega
  have hnn : ∀ l l' : Fin j,
      (Fin.natAdd k l < Fin.natAdd k l') ↔ l < l' := by
    intro l l'
    rw [Fin.lt_def, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd, Nat.add_lt_add_iff_left]
  have hpot :
      (∑ i : Fin (k + j), ∑ j' : Fin (k + j),
        if i < j' then g (((Fin.append z y) i).1 - ((Fin.append z y) j').1) else 0) =
      (∑ i : Fin k, ∑ i' : Fin k,
          if i < i' then g ((z i).1 - (z i').1) else 0)
        + (∑ l : Fin j, ∑ l' : Fin j,
            if l < l' then g ((y l).1 - (y l').1) else 0)
        + (∑ i : Fin k, ∑ l : Fin j, g ((z i).1 - (y l).1)) := by
    rw [Fin.sum_univ_add]
    have h1 : ∀ i : Fin k,
        (∑ j' : Fin (k + j),
          if Fin.castAdd j i < j' then
            g (((Fin.append z y (Fin.castAdd j i)).1) -
              ((Fin.append z y j').1)) else 0) =
        (∑ i' : Fin k,
            if i < i' then g ((z i).1 - (z i').1) else 0)
          + (∑ l : Fin j, g ((z i).1 - (y l).1)) := by
      intro i
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Fin.append_left, Fin.append_left, if_congr (hcc i i') rfl rfl]
      · refine Finset.sum_congr rfl fun l _ => ?_
        have hlt : Fin.castAdd j i < Fin.natAdd k l := hcn i l
        simp [hlt, Fin.append_left, Fin.append_right]
    have h2 : ∀ l : Fin j,
        (∑ j' : Fin (k + j),
          if Fin.natAdd k l < j' then
            g (((Fin.append z y (Fin.natAdd k l)).1) -
              ((Fin.append z y j').1)) else 0) =
        (∑ l' : Fin j,
            if l < l' then g ((y l).1 - (y l').1) else 0) := by
      intro l
      rw [Fin.sum_univ_add]
      have hzero : (∑ i' : Fin k,
          if Fin.natAdd k l < Fin.castAdd j i' then
            g (((Fin.append z y (Fin.natAdd k l)).1) -
              ((Fin.append z y (Fin.castAdd j i')).1)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i' _ => ?_
        simp [hnc l i']
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [Fin.append_right, Fin.append_right, if_congr (hnn l l') rfl rfl]
    simp_rw [h1, h2]
    rw [Finset.sum_add_distrib]
    ring
  rw [hkin, hpot]
  ring

/-- Lower bound on `𝔥_{k+j}` along `Fin.append`: the retained energy plus the
kinetic energy of the projected variables, when `g` is nonnegative on the relevant
forward pairs. -/
lemma trkSupport_HkGen_append_ge {g : Pos → ℝ} {N k j : ℕ}
    {z : Fin k → Phase} {y : Fin j → Phase}
    (hy : ∀ l l' : Fin j, l < l' → 0 ≤ g ((y l).1 - (y l').1))
    (hcross : ∀ i : Fin k, ∀ l : Fin j, 0 ≤ g ((z i).1 - (y l).1)) :
    trkSupport_HkGen g N k z + (∑ l : Fin j, ‖(y l).2‖ ^ 2) ≤
      trkSupport_HkGen g N (k + j) (Fin.append z y) := by
  rw [trkSupport_HkGen_append]
  have hkin := trkSupport_HkGen_ge_kinetic (g := g) (N := N) (k := j) (z := y) hy
  have hcross_nn : 0 ≤ ∑ i : Fin k, ∑ l : Fin j, g ((z i).1 - (y l).1) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hcross i l
  have hmul : 0 ≤ (2 / (N : ℝ)) * ∑ i : Fin k, ∑ l : Fin j,
      g ((z i).1 - (y l).1) :=
    mul_nonneg (trkSupport_two_div_nat_nonneg N) hcross_nn
  linarith

/-- Lower bound on `𝔥_{k+j}` along `Fin.append` from pointwise nonnegativity of
`g` away from the origin. -/
lemma trkSupport_HkGen_append_ge_of_ne {g : Pos → ℝ} {N k j : ℕ}
    {z : Fin k → Phase} {y : Fin j → Phase}
    (hg : ∀ x : Pos, x ≠ 0 → 0 ≤ g x)
    (hy : ∀ l l' : Fin j, l < l' → (y l).1 ≠ (y l').1)
    (hcross : ∀ i : Fin k, ∀ l : Fin j, (z i).1 ≠ (y l).1) :
    trkSupport_HkGen g N k z + (∑ l : Fin j, ‖(y l).2‖ ^ 2) ≤
      trkSupport_HkGen g N (k + j) (Fin.append z y) := by
  refine trkSupport_HkGen_append_ge (g := g) (N := N) ?_ ?_
  · intro l l' hll'
    exact hg _ (sub_ne_zero.mpr (hy l l' hll'))
  · intro i l
    exact hg _ (sub_ne_zero.mpr (hcross i l))

/-- `trkH3_Hk` splits exactly along `Fin.append`. -/
lemma trkSupport_trkH3_Hk_append (φ : Pos → ℝ) (N k j : ℕ)
    (z : Fin k → Phase) (y : Fin j → Phase) :
    Interface.trkH3_Hk φ N (k + j) (Fin.append z y) =
      Interface.trkH3_Hk φ N k z + Interface.trkH3_Hk φ N j y
        + (2 / (N : ℝ)) * ∑ i : Fin k, ∑ l : Fin j,
            Interface.trkH3_g φ (Interface.trkH3_a N) ((z i).1 - (y l).1) := by
  rw [← trkSupport_HkGen_eq_trkH3, ← trkSupport_HkGen_eq_trkH3,
    ← trkSupport_HkGen_eq_trkH3]
  exact trkSupport_HkGen_append _ _ _ _ _ _

/-- `trkH4_Hk` splits exactly along `Fin.append`. -/
lemma trkSupport_trkH4_Hk_append (φ : Pos → ℝ) (N k j : ℕ)
    (z : Fin k → Phase) (y : Fin j → Phase) :
    Interface.trkH4_Hk φ N (k + j) (Fin.append z y) =
      Interface.trkH4_Hk φ N k z + Interface.trkH4_Hk φ N j y
        + (2 / (N : ℝ)) * ∑ i : Fin k, ∑ l : Fin j,
            Interface.trkH4_g φ (Interface.trkH4_a N) ((z i).1 - (y l).1) := by
  rw [← trkSupport_HkGen_eq_trkH4, ← trkSupport_HkGen_eq_trkH4,
    ← trkSupport_HkGen_eq_trkH4]
  exact trkSupport_HkGen_append _ _ _ _ _ _

/-- `L = log(e + N)` is positive for every `N`. -/
lemma trkSupport_trkH3_L_pos (N : ℕ) : 0 < Interface.trkH3_L N := by
  unfold Interface.trkH3_L
  apply Real.log_pos
  have he : (1 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-- `a = (L² / N)^{1/3}` is positive for `N ≥ 2` (H3 convention). -/
lemma trkSupport_trkH3_a_pos {N : ℕ} (hN : 1 ≤ N) : 0 < Interface.trkH3_a N := by
  unfold Interface.trkH3_a
  apply Real.rpow_pos_of_pos
  apply div_pos (sq_pos_of_pos (trkSupport_trkH3_L_pos N))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact hNpos

/-- `L = log(e + N)` is positive for every `N` (H4 convention). -/
lemma trkSupport_trkH4_L_pos (N : ℕ) : 0 < Interface.trkH4_L N := by
  unfold Interface.trkH4_L
  apply Real.log_pos
  have he : (1 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-- `a = (L² / N)^{1/3}` is positive for `N ≥ 2` (H4 convention). -/
lemma trkSupport_trkH4_a_pos {N : ℕ} (hN : 1 ≤ N) : 0 < Interface.trkH4_a N := by
  unfold Interface.trkH4_a
  apply Real.rpow_pos_of_pos
  apply div_pos (sq_pos_of_pos (trkSupport_trkH4_L_pos N))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact hNpos

/-- Lower bound on `𝔥_{k+j}` along `Fin.append` for the H3 energy. -/
lemma trkSupport_trkH3_Hk_append_ge {φ : Pos → ℝ}
    (hφ : Interface.trkH3_Mollifier φ) {N k j : ℕ} (hN : 2 ≤ N)
    {z : Fin k → Phase} {y : Fin j → Phase}
    (hy : ∀ l l' : Fin j, l < l' → (y l).1 ≠ (y l').1)
    (hcross : ∀ i : Fin k, ∀ l : Fin j, (z i).1 ≠ (y l).1) :
    Interface.trkH3_Hk φ N k z + (∑ l : Fin j, ‖(y l).2‖ ^ 2) ≤
      Interface.trkH3_Hk φ N (k + j) (Fin.append z y) := by
  rw [← trkSupport_HkGen_eq_trkH3, ← trkSupport_HkGen_eq_trkH3]
  exact trkSupport_HkGen_append_ge_of_ne
    (g := Interface.trkH3_g φ (Interface.trkH3_a N)) (N := N) (z := z) (y := y)
    (fun x hx => trkSupport_trkH3_g_nonneg hφ (trkSupport_trkH3_a_pos (by omega)) x hx)
    hy hcross

/-- Lower bound on `𝔥_{k+j}` along `Fin.append` for the H4 energy. -/
lemma trkSupport_trkH4_Hk_append_ge {φ : Pos → ℝ}
    (hφ : Interface.trkH4_Mollifier φ) {N k j : ℕ} (hN : 2 ≤ N)
    {z : Fin k → Phase} {y : Fin j → Phase}
    (hy : ∀ l l' : Fin j, l < l' → (y l).1 ≠ (y l').1)
    (hcross : ∀ i : Fin k, ∀ l : Fin j, (z i).1 ≠ (y l).1) :
    Interface.trkH4_Hk φ N k z + (∑ l : Fin j, ‖(y l).2‖ ^ 2) ≤
      Interface.trkH4_Hk φ N (k + j) (Fin.append z y) := by
  rw [← trkSupport_HkGen_eq_trkH4, ← trkSupport_HkGen_eq_trkH4]
  exact trkSupport_HkGen_append_ge_of_ne
    (g := Interface.trkH4_g φ (Interface.trkH4_a N)) (N := N) (z := z) (y := y)
    (fun x hx => trkSupport_trkH4_g_nonneg hφ (trkSupport_trkH4_a_pos (by omega)) x hx)
    hy hcross

/-! ## Transfer equalities between the H3 and H4 definitions -/

/-- The H4 energy `𝔥_k` is the H3 energy. -/
lemma trkSupport_trkH4_Hk_eq_trkH3 (φ : Pos → ℝ) (N k : ℕ) (z : Fin k → Phase) :
    Interface.trkH4_Hk φ N k z = Interface.trkH3_Hk φ N k z := by
  unfold Interface.trkH4_Hk Interface.trkH3_Hk Interface.trkH4_g Interface.trkH3_g
    Interface.trkH4_phi2 Interface.trkH3_phi2 Interface.trkH4_phiA Interface.trkH3_phiA
    Interface.trkH4_a Interface.trkH3_a Interface.trkH4_L Interface.trkH3_L
  rfl

/-- The H4 spatial weight `𝒲_k` is the H3 spatial weight. -/
lemma trkSupport_trkH4_Wcal_eq_trkH3 (m : ℝ) (q k : ℕ) (z : Fin k → Phase) :
    Interface.trkH4_Wcal m q k z = Interface.trkH3_Wcal m q k z := rfl

/-- The H4 product weight `w^{⊗j}` is the H3 product weight. -/
lemma trkSupport_trkH4_wtensor_eq_trkH3 (m lamStar : ℝ) (j : ℕ)
    (y : Fin j → Phase) :
    Interface.trkH4_wtensor m lamStar j y = Interface.trkH3_wtensor m lamStar j y := by
  unfold Interface.trkH4_wtensor Interface.trkH3_wtensor Interface.trkH4_w Interface.trkH3_w
  rfl

end VPFPChaos.Tracking.Support
