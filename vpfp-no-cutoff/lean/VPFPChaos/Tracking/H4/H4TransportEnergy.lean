module

public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.Support.SupportBasic
public import VPFPChaos.Tracking.A1.All
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# H4 energy support: transport identities for `𝔥_k`

Partial proof support toward `trkH4_Yineq`: derivative identities for the H4
Newton defect `g`, its force `A = -∇g`, and preservation of the energy
`𝔥_k` by the internal transport field `A_{ij}/N`.

Main declarations: `trkH4_A_eq_trkA1`, `trkH4_g_neg`, `trkH4_A_neg`,
`trkH4_fderiv_g_eq`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The H4 Newton force `A` agrees with the A1 force. -/
lemma trkH4_A_eq_trkA1 (φ : Pos → ℝ) (a : ℝ) (x : Pos) :
    trkH4_A φ a x = Interface.trkA1_A φ a x := by
  unfold Interface.trkH4_A Interface.trkA1_A Interface.trkH4_Ka Interface.trkA1_Ka
    Interface.trkH4_kernelConv Interface.trkA1_convK
    Interface.trkH4_phi2 Interface.trkA1_phi2
    Interface.trkH4_phiA Interface.trkA1_phiA
  rfl

/-- The H4 defect `g` is even away from the origin. -/
lemma trkH4_g_neg {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {x : Pos} (hx : x ≠ 0) :
    trkH4_g φ a (-x) = trkH4_g φ a x := by
  have hA1 := VPFPChaos.Tracking.Support.trkSupport_trkA1_Mollifier_of_trkH4 hφ
  have hx' : -x ≠ 0 := neg_ne_zero.mpr hx
  rw [VPFPChaos.Tracking.Support.trkSupport_trkH4_g_eq_trkA1 φ a (-x),
    VPFPChaos.Tracking.Support.trkSupport_trkH4_g_eq_trkA1 φ a x]
  rw [VPFPChaos.Tracking.A1.trkA1_g_eq_H hA1 ha hx',
    VPFPChaos.Tracking.A1.trkA1_g_eq_H hA1 ha hx]
  simp [norm_neg]

/-- The H4 force `A` is odd away from the origin. -/
lemma trkH4_A_neg {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {x : Pos} (hx : x ≠ 0) :
    trkH4_A φ a (-x) = -trkH4_A φ a x := by
  have hA1 := VPFPChaos.Tracking.Support.trkSupport_trkA1_Mollifier_of_trkH4 hφ
  have hx' : -x ≠ 0 := neg_ne_zero.mpr hx
  have hgneg : gradient (Interface.trkA1_g φ a) (-x) =
      -gradient (Interface.trkA1_g φ a) x := by
    refine ext_inner_right ℝ fun u => ?_
    have hd_pos := VPFPChaos.Tracking.A1.trkA1_g_hasFDerivAt hA1 ha hx
    have hd_neg := VPFPChaos.Tracking.A1.trkA1_g_hasFDerivAt hA1 ha hx'
    rw [inner_gradient_left, inner_neg_left, inner_gradient_left, hd_neg.fderiv, hd_pos.fderiv]
    simp [norm_neg]
  rw [trkH4_A_eq_trkA1, trkH4_A_eq_trkA1,
    VPFPChaos.Tracking.A1.trkA1_A_eq_neg_gradient hA1 ha (-x) hx',
    VPFPChaos.Tracking.A1.trkA1_A_eq_neg_gradient hA1 ha x hx, hgneg]

/-- Fréchet derivative of the H4 defect: `fderiv g = innerSL (-A)` off the origin. -/
lemma trkH4_fderiv_g_eq {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {y : Pos} (hy : y ≠ 0) :
    fderiv ℝ (trkH4_g φ a) y = innerSL ℝ (-trkH4_A φ a y) := by
  have hg : fderiv ℝ (trkH4_g φ a) y = innerSL ℝ (gradient (trkH4_g φ a) y) := by
    ext u
    rw [innerSL_apply_apply]
    unfold gradient
    rw [InnerProductSpace.toDual_symm_apply]
  have hA1 := VPFPChaos.Tracking.Support.trkSupport_trkA1_Mollifier_of_trkH4 hφ
  have hgrad : gradient (trkH4_g φ a) y = -trkH4_A φ a y := by
    have hge : trkH4_g φ a = Interface.trkA1_g φ a := by
      funext x
      exact VPFPChaos.Tracking.Support.trkSupport_trkH4_g_eq_trkA1 φ a x
    rw [hge]
    have hneg := VPFPChaos.Tracking.A1.trkA1_A_eq_neg_gradient hA1 ha y hy
    rw [trkH4_A_eq_trkA1]
    -- `hneg : A1_A = -gradient g`, so `gradient g = -A1_A`.
    rw [hneg]; simp
  rw [hg, hgrad]

/-- `HasFDerivAt` form of `trkH4_fderiv_g_eq`. -/
lemma trkH4_hasFDerivAt_g {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {y : Pos} (hy : y ≠ 0) :
    HasFDerivAt (trkH4_g φ a) (innerSL ℝ (-trkH4_A φ a y)) y := by
  have hA1 := VPFPChaos.Tracking.Support.trkSupport_trkA1_Mollifier_of_trkH4 hφ
  have hge : trkH4_g φ a = Interface.trkA1_g φ a := by
    funext x
    exact VPFPChaos.Tracking.Support.trkSupport_trkH4_g_eq_trkA1 φ a x
  have hd : DifferentiableAt ℝ (trkH4_g φ a) y := by
    rw [hge]
    exact (VPFPChaos.Tracking.A1.trkA1_g_hasFDerivAt hA1 ha hy).differentiableAt
  simpa [trkH4_fderiv_g_eq hφ ha hy] using hd.hasFDerivAt

/-- Derivative vector of one pair `1_{a<b} g(x_a-x_b)` in the position of
particle `i`. -/
noncomputable def trkH4_pairW (φ : Pos → ℝ) (a0 : ℝ) {k : ℕ} (z : Fin k → Phase)
    (i a b : Fin k) : Pos :=
  if a < b then
    (if a = i then -trkH4_A φ a0 ((z i).1 - (z b).1) else 0)
      + (if b = i then trkH4_A φ a0 ((z a).1 - (z i).1) else 0)
  else 0

/-- Derivative in `x_i` of one pair term of the H4 energy. -/
lemma trkH4_pair_hasFDerivAt {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {a0 : ℝ}
    (ha : 0 < a0) {k : ℕ} (z : Fin k → Phase) (i a b : Fin k)
    (hne : ∀ j, j ≠ i → (z i).1 - (z j).1 ≠ 0) :
    HasFDerivAt (fun x : Pos => if a < b then
        trkH4_g φ a0 ((Function.update z i (x, (z i).2) a).1 -
          (Function.update z i (x, (z i).2) b).1) else 0)
      (innerSL ℝ (trkH4_pairW φ a0 z i a b)) (z i).1 := by
  by_cases hab : a < b
  · by_cases hai : a = i
    · have hbi : b ≠ i := fun h => (ne_of_lt hab) (hai.trans h.symm)
      have hnle : ¬ b ≤ i := not_le.mpr (hai ▸ hab)
      have hfun : (fun x : Pos => if a < b then
          trkH4_g φ a0 ((Function.update z i (x, (z i).2) a).1 -
            (Function.update z i (x, (z i).2) b).1) else 0)
          = fun x => trkH4_g φ a0 (x - (z b).1) := by
        funext x
        simp [hai, hbi, hnle]
      rw [hfun]
      have hw : trkH4_pairW φ a0 z i a b = -trkH4_A φ a0 ((z i).1 - (z b).1) := by
        unfold trkH4_pairW; simp [hai, hbi, hnle]
      have h1 := (trkH4_hasFDerivAt_g hφ ha (hne b hbi)).comp
        (z i).1 ((hasFDerivAt_id (z i).1).sub_const (z b).1)
      refine h1.congr_fderiv ?_
      rw [hw]
      ext u
      simp [innerSL_apply_apply]
    · by_cases hbi : b = i
      · have hnle : ¬ i ≤ a := not_le.mpr (hbi ▸ hab)
        have hfun : (fun x : Pos => if a < b then
            trkH4_g φ a0 ((Function.update z i (x, (z i).2) a).1 -
              (Function.update z i (x, (z i).2) b).1) else 0)
            = fun x => trkH4_g φ a0 ((z a).1 - x) := by
          funext x
          simp [hai, hbi, hnle]
        rw [hfun]
        have hy0 : (z a).1 - (z i).1 ≠ 0 := by
          intro h0
          apply hne a hai
          have hneg : (z i).1 - (z a).1 = -((z a).1 - (z i).1) := by abel
          rw [hneg, h0, neg_zero]
        have hw : trkH4_pairW φ a0 z i a b = trkH4_A φ a0 ((z a).1 - (z i).1) := by
          unfold trkH4_pairW; simp [hai, hbi, hnle]
        have hlin : HasFDerivAt (fun x : Pos => (z a).1 - x)
            (-(ContinuousLinearMap.id ℝ Pos)) (z i).1 := by
          have h0 := (hasFDerivAt_const (𝕜 := ℝ) ((z a).1) ((z i).1)).sub
            (hasFDerivAt_id (𝕜 := ℝ) (z i).1)
          convert h0 using 1
          · funext x; rfl
          · simp
        have houter := trkH4_hasFDerivAt_g hφ ha hy0
        have h1 := houter.comp (z i).1 hlin
        refine h1.congr_fderiv ?_
        rw [hw]
        ext u
        simp [innerSL_apply_apply]
      · have hfun : (fun x : Pos => if a < b then
            trkH4_g φ a0 ((Function.update z i (x, (z i).2) a).1 -
              (Function.update z i (x, (z i).2) b).1) else 0)
            = fun _ => trkH4_g φ a0 ((z a).1 - (z b).1) := by
          funext x
          simp [hab, hai, hbi]
        have hw : trkH4_pairW φ a0 z i a b = 0 := by
          unfold trkH4_pairW; simp [hab, hai, hbi]
        rw [hfun, hw, map_zero]
        exact hasFDerivAt_const _ _
  · have hfun : (fun x : Pos => if a < b then
        trkH4_g φ a0 ((Function.update z i (x, (z i).2) a).1 -
          (Function.update z i (x, (z i).2) b).1) else 0)
        = fun _ => (0 : ℝ) := by
      funext x; simp [hab]
    have hw : trkH4_pairW φ a0 z i a b = 0 := by unfold trkH4_pairW; simp [hab]
    rw [hfun, hw, map_zero]
    exact hasFDerivAt_const _ _

/-- Splitting of the pair derivative vector into its two indicator parts. -/
lemma trkH4_pairW_split (φ : Pos → ℝ) (a0 : ℝ) {k : ℕ} (z : Fin k → Phase)
    (i a b : Fin k) :
    trkH4_pairW φ a0 z i a b =
      (if a = i then (if i < b then -trkH4_A φ a0 ((z i).1 - (z b).1) else 0) else 0)
        + (if b = i then (if a < i then trkH4_A φ a0 ((z a).1 - (z i).1) else 0) else 0) := by
  unfold trkH4_pairW
  by_cases ha : a = i <;> by_cases hb : b = i <;> subst_vars <;>
    simp_all

/-- The pair derivative vectors sum to minus the internal force on particle `i`. -/
lemma trkH4_pairW_sum {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {a0 : ℝ} (ha : 0 < a0)
    {k : ℕ} (z : Fin k → Phase) (i : Fin k)
    (hne : ∀ j, j ≠ i → (z i).1 - (z j).1 ≠ 0) :
    ∑ a, ∑ b, trkH4_pairW φ a0 z i a b =
      -∑ j ∈ Finset.univ.erase i, trkH4_A φ a0 ((z i).1 - (z j).1) := by
  simp only [trkH4_pairW_split, Finset.sum_add_distrib]
  have t1 : (∑ a, ∑ b, if a = i then
      (if i < b then -trkH4_A φ a0 ((z i).1 - (z b).1) else 0) else 0)
      = ∑ b, if i < b then -trkH4_A φ a0 ((z i).1 - (z b).1) else 0 := by
    rw [Finset.sum_comm]
    simp
  have t2 : (∑ a, ∑ b, if b = i then
      (if a < i then trkH4_A φ a0 ((z a).1 - (z i).1) else 0) else 0)
      = ∑ a, if a < i then -trkH4_A φ a0 ((z i).1 - (z a).1) else 0 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hai : a < i
    · have hai_ne : a ≠ i := ne_of_lt hai
      have hA : trkH4_A φ a0 ((z a).1 - (z i).1) =
          -trkH4_A φ a0 ((z i).1 - (z a).1) := by
        have hneg : (z a).1 - (z i).1 = -((z i).1 - (z a).1) := by abel
        rw [hneg, trkH4_A_neg hφ ha (hne a hai_ne)]
      simp [hai, hA]
    · simp [hai]
  rw [t1, t2]
  have key : ∀ j, (if i < j then -trkH4_A φ a0 ((z i).1 - (z j).1) else 0)
      + (if j < i then -trkH4_A φ a0 ((z i).1 - (z j).1) else 0)
      = if j = i then 0 else -trkH4_A φ a0 ((z i).1 - (z j).1) := by
    intro j
    rcases lt_trichotomy i j with h | h | h
    · have hji : j ≠ i := h.ne'
      simp [h, hji, not_lt.mpr h.le]
    · subst h; simp
    · have hij : j ≠ i := h.ne
      simp [h, hij, not_lt.mpr h.le]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => key j)]
  have hs : ∑ j, (if j = i then (0 : Pos) else -trkH4_A φ a0 ((z i).1 - (z j).1))
      = ∑ j ∈ Finset.univ.erase i, -trkH4_A φ a0 ((z i).1 - (z j).1) := by
    rw [← Finset.sum_erase Finset.univ
      (f := fun j => if j = i then (0 : Pos) else -trkH4_A φ a0 ((z i).1 - (z j).1))
      (a := i) (by simp)]
    exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
  rw [hs, Finset.sum_neg_distrib]

/-- Internal force on particle `i` with the `1/N` factor of the H4 subsystem. -/
noncomputable def trkH4_internalForce (φ : Pos → ℝ) (N : ℕ) {k : ℕ}
    (z : Fin k → Phase) (i : Fin k) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
    trkH4_A φ (trkH4_a N) ((z i).1 - (z j).1)

/-- Derivative of the pair sum in `𝔥_k` with respect to `x_i`. -/
lemma trkH4_pairSum_hasFDerivAt {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ)
    (N : ℕ) (hN : 1 ≤ N) {k : ℕ} (z : Fin k → Phase) (i : Fin k)
    (hne : ∀ j, j ≠ i → (z i).1 - (z j).1 ≠ 0) :
    HasFDerivAt (fun y : Pos => ∑ a, ∑ b, (if a < b then
        trkH4_g φ (trkH4_a N) ((Function.update z i (y, (z i).2) a).1 -
          (Function.update z i (y, (z i).2) b).1) else 0))
      (innerSL ℝ (-∑ j ∈ Finset.univ.erase i,
        trkH4_A φ (trkH4_a N) ((z i).1 - (z j).1))) (z i).1 := by
  have ha : 0 < trkH4_a N := VPFPChaos.Tracking.Support.trkSupport_trkH4_a_pos hN
  have h := HasFDerivAt.sum (u := Finset.univ) (fun a _ =>
    HasFDerivAt.sum (u := Finset.univ) (fun b _ =>
      trkH4_pair_hasFDerivAt hφ ha z i a b hne))
  convert h using 1
  · funext y
    simp [Finset.sum_apply]
  · rw [← trkH4_pairW_sum hφ ha z i hne]
    simp only [map_sum]

/-- The `x_i`-derivative of `𝔥_k` is `-2` times the internal force. -/
lemma trkH4_Hk_x_hasFDerivAt {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ)
    (N : ℕ) (hN : 1 ≤ N) {k : ℕ} (z : Fin k → Phase) (i : Fin k)
    (hne : ∀ j, j ≠ i → (z i).1 - (z j).1 ≠ 0) :
    HasFDerivAt (fun y : Pos => trkH4_Hk φ N k (Function.update z i (y, (z i).2)))
      (innerSL ℝ ((-2 : ℝ) • trkH4_internalForce φ N z i)) (z i).1 := by
  have ha : 0 < trkH4_a N := VPFPChaos.Tracking.Support.trkSupport_trkH4_a_pos hN
  have hs : ∀ y : Pos, ∀ a : Fin k,
      (Function.update z i (y, (z i).2) a).2 = (z a).2 := by
    intro y a
    by_cases h : a = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hfun : (fun y : Pos => trkH4_Hk φ N k (Function.update z i (y, (z i).2)))
      = fun y => (∑ a, ‖(z a).2‖ ^ 2) + (2 / (N : ℝ)) *
          ∑ a, ∑ b, (if a < b then
            trkH4_g φ (trkH4_a N) ((Function.update z i (y, (z i).2) a).1 -
              (Function.update z i (y, (z i).2) b).1) else 0) := by
    funext y
    unfold trkH4_Hk
    simp only [hs y]
  rw [hfun]
  have hH := ((trkH4_pairSum_hasFDerivAt hφ N hN z i hne).const_mul
    (2 / (N : ℝ))).const_add (∑ a, ‖(z a).2‖ ^ 2)
  refine hH.congr_fderiv ?_
  unfold trkH4_internalForce
  rw [← map_smul]
  congr 1
  rw [smul_neg, neg_smul]
  congr 1
  simp only [smul_smul, div_eq_mul_inv]

/-- The `v_i`-derivative of `𝔥_k` is `2 v_i`. -/
lemma trkH4_Hk_v_hasFDerivAt {φ : Pos → ℝ} (N : ℕ) {k : ℕ}
    (z : Fin k → Phase) (i : Fin k) :
    HasFDerivAt (fun v : Pos => trkH4_Hk φ N k (Function.update z i ((z i).1, v)))
      (innerSL ℝ ((2 : ℝ) • (z i).2)) (z i).2 := by
  have hfst : ∀ v : Pos, ∀ a : Fin k,
      (Function.update z i ((z i).1, v) a).1 = (z a).1 := by
    intro v a
    by_cases h : a = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hfun : (fun v : Pos => trkH4_Hk φ N k (Function.update z i ((z i).1, v)))
      = fun v => (∑ a, ‖(Function.update z i ((z i).1, v) a).2‖ ^ 2)
          + (2 / (N : ℝ)) * ∑ a, ∑ b, (if a < b then
            trkH4_g φ (trkH4_a N) ((z a).1 - (z b).1) else 0) := by
    funext v
    unfold trkH4_Hk
    simp only [hfst v]
  rw [hfun]
  have hsum : HasFDerivAt
      (fun v : Pos => ∑ a, ‖(Function.update z i ((z i).1, v) a).2‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • (z i).2)) (z i).2 := by
    have hterm : ∀ a : Fin k, HasFDerivAt
        (fun v : Pos => ‖(Function.update z i ((z i).1, v) a).2‖ ^ 2)
        (if a = i then innerSL ℝ ((2 : ℝ) • (z i).2) else 0) (z i).2 := by
      intro a
      by_cases ha : a = i
      · subst a
        simp only [Function.update_self, ↓reduceIte]
        have hbase := (hasStrictFDerivAt_norm_sq (z i).2).hasFDerivAt
        convert hbase using 1
        ext u
        simp [innerSL_apply_apply]
      · simp only [Function.update_of_ne ha, ha, ↓reduceIte]
        simpa using hasFDerivAt_const (𝕜 := ℝ) (‖(z a).2‖ ^ 2) ((z i).2)
    have h := HasFDerivAt.sum (u := Finset.univ) (fun a _ => hterm a)
    convert h using 1
    · funext v; simp [Finset.sum_apply]
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hH := hsum.const_add ((2 / (N : ℝ)) *
      ∑ a, ∑ b, (if a < b then trkH4_g φ (trkH4_a N) ((z a).1 - (z b).1) else 0))
  simpa using hH

/-- Internal transport preserves the H4 energy `𝔥_k` along a collision-free
configuration: the `x`-gradient and `v`-gradient contributions cancel. -/
theorem trkH4_Hk_transport_preserved {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ)
    (N : ℕ) (hN : 1 ≤ N) {k : ℕ} (z : Fin k → Phase)
    (hne : ∀ i j, i ≠ j → (z i).1 - (z j).1 ≠ 0) :
    (∑ i : Fin k, inner ℝ (z i).2
        (gradient (fun x : Pos => trkH4_Hk φ N k (Function.update z i (x, (z i).2)))
          (z i).1))
      + (∑ i : Fin k, inner ℝ (trkH4_internalForce φ N z i)
          (gradient (fun v : Pos => trkH4_Hk φ N k (Function.update z i ((z i).1, v)))
            (z i).2)) = 0 := by
  have hx : ∀ i : Fin k, inner ℝ (z i).2
      (gradient (fun x : Pos => trkH4_Hk φ N k (Function.update z i (x, (z i).2)))
        (z i).1)
      = -2 * inner ℝ (z i).2 (trkH4_internalForce φ N z i) := by
    intro i
    have hder := trkH4_Hk_x_hasFDerivAt hφ N hN z i (fun j hj => hne i j (Ne.symm hj))
    rw [inner_gradient_right, hder.fderiv]
    simp only [innerSL_apply_apply, real_inner_smul_left]
    rw [real_inner_comm (z i).2 (trkH4_internalForce φ N z i)]
    simp
  have hv : ∀ i : Fin k, inner ℝ (trkH4_internalForce φ N z i)
      (gradient (fun v : Pos => trkH4_Hk φ N k (Function.update z i ((z i).1, v)))
        (z i).2)
      = 2 * inner ℝ (trkH4_internalForce φ N z i) (z i).2 := by
    intro i
    have hder := trkH4_Hk_v_hasFDerivAt (φ := φ) N z i
    rw [inner_gradient_right, hder.fderiv]
    simp only [innerSL_apply_apply, real_inner_smul_left]
    rw [real_inner_comm (trkH4_internalForce φ N z i) (z i).2]
    simp
  calc
    (∑ i : Fin k, inner ℝ (z i).2
        (gradient (fun x : Pos => trkH4_Hk φ N k (Function.update z i (x, (z i).2)))
          (z i).1))
      + (∑ i : Fin k, inner ℝ (trkH4_internalForce φ N z i)
          (gradient (fun v : Pos => trkH4_Hk φ N k (Function.update z i ((z i).1, v)))
            (z i).2))
        = (∑ i : Fin k, (-2 * inner ℝ (z i).2 (trkH4_internalForce φ N z i)))
          + (∑ i : Fin k, (2 * inner ℝ (trkH4_internalForce φ N z i) (z i).2)) := by
            rw [Finset.sum_congr rfl (fun i _ => hx i),
              Finset.sum_congr rfl (fun i _ => hv i)]
    _ = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [real_inner_comm (trkH4_internalForce φ N z i) (z i).2]
      ring

/-- Contribution of an external field `E` to the `v`-derivative of `𝔥_k`. -/
theorem trkH4_Hk_external_transport {φ : Pos → ℝ} (N : ℕ) {k : ℕ}
    (z : Fin k → Phase) (E : Fin k → Pos) :
    (∑ i : Fin k, inner ℝ (E i)
        (gradient (fun v : Pos => trkH4_Hk φ N k (Function.update z i ((z i).1, v)))
          (z i).2))
      = 2 * ∑ i : Fin k, inner ℝ (E i) (z i).2 := by
  have hv : ∀ i : Fin k, inner ℝ (E i)
      (gradient (fun v : Pos => trkH4_Hk φ N k (Function.update z i ((z i).1, v)))
        (z i).2)
      = 2 * inner ℝ (E i) (z i).2 := by
    intro i
    have hder := trkH4_Hk_v_hasFDerivAt (φ := φ) N z i
    rw [inner_gradient_right, hder.fderiv]
    simp only [innerSL_apply_apply, real_inner_smul_left]
    rw [real_inner_comm (E i) (z i).2]
    simp
  rw [Finset.sum_congr rfl (fun i _ => hv i), Finset.mul_sum]

/-- Full transport bracket for `𝔥_k`: the internal force cancels and only the
external field term `2 ∑ ⟨E_i, v_i⟩` remains. -/
theorem trkH4_Hk_full_transport {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ)
    (N : ℕ) (hN : 1 ≤ N) {k : ℕ} (z : Fin k → Phase)
    (hne : ∀ i j, i ≠ j → (z i).1 - (z j).1 ≠ 0) (E : Fin k → Pos) :
    (∑ i : Fin k, inner ℝ (z i).2
        (gradient (fun x : Pos => trkH4_Hk φ N k (Function.update z i (x, (z i).2)))
          (z i).1))
      + (∑ i : Fin k, inner ℝ (E i + trkH4_internalForce φ N z i)
          (gradient (fun v : Pos => trkH4_Hk φ N k (Function.update z i ((z i).1, v)))
            (z i).2))
      = 2 * ∑ i : Fin k, inner ℝ (E i) (z i).2 := by
  have hsplit : (∑ i : Fin k, inner ℝ (E i + trkH4_internalForce φ N z i)
      (gradient (fun v : Pos => trkH4_Hk φ N k (Function.update z i ((z i).1, v)))
        (z i).2))
      = (∑ i : Fin k, inner ℝ (E i)
          (gradient (fun v : Pos => trkH4_Hk φ N k (Function.update z i ((z i).1, v)))
            (z i).2))
        + (∑ i : Fin k, inner ℝ (trkH4_internalForce φ N z i)
            (gradient (fun v : Pos => trkH4_Hk φ N k (Function.update z i ((z i).1, v)))
              (z i).2)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => inner_add_left _ _ _
  rw [hsplit]
  linarith [trkH4_Hk_transport_preserved hφ N hN z hne,
    trkH4_Hk_external_transport (φ := φ) N z E]

/-- On a collision-free configuration, `𝔥_k` dominates the kinetic energy and is nonnegative. -/
lemma trkH4_Hk_ge_kinetic {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ)
    (N : ℕ) (hN : 1 ≤ N) {k : ℕ} (z : Fin k → Phase)
    (hne : ∀ i j, i ≠ j → (z i).1 - (z j).1 ≠ 0) :
    (∑ i : Fin k, ‖(z i).2‖ ^ 2) ≤ trkH4_Hk φ N k z ∧ 0 ≤ trkH4_Hk φ N k z := by
  have ha : 0 < trkH4_a N := VPFPChaos.Tracking.Support.trkSupport_trkH4_a_pos hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpot : 0 ≤ (2 / (N : ℝ)) * ∑ i : Fin k, ∑ j : Fin k,
      if i < j then trkH4_g φ (trkH4_a N) ((z i).1 - (z j).1) else 0 := by
    refine mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    split_ifs with hij
    · exact VPFPChaos.Tracking.Support.trkSupport_trkH4_g_nonneg hφ ha _ (hne i j hij.ne)
    · exact le_rfl
  have hkin : 0 ≤ ∑ i : Fin k, ‖(z i).2‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold trkH4_Hk
  exact ⟨by linarith, by linarith⟩
end VPFPChaos.Tracking.H4
