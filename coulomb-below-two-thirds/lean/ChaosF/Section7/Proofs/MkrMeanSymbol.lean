module

public import ChaosF.Section7.Proofs.MkrMeanGen
public import ChaosF.Section5.Proofs.TangentFlowC3
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Functions whose `m`-th derivatives decay like `⟨y⟩^{-(k+m)}`, uniformly in a parameter. -/

@[expose] public section

namespace ChaosF.S7

open Set Metric ChaosF.Proofs
open CoulombCutoff (Pos)
open scoped ContDiff

noncomputable def mkr_jb (y : Pos) : ℝ := Real.sqrt (1 + ‖y‖ ^ 2)

theorem mkr_jb_ge (y : Pos) : 1 ≤ mkr_jb y := by
  unfold mkr_jb
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖y‖])

theorem mkr_jb_sq (y : Pos) : mkr_jb y ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem mkr_jb_pos (y : Pos) : 0 < mkr_jb y := lt_of_lt_of_le one_pos (mkr_jb_ge y)

theorem mkr_norm_le_jb (y : Pos) : ‖y‖ ≤ mkr_jb y := by
  have h := mkr_jb_sq y
  nlinarith [norm_nonneg y, mkr_jb_pos y]

theorem mkr_jb_le (y : Pos) : mkr_jb y ≤ 1 + ‖y‖ := by
  have h := mkr_jb_sq y
  nlinarith [norm_nonneg y, mkr_jb_pos y]

theorem mkr_jbi_pos (y : Pos) : 0 < (mkr_jb y)⁻¹ := inv_pos.mpr (mkr_jb_pos y)

theorem mkr_jbi_le (y : Pos) : (mkr_jb y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (mkr_jb_ge y)

theorem mkr_jbi_anti (y : Pos) {m n : ℕ} (h : m ≤ n) : (mkr_jb y)⁻¹ ^ n ≤ (mkr_jb y)⁻¹ ^ m :=
  pow_le_pow_of_le_one (mkr_jbi_pos y).le (mkr_jbi_le y) h

def MkrSym {ι : Type*} (k : ℕ) (S : ι → Pos → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (S i)) ∧
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i y, ‖iteratedFDeriv ℝ m (S i) y‖ ≤ C * (mkr_jb y)⁻¹ ^ (k + m)

theorem mkr_sym_add {ι : Type*} {k : ℕ} {S T : ι → Pos → ℝ} (hS : MkrSym k S) (hT : MkrSym k T) :
    MkrSym k (fun i y => S i y + T i y) := by
  refine ⟨fun i => (hS.1 i).add (hT.1 i), fun m => ?_⟩
  obtain ⟨C, hC, h⟩ := hS.2 m
  obtain ⟨D, hD, h'⟩ := hT.2 m
  refine ⟨C + D, add_nonneg hC hD, fun i y => ?_⟩
  have he : iteratedFDeriv ℝ m (fun y => S i y + T i y) y =
      iteratedFDeriv ℝ m (S i) y + iteratedFDeriv ℝ m (T i) y :=
    iteratedFDeriv_add_apply ((hS.1 i).of_le (by exact_mod_cast le_top)).contDiffAt
      ((hT.1 i).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [he, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h i y) (h' i y))

theorem mkr_sym_neg {ι : Type*} {k : ℕ} {S : ι → Pos → ℝ} (hS : MkrSym k S) :
    MkrSym k (fun i y => -S i y) := by
  refine ⟨fun i => (hS.1 i).neg, fun m => ?_⟩
  obtain ⟨C, hC, h⟩ := hS.2 m
  refine ⟨C, hC, fun i y => ?_⟩
  show ‖iteratedFDeriv ℝ m (-(S i)) y‖ ≤ _
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact h i y

theorem mkr_sym_one {ι : Type*} : MkrSym (ι := ι) 0 (fun _ _ => 1) := by
  refine ⟨fun _ => contDiff_const, fun m => ⟨1, zero_le_one, fun _ y => ?_⟩⟩
  cases m with
  | zero => simp
  | succ m =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
    exact mul_nonneg zero_le_one (pow_nonneg (mkr_jbi_pos y).le _)

theorem mkr_sym_mul {ι : Type*} {k l : ℕ} {S T : ι → Pos → ℝ} (hS : MkrSym k S) (hT : MkrSym l T) :
    MkrSym (k + l) (fun i y => S i y * T i y) := by
  refine ⟨fun i => (hS.1 i).mul (hT.1 i), fun m => ?_⟩
  choose C hC h using hS.2
  choose D hD h' using hT.2
  refine ⟨∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (C j * D (m - j)), ?_, fun i y => ?_⟩
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (mul_nonneg (hC _) (hD _))
  refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) (hS.1 i) (hT.1 i) y (n := m)
    (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hb := mul_le_mul (h j i y) (h' (m - j) i y) (norm_nonneg _)
    (mul_nonneg (hC _) (pow_nonneg (mkr_jbi_pos y).le _))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  have he : k + l + m = (k + j) + (l + (m - j)) := by omega
  rw [he, pow_add _ (k + j)]
  ring

theorem mkr_sym_reindex {ι κ : Type*} {k : ℕ} {S : ι → Pos → ℝ} (hS : MkrSym k S) (f : κ → ι) :
    MkrSym k (fun i => S (f i)) := by
  refine ⟨fun i => hS.1 (f i), fun m => ?_⟩
  obtain ⟨C, hC, h⟩ := hS.2 m
  exact ⟨C, hC, fun i y => h (f i) y⟩

/-! ## The powers `⟨y⟩^{-p}` -/

/-- The homogeneous function on `ℝ⁴`, cut off near the origin. -/
noncomputable def mkr_hom (p : ℕ) (z : WithLp 2 (Pos × ℝ)) : ℝ :=
  Real.smoothTransition (8 * ‖z‖ ^ 2 - 1) * ‖z‖⁻¹ ^ p

theorem mkr_hom_contDiff (p : ℕ) : ContDiff ℝ ∞ (mkr_hom p) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = 0
  · subst hz
    have he : mkr_hom p =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
      have hc : ContinuousAt (fun z : WithLp 2 (Pos × ℝ) => 8 * ‖z‖ ^ 2 - 1) 0 := by fun_prop
      have := hc.eventually (gt_mem_nhds (show 8 * ‖(0 : WithLp 2 (Pos × ℝ))‖ ^ 2 - 1 < 0 by simp))
      filter_upwards [this] with z hz
      unfold mkr_hom
      rw [Real.smoothTransition.zero_of_nonpos hz.le, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have h1 : ContDiffAt ℝ ∞ (fun z : WithLp 2 (Pos × ℝ) => Real.smoothTransition (8 * ‖z‖ ^ 2 - 1)) z :=
      Real.smoothTransition.contDiffAt.comp z
        ((contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt).sub contDiffAt_const)
    have h2 : ContDiffAt ℝ ∞ (fun z : WithLp 2 (Pos × ℝ) => ‖z‖⁻¹ ^ p) z :=
      ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).pow p
    exact h1.mul h2

noncomputable def mkr_emb : Pos →L[ℝ] WithLp 2 (Pos × ℝ) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ Pos ℝ).symm : (Pos × ℝ) →L[ℝ] WithLp 2 (Pos × ℝ)).comp
    (ContinuousLinearMap.inl ℝ Pos ℝ)

theorem mkr_emb_norm : ‖mkr_emb‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h : ‖mkr_emb x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [mkr_emb]
  rw [one_mul]
  nlinarith [norm_nonneg x, norm_nonneg (mkr_emb x)]

theorem mkr_sym_jb (p : ℕ) : MkrSym (ι := Unit) p (fun _ y => (mkr_jb y)⁻¹ ^ p) := by
  have hsm : ContDiff ℝ ∞ (fun y : Pos => (mkr_jb y)⁻¹ ^ p) := by
    have h : ContDiff ℝ ∞ mkr_jb :=
      (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => by positivity
    exact (h.inv fun y => (mkr_jb_pos y).ne').pow p
  refine ⟨fun _ => hsm, fun m => ?_⟩
  have hc : Continuous (iteratedFDeriv ℝ m (mkr_hom p)) :=
    (mkr_hom_contDiff p).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : WithLp 2 (Pos × ℝ)) 1).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun _ y₀ => ?_⟩
  set R := mkr_jb y₀ with hR
  have hR0 : 0 < R := mkr_jb_pos y₀
  set z₀ : WithLp 2 (Pos × ℝ) := WithLp.toLp 2 (R⁻¹ • y₀, R⁻¹) with hz₀
  have hnorm : ∀ v : Pos, ‖z₀ + mkr_emb v‖ ^ 2 = ‖R⁻¹ • y₀ + v‖ ^ 2 + (R⁻¹) ^ 2 := by
    intro v
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [mkr_emb, hz₀, sq_abs]
  have hz1 : ‖z₀‖ = 1 := by
    have h := hnorm 0
    rw [map_zero, add_zero, add_zero, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le] at h
    have h2 : (R⁻¹ * ‖y₀‖) ^ 2 + (R⁻¹) ^ 2 = 1 := by
      have := mkr_jb_sq y₀
      rw [← hR] at this
      field_simp
      linarith
    rw [h2] at h
    nlinarith [norm_nonneg z₀]
  set L : Pos →L[ℝ] WithLp 2 (Pos × ℝ) := R⁻¹ • mkr_emb with hL
  set b : WithLp 2 (Pos × ℝ) := z₀ - L y₀ with hb
  have hLn : ‖L‖ ≤ R⁻¹ := by
    rw [hL, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hR0.le) mkr_emb_norm
  have hev : (fun y : Pos => (mkr_jb y)⁻¹ ^ p) =ᶠ[nhds y₀]
      fun y => R⁻¹ ^ p * mkr_hom p (L y + b) := by
    filter_upwards [ball_mem_nhds y₀ (show 0 < R / 2 by positivity)] with y hy
    set v : Pos := R⁻¹ • (y - y₀) with hv
    have hv' : ‖v‖ < 1 / 2 := by
      rw [hv, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
      rw [mem_ball, dist_eq_norm] at hy
      rw [inv_mul_lt_iff₀ hR0]
      linarith
    have hLy : L y + b = z₀ + mkr_emb v := by
      have h1 : L y + b = z₀ + L (y - y₀) := by rw [hb, map_sub]; abel
      have h2 : L (y - y₀) = mkr_emb v := by rw [hv, _root_.map_smul]; rfl
      rw [h1, h2]
    have hlow : 1 / 2 ≤ ‖z₀ + mkr_emb v‖ := by
      have h1 := norm_sub_le (z₀ + mkr_emb v) (mkr_emb v)
      rw [add_sub_cancel_right, hz1] at h1
      have h2 : ‖mkr_emb v‖ ≤ ‖v‖ :=
        (mkr_emb.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) mkr_emb_norm)
      linarith
    have hjb : mkr_jb y = R * ‖z₀ + mkr_emb v‖ := by
      have h1 : (R * ‖z₀ + mkr_emb v‖) ^ 2 = mkr_jb y ^ 2 := by
        have hy' : y = R • (R⁻¹ • y₀ + v) := by
          rw [hv, smul_add, smul_inv_smul₀ hR0.ne', smul_inv_smul₀ hR0.ne']
          abel
        rw [mul_pow, hnorm, mkr_jb_sq y]
        conv_rhs => rw [hy', norm_smul, Real.norm_of_nonneg hR0.le]
        field_simp
        ring
      exact (pow_left_inj₀ (mkr_jb_pos y).le (mul_nonneg hR0.le (norm_nonneg _)) two_ne_zero).mp h1.symm
    have hcut : Real.smoothTransition (8 * ‖z₀ + mkr_emb v‖ ^ 2 - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by nlinarith)
    show (mkr_jb y)⁻¹ ^ p = R⁻¹ ^ p * mkr_hom p (L y + b)
    rw [hLy]
    unfold mkr_hom
    rw [hcut, one_mul, hjb, mul_inv, mul_pow]
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
  have hcomp : ContDiff ℝ m (fun y => mkr_hom p (L y + b)) :=
    ((mkr_hom_contDiff p).of_le (by exact_mod_cast le_top)).comp (L.contDiff.add contDiff_const)
  have hsmul : iteratedFDeriv ℝ m (fun y => R⁻¹ ^ p * mkr_hom p (L y + b)) y₀ =
      R⁻¹ ^ p • iteratedFDeriv ℝ m (fun y => mkr_hom p (L y + b)) y₀ :=
    iteratedFDeriv_const_smul_apply' (a := R⁻¹ ^ p) hcomp.contDiffAt
  rw [hsmul, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 := norm_iteratedFDeriv_affine_le (mkr_hom p) L b m
    ((mkr_hom_contDiff p).of_le (by exact_mod_cast le_top)) y₀
  have h2 : L y₀ + b = z₀ := by rw [hb]; abel
  rw [h2] at h1
  have h3 : ‖iteratedFDeriv ℝ m (mkr_hom p) z₀‖ ≤ max C 0 :=
    (hC z₀ (by simpa using hz1)).trans (le_max_left _ _)
  have h4 := h1.trans (mul_le_mul h3 (pow_le_pow_left₀ (norm_nonneg _) hLn m)
    (by positivity) (le_max_right _ _))
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

/-! ## Radial cutoffs -/

structure MkrCut (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  range : ∀ r, 0 ≤ φ r ∧ φ r ≤ 1
  inner : ∀ r ≤ 1, φ r = 1
  outer : ∀ r ≥ 2, φ r = 0

theorem mkr_cut_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ℝ → ℝ} (h : MkrCut φ) : ContDiff ℝ ∞ (fun z : E => φ ‖z‖) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = 0
  · subst hz
    have he : (fun z : E => φ ‖z‖) =ᶠ[nhds 0] fun _ => (1 : ℝ) := by
      filter_upwards [ball_mem_nhds (0 : E) one_pos] with z hz
      exact h.inner _ (le_of_lt (by simpa [mem_ball, dist_zero_right] using hz))
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact h.smooth.contDiffAt.comp z (contDiffAt_norm ℝ hz)

/-- The cutoff `φ(|y|/λ)`. -/
noncomputable def mkr_phi (φ : ℝ → ℝ) (a : ℝ) (y : Pos) : ℝ := φ ‖a⁻¹ • y‖

theorem mkr_sym_phi {φ : ℝ → ℝ} (h : MkrCut φ) :
    MkrSym (ι := {a : ℝ // 1 ≤ a}) 0 (fun a => mkr_phi φ a.1) := by
  have hc : ContDiff ℝ ∞ (fun z : Pos => φ ‖z‖) := mkr_cut_smooth h
  have hsm : ∀ a : ℝ, ContDiff ℝ ∞ (mkr_phi φ a) :=
    fun a => hc.comp (contDiff_id.const_smul a⁻¹)
  refine ⟨fun a => hsm a.1, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, zero_le_one, fun a y => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    simp only [mkr_phi, add_zero, pow_zero, mul_one]
    rw [Real.norm_of_nonneg (h.range _).1]
    exact (h.range _).2
  have hcont : Continuous (iteratedFDeriv ℝ m (fun z : Pos => φ ‖z‖)) :=
    hc.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Pos) 2).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0 * 3 ^ m, by positivity, fun a y => ?_⟩
  obtain ⟨a, ha⟩ := a
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha
  set L : Pos →L[ℝ] Pos := a⁻¹ • ContinuousLinearMap.id ℝ Pos with hL
  have he : mkr_phi φ a = fun y => (fun z : Pos => φ ‖z‖) (L y + 0) := by
    funext y
    rw [add_zero]
    rfl
  have h1 := norm_iteratedFDeriv_affine_le (fun z : Pos => φ ‖z‖) L 0 m
    (hc.of_le (by exact_mod_cast le_top)) y
  rw [← he, add_zero] at h1
  have hLy : L y = a⁻¹ • y := rfl
  have hLn : ‖L‖ ≤ a⁻¹ := by
    rw [hL, norm_smul, norm_inv, Real.norm_of_nonneg ha0.le]
    exact mul_le_of_le_one_right (inv_nonneg.mpr ha0.le) ContinuousLinearMap.norm_id_le
  simp only [zero_add]
  by_cases hz : iteratedFDeriv ℝ m (fun z : Pos => φ ‖z‖) (L y) = 0
  · rw [hz, norm_zero, zero_mul] at h1
    exact h1.trans (mul_nonneg (by positivity) (pow_nonneg (mkr_jbi_pos y).le _))
  have hsupp : 1 ≤ ‖L y‖ ∧ ‖L y‖ ≤ 2 := by
    constructor
    · by_contra! hlt
      apply hz
      have hev : (fun z : Pos => φ ‖z‖) =ᶠ[nhds (L y)] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with z hz
        exact h.inner _ (le_of_lt hz)
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_const_of_ne hm.ne']
      rfl
    · by_contra! hlt
      apply hz
      have hev : (fun z : Pos => φ ‖z‖) =ᶠ[nhds (L y)] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with z hz
        exact h.outer _ (le_of_lt hz)
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_const_of_ne hm.ne']
      rfl
  have hCz := (hC (L y) (by simpa [mem_closedBall, dist_zero_right] using hsupp.2)).trans
    (le_max_left C 0)
  have h2 := h1.trans (mul_le_mul hCz (pow_le_pow_left₀ (norm_nonneg _) hLn m)
    (by positivity) (le_max_right _ _))
  refine h2.trans ?_
  have hjb : mkr_jb y ≤ 3 * a := by
    have h3 := hsupp.2
    rw [hLy, norm_smul, norm_inv, Real.norm_of_nonneg ha0.le, inv_mul_le_iff₀ ha0] at h3
    linarith [mkr_jb_le y]
  have h4 : a⁻¹ ≤ 3 * (mkr_jb y)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (mkr_jb_pos y), inv_mul_le_iff₀ ha0, mul_comm]
    exact hjb
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr ha0.le) h4 m) (le_max_right _ _)

end ChaosF.S7
