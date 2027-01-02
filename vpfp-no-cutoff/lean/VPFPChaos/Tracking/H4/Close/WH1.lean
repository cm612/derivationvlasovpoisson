module

public import VPFPChaos.Tracking.H4.Close.WG2
public import VPFPChaos.Tracking.F1.MaxEnergyCalc

/-!
# H4 weight: derivatives of the regularised energy

For a smooth even kernel `G : Pos → ℝ`, the energy `trkH4w_HG G c z = ∑ |v_i|² + c ∑_{i<j} G(x_i - x_j)`
has the following derivatives: in `x_i` it is `c ∑_{j≠i} ∇G(x_i - x_j)` (the internal force
with the factor `c/2` inverted); in `v_i` it is `2 v_i`, and its `v_i`-Laplacian is `6`.
These are the identities used in the bracket of `trkH4c_bracket`.

Main declarations: `trkH4w_HG_x_hasFDerivAt`, `trkH4w_HG_v_hasFDerivAt`,
`trkH4w_v_gradient`, `trkH4w_v_laplacian`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set InnerProductSpace
open VPFPChaos.Tracking.Interface

/-- The energy `∑ |v_i|² + c ∑_{i<j} G(x_i - x_j)` for a kernel `G`. -/
noncomputable def trkH4w_HG (G : Pos → ℝ) (c : ℝ) {k : ℕ} (z : Fin k → Phase) : ℝ :=
  ∑ i : Fin k, ‖(z i).2‖ ^ 2
    + c * ∑ i : Fin k, ∑ j : Fin k, if i < j then G ((z i).1 - (z j).1) else 0

/-- The derivative vector of the pair `∑_{a<b} G(x_a - x_b)` in the position of particle `i`. -/
noncomputable def trkH4w_pairW (G : Pos → ℝ) {k : ℕ} (z : Fin k → Phase) (i a b : Fin k) : Pos :=
  if a < b then
    (if a = i then gradient G ((z i).1 - (z b).1) else 0)
      + (if b = i then -gradient G ((z a).1 - (z i).1) else 0)
  else 0

/-- Derivative of one pair term in the position of particle `i`, with velocity `v` there. -/
lemma trkH4w_pair_hasFDerivAt {G : Pos → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {k : ℕ}
    (z : Fin k → Phase) (i a b : Fin k) (v : Pos) :
    HasFDerivAt (fun y : Pos => if a < b then
        G ((Function.update z i (y, v) a).1 - (Function.update z i (y, v) b).1) else 0)
      (innerSL ℝ (trkH4w_pairW G z i a b)) (z i).1 := by
  have hd : Differentiable ℝ G := hG.differentiable (by simp)
  by_cases hab : a < b
  · by_cases hai : a = i
    · rw [hai] at hab ⊢
      have hbi : b ≠ i := ne_of_gt hab
      have hfun : (fun y : Pos => if i < b then
            G ((Function.update z i (y, v) i).1 - (Function.update z i (y, v) b).1) else 0)
          = fun y => G (y - (z b).1) := by
        funext y
        simp [hab, Function.update_of_ne hbi]
      have hw : trkH4w_pairW G z i i b = gradient G ((z i).1 - (z b).1) := by
        unfold trkH4w_pairW
        simp [hab, hbi]
      rw [hfun, hw]
      have h1 := (hd ((z i).1 - (z b).1)).hasFDerivAt.comp (z i).1
        ((hasFDerivAt_id (z i).1).sub_const (z b).1)
      refine h1.congr_fderiv ?_
      ext u
      simp [innerSL_apply_apply, inner_gradient_left]
    · by_cases hbi : b = i
      · rw [hbi] at hab ⊢
        have hfun : (fun y : Pos => if a < i then
              G ((Function.update z i (y, v) a).1 - (Function.update z i (y, v) i).1) else 0)
            = fun y => G ((z a).1 - y) := by
          funext y
          simp [hab, Function.update_of_ne hai]
        have hw : trkH4w_pairW G z i a i = -gradient G ((z a).1 - (z i).1) := by
          unfold trkH4w_pairW
          simp [hab, hai]
        rw [hfun, hw]
        have h1 := (hd ((z a).1 - (z i).1)).hasFDerivAt.comp (z i).1
          ((hasFDerivAt_const (z a).1 (z i).1).sub (hasFDerivAt_id (z i).1))
        refine h1.congr_fderiv ?_
        ext u
        simp [innerSL_apply_apply, inner_gradient_left]
      · have hfun : (fun y : Pos => if a < b then
              G ((Function.update z i (y, v) a).1 - (Function.update z i (y, v) b).1) else 0)
            = fun _ => G ((z a).1 - (z b).1) := by
          funext y
          simp [hab, Function.update_of_ne hai, Function.update_of_ne hbi]
        have hw : trkH4w_pairW G z i a b = 0 := by
          unfold trkH4w_pairW
          simp [hab, hai, hbi]
        rw [hfun, hw]
        simp only [map_zero]
        exact hasFDerivAt_const _ _
  · have hfun : (fun y : Pos => if a < b then
        G ((Function.update z i (y, v) a).1 - (Function.update z i (y, v) b).1) else 0)
          = fun _ => (0 : ℝ) := by
      funext y
      simp [hab]
    have hw : trkH4w_pairW G z i a b = 0 := by
      unfold trkH4w_pairW
      simp [hab]
    rw [hfun, hw]
    simp only [map_zero]
    exact hasFDerivAt_const _ _

/-- The sum of the pair derivatives is the sum of the gradients `∇G(x_i - x_j)`, `j ≠ i`. -/
lemma trkH4w_pairW_sum {G : Pos → ℝ} (hodd : ∀ y, gradient G (-y) = -gradient G y)
    {k : ℕ} (z : Fin k → Phase) (i : Fin k) :
    ∑ a : Fin k, ∑ b : Fin k, trkH4w_pairW G z i a b
      = ∑ j ∈ Finset.univ.erase i, gradient G ((z i).1 - (z j).1) := by
  have hA : ∀ a b : Fin k, trkH4w_pairW G z i a b
      = (if a = i then (if i < b then gradient G ((z i).1 - (z b).1) else 0) else 0)
        + (if b = i then (if a < i then -gradient G ((z a).1 - (z i).1) else 0) else 0) := by
    intro a b
    unfold trkH4w_pairW
    by_cases hai : a = i <;> by_cases hbi : b = i <;> by_cases hab : a < b <;>
      simp_all
  simp only [hA, Finset.sum_add_distrib]
  have h1 : ∑ a : Fin k, ∑ b : Fin k,
      (if a = i then (if i < b then gradient G ((z i).1 - (z b).1) else 0) else 0)
        = ∑ b : Fin k, (if i < b then gradient G ((z i).1 - (z b).1) else 0) := by
    rw [Finset.sum_comm]
    simp
  have h2 : ∑ a : Fin k, ∑ b : Fin k,
      (if b = i then (if a < i then -gradient G ((z a).1 - (z i).1) else 0) else 0)
        = ∑ a : Fin k, (if a < i then -gradient G ((z a).1 - (z i).1) else 0) := by
    simp
  rw [h1, h2, ← Finset.sum_add_distrib]
  rw [← Finset.sum_subset (Finset.erase_subset i Finset.univ) (fun x _ hx => ?_)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hxi : x ≠ i := Finset.ne_of_mem_erase hx
    rcases lt_or_gt_of_ne hxi with hlt | hgt
    · rw [if_neg (not_lt.mpr hlt.le), if_pos hlt, zero_add]
      have := hodd ((z i).1 - (z x).1)
      rw [neg_sub] at this
      rw [this, neg_neg]
    · rw [if_pos hgt, if_neg (not_lt.mpr hgt.le), add_zero]
  · have hxi : x = i := by
      by_contra hne
      exact hx (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
    subst hxi
    simp

/-- The `x_i`-derivative of the energy: `c ∑_{j≠i} ∇G(x_i - x_j)`. -/
lemma trkH4w_HG_x_hasFDerivAt {G : Pos → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hodd : ∀ y, gradient G (-y) = -gradient G y) (c : ℝ) {k : ℕ}
    (z : Fin k → Phase) (i : Fin k) :
    HasFDerivAt (fun y : Pos => trkH4w_HG G c (Function.update z i (y, (z i).2)))
      (innerSL ℝ (c • ∑ j ∈ Finset.univ.erase i, gradient G ((z i).1 - (z j).1)))
      (z i).1 := by
  have hs : ∀ y : Pos, ∀ a : Fin k,
      (Function.update z i (y, (z i).2) a).2 = (z a).2 := by
    intro y a
    by_cases h : a = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hfun : (fun y : Pos => trkH4w_HG G c (Function.update z i (y, (z i).2)))
      = fun y => (∑ a : Fin k, ‖(z a).2‖ ^ 2) + c * ∑ a : Fin k, ∑ b : Fin k,
          (if a < b then G ((Function.update z i (y, (z i).2) a).1 -
            (Function.update z i (y, (z i).2) b).1) else 0) := by
    funext y
    unfold trkH4w_HG
    simp only [hs y]
  rw [hfun]
  have hsum := HasFDerivAt.sum (u := Finset.univ) (fun a _ =>
    HasFDerivAt.sum (u := Finset.univ) (fun b _ =>
      trkH4w_pair_hasFDerivAt hG z i a b (z i).2))
  have hH := (hsum.const_mul c).const_add (∑ a : Fin k, ‖(z a).2‖ ^ 2)
  convert hH using 1
  · funext y
    simp [Finset.sum_apply]
  · rw [← trkH4w_pairW_sum hodd z i]
    simp only [map_smul, map_sum]

/-- The correction constant of `𝔥` in the velocity `v_i`. -/
noncomputable def trkH4w_Kv (G : Pos → ℝ) (c : ℝ) {k : ℕ} (z : Fin k → Phase) (i : Fin k) : ℝ :=
  ∑ j : Fin k, (if j = i then 0 else ‖(z j).2‖ ^ 2)
    + c * ∑ a : Fin k, ∑ b : Fin k, (if a < b then G ((z a).1 - (z b).1) else 0)

/-- Along the velocity of particle `i`, the energy is `‖v‖² + K`. -/
lemma trkH4w_HG_v_eq (G : Pos → ℝ) (c : ℝ) {k : ℕ} (z : Fin k → Phase) (i : Fin k) (v : Pos) :
    trkH4w_HG G c (Function.update z i ((z i).1, v)) = ‖v‖ ^ 2 + trkH4w_Kv G c z i := by
  have hfst : ∀ a : Fin k, (Function.update z i ((z i).1, v) a).1 = (z a).1 := by
    intro a
    by_cases h : a = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hsq : ∀ a : Fin k, ‖(Function.update z i ((z i).1, v) a).2‖ ^ 2
      = (if a = i then ‖v‖ ^ 2 else 0) + (if a = i then 0 else ‖(z a).2‖ ^ 2) := by
    intro a
    by_cases h : a = i
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  unfold trkH4w_HG trkH4w_Kv
  simp only [hfst]
  rw [Finset.sum_congr rfl fun a _ => hsq a, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- The `v_i`-derivative of `a · 𝔥 + b`: `2a v_i`. -/
lemma trkH4w_v_hasFDerivAt (G : Pos → ℝ) (a b c : ℝ) {k : ℕ} (z : Fin k → Phase) (i : Fin k) :
    HasFDerivAt (fun v : Pos => a * trkH4w_HG G c (Function.update z i ((z i).1, v)) + b)
      (innerSL ℝ ((2 * a) • (z i).2)) (z i).2 := by
  have hfun : (fun v : Pos => a * trkH4w_HG G c (Function.update z i ((z i).1, v)) + b)
      = fun v => a * (‖v‖ ^ 2 + trkH4w_Kv G c z i) + b := by
    funext v
    rw [trkH4w_HG_v_eq]
  rw [hfun]
  have hn := (hasStrictFDerivAt_norm_sq (z i).2).hasFDerivAt
  have := ((hn.add_const (trkH4w_Kv G c z i)).const_mul a).add_const b
  refine this.congr_fderiv ?_
  ext u
  simp [innerSL_apply_apply, real_inner_smul_left]
  ring

/-- The `v_i`-gradient of `a · 𝔥 + b` is `2a v_i`. -/
lemma trkH4w_v_gradient (G : Pos → ℝ) (a b c : ℝ) {k : ℕ} (z : Fin k → Phase) (i : Fin k) :
    gradient (fun v : Pos => a * trkH4w_HG G c (Function.update z i ((z i).1, v)) + b) (z i).2
      = (2 * a) • (z i).2 := by
  unfold gradient
  rw [(trkH4w_v_hasFDerivAt G a b c z i).fderiv]
  exact (InnerProductSpace.toDual ℝ Pos).symm_apply_apply _

/-- The `v_i`-Laplacian of `a · 𝔥 + b` is `6a`. -/
lemma trkH4w_v_laplacian (G : Pos → ℝ) (a b c : ℝ) {k : ℕ} (z : Fin k → Phase) (i : Fin k) :
    Laplacian.laplacian
        (fun v : Pos => a * trkH4w_HG G c (Function.update z i ((z i).1, v)) + b) (z i).2
      = 6 * a := by
  have hfun : (fun v : Pos => a * trkH4w_HG G c (Function.update z i ((z i).1, v)) + b)
      = fun v => a * ‖v‖ ^ 2 + (a * trkH4w_Kv G c z i + b) := by
    funext v
    rw [trkH4w_HG_v_eq]
    ring
  rw [hfun]
  have hsq : ContDiffAt ℝ 2 (fun v : Pos => ‖v‖ ^ 2) (z i).2 :=
    (contDiff_norm_sq ℝ).contDiffAt
  have e : (fun v : Pos => a * ‖v‖ ^ 2 + (a * trkH4w_Kv G c z i + b))
      = (a • (fun v : Pos => ‖v‖ ^ 2)) + (fun _ : Pos => a * trkH4w_Kv G c z i + b) := by
    funext v
    simp [smul_eq_mul]
  have h1 : ContDiffAt ℝ 2 (a • (fun v : Pos => ‖v‖ ^ 2)) (z i).2 := hsq.const_smul a
  have h2 : ContDiffAt ℝ 2 (fun _ : Pos => a * trkH4w_Kv G c z i + b) (z i).2 := contDiffAt_const
  rw [e, ContDiffAt.laplacian_add h1 h2, laplacian_smul a hsq, laplacian_const,
    VPFPChaos.Tracking.F1.trkF1_laplacian_norm_sq]
  simp [smul_eq_mul]
  ring

end VPFPChaos.Tracking.H4.Close
