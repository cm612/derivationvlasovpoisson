module

public import RepulsiveChaos.Final.Example.Joint
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import RepulsiveChaos.Final.Example.JointField

/-!
# Transport gain (plan `ExampleSplit`, stream J, items J3-J7)

Helpers `ex_tg_*` for J4 (`ex_transport_gain`), J5-J7 (`ex_jointP_vlasov`, `ex_joint_stage`).
Joint statements are on `Ω = Ioo (-1) 2 ×ˢ univ`.
-/

@[expose] public section

namespace RepulsiveChaos.ExampleSplit

open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

/-- `(1+r)^n e^{-δ r} ≤ K` for `r ≥ 0`, `δ > 0`. -/
theorem ex_poly_pow_exp (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ n * Real.exp (-δ * r) ≤ K := by
  set d := δ / ((n : ℝ) + 1) with hd_def
  have hd : 0 < d := by positivity
  have hδd : δ = ((n : ℝ) + 1) * d := by rw [hd_def]; field_simp
  refine ⟨(1 + 1 / d) ^ n, by positivity, fun r hr => ?_⟩
  have hE := Real.exp_pos (-d * r)
  have hprod : Real.exp (-d * r) * Real.exp (d * r) = 1 := by
    rw [← Real.exp_add]; simp
  have h1 : r * Real.exp (-d * r) ≤ 1 / d := by
    rw [le_div_iff₀ hd]
    have h := Real.add_one_le_exp (d * r)
    nlinarith [mul_le_mul_of_nonneg_left (show d * r ≤ Real.exp (d * r) by linarith) hE.le]
  have hE1 : Real.exp (-d * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : (1 + r) * Real.exp (-d * r) ≤ 1 + 1 / d := by nlinarith
  have h3 : Real.exp (-δ * r) ≤ Real.exp (-((n : ℝ) * d) * r) :=
    Real.exp_le_exp.mpr (by rw [hδd]; nlinarith [mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hd.le hr)])
  have h4 : Real.exp (-((n : ℝ) * d) * r) = Real.exp (-d * r) ^ n := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  calc (1 + r) ^ n * Real.exp (-δ * r) ≤ (1 + r) ^ n * Real.exp (-((n : ℝ) * d) * r) :=
        mul_le_mul_of_nonneg_left h3 (pow_nonneg (by linarith) _)
    _ = ((1 + r) * Real.exp (-d * r)) ^ n := by rw [h4, mul_pow]
    _ ≤ (1 + 1 / d) ^ n :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hE.le) h2 n

/-- Polynomially bounded joint regularity of a family with values in `V` (the `JointP` shape). -/
def PolyJ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) (v : ℝ → Phase → V) : Prop :=
  ContDiffOn ℝ k (fun p : ℝ × Phase => v p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) ∧
    ∀ a' b' : ℝ, -1 < a' → b' < 2 → ∃ (C : ℝ) (N : ℕ), ∀ j ≤ k, ∀ t ∈ Icc a' b', ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Phase => v p.1 p.2) (t, z)‖ ≤ C * (1 + ‖z‖) ^ N

/-- (a) PRODUCT.  A bilinear `B` applied to a jet `u` of weight `e^{-c‖z‖}` and a polynomially bounded
family `v` is a jet of weight `e^{-c'‖z‖}`, `c' < c`. -/
theorem ex_tg_prod {U V Z : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : U →L[ℝ] V →L[ℝ] Z) {c c' : ℝ}
    (hcc : c' < c) {k : ℕ} {u : ℝ → Phase → U} {v : ℝ → Phase → V} (hu : JointW c k u)
    (hv : PolyJ k v) :
    JointW c' k (fun t z => B (u t z) (v t z)) := by
  obtain ⟨hud, hub⟩ := hu
  obtain ⟨hvd, hvb⟩ := hv
  have hΩ : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  refine ⟨(B.contDiff.comp_contDiffOn hud).clm_apply hvd, fun a' b' ha' hb' => ?_⟩
  obtain ⟨Cu, hCu⟩ := hub a' b' ha' hb'
  obtain ⟨Cv, N, hCv⟩ := hvb a' b' ha' hb'
  obtain ⟨K, hK0, hK⟩ := ex_poly_pow_exp N (sub_pos.mpr hcc)
  refine ⟨‖B‖ * (((k : ℝ) + 1) * 2 ^ k * max Cu 0 * max Cv 0) * K, fun j hj t ht z => ?_⟩
  have htΩ : t ∈ Ioo (-1 : ℝ) 2 := ⟨lt_of_lt_of_le ha' ht.1, lt_of_le_of_lt ht.2 hb'⟩
  have hx : (t, z) ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase) := ⟨htΩ, trivial⟩
  have hn : ∀ i : ℕ, i ≤ k → ((i : ℕ∞ω) ≤ (k : ℕ∞ω)) := fun i hi => by exact_mod_cast hi
  have hL := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear B
    (N := (k : ℕ∞ω)) (f := fun p : ℝ × Phase => u p.1 p.2) (g := fun p : ℝ × Phase => v p.1 p.2)
    hud hvd hΩ.uniqueDiffOn hx (n := j) (hn j (by omega))
  have hf_i : ∀ i, ‖iteratedFDerivWithin ℝ i (fun p : ℝ × Phase => u p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) (t, z)‖
      = ‖iteratedFDeriv ℝ i (fun p : ℝ × Phase => u p.1 p.2) (t, z)‖ := fun i => by
    rw [iteratedFDerivWithin_of_isOpen i hΩ hx]
  have hg_i : ∀ i, ‖iteratedFDerivWithin ℝ i (fun p : ℝ × Phase => v p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) (t, z)‖
      = ‖iteratedFDeriv ℝ i (fun p : ℝ × Phase => v p.1 p.2) (t, z)‖ := fun i => by
    rw [iteratedFDerivWithin_of_isOpen i hΩ hx]
  have he : iteratedFDerivWithin ℝ j (fun p : ℝ × Phase => B (u p.1 p.2) (v p.1 p.2))
      (Ioo (-1 : ℝ) 2 ×ˢ univ) (t, z) = iteratedFDeriv ℝ j (fun p : ℝ × Phase => B (u p.1 p.2) (v p.1 p.2)) (t, z) :=
    iteratedFDerivWithin_of_isOpen j hΩ hx
  rw [he] at hL
  simp only [hf_i, hg_i] at hL
  have hKz := hK ‖z‖ (norm_nonneg z)
  have hsplit : Real.exp (-c * ‖z‖) = Real.exp (-(c - c') * ‖z‖) * Real.exp (-c' * ‖z‖) := by
    rw [← Real.exp_add]; ring_nf
  have hsum : ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun p : ℝ × Phase => u p.1 p.2) (t, z)‖ *
        ‖iteratedFDeriv ℝ (j - i) (fun p : ℝ × Phase => v p.1 p.2) (t, z)‖
      ≤ ((k : ℝ) + 1) * (2 ^ k * (max Cu 0 * Real.exp (-c * ‖z‖)) * (max Cv 0 * (1 + ‖z‖) ^ N)) := by
    calc _ ≤ ∑ i ∈ Finset.range (j + 1), (2 ^ k * (max Cu 0 * Real.exp (-c * ‖z‖)) *
            (max Cv 0 * (1 + ‖z‖) ^ N)) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hch : (j.choose i : ℝ) ≤ 2 ^ k := by
            have h1 := Nat.choose_le_two_pow j i
            have h2 : (2 : ℕ) ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hj
            exact_mod_cast h1.trans h2
          have hDu : ‖iteratedFDeriv ℝ i (fun p : ℝ × Phase => u p.1 p.2) (t, z)‖ ≤
              max Cu 0 * Real.exp (-c * ‖z‖) :=
            (hCu i (by omega) t ht z).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
          have hDv : ‖iteratedFDeriv ℝ (j - i) (fun p : ℝ × Phase => v p.1 p.2) (t, z)‖ ≤
              max Cv 0 * (1 + ‖z‖) ^ N :=
            (hCv (j - i) (by omega) t ht z).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          exact mul_le_mul (mul_le_mul hch hDu (norm_nonneg _) (by positivity)) hDv (norm_nonneg _)
            (by positivity)
      _ = ((j : ℝ) + 1) * (2 ^ k * (max Cu 0 * Real.exp (-c * ‖z‖)) *
            (max Cv 0 * (1 + ‖z‖) ^ N)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ((k : ℝ) + 1) * (2 ^ k * (max Cu 0 * Real.exp (-c * ‖z‖)) *
            (max Cv 0 * (1 + ‖z‖) ^ N)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (j : ℝ) ≤ k := by exact_mod_cast hj
          linarith
  have hA : 0 ≤ ‖B‖ * (((k : ℝ) + 1) * 2 ^ k * max Cu 0 * max Cv 0) := by positivity
  calc ‖iteratedFDeriv ℝ j (fun p : ℝ × Phase => B (u p.1 p.2) (v p.1 p.2)) (t, z)‖
      ≤ ‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun p : ℝ × Phase => u p.1 p.2) (t, z)‖ *
          ‖iteratedFDeriv ℝ (j - i) (fun p : ℝ × Phase => v p.1 p.2) (t, z)‖ := hL
    _ ≤ ‖B‖ * (((k : ℝ) + 1) * (2 ^ k * (max Cu 0 * Real.exp (-c * ‖z‖)) *
            (max Cv 0 * (1 + ‖z‖) ^ N))) := mul_le_mul_of_nonneg_left hsum (norm_nonneg B)
    _ = (‖B‖ * (((k : ℝ) + 1) * 2 ^ k * max Cu 0 * max Cv 0)) *
          ((1 + ‖z‖) ^ N * Real.exp (-(c - c') * ‖z‖) * Real.exp (-c' * ‖z‖)) := by
          rw [hsplit]; ring
    _ ≤ (‖B‖ * (((k : ℝ) + 1) * 2 ^ k * max Cu 0 * max Cv 0)) * (K * Real.exp (-c' * ‖z‖)) := by
          apply mul_le_mul_of_nonneg_left _ hA
          exact mul_le_mul_of_nonneg_right hKz (Real.exp_pos _).le
    _ = ‖B‖ * (((k : ℝ) + 1) * 2 ^ k * max Cu 0 * max Cv 0) * K * Real.exp (-c' * ‖z‖) := by ring

/-- (b0) Core of the slice derivative: `D_z u = (· ∘L Jd) ∘ D F` on `Ω`, so the joint derivatives of order `j ≤ k`
of the slice derivative are bounded by `K` times the derivatives of order `j+1` of `F`. -/
theorem ex_tg_slice_core {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {u : ℝ → Phase → E}
    (hu : ContDiffOn ℝ (k + 1) (fun p : ℝ × Phase => u p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ContDiffOn ℝ k (fun p : ℝ × Phase => fderiv ℝ (u p.1) p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) ∧
      ∀ j ≤ k, ∀ x ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase),
        ‖iteratedFDeriv ℝ j (fun p : ℝ × Phase => fderiv ℝ (u p.1) p.2) x‖ ≤
          K * ‖iteratedFDeriv ℝ (j + 1) (fun p : ℝ × Phase => u p.1 p.2) x‖ := by
  have hΩ : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  set Jd : Phase →L[ℝ] ℝ × Phase := (0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase) with hJd
  set Rj : (ℝ × Phase →L[ℝ] E) →L[ℝ] (Phase →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ Phase (ℝ × Phase) E).flip Jd with hRj
  have hRj_apply : ∀ M : ℝ × Phase →L[ℝ] E, Rj M = M.comp Jd := fun M => by
    simp [hRj]
  have hFd : ∀ p ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase),
      DifferentiableAt ℝ (fun q : ℝ × Phase => u q.1 q.2) p := fun p hp =>
    (hu.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hp)
  have hslice : ∀ p ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase),
      fderiv ℝ (u p.1) p.2 = Rj (fderiv ℝ (fun q : ℝ × Phase => u q.1 q.2) p) := by
    intro p hp
    rw [hRj_apply]
    have hline : HasFDerivAt (fun x : Phase => (p.1, x)) Jd p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have h2 := (hFd p hp).hasFDerivAt.comp p.2 hline
    exact h2.fderiv
  have hEq : EqOn (fun p : ℝ × Phase => fderiv ℝ (u p.1) p.2)
      (fun p : ℝ × Phase => Rj (fderiv ℝ (fun q : ℝ × Phase => u q.1 q.2) p))
      (Ioo (-1 : ℝ) 2 ×ˢ univ) := fun p hp => hslice p hp
  have hG : ContDiffOn ℝ k (fun p : ℝ × Phase => fderiv ℝ (fun q : ℝ × Phase => u q.1 q.2) p)
      (Ioo (-1 : ℝ) 2 ×ˢ univ) := hu.fderiv_of_isOpen hΩ le_rfl
  refine ⟨‖Rj‖, norm_nonneg Rj, (Rj.contDiff.comp_contDiffOn hG).congr hEq, fun j hj x hx => ?_⟩
  have hn : ((j : ℕ∞ω)) ≤ ((k : ℕ∞ω)) := by exact_mod_cast hj
  have e1 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
    (f := fun p : ℝ × Phase => fderiv ℝ (u p.1) p.2) j hΩ hx
  rw [← e1, iteratedFDerivWithin_congr hEq hx j]
  refine (Rj.norm_iteratedFDerivWithin_comp_left (hG.contDiffWithinAt hx) hΩ.uniqueDiffOn hx hn).trans ?_
  have e2 : iteratedFDerivWithin ℝ j (fun p : ℝ × Phase => fderiv ℝ (fun q : ℝ × Phase => u q.1 q.2) p)
      (Ioo (-1 : ℝ) 2 ×ˢ univ) x
      = iteratedFDerivWithin ℝ j
          (fderivWithin ℝ (fun q : ℝ × Phase => u q.1 q.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
          (Ioo (-1 : ℝ) 2 ×ˢ univ) x :=
    iteratedFDerivWithin_congr (fun p hp => (fderivWithin_of_isOpen hΩ hp).symm) hx j
  have e3 := norm_iteratedFDerivWithin_fderivWithin (𝕜 := ℝ)
    (f := fun q : ℝ × Phase => u q.1 q.2) (n := j) hΩ.uniqueDiffOn hx
  have e4 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
    (f := fun q : ℝ × Phase => u q.1 q.2) (j + 1) hΩ hx
  rw [e2, e3, ← e4]

/-- (b) SLICE DERIVATIVE, exponential weights: `(t,z) ↦ D_z u(t,z)` is jointly `C^k` with weights `e^{-c‖z‖}`
when `u` is jointly `C^{k+1}` with weights `e^{-c‖z‖}` up to order `k+1`.  [route: `ex_tg_slice_core`] -/
theorem ex_tg_slice_exp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {u : ℝ → Phase → E}
    {c : ℝ} (hu : JointW c (k + 1) u) :
    JointW c k (fun t z => fderiv ℝ (u t) z) := by
  obtain ⟨hud, hub⟩ := hu
  obtain ⟨K, hK0, hcd, hK⟩ := ex_tg_slice_core hud
  refine ⟨hcd, fun a' b' ha' hb' => ?_⟩
  obtain ⟨C, hC⟩ := hub a' b' ha' hb'
  refine ⟨K * max C 0, fun j hj t ht z => ?_⟩
  have hx : (t, z) ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase) :=
    ⟨⟨lt_of_lt_of_le ha' ht.1, lt_of_le_of_lt ht.2 hb'⟩, trivial⟩
  refine (hK j hj (t, z) hx).trans ?_
  have hCj := hC (j + 1) (by omega) t ht z
  calc K * ‖iteratedFDeriv ℝ (j + 1) (fun p : ℝ × Phase => u p.1 p.2) (t, z)‖
      ≤ K * (max C 0 * Real.exp (-c * ‖z‖)) :=
        mul_le_mul_of_nonneg_left (hCj.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.exp_pos _).le)) hK0
    _ = K * max C 0 * Real.exp (-c * ‖z‖) := by ring

/-- (b) SLICE DERIVATIVE, polynomial weights (for values in `Phase →L Phase`, e.g. `D_z a`). -/
theorem ex_tg_slice_poly {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {u : ℝ → Phase → E} (hu : PolyJ (k + 1) u) :
    PolyJ k (fun t z => fderiv ℝ (u t) z) := by
  obtain ⟨hud, hub⟩ := hu
  obtain ⟨K, hK0, hcd, hK⟩ := ex_tg_slice_core hud
  refine ⟨hcd, fun a' b' ha' hb' => ?_⟩
  obtain ⟨C, N, hC⟩ := hub a' b' ha' hb'
  refine ⟨K * max C 0, N, fun j hj t ht z => ?_⟩
  have hx : (t, z) ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase) :=
    ⟨⟨lt_of_lt_of_le ha' ht.1, lt_of_le_of_lt ht.2 hb'⟩, trivial⟩
  refine (hK j hj (t, z) hx).trans ?_
  have hCj := hC (j + 1) (by omega) t ht z
  calc K * ‖iteratedFDeriv ℝ (j + 1) (fun p : ℝ × Phase => u p.1 p.2) (t, z)‖
      ≤ K * (max C 0 * (1 + ‖z‖) ^ N) :=
        mul_le_mul_of_nonneg_left (hCj.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity))) hK0
    _ = K * max C 0 * (1 + ‖z‖) ^ N := by ring

/-- Evaluation `(M, z) ↦ M z` as a continuous bilinear map. -/
noncomputable def ex_tg_ev (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (Phase →L[ℝ] W) →L[ℝ] Phase →L[ℝ] W :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (M : Phase →L[ℝ] W) (z : Phase) => M z)
      (fun m₁ m₂ n => by simp) (fun c m n => by simp) (fun m n₁ n₂ => by simp)
      (fun c m n => by simp)) 1
    (fun M z => by
      show ‖M z‖ ≤ 1 * ‖M‖ * ‖z‖
      rw [one_mul]; exact M.le_opNorm z)

/-- Post-composition with a fixed continuous linear map preserves `JointW` (weight unchanged). -/
theorem ex_tg_post {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (L : E →L[ℝ] E') {c : ℝ} {k : ℕ} {g : ℝ → Phase → E} (hg : JointW c k g) :
    JointW c k (fun t z => L (g t z)) := by
  obtain ⟨hgd, hgb⟩ := hg
  have hΩ : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  refine ⟨L.contDiff.comp_contDiffOn hgd, fun a' b' ha' hb' => ?_⟩
  obtain ⟨C, hC⟩ := hgb a' b' ha' hb'
  refine ⟨‖L‖ * max C 0, fun j hj t ht z => ?_⟩
  have hx : (t, z) ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase) :=
    ⟨⟨lt_of_lt_of_le ha' ht.1, lt_of_le_of_lt ht.2 hb'⟩, trivial⟩
  have hn : ((j : ℕ∞ω)) ≤ ((k : ℕ∞ω)) := by exact_mod_cast hj
  have e1 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
    (f := fun p : ℝ × Phase => L (g p.1 p.2)) j hΩ hx
  rw [← e1]
  refine (L.norm_iteratedFDerivWithin_comp_left (hgd.contDiffWithinAt hx) hΩ.uniqueDiffOn hx hn).trans ?_
  rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := fun p : ℝ × Phase => g p.1 p.2) j hΩ hx]
  calc ‖L‖ * ‖iteratedFDeriv ℝ j (fun p : ℝ × Phase => g p.1 p.2) (t, z)‖
      ≤ ‖L‖ * (max C 0 * Real.exp (-c * ‖z‖)) :=
        mul_le_mul_of_nonneg_left ((hC j hj t ht z).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) (norm_nonneg _)
    _ = ‖L‖ * max C 0 * Real.exp (-c * ‖z‖) := by ring

/-- Sum of two `JointW` families. -/
theorem ex_tg_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} {k : ℕ}
    {f g : ℝ → Phase → E} (hf : JointW c k f) (hg : JointW c k g) :
    JointW c k (fun t z => f t z + g t z) := by
  obtain ⟨hfd, hfb⟩ := hf
  obtain ⟨hgd, hgb⟩ := hg
  have hΩ : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  refine ⟨hfd.add hgd, fun a' b' ha' hb' => ?_⟩
  obtain ⟨C, hC⟩ := hfb a' b' ha' hb'
  obtain ⟨D, hD⟩ := hgb a' b' ha' hb'
  refine ⟨max C 0 + max D 0, fun j hj t ht z => ?_⟩
  have hx : (t, z) ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase) :=
    ⟨⟨lt_of_lt_of_le ha' ht.1, lt_of_le_of_lt ht.2 hb'⟩, trivial⟩
  have hf1 : ContDiffAt ℝ j (fun p : ℝ × Phase => f p.1 p.2) (t, z) :=
    (hfd.contDiffAt (hΩ.mem_nhds hx)).of_le (by exact_mod_cast hj)
  have hg1 : ContDiffAt ℝ j (fun p : ℝ × Phase => g p.1 p.2) (t, z) :=
    (hgd.contDiffAt (hΩ.mem_nhds hx)).of_le (by exact_mod_cast hj)
  have hsum : (fun p : ℝ × Phase => f p.1 p.2 + g p.1 p.2)
      = (fun p : ℝ × Phase => f p.1 p.2) + (fun p : ℝ × Phase => g p.1 p.2) := rfl
  rw [hsum, iteratedFDeriv_add_apply hf1 hg1]
  refine (norm_add_le _ _).trans ?_
  have h1 := hC j hj t ht z
  have h2 := hD j hj t ht z
  have hE : 0 ≤ Real.exp (-c * ‖z‖) := (Real.exp_pos _).le
  nlinarith [le_max_left C 0, le_max_left D 0, le_max_right C 0, le_max_right D 0,
    mul_le_mul_of_nonneg_right (le_max_left C 0) hE, mul_le_mul_of_nonneg_right (le_max_left D 0) hE]

/-- Difference of two `JointW` families. -/
theorem ex_tg_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} {k : ℕ}
    {f g : ℝ → Phase → E} (hf : JointW c k f) (hg : JointW c k g) :
    JointW c k (fun t z => f t z - g t z) := by
  obtain ⟨hfd, hfb⟩ := hf
  obtain ⟨hgd, hgb⟩ := hg
  have hΩ : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  refine ⟨hfd.sub hgd, fun a' b' ha' hb' => ?_⟩
  obtain ⟨C, hC⟩ := hfb a' b' ha' hb'
  obtain ⟨D, hD⟩ := hgb a' b' ha' hb'
  refine ⟨max C 0 + max D 0, fun j hj t ht z => ?_⟩
  have hx : (t, z) ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase) :=
    ⟨⟨lt_of_lt_of_le ha' ht.1, lt_of_le_of_lt ht.2 hb'⟩, trivial⟩
  have hf1 : ContDiffAt ℝ j (fun p : ℝ × Phase => f p.1 p.2) (t, z) :=
    (hfd.contDiffAt (hΩ.mem_nhds hx)).of_le (by exact_mod_cast hj)
  have hg1 : ContDiffAt ℝ j (fun p : ℝ × Phase => g p.1 p.2) (t, z) :=
    (hgd.contDiffAt (hΩ.mem_nhds hx)).of_le (by exact_mod_cast hj)
  have hsub : (fun p : ℝ × Phase => f p.1 p.2 - g p.1 p.2)
      = (fun p : ℝ × Phase => f p.1 p.2) - (fun p : ℝ × Phase => g p.1 p.2) := rfl
  rw [hsub, iteratedFDeriv_sub_apply hf1 hg1]
  refine (norm_sub_le _ _).trans ?_
  have h1 := hC j hj t ht z
  have h2 := hD j hj t ht z
  have hE : 0 ≤ Real.exp (-c * ‖z‖) := (Real.exp_pos _).le
  nlinarith [le_max_left C 0, le_max_left D 0, le_max_right C 0, le_max_right D 0,
    mul_le_mul_of_nonneg_right (le_max_left C 0) hE, mul_le_mul_of_nonneg_right (le_max_left D 0) hE]

/-- Norm identity: on the open set `Ω`, `‖D^{j+1} F‖ = ‖D^j G‖` when `D F = G` there. -/
theorem ex_tg_norm_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × Phase → E}
    {G : ℝ × Phase → (ℝ × Phase →L[ℝ] E)} {j : ℕ} {x : ℝ × Phase}
    (hG : EqOn (fun p : ℝ × Phase => fderiv ℝ F p) G (Ioo (-1 : ℝ) 2 ×ˢ univ))
    (hx : x ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) :
    ‖iteratedFDeriv ℝ (j + 1) F x‖ = ‖iteratedFDeriv ℝ j G x‖ := by
  have hΩ : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  rw [← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (j + 1) hΩ hx,
    ← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) j hΩ hx,
    ← norm_iteratedFDerivWithin_fderivWithin (𝕜 := ℝ) (f := F) (n := j) hΩ.uniqueDiffOn hx,
    iteratedFDerivWithin_congr (fun p hp => fderivWithin_of_isOpen hΩ hp) hx j,
    iteratedFDerivWithin_congr hG hx j]

/-- Bookkeeping: a bound with constant `C` gives a bound with the sum of maxima. -/
theorem ex_tg_max_le {x C D e : ℝ} (he : 0 ≤ e) (h : x ≤ C * e) :
    x ≤ (max C 0 + max D 0) * e := by
  have h1 : C * e ≤ max C 0 * e := mul_le_mul_of_nonneg_right (le_max_left _ _) he
  have h2 : 0 ≤ max D 0 * e := mul_nonneg (le_max_right _ _) he
  have h3 : (max C 0 + max D 0) * e = max C 0 * e + max D 0 * e := by ring
  rw [h3]; linarith

/-- (c) RAISE.  If `D u(t,z)(τ,ζ) = w t z ζ + τ • (b t z - w t z (a t z))`, `u` is `C^1` on `Ω` with bounded
order-`0` weight, and `w, b` are `JointW c k` with `a` polynomially bounded, then `u` is `JointW c' (k+1)`
for `c' = c/2`. -/
theorem ex_tg_raise {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : ℝ} (hc : 0 < c) {k : ℕ}
    {u : ℝ → Phase → W} {w : ℝ → Phase → (Phase →L[ℝ] W)} {b : ℝ → Phase → W} {a : ℝ → Phase → Phase}
    (hu0 : JointW c 0 u) (hw : JointW c k w) (hb : JointW c k b) (ha : PolyJ k a)
    (hd : DifferentiableOn ℝ (fun p : ℝ × Phase => u p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    (hD : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase, ∀ (τ : ℝ) (ζ : Phase),
      fderiv ℝ (fun p : ℝ × Phase => u p.1 p.2) (t, z) (τ, ζ)
        = w t z ζ + τ • (b t z - w t z (a t z))) :
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ JointW c' (k + 1) u := by
  have hΩ : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  set c' := c / 2 with hc'
  have hc'pos : 0 < c' := by positivity
  have hc'le : c' ≤ c := by linarith
  have hc'lt : c' < c := by linarith
  have hwc : JointW c' k w := jointW_mono hc'le hw
  have hbc : JointW c' k b := jointW_mono hc'le hb
  have hwa : JointW c' k (fun t z => w t z (a t z)) := ex_tg_prod (ex_tg_ev W) hc'lt hw ha
  set Rw : (Phase →L[ℝ] W) →L[ℝ] (ℝ × Phase →L[ℝ] W) :=
    (ContinuousLinearMap.compL ℝ (ℝ × Phase) Phase W).flip (ContinuousLinearMap.snd ℝ ℝ Phase) with hRw
  set Ry : W →L[ℝ] (ℝ × Phase →L[ℝ] W) :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × Phase) W (ContinuousLinearMap.fst ℝ ℝ Phase) with hRy
  have hRw_apply : ∀ (M : Phase →L[ℝ] W) (τζ : ℝ × Phase), Rw M τζ = M τζ.2 := fun M τζ => by
    simp [hRw]
  have hRy_apply : ∀ (y : W) (τζ : ℝ × Phase), Ry y τζ = τζ.1 • y := fun y τζ => by
    simp [hRy]
  set Φ : ℝ → Phase → (ℝ × Phase →L[ℝ] W) :=
    fun t z => Rw (w t z) + (Ry (b t z) - Ry (w t z (a t z))) with hΦdef
  have hΦ : JointW c' k Φ :=
    ex_tg_add (ex_tg_post Rw hwc) (ex_tg_sub (ex_tg_post Ry hbc) (ex_tg_post Ry hwa))
  have hΦeq : EqOn (fun p : ℝ × Phase => fderiv ℝ (fun q : ℝ × Phase => u q.1 q.2) p)
      (fun p : ℝ × Phase => Φ p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) := by
    rintro ⟨t, z⟩ hp
    refine ContinuousLinearMap.ext fun τζ => ?_
    obtain ⟨τ, ζ⟩ := τζ
    have ht : t ∈ Ioo (-1 : ℝ) 2 := hp.1
    rw [hD t ht z τ ζ]
    simp [hΦdef, hRw_apply, hRy_apply, smul_sub]
  have hd' : ContDiffOn ℝ k (fun p : ℝ × Phase => fderiv ℝ (fun q : ℝ × Phase => u q.1 q.2) p)
      (Ioo (-1 : ℝ) 2 ×ˢ univ) := hΦ.1.congr hΦeq
  refine ⟨c', hc'pos, hc'le, ?_, ?_⟩
  · refine (contDiffOn_succ_iff_fderiv_of_isOpen hΩ).2 ⟨hd, fun h => ?_, hd'⟩
    exact absurd h (by simp)
  · intro a' b' ha' hb'
    obtain ⟨C, hC⟩ := (jointW_mono hc'le hu0).2 a' b' ha' hb'
    obtain ⟨E, hE⟩ := hΦ.2 a' b' ha' hb'
    refine ⟨max C 0 + max E 0, fun j hj t ht z => ?_⟩
    have hx : (t, z) ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase) :=
      ⟨⟨lt_of_lt_of_le ha' ht.1, lt_of_le_of_lt ht.2 hb'⟩, trivial⟩
    have he : 0 ≤ Real.exp (-c' * ‖z‖) := (Real.exp_pos _).le
    cases j with
    | zero =>
      exact ex_tg_max_le he (hC 0 le_rfl t ht z)
    | succ j =>
      have hjk : j ≤ k := by omega
      rw [ex_tg_norm_fderiv (F := fun q : ℝ × Phase => u q.1 q.2) (G := fun p : ℝ × Phase => Φ p.1 p.2)
        hΦeq hx]
      exact (ex_tg_max_le (C := E) (D := C) he (hE j hjk t ht z)).trans_eq (by ring)

/-- (d) JOINT DERIVATIVE.  If `∂_t u(t,z) = g(t,z)` and `z ↦ u(t,z)` is differentiable, with `g` and
`D_z u` jointly continuous on `Ω`, then `(t,z) ↦ u(t,z)` is differentiable at each point of `Ω` with
derivative `(τ,ζ) ↦ D_z u(t,z) ζ + τ • g(t,z)`. -/
theorem ex_tg_joint_deriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : ℝ → Phase → W} {g : ℝ → Phase → W}
    (hdt : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase, HasDerivAt (fun s => u s z) (g t z) t)
    (hdz : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase, DifferentiableAt ℝ (u t) z)
    (hg : ContinuousOn (fun p : ℝ × Phase => g p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    (hf : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (u p.1) p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    {t : ℝ} {z : Phase} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    HasFDerivAt (fun p : ℝ × Phase => u p.1 p.2)
      ((fderiv ℝ (u t) z).comp (ContinuousLinearMap.snd ℝ ℝ Phase)
        + (ContinuousLinearMap.fst ℝ ℝ Phase).smulRight (g t z)) (t, z) := by
  have hΩ : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hx : (t, z) ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase) := ⟨ht, trivial⟩
  have hnhds := hΩ.mem_nhds hx
  have df1 : ∀ᶠ v in nhds (t, z),
      HasFDerivAt (fun s => u s v.2) ((1 : ℝ →L[ℝ] ℝ).smulRight (g v.1 v.2)) v.1 := by
    refine Filter.eventually_of_mem hnhds (fun v hv => ?_)
    exact (hdt v.1 hv.1 v.2).hasFDerivAt
  have df2 : ∀ᶠ v in nhds (t, z),
      HasFDerivAt (fun s => u v.1 s) (fderiv ℝ (u v.1) v.2) v.2 := by
    refine Filter.eventually_of_mem hnhds (fun v hv => ?_)
    exact (hdz v.1 hv.1 v.2).hasFDerivAt
  have cf1 : ContinuousAt (fun v : ℝ × Phase => (1 : ℝ →L[ℝ] ℝ).smulRight (g v.1 v.2)) (t, z) := by
    have hc : Continuous (fun w : W => (1 : ℝ →L[ℝ] ℝ).smulRight w) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ W (1 : ℝ →L[ℝ] ℝ)).continuous
    exact (hc.comp_continuousOn hg).continuousAt hnhds
  have cf2 : ContinuousAt (fun v : ℝ × Phase => fderiv ℝ (u v.1) v.2) (t, z) :=
    (hf.continuousAt hnhds)
  have key := hasStrictFDerivAt_uncurry_coprod (u := (t, z))
    (f := fun s (y : Phase) => u s y)
    (f₁ := fun s y => (1 : ℝ →L[ℝ] ℝ).smulRight (g s y))
    (f₂ := fun s y => fderiv ℝ (u s) y) df1 df2 cf1 cf2
  have hcoprod : ((1 : ℝ →L[ℝ] ℝ).smulRight (g t z)).coprod (fderiv ℝ (u t) z)
      = (fderiv ℝ (u t) z).comp (ContinuousLinearMap.snd ℝ ℝ Phase)
        + (ContinuousLinearMap.fst ℝ ℝ Phase).smulRight (g t z) := by
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨τ, ζ⟩ := p
    simp [ContinuousLinearMap.coprod_apply, add_comm]
  have hk : HasFDerivAt (fun p : ℝ × Phase => u p.1 p.2)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (g t z)).coprod (fderiv ℝ (u t) z)) (t, z) := key.hasFDerivAt
  rw [hcoprod] at hk
  exact hk


/-- Lower the joint regularity order of a `JointW` family to order `0`. -/
theorem ex_tg_jointW_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : ℝ} {k : ℕ}
    {u : ℝ → Phase → W} (hk : JointW c k u) : JointW c 0 u := by
  obtain ⟨hd, hb⟩ := hk
  refine ⟨hd.of_le (by exact_mod_cast Nat.zero_le k), fun a' b' ha' hb' => ?_⟩
  obtain ⟨C, hC⟩ := hb a' b' ha' hb'
  exact ⟨C, fun j hj => hC j (hj.trans (Nat.zero_le k))⟩

/-- Order-`0` joint regularity of a `ZReg` family (continuity from clause 2 at `j = 0`, bounds at `j = 0`). -/
theorem ex_tg_zreg_jointW0 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} {c : ℝ}
    {v : ℝ → Phase → W} (hz : ZReg n c v) : JointW c 0 v := by
  obtain ⟨_, h2, h3⟩ := hz
  refine ⟨contDiffOn_zero.2 ?_, fun a' b' ha' hb' => ?_⟩
  · have h0 := h2 0 (Nat.zero_le _)
    have hfun : (fun p : ℝ × Phase => v p.1 p.2)
        = (continuousMultilinearCurryFin0 ℝ Phase W) ∘
          (fun p : ℝ × Phase => iteratedFDeriv ℝ 0 (v p.1) p.2) := by
      funext p
      simp [iteratedFDeriv_zero_eq_comp]
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ Phase W).continuous.comp_continuousOn h0
  · obtain ⟨C, hC⟩ := h3 a' b' ha' hb'
    refine ⟨C, fun j hj t ht z => ?_⟩
    obtain rfl : j = 0 := by omega
    have := hC 0 (Nat.zero_le _) t ht z
    rw [norm_iteratedFDeriv_zero]
    rwa [norm_iteratedFDeriv_zero] at this

/-- The `z`-derivative of a `ZReg (n+1)` family is `ZReg n` (one order lower). -/
theorem ex_tg_zreg_fderiv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} {c : ℝ}
    {u : ℝ → Phase → W} (hz : ZReg (n + 1) c u) :
    ZReg n c (fun t z => fderiv ℝ (u t) z) := by
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨fun t ht => (h1 t ht).fderiv_right (m := n) le_rfl, fun j hj => ?_, fun a' b' ha' hb' => ?_⟩
  · refine ContinuousOn.congr ((continuousMultilinearCurryRightEquiv' ℝ j Phase W).continuous.comp_continuousOn
      (h2 (j + 1) (by omega))) ?_
    intro p _
    simp [iteratedFDeriv_succ_eq_comp_right]
  · obtain ⟨C, hC⟩ := h3 a' b' ha' hb'
    refine ⟨C, fun j hj t ht z => ?_⟩
    exact (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := j) (f := u t) (x := z)).trans_le
      (hC (j + 1) (by omega) t ht z)

/-- Joint order-`0` regularity of the `z`-derivative of a `ZReg (n+1)` family. -/
theorem ex_tg_fderiv_jointW0 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} {c : ℝ}
    {u : ℝ → Phase → W} (hz : ZReg (n + 1) c u) :
    JointW c 0 (fun t z => fderiv ℝ (u t) z) :=
  ex_tg_zreg_jointW0 (ex_tg_zreg_fderiv hz)


/-- Joint continuity of the `z`-derivative of a `C^1` joint family. -/
theorem ex_tg_slice_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → Phase → E)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (F p.1) p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) := by
  obtain ⟨_, _, hcd, _⟩ := ex_tg_slice_core (k := 0) hF
  exact hcd.continuousOn

/-- A `C^1` joint family is differentiable in `z` on each slice of `Ω`. -/
theorem ex_tg_slice_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → Phase → E)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) (z : Phase) : DifferentiableAt ℝ (F t) z := by
  have hΩ : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hx : (t, z) ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase) := ⟨ht, trivial⟩
  have hc := hF.contDiffAt (hΩ.mem_nhds hx)
  have hl : ContDiffAt ℝ 1 (fun y : Phase => (t, y)) z :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  exact (hc.comp z hl).differentiableAt (by norm_num)

/-- (e1) TRANSPORT IDENTITY FOR `w = D_z u`.  With `b_w = D_z b − w ∘ D_z a`,
`∂_t (D_z u)(t,z) = b_w − D_z(D_z u)(a)` (the second-derivative symmetry is used). -/
theorem ex_tg_eq_w {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : ℝ}
    {u b : ℝ → Phase → W} {a : ℝ → Phase → Phase}
    (hu1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => u p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    (hu2 : ZReg 2 c u)
    (hb1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => b p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    (ha1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => a p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    (heq : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase,
      HasDerivAt (fun s => u s z) (b t z - fderiv ℝ (u t) z (a t z)) t) :
    ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase,
      HasDerivAt (fun s => fderiv ℝ (u s) z)
        (fderiv ℝ (b t) z - (fderiv ℝ (u t) z).comp (fderiv ℝ (a t) z)
          - fderiv ℝ (fun y => fderiv ℝ (u t) y) z (a t z)) t := by
  have hΩ : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hw1 : ZReg 1 c (fun t z => fderiv ℝ (u t) z) := ex_tg_zreg_fderiv (n := 1) hu2
  have hwc : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fun y => fderiv ℝ (u p.1) y) p.2)
      (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
    (ex_tg_fderiv_jointW0 (n := 0) hw1).1.continuousOn
  have huc := ex_tg_slice_cont u hu1
  have hbc := ex_tg_slice_cont b hb1
  have hac := ex_tg_slice_cont a ha1
  have hac0 : ContinuousOn (fun p : ℝ × Phase => a p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
    ha1.continuousOn
  have hGd_cont : ContinuousOn (fun p : ℝ × Phase =>
      fderiv ℝ (b p.1) p.2 - ((fderiv ℝ (u p.1) p.2).comp (fderiv ℝ (a p.1) p.2)
        + fderiv ℝ (fun y => fderiv ℝ (u p.1) y) p.2 (a p.1 p.2))) (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
    hbc.sub ((huc.clm_comp hac).add (hwc.clm_apply hac0))
  -- symmetry of the second derivative, in the form needed for the flip
  have hflip : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase,
      (fderiv ℝ (fun y => fderiv ℝ (u t) y) z).flip (a t z)
        = fderiv ℝ (fun y => fderiv ℝ (u t) y) z (a t z) := by
    intro t ht z
    have hC2 : ContDiffAt ℝ 2 (u t) z := (hu2.1 t ht).contDiffAt
    have hsymm : IsSymmSndFDerivAt ℝ (u t) z :=
      ContDiffAt.isSymmSndFDerivAt hC2 (by simp [minSmoothness_of_isRCLikeNormedField])
    refine ContinuousLinearMap.ext fun ζ => ?_
    rw [ContinuousLinearMap.flip_apply]
    exact hsymm ζ (a t z)
  -- the derivative of `g t` in `z`
  have hkey : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase,
      HasFDerivAt (fun z' => b t z' - fderiv ℝ (u t) z' (a t z'))
        (fderiv ℝ (b t) z - ((fderiv ℝ (u t) z).comp (fderiv ℝ (a t) z)
          + (fderiv ℝ (fun y => fderiv ℝ (u t) y) z).flip (a t z))) z := by
    intro t ht z
    have hbH : HasFDerivAt (b t) (fderiv ℝ (b t) z) z :=
      (ex_tg_slice_diff b hb1 ht z).hasFDerivAt
    have hC2 : ContDiffAt ℝ 2 (u t) z := (hu2.1 t ht).contDiffAt
    have hdw : DifferentiableAt ℝ (fun y => fderiv ℝ (u t) y) z :=
      (hC2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hwH : HasFDerivAt (fun y => fderiv ℝ (u t) y) (fderiv ℝ (fun y => fderiv ℝ (u t) y) z) z :=
      hdw.hasFDerivAt
    have haH : HasFDerivAt (a t) (fderiv ℝ (a t) z) z :=
      (ex_tg_slice_diff a ha1 ht z).hasFDerivAt
    have hcomb := hwH.clm_apply haH
    exact hbH.sub hcomb
  have hgd : ∀ t ∈ Ioo (-1 : ℝ) 2, Differentiable ℝ (fun z => b t z - fderiv ℝ (u t) z (a t z)) :=
    fun t ht z => (hkey t ht z).differentiableAt
  have hgc : ContinuousOn (fun p : ℝ × Phase =>
      fderiv ℝ (fun z => b p.1 z - fderiv ℝ (u p.1) z (a p.1 z)) p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) := by
    refine hGd_cont.congr (fun p hp => ?_)
    rw [(hkey p.1 hp.1 p.2).fderiv, hflip p.1 hp.1 p.2]
  have hcd := ex_comm_deriv (u := u) (g := fun t z => b t z - fderiv ℝ (u t) z (a t z))
    hu1 heq hgd hgc
  intro t ht z
  have e : fderiv ℝ (b t) z - (fderiv ℝ (u t) z).comp (fderiv ℝ (a t) z)
      - fderiv ℝ (fun y => fderiv ℝ (u t) y) z (a t z)
      = fderiv ℝ (fun z' => b t z' - fderiv ℝ (u t) z' (a t z')) z := by
    rw [(hkey t ht z).fderiv, hflip t ht z]
    abel
  rw [e]
  exact hcd t ht z


/-- Lower the order of a `PolyJ` family. -/
theorem ex_tg_polyJ_lower {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    {v : ℝ → Phase → V} (hv : PolyJ (k + 1) v) : PolyJ k v := by
  obtain ⟨hd, hb⟩ := hv
  refine ⟨hd.of_le (by exact_mod_cast Nat.le_succ k), fun a' b' ha' hb' => ?_⟩
  obtain ⟨C, N, hC⟩ := hb a' b' ha' hb'
  exact ⟨C, N, fun j hj => hC j (hj.trans (Nat.le_succ k))⟩

/-- (e2) `b_w = D_z b − w ∘ D_z a` is `JointW` of order `k` at weight `c/2 < c`. -/
theorem ex_tg_bw {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : ℝ} (hc : 0 < c) {k : ℕ}
    {b : ℝ → Phase → W} {a : ℝ → Phase → Phase} {w : ℝ → Phase → (Phase →L[ℝ] W)}
    (hb : JointW c (k + 1) b) (ha : PolyJ (k + 1) a) (hw : JointW c k w) :
    JointW (c / 2) k (fun t z => fderiv ℝ (b t) z - (w t z).comp (fderiv ℝ (a t) z)) := by
  have hlt : c / 2 < c := by linarith
  have hle : c / 2 ≤ c := le_of_lt hlt
  have hDa : PolyJ k (fun t z => fderiv ℝ (a t) z) := ex_tg_slice_poly ha
  have hprod : JointW (c / 2) k
      (fun t z => (ContinuousLinearMap.compL ℝ Phase Phase W) (w t z) (fderiv ℝ (a t) z)) :=
    ex_tg_prod (ContinuousLinearMap.compL ℝ Phase Phase W) hlt hw hDa
  have hdb : JointW (c / 2) k (fun t z => fderiv ℝ (b t) z) :=
    jointW_mono hle (ex_tg_slice_exp hb)
  exact ex_tg_sub hdb hprod


/-- Packaging of (d) for the raise step: differentiability on `Ω` and the derivative formula. -/
theorem ex_tg_derivs {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : ℝ → Phase → W} {g : ℝ → Phase → W}
    (hdt : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase, HasDerivAt (fun s => u s z) (g t z) t)
    (hdz : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase, DifferentiableAt ℝ (u t) z)
    (hg : ContinuousOn (fun p : ℝ × Phase => g p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    (hf : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (u p.1) p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ)) :
    DifferentiableOn ℝ (fun p : ℝ × Phase => u p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase, ∀ (τ : ℝ) (ζ : Phase),
        fderiv ℝ (fun p : ℝ × Phase => u p.1 p.2) (t, z) (τ, ζ)
          = fderiv ℝ (u t) z ζ + τ • g t z := by
  have hH : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase,
      HasFDerivAt (fun p : ℝ × Phase => u p.1 p.2)
        ((fderiv ℝ (u t) z).comp (ContinuousLinearMap.snd ℝ ℝ Phase)
          + (ContinuousLinearMap.fst ℝ ℝ Phase).smulRight (g t z)) (t, z) :=
    fun t ht z => ex_tg_joint_deriv hdt hdz hg hf ht
  refine ⟨fun p hp => (hH p.1 hp.1 p.2).differentiableAt.differentiableWithinAt, fun t ht z τ ζ => ?_⟩
  rw [(hH t ht z).fderiv]
  simp

/-- (e) INDUCTION.  Joint regularity `k+1` of `u` from order `k` data and the transport identity. -/
theorem ex_tg_induct (k : ℕ) : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {c : ℝ} {u b : ℝ → Phase → W} {a : ℝ → Phase → Phase}, 0 < c → JointW c k u → JointW c k b →
      PolyJ k a → ZReg (k + 1) c u →
      (∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase,
        HasDerivAt (fun s => u s z) (b t z - fderiv ℝ (u t) z (a t z)) t) →
      ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ JointW c' (k + 1) u := by
  induction k with
  | zero =>
    intro W _ _ c u b a hc hu hb ha hz heq
    have hw0 : JointW c 0 (fun t z => fderiv ℝ (u t) z) := ex_tg_fderiv_jointW0 (n := 0) hz
    have hdz : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase, DifferentiableAt ℝ (u t) z :=
      fun t ht z => (hz.1 t ht).differentiable (by norm_num) z
    have hg : ContinuousOn (fun p : ℝ × Phase => b p.1 p.2 - fderiv ℝ (u p.1) p.2 (a p.1 p.2))
        (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
      hb.1.continuousOn.sub (hw0.1.continuousOn.clm_apply ha.1.continuousOn)
    have hf : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (u p.1) p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
      hw0.1.continuousOn
    obtain ⟨hd, hD⟩ := ex_tg_derivs heq hdz hg hf
    exact ex_tg_raise hc (ex_tg_jointW_zero hu) hw0 hb ha hd hD
  | succ k ih =>
    intro W _ _ c u b a hc hu hb ha hz heq
    have hcpos2 : 0 < c / 2 := by linarith
    have hlt : c / 2 ≤ c := by linarith
    have hw : JointW c k (fun t z => fderiv ℝ (u t) z) := ex_tg_slice_exp hu
    have hbw := ex_tg_bw hc hb ha hw
    have hw'' : JointW (c / 2) k (fun t z => fderiv ℝ (u t) z) := jointW_mono hlt hw
    have hz'' : ZReg (k + 1) (c / 2) (fun t z => fderiv ℝ (u t) z) :=
      zreg_mono hlt le_rfl (ex_tg_zreg_fderiv hz)
    have hu2 : ZReg 2 c u := zreg_mono le_rfl (by omega) hz
    have hu1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => u p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
      hu.1.of_le (by exact_mod_cast Nat.le_add_left 1 k)
    have hb1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => b p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
      hb.1.of_le (by exact_mod_cast Nat.le_add_left 1 k)
    have ha1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => a p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
      ha.1.of_le (by exact_mod_cast Nat.le_add_left 1 k)
    have heq_w := ex_tg_eq_w hu1 hu2 hb1 ha1 heq
    have ha' : PolyJ k a := ex_tg_polyJ_lower ha
    obtain ⟨c₃, hc₃, hc₃le, hw3⟩ :=
      ih (W := Phase →L[ℝ] W) hcpos2 hw'' hbw ha' hz'' heq_w
    have hu0 : JointW c₃ 0 u := jointW_mono (le_trans hc₃le hlt) (ex_tg_jointW_zero hu)
    have hb3 : JointW c₃ (k + 1) b := jointW_mono (le_trans hc₃le hlt) hb
    have hdz : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase, DifferentiableAt ℝ (u t) z :=
      fun t ht z => (hz.1 t ht).differentiable (by norm_num) z
    have hw0 : JointW c 0 (fun t z => fderiv ℝ (u t) z) := ex_tg_fderiv_jointW0 hz
    have hg : ContinuousOn (fun p : ℝ × Phase => b p.1 p.2 - fderiv ℝ (u p.1) p.2 (a p.1 p.2))
        (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
      hb.1.continuousOn.sub (hw0.1.continuousOn.clm_apply ha.1.continuousOn)
    have hf : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (u p.1) p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
      hw0.1.continuousOn
    obtain ⟨hd, hD⟩ := ex_tg_derivs heq hdz hg hf
    obtain ⟨c', hc', hc'le, hJ⟩ := ex_tg_raise hc₃ hu0 hw3 hb3 ha hd hD
    exact ⟨c', hc', le_trans hc'le (le_trans hc₃le hlt), hJ⟩


/-- (J4) TRANSPORT GAIN.  If `∂_t u = b − D_z u(a)` with `u, b` in `JointW c (k-1)`, `a` in `JointP (k-1)`,
and `u` `ZReg k`, then `u` is `JointW c' k` for some `0 < c' ≤ c`. -/
theorem ex_transport_gain {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} (hk : 1 ≤ k)
    {c : ℝ} (hc : 0 < c) {u b : ℝ → Phase → W} {a : ℝ → Phase → Phase}
    (hu : JointW c (k - 1) u) (hb : JointW c (k - 1) b) (ha : JointP (k - 1) a) (hz : ZReg k c u)
    (heq : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z, HasDerivAt (fun s => u s z) (b t z - fderiv ℝ (u t) z (a t z)) t) :
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ JointW c' k u := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : j + 1 - 1 = j := by omega
  rw [hj] at hu hb ha
  exact ex_tg_induct j hc hu hb ha hz heq


/-- Iterated derivatives of a continuous linear map: order `0` gives `‖A x‖`, order `1` gives `‖A‖`, order `≥ 2` is `0`. -/
theorem ex_tg_clm_iter_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (⇑A) x‖ ≤ ‖A‖ * (1 + ‖x‖) := by
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have hA : 0 ≤ ‖A‖ := norm_nonneg A
  rcases j with _ | _ | j
  · rw [norm_iteratedFDeriv_zero]
    have := A.le_opNorm x
    nlinarith
  · rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
    nlinarith
  · have hfd : fderiv ℝ (⇑A) = fun _ => A := funext fun y => A.fderiv
    rw [← norm_iteratedFDeriv_fderiv, hfd, iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- The bilinear-free linear part `(t,z) ↦ (z.2, 0)`. -/
noncomputable def ex_tg_Ac : ℝ × Phase →L[ℝ] Phase :=
  ((ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ ℝ Phase)).prod 0

/-- The linear map `(t,z) ↦ (t, z.1)`. -/
noncomputable def ex_tg_L : ℝ × Phase →L[ℝ] ℝ × Pos :=
  (ContinuousLinearMap.fst ℝ ℝ Phase).prod
    ((ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ ℝ Phase))

theorem ex_tg_L_norm : ‖ex_tg_L‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => ?_)
  rw [one_mul]
  have h1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
  have h2 : ‖q.2.1‖ ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
  have hL : ex_tg_L q = (q.1, q.2.1) := rfl
  rw [hL, Prod.norm_def]
  exact max_le h1 h2

/-- (J5-J7 item) The transport field `a(t,z) = (z.2, E_t(z.1))` is `JointP` from `JointB` of `E`. -/
theorem ex_jointP_vlasov {f : ℝ → Phase → ℝ} {k : ℕ} (hE : JointB k (fun t x => E f t x)) :
    JointP k (fun t z => (z.2, E f t z.1)) := by
  obtain ⟨hHd, hHb⟩ := hE
  have hΩ : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hΩp : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) := isOpen_Ioo.prod isOpen_univ
  have hH : ContDiffOn ℝ k (fun q : ℝ × Pos => E f q.1 q.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) := hHd
  have hGd : ContDiffOn ℝ k (fun p : ℝ × Phase => E f p.1 p.2.1) (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
    hH.comp ex_tg_L.contDiff.contDiffOn (fun p hp => ⟨hp.1, trivial⟩)
  have hBd : ContDiffOn ℝ k (fun p : ℝ × Phase => ContinuousLinearMap.inr ℝ Pos Pos (E f p.1 p.2.1))
      (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
    (ContinuousLinearMap.inr ℝ Pos Pos).contDiff.comp_contDiffOn hGd
  have hAd : ContDiffOn ℝ k (fun p : ℝ × Phase => ex_tg_Ac p) (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
    (ex_tg_Ac.contDiff.of_le le_top).contDiffOn
  have hv : (fun p : ℝ × Phase => (p.2.2, E f p.1 p.2.1))
      = fun p : ℝ × Phase => ex_tg_Ac p + ContinuousLinearMap.inr ℝ Pos Pos (E f p.1 p.2.1) := by
    funext p
    ext <;> simp [ex_tg_Ac]
  refine ⟨(hAd.add hBd).congr (fun p _ => congr_fun hv p), ?_⟩
  intro a' b' ha' hb'
  obtain ⟨C0, hC0⟩ := hHb a' b' ha' hb'
  set B := max |a'| |b'| with hBdef
  have hB0 : 0 ≤ B := (abs_nonneg a').trans (le_max_left _ _)
  have htB : ∀ t ∈ Icc a' b', |t| ≤ B := by
    intro t ht
    have h1 : |a'| ≤ B := le_max_left _ _
    have h2 : |b'| ≤ B := le_max_right _ _
    rw [abs_le]
    constructor
    · linarith [ht.1, neg_abs_le a']
    · linarith [ht.2, le_abs_self b']
  refine ⟨‖ex_tg_Ac‖ * (1 + B) + ‖ContinuousLinearMap.inr ℝ Pos Pos‖ * max C0 0, 1,
    fun j hj t ht z => ?_⟩
  have hx : (t, z) ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase) :=
    ⟨⟨lt_of_lt_of_le ha' ht.1, lt_of_le_of_lt ht.2 hb'⟩, trivial⟩
  have hjk : (j : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hj
  have hdA : ContDiffAt ℝ j (fun p : ℝ × Phase => ex_tg_Ac p) (t, z) :=
    (hAd.contDiffAt (hΩ.mem_nhds hx)).of_le (by exact_mod_cast hj)
  have hdB : ContDiffAt ℝ j (fun p : ℝ × Phase => ContinuousLinearMap.inr ℝ Pos Pos (E f p.1 p.2.1))
      (t, z) := (hBd.contDiffAt (hΩ.mem_nhds hx)).of_le (by exact_mod_cast hj)
  have hsplit : iteratedFDeriv ℝ j (fun p : ℝ × Phase => (p.2.2, E f p.1 p.2.1)) (t, z)
      = iteratedFDeriv ℝ j (fun p : ℝ × Phase => ex_tg_Ac p
          + ContinuousLinearMap.inr ℝ Pos Pos (E f p.1 p.2.1)) (t, z) := by
    rw [hv]
  have esum : (fun p : ℝ × Phase => ex_tg_Ac p + ContinuousLinearMap.inr ℝ Pos Pos (E f p.1 p.2.1))
      = (fun p : ℝ × Phase => ex_tg_Ac p)
        + (fun p : ℝ × Phase => ContinuousLinearMap.inr ℝ Pos Pos (E f p.1 p.2.1)) := rfl
  rw [hsplit, esum, iteratedFDeriv_add_apply hdA hdB]
  refine (norm_add_le _ _).trans ?_
  -- linear part
  have hA := ex_tg_clm_iter_le ex_tg_Ac j (t, z)
  have hnorm : ‖((t, z) : ℝ × Phase)‖ ≤ B + ‖z‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · show ‖t‖ ≤ B + ‖z‖
      rw [Real.norm_eq_abs]
      linarith [htB t ht, norm_nonneg z]
    · show ‖z‖ ≤ B + ‖z‖
      linarith
  have h1 : ‖iteratedFDeriv ℝ j (fun p : ℝ × Phase => ex_tg_Ac p) (t, z)‖
      ≤ ‖ex_tg_Ac‖ * (1 + (B + ‖z‖)) :=
    hA.trans (mul_le_mul_of_nonneg_left (by linarith [hnorm]) (norm_nonneg _))
  -- `E` part
  have hGdAt : ContDiffAt ℝ (k : ℕ∞ω) (fun p : ℝ × Phase => E f p.1 p.2.1) (t, z) :=
    hGd.contDiffAt (hΩ.mem_nhds hx)
  have hBnorm : ‖iteratedFDeriv ℝ j (fun p : ℝ × Phase => ContinuousLinearMap.inr ℝ Pos Pos
      (E f p.1 p.2.1)) (t, z)‖
      ≤ ‖ContinuousLinearMap.inr ℝ Pos Pos‖
        * ‖iteratedFDeriv ℝ j (fun p : ℝ × Phase => E f p.1 p.2.1) (t, z)‖ :=
    ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hGdAt hjk
  have hGb : ‖iteratedFDeriv ℝ j (fun p : ℝ × Phase => E f p.1 p.2.1) (t, z)‖ ≤ C0 := by
    have ha0 := aff_norm_le (H := fun q : ℝ × Pos => E f q.1 q.2) hΩp hH ex_tg_L ex_tg_L_norm
      (0 : ℝ × Pos) (p := (t, z))
      (by
        simp only [zero_add]
        exact ⟨⟨lt_of_lt_of_le ha' ht.1, lt_of_le_of_lt ht.2 hb'⟩, trivial⟩) hj
    simp only [zero_add] at ha0
    have hLt : ex_tg_L (t, z) = (t, z.1) := rfl
    rw [hLt] at ha0
    exact ha0.trans (hC0 j hj t ht z.1)
  have h2 : ‖iteratedFDeriv ℝ j (fun p : ℝ × Phase => ContinuousLinearMap.inr ℝ Pos Pos
      (E f p.1 p.2.1)) (t, z)‖ ≤ ‖ContinuousLinearMap.inr ℝ Pos Pos‖ * max C0 0 :=
    hBnorm.trans (mul_le_mul_of_nonneg_left (hGb.trans (le_max_left _ _)) (norm_nonneg _))
  rw [pow_one]
  have hc0 : 0 ≤ max C0 0 := le_max_right _ _
  nlinarith [mul_nonneg (mul_nonneg (norm_nonneg ex_tg_Ac) hB0) (norm_nonneg z),
    mul_nonneg (mul_nonneg (norm_nonneg (ContinuousLinearMap.inr ℝ Pos Pos)) hc0) (norm_nonneg z),
    mul_nonneg (norm_nonneg ex_tg_Ac) (norm_nonneg z),
    mul_nonneg (norm_nonneg (ContinuousLinearMap.inr ℝ Pos Pos)) hc0]

end RepulsiveChaos.ExampleSplit
