module

public import VPFPChaos.Hierarchy.Weight
public import VPFPChaos.Hierarchy.WeakTop
public import VPFPChaos.Hierarchy.Flux
public import VPFPChaos.Hierarchy.Scales
public import VPFPChaos.Hierarchy.Stop
public import VPFPChaos.Setting.Oddness
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Group W2: regularised weight `w_k^{reg}` and its bracket bound (blueprint `HIERARCHY.md`, File 2)

The weight `w_k` with the pair potential `g` replaced by a smooth `gt` that agrees with `g` away
from the lattice (`exists_regPot`); `wReg_pos`, `wReg_contDiff`, the agreement `wReg_eq` with
`wk` on separated configurations, and the bracket bound `wReg_bracket_le`, obtained from the
calculus of `wk` (the `t`-derivative, the `x_i`- and `v_i`-gradients and the velocity Laplacian)
and `weight_bracket_bound`.

Main declarations: `exists_regPot`, `wReg`, `wReg_pos`, `wReg_contDiff`, `wReg_eq`,
`wReg_bracket_le`.
-/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory
open scoped NNReal ENNReal
open Filter Topology Metric Set

namespace VPFPChaos.Hierarchy

/-- The weight `w_k` with the potential `g` replaced by `gt`. -/
noncomputable def wReg (G : Geometry) (gt : Pos → ℝ) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) (z : Fin k → Phase) : ℝ :=
  omegaFac G hk z * Real.exp (lam l0 κ t *
    (∑ i, ‖(z i).2‖ ^ 2 + 2 / (N : ℝ) * ∑ i, ∑ j, if i < j then gt ((z i).1 - (z j).1) else 0))

/-- Positivity of the spatial weight factor `omegaFac`. -/
theorem omegaFac_pos' (G : Geometry) {k : ℕ} (hk : 0 < k) (z : Fin k → Phase) : 0 < omegaFac G hk z := by
  unfold omegaFac omegaW
  split_ifs
  · exact Real.exp_pos _
  · exact Finset.prod_pos fun i _ => Real.exp_pos _

/-- The regularised weight is positive. -/
theorem wReg_pos (G : Geometry) (gt : Pos → ℝ) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) (z : Fin k → Phase) :
    0 < wReg G gt N hk l0 κ t z :=
  mul_pos (omegaFac_pos' G hk z) (Real.exp_pos _)

/-- The regularised weight coincides with `wk` on configurations separated by `ρ`. -/
theorem wReg_eq (I : Interaction) {gt : Pos → ℝ} {ρ : ℝ} (hgt : ∀ x, ρ ≤ Metric.infDist x I.geom.periods → gt x = I.g x)
    (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) {z : Fin k → Phase} (hz : ∀ i j, i ≠ j → ρ ≤ rd I.geom (z i).1 (z j).1) :
    wReg I.geom gt N hk l0 κ t z = wk I N hk l0 κ t z := by
  have hsum : (∑ i, ∑ j, if i < j then gt ((z i).1 - (z j).1) else 0)
      = ∑ i, ∑ j, if i < j then I.g ((z i).1 - (z j).1) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · exact hgt _ (hz i j (ne_of_lt hij))
    · rfl
  unfold wReg wk Hk
  rw [hsum]

/-- The distance to the periods is nonnegative. -/
theorem periods_nonneg_dist (I : Interaction) (x : Pos) : 0 ≤ Metric.infDist x I.geom.periods :=
  Metric.infDist_nonneg

/-- A smooth function which agrees with the potential at distance `≥ ρ` from the periods. -/
theorem exists_regPot (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ gt : Pos → ℝ, ContDiff ℝ (⊤ : ℕ∞) gt ∧ ∀ x, ρ ≤ Metric.infDist x I.geom.periods → gt x = I.g x := by
  set P := I.geom.periods with hP
  have hPc : IsClosed P := Oddness.periods_isClosed I
  have hs : IsClosed {x : Pos | Metric.infDist x P ≤ ρ / 2} :=
    isClosed_le (Metric.continuous_infDist_pt P) continuous_const
  have ht : IsClosed {x : Pos | ρ ≤ Metric.infDist x P} :=
    isClosed_le continuous_const (Metric.continuous_infDist_pt P)
  have hd : Disjoint {x : Pos | Metric.infDist x P ≤ ρ / 2} {x : Pos | ρ ≤ Metric.infDist x P} := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2
    linarith
  obtain ⟨f, h0, h1, _⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (modelWithCornersSelf ℝ Pos) hs ht hd
  have hf : ContDiff ℝ (⊤ : ℕ∞) (f : Pos → ℝ) := contMDiff_iff_contDiff.1 f.contMDiff
  refine ⟨fun x => f x * I.g x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : Metric.infDist x P < ρ / 2
    · have hev : (fun y => (f : Pos → ℝ) y * I.g y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {y : Pos | Metric.infDist y P < ρ / 2} :=
          isOpen_lt (Metric.continuous_infDist_pt P) continuous_const
        filter_upwards [hopen.mem_nhds hx] with y hy
        have : (f : Pos → ℝ) y = 0 := h0 (show y ∈ {x : Pos | Metric.infDist x P ≤ ρ / 2} from le_of_lt hy)
        simp [this]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push_neg at hx
      have hxP : x ∉ P := by
        intro h
        have := Metric.infDist_zero_of_mem h
        linarith
      have hg : ContDiffAt ℝ (⊤ : ℕ∞) I.g x :=
        I.g_smooth.contDiffAt ((hPc.isOpen_compl).mem_nhds hxP)
      exact (hf.contDiffAt).mul hg
  · intro x hx
    have : (f : Pos → ℝ) x = 1 := h1 (show x ∈ {x : Pos | ρ ≤ Metric.infDist x P} from hx)
    simp [this]


/-- The spatial weight `omegaW` is smooth. -/
theorem omegaW_contDiff : ContDiff ℝ (⊤ : ℕ∞) fun x : Pos => omegaW x := by
  unfold omegaW
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : Pos => Real.sqrt (1 + ‖x‖ ^ 2) :=
    ContDiff.sqrt (contDiff_const.add (contDiff_norm_sq ℝ)) (fun x => by positivity)
  exact Real.contDiff_exp.comp h1

/-- The regularised weight is `C²` in `(t, z)` when `gt` is smooth. -/
theorem wReg_contDiff (G : Geometry) {gt : Pos → ℝ} (hgt : ContDiff ℝ (⊤ : ℕ∞) gt) (N : ℕ) {k : ℕ} (hk : 0 < k)
    (l0 κ : ℝ) :
    ContDiff ℝ 2 fun q : ℝ × (Fin k → Phase) => wReg G gt N hk l0 κ q.1 q.2 := by
  have hom : ContDiff ℝ 2 fun z : Fin k → Phase => omegaFac G hk z := by
    unfold omegaFac
    split_ifs
    · have : ContDiff ℝ (⊤ : ℕ∞) fun z : Fin k → Phase => omegaW (z ⟨0, hk⟩).1 := by
        exact omegaW_contDiff.comp (by fun_prop)
      exact this.of_le (by simp)
    · have : ContDiff ℝ (⊤ : ℕ∞) fun z : Fin k → Phase => ∏ i, omegaW (z i).1 := by
        have hω : ContDiff ℝ (⊤ : ℕ∞) fun x : Pos => omegaW x := omegaW_contDiff
        fun_prop
      exact this.of_le (by simp)
  have hterm : ∀ i j : Fin k, ContDiff ℝ 2 fun q : ℝ × (Fin k → Phase) =>
      if i < j then gt ((q.2 i).1 - (q.2 j).1) else 0 := by
    intro i j
    by_cases h : i < j
    · simp only [h, if_true]
      exact (hgt.comp (by fun_prop)).of_le (by simp)
    · simp only [h, if_false]
      exact contDiff_const
  have hH : ContDiff ℝ 2 fun q : ℝ × (Fin k → Phase) =>
      ∑ i, ‖(q.2 i).2‖ ^ 2 + 2 / (N : ℝ) * ∑ i, ∑ j, if i < j then gt ((q.2 i).1 - (q.2 j).1) else 0 := by
    refine ContDiff.add (ContDiff.sum fun i _ => ?_) (ContDiff.mul contDiff_const
      (ContDiff.sum fun i _ => ContDiff.sum fun j _ => hterm i j))
    exact (contDiff_norm_sq ℝ).comp (by fun_prop)
  have hl : ContDiff ℝ 2 fun t : ℝ => lam l0 κ t := by
    unfold lam
    fun_prop
  exact (hom.comp contDiff_snd).mul (Real.contDiff_exp.comp ((hl.comp contDiff_fst).mul hH))


-- from c26_W2.lean

/-- Derivative of `exp(c‖x‖²)`. -/
theorem gauss_hasFDerivAt (c : ℝ) (w : Pos) :
    HasFDerivAt (fun x : Pos => Real.exp (c * ‖x‖ ^ 2))
      (Real.exp (c * ‖w‖ ^ 2) • (c • (2 • innerSL ℝ w))) w :=
  ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul c).exp

/-- Fréchet derivative of `exp(c‖x‖²)`. -/
theorem gauss_fderiv (c : ℝ) (w : Pos) :
    fderiv ℝ (fun x : Pos => Real.exp (c * ‖x‖ ^ 2)) w = Real.exp (c * ‖w‖ ^ 2) • (c • (2 • innerSL ℝ w)) :=
  (gauss_hasFDerivAt c w).fderiv

/-- Second derivative of `exp(c‖x‖²)` in directions `b, b`. -/
theorem gauss_fderiv_fderiv (c : ℝ) (v b : Pos) :
    fderiv ℝ (fderiv ℝ (fun x : Pos => Real.exp (c * ‖x‖ ^ 2))) v b b
      = Real.exp (c * ‖v‖ ^ 2) * (2 * c * inner ℝ b b + 4 * c ^ 2 * (inner ℝ v b) ^ 2) := by
  have hL : HasFDerivAt (fun w : Pos => c • (2 • innerSL ℝ w)) (c • (2 • innerSL ℝ)) v :=
    (c • (2 • innerSL ℝ)).hasFDerivAt
  have h : HasFDerivAt (fun w : Pos => Real.exp (c * ‖w‖ ^ 2) • (c • (2 • innerSL ℝ w))) _ v :=
    (gauss_hasFDerivAt c v).smul hL
  have hfd : fderiv ℝ (fun x : Pos => Real.exp (c * ‖x‖ ^ 2))
      = fun w => Real.exp (c * ‖w‖ ^ 2) • (c • (2 • innerSL ℝ w)) := funext (gauss_fderiv c)
  rw [hfd, h.fderiv]
  simp [ContinuousLinearMap.smulRight_apply]
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  ring


/-- Laplacian of `exp(c‖x‖²)`. -/
theorem gauss_lap (c : ℝ) (v : Pos) :
    Laplacian.laplacian (fun x : Pos => Real.exp (c * ‖x‖ ^ 2)) v
      = Real.exp (c * ‖v‖ ^ 2) * (6 * c + 4 * c ^ 2 * ‖v‖ ^ 2) := by
  rw [VPFPChaos.Oddness.lap_eq_sum_basis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  simp only [gauss_fderiv_fderiv]
  have h1 : ∑ i : Fin 3, inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) = 3 := by
    simp [real_inner_self_eq_norm_sq]
  have h2 : ∑ i : Fin 3, (inner ℝ v (EuclideanSpace.basisFun (Fin 3) ℝ i)) ^ 2 = ‖v‖ ^ 2 := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner v v
    simp only [real_inner_comm, real_inner_self_eq_norm_sq] at this
    simpa [sq] using this
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
  ring


-- from c26_W3.lean

/-- The Fréchet derivative of `g` off the periods is `-K`. -/
theorem fderiv_g_eq (I : Interaction) {y : Pos} (hy : y ∉ I.geom.periods) :
    fderiv ℝ I.g y = innerSL ℝ (-I.K y) := by
  have hg : fderiv ℝ I.g y = innerSL ℝ (gradient I.g y) := by
    ext u
    rw [innerSL_apply_apply]
    unfold gradient
    rw [InnerProductSpace.toDual_symm_apply]
  have hK : gradient I.g y = -I.K y := by rw [I.K_eq y hy, neg_neg]
  rw [hg, hK]

/-- Derivative vector of the pair term `1_{a<b} g(x_a - x_b)` in the position `x_i`. -/
noncomputable def pairW (I : Interaction) {k : ℕ} (z : Fin k → Phase) (i a b : Fin k) : Pos :=
  if a < b then (if a = i then -I.K ((z i).1 - (z b).1) else 0)
    + (if b = i then I.K ((z a).1 - (z i).1) else 0) else 0

/-- Splitting of the pair derivative vector into its two indicator parts. -/
theorem pairW_split (I : Interaction) {k : ℕ} (z : Fin k → Phase) (i a b : Fin k) :
    pairW I z i a b = (if a = i then (if i < b then -I.K ((z i).1 - (z b).1) else 0) else 0)
      + (if b = i then (if a < i then I.K ((z a).1 - (z i).1) else 0) else 0) := by
  unfold pairW
  by_cases ha : a = i <;> by_cases hb : b = i <;> subst_vars <;> simp_all [lt_irrefl]

/-- The pair derivative vectors sum to minus the force on particle `i`. -/
theorem pairW_sum (I : Interaction) {k : ℕ} (z : Fin k → Phase) (i : Fin k)
    (hne : ∀ j, j ≠ i → (z i).1 - (z j).1 ∉ I.geom.periods) :
    ∑ a, ∑ b, pairW I z i a b = -∑ j ∈ Finset.univ.erase i, I.K ((z i).1 - (z j).1) := by
  simp only [pairW_split, Finset.sum_add_distrib]
  have t1 : (∑ a, ∑ b, if a = i then (if i < b then -I.K ((z i).1 - (z b).1) else 0) else 0)
      = ∑ b, if i < b then -I.K ((z i).1 - (z b).1) else 0 := by
    rw [Finset.sum_comm]
    simp
  have t2 : (∑ a, ∑ b, if b = i then (if a < i then I.K ((z a).1 - (z i).1) else 0) else 0)
      = ∑ a, if a < i then -I.K ((z i).1 - (z a).1) else 0 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a < i
    · have hai : a ≠ i := ne_of_lt ha
      have hK : I.K ((z a).1 - (z i).1) = -I.K ((z i).1 - (z a).1) := by
        rw [← neg_sub, K_neg I (hne a hai)]
      simp [ha, hK]
    · simp [ha]
  rw [t1, t2]
  have key : ∀ j, (if i < j then -I.K ((z i).1 - (z j).1) else 0)
      + (if j < i then -I.K ((z i).1 - (z j).1) else 0)
      = if j = i then 0 else -I.K ((z i).1 - (z j).1) := by
    intro j
    rcases lt_trichotomy i j with h | h | h
    · have hji : j ≠ i := h.ne'
      simp [h, hji, not_lt.mpr h.le]
    · subst h; simp
    · have hij : j ≠ i := h.ne
      simp [h, hij, not_lt.mpr h.le]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => key j)]
  have hs : ∑ j, (if j = i then (0 : Pos) else -I.K ((z i).1 - (z j).1))
      = ∑ j ∈ Finset.univ.erase i, -I.K ((z i).1 - (z j).1) := by
    rw [← Finset.sum_erase Finset.univ (f := fun j => if j = i then (0 : Pos) else -I.K ((z i).1 - (z j).1)) (a := i) (by simp)]
    exact Finset.sum_congr rfl (fun j hj => by simp [Finset.ne_of_mem_erase hj])
  rw [hs, Finset.sum_neg_distrib]


/-- `g` is Fréchet differentiable off the periods. -/
theorem g_hasFDerivAt (I : Interaction) {y : Pos} (hy : y ∉ I.geom.periods) :
    HasFDerivAt I.g (fderiv ℝ I.g y) y :=
  ((I.g_smooth.contDiffAt ((VPFPChaos.Oddness.periods_isClosed I).isOpen_compl.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt

/-- Derivative in `x_i` of one pair term of `H_k`. -/
theorem pair_hasFDerivAt (I : Interaction) {k : ℕ} (z : Fin k → Phase) (i a b : Fin k)
    (hne : ∀ j, j ≠ i → (z i).1 - (z j).1 ∉ I.geom.periods) :
    HasFDerivAt (fun x : Pos => if a < b then
        I.g ((Function.update z i (x, (z i).2) a).1 - (Function.update z i (x, (z i).2) b).1) else 0)
      (innerSL ℝ (pairW I z i a b)) (z i).1 := by
  by_cases hab : a < b
  · by_cases hai : a = i
    · have hbi : b ≠ i := fun h => (ne_of_lt hab) (hai.trans h.symm)
      have hnle : ¬ b ≤ i := not_le.mpr (hai ▸ hab)
      have hfun : (fun x : Pos => if a < b then
          I.g ((Function.update z i (x, (z i).2) a).1 - (Function.update z i (x, (z i).2) b).1) else 0)
          = fun x => I.g (x - (z b).1) := by
        funext x
        simp [Function.update_apply, hab, hai, hbi, hnle]
      rw [hfun]
      have hw : pairW I z i a b = -I.K ((z i).1 - (z b).1) := by
        unfold pairW; simp [hab, hai, hbi, hnle]
      have h1 := (g_hasFDerivAt I (hne b hbi)).comp (z i).1 ((hasFDerivAt_id (z i).1).sub_const (z b).1)
      refine h1.congr_fderiv ?_
      rw [hw, fderiv_g_eq I (hne b hbi)]
      ext u
      simp
    · by_cases hbi : b = i
      · have hnle : ¬ i ≤ a := not_le.mpr (hbi ▸ hab)
        have hfun : (fun x : Pos => if a < b then
            I.g ((Function.update z i (x, (z i).2) a).1 - (Function.update z i (x, (z i).2) b).1) else 0)
            = fun x => I.g ((z a).1 - x) := by
          funext x
          simp [Function.update_apply, hab, hai, hbi, hnle]
        rw [hfun]
        have hy : (z a).1 - (z i).1 ∉ I.geom.periods := by
          rw [← neg_sub]; exact VPFPChaos.Oddness.neg_not_mem_periods I (hne a hai)
        have hw : pairW I z i a b = I.K ((z a).1 - (z i).1) := by
          unfold pairW; simp [hab, hai, hbi, hnle]
        have h1 := (g_hasFDerivAt I hy).comp (z i).1 ((hasFDerivAt_id (z i).1).const_sub (z a).1)
        refine h1.congr_fderiv ?_
        rw [hw, fderiv_g_eq I hy]
        ext u
        simp
      · have hfun : (fun x : Pos => if a < b then
            I.g ((Function.update z i (x, (z i).2) a).1 - (Function.update z i (x, (z i).2) b).1) else 0)
            = fun _ => I.g ((z a).1 - (z b).1) := by
          funext x
          simp [Function.update_apply, hab, hai, hbi]
        have hw : pairW I z i a b = 0 := by
          unfold pairW; simp [hab, hai, hbi]
        rw [hfun, hw, map_zero]
        exact hasFDerivAt_const _ _
  · have hfun : (fun x : Pos => if a < b then
        I.g ((Function.update z i (x, (z i).2) a).1 - (Function.update z i (x, (z i).2) b).1) else 0)
        = fun _ => (0 : ℝ) := by
      funext x; simp [hab]
    have hw : pairW I z i a b = 0 := by unfold pairW; simp [hab]
    rw [hfun, hw, map_zero]
    exact hasFDerivAt_const _ _


-- from c26_W4.lean

/-- Row bound from the third component of `GoodConf`, for `k ≤ N` particles. -/
theorem row_of_goodConf (I : Interaction) (A : ℝ) (N : ℕ) [NeZero N] {k : ℕ} (hkN : k ≤ N)
    (z : Fin k → Phase)
    (h3 : ∀ i : Fin k, (N : ℝ)⁻¹ * ∑ j : Fin k, Qf N (rd I.geom (z i).1 (z j).1) < A) (i : Fin k) :
    ∑ j ∈ Finset.univ.erase i, (if Rr N ≤ rd I.geom (z i).1 (z j).1 then Uij I.geom N (z i).1 (z j).1 else 0)
      ≤ 1 + A := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hQi := h3 i
  have hsum : ∑ j ∈ Finset.univ.erase i, (Qf N (rd I.geom (z i).1 (z j).1) + 1) / N
      = (∑ j ∈ Finset.univ.erase i, Qf N (rd I.geom (z i).1 (z j).1)) / N +
        ((Finset.univ.erase i).card : ℝ) / N := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, add_div]
    simp
  have hsub : ∑ j ∈ Finset.univ.erase i, Qf N (rd I.geom (z i).1 (z j).1) ≤
      ∑ j, Qf N (rd I.geom (z i).1 (z j).1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun j _ _ => Qf_nonneg N _)
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    have h := Finset.card_erase_le (s := (Finset.univ : Finset (Fin k))) (a := i)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast (le_trans h hkN)
  have hdiv : (∑ j, Qf N (rd I.geom (z i).1 (z j).1)) / N < A := by
    rw [div_eq_inv_mul]; exact hQi
  have h1 : (∑ j ∈ Finset.univ.erase i, Qf N (rd I.geom (z i).1 (z j).1)) / N ≤
      (∑ j, Qf N (rd I.geom (z i).1 (z j).1)) / N := by gcongr
  have h2 : ((Finset.univ.erase i).card : ℝ) / N ≤ 1 := by
    rw [div_le_one hNpos]; exact hcard
  calc ∑ j ∈ Finset.univ.erase i, (if Rr N ≤ rd I.geom (z i).1 (z j).1 then Uij I.geom N (z i).1 (z j).1 else 0)
      ≤ ∑ j ∈ Finset.univ.erase i, (Qf N (rd I.geom (z i).1 (z j).1) + 1) / N :=
        Finset.sum_le_sum fun j _ => Uij_le_term N I.geom _ _
    _ = (∑ j ∈ Finset.univ.erase i, Qf N (rd I.geom (z i).1 (z j).1)) / N +
        ((Finset.univ.erase i).card : ℝ) / N := hsum
    _ ≤ 1 + A := by linarith

/-- The gradient of `c ‖x‖²` is `2c x`. -/
theorem gradient_mul_norm_sq (c : ℝ) (x : Pos) :
    gradient (fun y : Pos => c * ‖y‖ ^ 2) x = (2 * c) • x := by
  have hd : fderiv ℝ (fun y : Pos => c * ‖y‖ ^ 2) x = innerSL ℝ ((2 * c) • x) := by
    rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul c).fderiv]
    ext u
    simp [innerSL_apply_apply]
    ring
  unfold gradient
  rw [hd]
  apply (InnerProductSpace.toDual ℝ Pos).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext u
  rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- Inner product with a gradient is the directional derivative. -/
theorem inner_gradient_eq (f : Pos → ℝ) (x v : Pos) :
    inner ℝ v (gradient f x) = fderiv ℝ f x v := by
  unfold gradient
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]


-- from c26_W5.lean

/-- Derivative of the spatial weight `omegaW`. -/
theorem omegaW_hasFDerivAt (x : Pos) :
    HasFDerivAt omegaW ((omegaW x / Real.sqrt (1 + ‖x‖ ^ 2)) • innerSL ℝ x) x := by
  have hs : HasFDerivAt (fun y : Pos => 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have hpos : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have hq := hs.sqrt hpos
  have he := hq.exp
  unfold omegaW
  refine he.congr_fderiv ?_
  ext u
  have hsq : Real.sqrt (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  simp [innerSL_apply_apply]
  field_simp

/-- Bound on the directional derivative of `omegaW`. -/
theorem omegaW_bound (x u : Pos) :
    |(omegaW x / Real.sqrt (1 + ‖x‖ ^ 2)) * inner ℝ x u| ≤ omegaW x * ‖u‖ := by
  have hs : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hω : 0 < omegaW x := Real.exp_pos _
  have hcs : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
    apply Real.le_sqrt_of_sq_le; nlinarith
  have hin : |inner ℝ x u| ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
  have h2 : |inner ℝ x u| ≤ Real.sqrt (1 + ‖x‖ ^ 2) * ‖u‖ :=
    le_trans hin (mul_le_mul_of_nonneg_right hcs (norm_nonneg u))
  have h3 := mul_le_mul_of_nonneg_left h2 hω.le
  rw [abs_mul, abs_div, abs_of_pos hω, abs_of_pos hs, div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith [h3]


/-- Derivative of `omegaW` times a constant. -/
theorem omegaW_mul_const_hasFDerivAt (x : Pos) (P : ℝ) :
    HasFDerivAt (fun y : Pos => omegaW y * P)
      (P • ((omegaW x / Real.sqrt (1 + ‖x‖ ^ 2)) • innerSL ℝ x)) x :=
  (omegaW_hasFDerivAt x).mul_const P

/-- Bound on the directional derivative of `omegaW` times a constant. -/
theorem omegaW_mul_const_bound (x u : Pos) (P : ℝ) (hP : 0 ≤ P) :
    |P * ((omegaW x / Real.sqrt (1 + ‖x‖ ^ 2)) * inner ℝ x u)| ≤ omegaW x * P * ‖u‖ := by
  rw [abs_mul, abs_of_nonneg hP]
  have h := omegaW_bound x u
  calc P * |(omegaW x / Real.sqrt (1 + ‖x‖ ^ 2)) * inner ℝ x u|
      ≤ P * (omegaW x * ‖u‖) := mul_le_mul_of_nonneg_left h hP
    _ = omegaW x * P * ‖u‖ := by ring

/-- Product of the spatial weights after moving one particle. -/
theorem prod_update_fst {k : ℕ} (z : Fin k → Phase) (i : Fin k) (y : Pos) :
    ∏ j, omegaW ((Function.update z i (y, (z i).2) j).1)
      = omegaW y * ∏ j ∈ Finset.univ.erase i, omegaW ((z j).1) := by
  have h := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
    (fun j => omegaW ((Function.update z i (y, (z i).2) j).1)) (Finset.mem_univ i)
  have he : ∏ j ∈ Finset.univ.erase i, omegaW ((Function.update z i (y, (z i).2) j).1)
      = ∏ j ∈ Finset.univ.erase i, omegaW ((z j).1) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← h, he]
  simp only [Function.update_self]

/-- `omegaFac` is differentiable in the position of particle `i`, with a bound by `omegaFac`. -/
theorem omegaFac_hasFDerivAt (G : Geometry) {k : ℕ} (hk : 0 < k) (z : Fin k → Phase) (i : Fin k) :
    ∃ D : Pos →L[ℝ] ℝ, HasFDerivAt (fun y : Pos => omegaFac G hk (Function.update z i (y, (z i).2)))
      D (z i).1 ∧ ∀ u : Pos, |D u| ≤ omegaFac G hk z * ‖u‖ := by
  have hωpos : ∀ y : Pos, 0 < omegaW y := fun y => Real.exp_pos _
  by_cases hG : G = .whole
  · by_cases hi : i = ⟨0, hk⟩
    · have hfun : (fun y : Pos => omegaFac G hk (Function.update z i (y, (z i).2)))
          = omegaW := by
        funext y
        simp [omegaFac, hG, hi]
      have hz : omegaFac G hk z = omegaW (z i).1 := by simp [omegaFac, hG, hi]
      refine ⟨(omegaW (z i).1 / Real.sqrt (1 + ‖(z i).1‖ ^ 2)) • innerSL ℝ (z i).1, ?_, ?_⟩
      · rw [hfun]
        exact omegaW_hasFDerivAt _
      · intro u
        rw [hz]
        simpa [innerSL_apply_apply] using omegaW_bound _ u
    · have hfun : (fun y : Pos => omegaFac G hk (Function.update z i (y, (z i).2)))
          = fun _ => omegaW (z ⟨0, hk⟩).1 := by
        funext y
        simp [omegaFac, hG, Function.update_apply, Ne.symm hi]
      refine ⟨0, ?_, ?_⟩
      · rw [hfun]; exact hasFDerivAt_const _ _
      · intro u
        have hpos : 0 ≤ omegaFac G hk z := by
          unfold omegaFac; rw [if_pos hG]; exact (hωpos _).le
        show |(0 : ℝ)| ≤ _
        rw [abs_zero]
        exact mul_nonneg hpos (norm_nonneg u)
  · have hprod : ∀ y : Pos, omegaFac G hk (Function.update z i (y, (z i).2))
        = omegaW y * ∏ j ∈ Finset.univ.erase i, omegaW ((z j).1) := by
      intro y
      unfold omegaFac
      rw [if_neg hG]
      exact prod_update_fst z i y
    have hz : omegaFac G hk z = omegaW (z i).1 * ∏ j ∈ Finset.univ.erase i, omegaW ((z j).1) := by
      have := hprod (z i).1
      simp only [Prod.mk.eta, Function.update_eq_self] at this
      exact this
    have hfun : (fun y : Pos => omegaFac G hk (Function.update z i (y, (z i).2)))
        = fun y => omegaW y * ∏ j ∈ Finset.univ.erase i, omegaW ((z j).1) := funext hprod
    have hP0 : 0 ≤ ∏ j ∈ Finset.univ.erase i, omegaW ((z j).1) :=
      Finset.prod_nonneg fun j _ => (hωpos _).le
    refine ⟨(∏ j ∈ Finset.univ.erase i, omegaW ((z j).1)) •
      ((omegaW (z i).1 / Real.sqrt (1 + ‖(z i).1‖ ^ 2)) • innerSL ℝ (z i).1), ?_, ?_⟩
    · rw [hfun]
      exact omegaW_mul_const_hasFDerivAt (z i).1 _
    · intro u
      rw [hz]
      have h := omegaW_mul_const_bound (z i).1 u _ hP0
      simpa [innerSL_apply_apply, mul_comm, mul_left_comm, mul_assoc] using h


/-- Positions are unchanged by a velocity update. -/
theorem fst_update_eq {k : ℕ} (z : Fin k → Phase) (i : Fin k) (x w w' : Pos) (a : Fin k) :
    (Function.update z i (x, w) a).1 = (Function.update z i (x, w') a).1 := by
  by_cases h : a = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Velocities of particles other than `i` are unchanged by `update`. -/
theorem snd_update_eq {k : ℕ} (z : Fin k → Phase) (i : Fin k) (x w : Pos) (a : Fin k) (h : a ≠ i) :
    (Function.update z i (x, w) a).2 = (z a).2 := by
  simp [Function.update_of_ne h]

/-- `H_k` with particle `i` moved: the velocity part is `‖w‖²` plus a term independent of `w`. -/
theorem Hk_update_sub (I : Interaction) (N : ℕ) {k : ℕ} (z : Fin k → Phase) (i : Fin k) (x w : Pos) :
    Hk I N (Function.update z i (x, w)) - ‖w‖ ^ 2
      = Hk I N (Function.update z i (x, (z i).2)) - ‖(z i).2‖ ^ 2 := by
  unfold Hk
  have hsq : ∀ w' : Pos, ∑ a, ‖(Function.update z i (x, w') a).2‖ ^ 2
      = ‖w'‖ ^ 2 + ∑ a ∈ Finset.univ.erase i, ‖(z a).2‖ ^ 2 := by
    intro w'
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun a ha => by
        rw [snd_update_eq z i x w' a (Finset.ne_of_mem_erase ha)]
  have hpair : ∀ w' : Pos, ∑ a, ∑ b, (if a < b then I.g ((Function.update z i (x, w') a).1
      - (Function.update z i (x, w') b).1) else 0)
      = ∑ a, ∑ b, (if a < b then I.g ((Function.update z i (x, (z i).2) a).1
      - (Function.update z i (x, (z i).2) b).1) else 0) := by
    intro w'
    simp only [fst_update_eq z i x w' ((z i).2)]
  rw [hsq w, hsq (z i).2, hpair w]
  ring

/-- The `x_i`-derivative of the pair sum in `H_k`. -/
theorem pairSum_hasFDerivAt (I : Interaction) {k : ℕ} (z : Fin k → Phase) (i : Fin k)
    (hne : ∀ j, j ≠ i → (z i).1 - (z j).1 ∉ I.geom.periods) :
    HasFDerivAt (fun y : Pos => ∑ a, ∑ b, (if a < b then I.g ((Function.update z i (y, (z i).2) a).1
      - (Function.update z i (y, (z i).2) b).1) else 0))
      (innerSL ℝ (-∑ j ∈ Finset.univ.erase i, I.K ((z i).1 - (z j).1))) (z i).1 := by
  have h := HasFDerivAt.sum (u := Finset.univ) (fun a _ =>
    HasFDerivAt.sum (u := Finset.univ) (fun b _ => pair_hasFDerivAt I z i a b hne))
  convert h using 1
  · funext y
    simp [Finset.sum_apply]
  · rw [← pairW_sum I z i hne]
    simp only [map_sum]

/-- The `x_i`-derivative of `H_k` is `-2 · intForce_i`. -/
theorem Hk_hasFDerivAt (I : Interaction) (N : ℕ) {k : ℕ} (z : Fin k → Phase) (i : Fin k)
    (hne : ∀ j, j ≠ i → (z i).1 - (z j).1 ∉ I.geom.periods) :
    HasFDerivAt (fun y : Pos => Hk I N (Function.update z i (y, (z i).2)))
      (innerSL ℝ ((-2 : ℝ) • intForce I N z i)) (z i).1 := by
  have hs : ∀ y : Pos, ∀ a, (Function.update z i (y, (z i).2) a).2 = (z a).2 := by
    intro y a
    by_cases h : a = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hfun : (fun y : Pos => Hk I N (Function.update z i (y, (z i).2)))
      = fun y => (∑ a, ‖(z a).2‖ ^ 2) + 2 / (N : ℝ) * ∑ a, ∑ b, (if a < b then I.g
          ((Function.update z i (y, (z i).2) a).1 - (Function.update z i (y, (z i).2) b).1) else 0) := by
    funext y
    unfold Hk
    simp only [hs y]
  rw [hfun]
  have hH := ((pairSum_hasFDerivAt I z i hne).const_mul (2 / (N : ℝ))).const_add
    (∑ a, ‖(z a).2‖ ^ 2)
  refine hH.congr_fderiv ?_
  unfold intForce
  have hsc : (-2 : ℝ) • ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, I.K ((z i).1 - (z j).1))
      = (2 / (N : ℝ)) • (-∑ j ∈ Finset.univ.erase i, I.K ((z i).1 - (z j).1)) := by
    module
  rw [hsc, map_smul]

/-- Gradient of `C exp(c‖x‖²)`. -/
theorem gaussC_hasFDerivAt (C c : ℝ) (w : Pos) :
    HasFDerivAt (fun x : Pos => C * Real.exp (c * ‖x‖ ^ 2))
      ((C * Real.exp (c * ‖w‖ ^ 2)) • (c • (2 • innerSL ℝ w))) w := by
  refine ((gauss_hasFDerivAt c w).const_mul C).congr_fderiv ?_
  exact smul_smul _ _ _

/-- Gradient of `C exp(c‖x‖²)`. -/
theorem gaussC_gradient (C c : ℝ) (w : Pos) :
    gradient (fun x : Pos => C * Real.exp (c * ‖x‖ ^ 2)) w
      = (C * Real.exp (c * ‖w‖ ^ 2) * (2 * c)) • w := by
  have hd : fderiv ℝ (fun x : Pos => C * Real.exp (c * ‖x‖ ^ 2)) w
      = innerSL ℝ ((C * Real.exp (c * ‖w‖ ^ 2) * (2 * c)) • w) := by
    rw [(gaussC_hasFDerivAt C c w).fderiv]
    ext u
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
    ring
  unfold gradient
  rw [hd]
  apply (InnerProductSpace.toDual ℝ Pos).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext u
  rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- Second derivative of `C exp(c‖x‖²)` in directions `b, b`. -/
theorem gaussC_fderiv_fderiv (C c : ℝ) (v b : Pos) :
    fderiv ℝ (fderiv ℝ (fun x : Pos => C * Real.exp (c * ‖x‖ ^ 2))) v b b
      = C * Real.exp (c * ‖v‖ ^ 2) * (2 * c * inner ℝ b b + 4 * c ^ 2 * (inner ℝ v b) ^ 2) := by
  have hL : HasFDerivAt (fun w : Pos => c • (2 • innerSL ℝ w)) (c • (2 • innerSL ℝ)) v :=
    (c • (2 • innerSL ℝ)).hasFDerivAt
  have h : HasFDerivAt (fun w : Pos => (C * Real.exp (c * ‖w‖ ^ 2)) • (c • (2 • innerSL ℝ w))) _ v :=
    (gaussC_hasFDerivAt C c v).smul hL
  have hfd : fderiv ℝ (fun x : Pos => C * Real.exp (c * ‖x‖ ^ 2))
      = fun w => (C * Real.exp (c * ‖w‖ ^ 2)) • (c • (2 • innerSL ℝ w)) :=
    funext fun w => (gaussC_hasFDerivAt C c w).fderiv
  rw [hfd, h.fderiv]
  simp [ContinuousLinearMap.smulRight_apply]
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  ring

/-- Laplacian of `C exp(c‖x‖²)`. -/
theorem gaussC_lap (C c : ℝ) (v : Pos) :
    Laplacian.laplacian (fun x : Pos => C * Real.exp (c * ‖x‖ ^ 2)) v
      = C * Real.exp (c * ‖v‖ ^ 2) * (6 * c + 4 * c ^ 2 * ‖v‖ ^ 2) := by
  rw [VPFPChaos.Oddness.lap_eq_sum_basis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [gaussC_fderiv_fderiv]
  have h1 : ∑ i : Fin 3, inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) = 3 := by
    simp [real_inner_self_eq_norm_sq]
  have h2 : ∑ i : Fin 3, (inner ℝ v (EuclideanSpace.basisFun (Fin 3) ℝ i)) ^ 2 = ‖v‖ ^ 2 := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner v v
    simp only [real_inner_comm, real_inner_self_eq_norm_sq] at this
    simpa [sq] using this
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
  ring

/-- Gradient of `a + c‖x‖²`. -/
theorem gradient_const_add_mul_norm_sq (a c : ℝ) (x : Pos) :
    gradient (fun y : Pos => a + c * ‖y‖ ^ 2) x = (2 * c) • x := by
  have hd : fderiv ℝ (fun y : Pos => a + c * ‖y‖ ^ 2) x = innerSL ℝ ((2 * c) • x) := by
    rw [((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul c)).const_add a).fderiv]
    ext u
    simp [innerSL_apply_apply]
    ring
  unfold gradient
  rw [hd]
  apply (InnerProductSpace.toDual ℝ Pos).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext u
  rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- `omegaFac` depends only on the positions. -/
theorem omegaFac_update_fst (G : Geometry) {k : ℕ} (hk : 0 < k) (z : Fin k → Phase) (i : Fin k)
    (x w w' : Pos) : omegaFac G hk (Function.update z i (x, w)) = omegaFac G hk (Function.update z i (x, w')) := by
  unfold omegaFac
  split_ifs
  · rw [fst_update_eq z i x w w' ⟨0, hk⟩]
  · exact Finset.prod_congr rfl fun j _ => by rw [fst_update_eq z i x w w' j]

/-- The weight restricted to the `v_i`-slice: `w = C · exp(lam ‖u‖²)`. -/
theorem wk_update_v (I : Interaction) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ)
    (z : Fin k → Phase) (i : Fin k) (x u : Pos) :
    wk I N hk l0 κ t (Function.update z i (x, u))
      = (omegaFac I.geom hk (Function.update z i (x, (z i).2))
          * Real.exp (lam l0 κ t * (Hk I N (Function.update z i (x, (z i).2)) - ‖(z i).2‖ ^ 2)))
        * Real.exp (lam l0 κ t * ‖u‖ ^ 2) := by
  have hH := Hk_update_sub I N z i x u
  have hexp : Real.exp (lam l0 κ t * Hk I N (Function.update z i (x, u)))
      = Real.exp (lam l0 κ t * (Hk I N (Function.update z i (x, (z i).2)) - ‖(z i).2‖ ^ 2))
        * Real.exp (lam l0 κ t * ‖u‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    have h' : Hk I N (Function.update z i (x, u))
        = (Hk I N (Function.update z i (x, (z i).2)) - ‖(z i).2‖ ^ 2) + ‖u‖ ^ 2 := by linarith
    rw [h']
    ring
  unfold wk
  rw [omegaFac_update_fst I.geom hk z i x u (z i).2, hexp]
  ring

/-- Time derivative of `wk`: `∂_t wk = -κ λ H_k wk`. -/
theorem wk_time_fderiv (I : Interaction) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ)
    (z : Fin k → Phase) :
    fderiv ℝ (fun r => wk I N hk l0 κ r z) t 1
      = -(κ * lam l0 κ t) * Hk I N z * wk I N hk l0 κ t z := by
  have hlam : HasDerivAt (fun r => lam l0 κ r) (-(κ * lam l0 κ t)) t := by
    unfold lam
    have h1 : HasDerivAt (fun r : ℝ => -κ * r) (-κ) t := by
      simpa using (hasDerivAt_id t).const_mul (-κ)
    have h2 := (h1.exp).const_mul l0
    convert h2 using 1
    ring
  have hf := (((hlam.mul_const (Hk I N z)).exp).const_mul (omegaFac I.geom hk z))
  unfold wk
  rw [fderiv_apply_one_eq_deriv, hf.deriv]
  ring

/-- The per-particle part of the bracket for `wk`, divided by `wk`. -/
theorem particle_term (I : Interaction) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ)
    (z : Fin k → Phase) (i : Fin k)
    (hne : ∀ j, j ≠ i → (z i).1 - (z j).1 ∉ I.geom.periods)
    (D : Pos →L[ℝ] ℝ)
    (hD : HasFDerivAt (fun y : Pos => omegaFac I.geom hk (Function.update z i (y, (z i).2))) D (z i).1)
    (hF : 0 < omegaFac I.geom hk z) :
    (inner ℝ (z i).2 (gradient (fun y : Pos => wk I N hk l0 κ t (Function.update z i (y, (z i).2))) (z i).1)
      + inner ℝ (intForce I N z i)
          (gradient (fun u : Pos => wk I N hk l0 κ t (Function.update z i ((z i).1, u))) (z i).2)
      + I.σ * Laplacian.laplacian (fun u : Pos => wk I N hk l0 κ t (Function.update z i ((z i).1, u)))
          (z i).2) / wk I N hk l0 κ t z
      = D (z i).2 / omegaFac I.geom hk z
        + I.σ * (6 * lam l0 κ t + 4 * (lam l0 κ t) ^ 2 * ‖(z i).2‖ ^ 2) := by
  have hupd : Function.update z i ((z i).1, (z i).2) = z := by simp
  have hslice : ∀ u : Pos, wk I N hk l0 κ t (Function.update z i ((z i).1, u))
      = (omegaFac I.geom hk z * Real.exp (lam l0 κ t * (Hk I N z - ‖(z i).2‖ ^ 2)))
        * Real.exp (lam l0 κ t * ‖u‖ ^ 2) := by
    intro u
    rw [wk_update_v, hupd]
  have hfunV : (fun u : Pos => wk I N hk l0 κ t (Function.update z i ((z i).1, u)))
      = fun u => (omegaFac I.geom hk z * Real.exp (lam l0 κ t * (Hk I N z - ‖(z i).2‖ ^ 2)))
        * Real.exp (lam l0 κ t * ‖u‖ ^ 2) := funext hslice
  have hwz : wk I N hk l0 κ t z
      = (omegaFac I.geom hk z * Real.exp (lam l0 κ t * (Hk I N z - ‖(z i).2‖ ^ 2)))
        * Real.exp (lam l0 κ t * ‖(z i).2‖ ^ 2) := by
    have := hslice (z i).2
    rw [hupd] at this
    exact this
  have hgradV : gradient (fun u : Pos => wk I N hk l0 κ t (Function.update z i ((z i).1, u))) (z i).2
      = ((omegaFac I.geom hk z * Real.exp (lam l0 κ t * (Hk I N z - ‖(z i).2‖ ^ 2)))
          * Real.exp (lam l0 κ t * ‖(z i).2‖ ^ 2) * (2 * lam l0 κ t)) • (z i).2 := by
    rw [hfunV]
    exact gaussC_gradient _ _ _
  have hlapV : Laplacian.laplacian (fun u : Pos => wk I N hk l0 κ t (Function.update z i ((z i).1, u)))
      (z i).2
      = (omegaFac I.geom hk z * Real.exp (lam l0 κ t * (Hk I N z - ‖(z i).2‖ ^ 2)))
          * Real.exp (lam l0 κ t * ‖(z i).2‖ ^ 2) * (6 * lam l0 κ t + 4 * (lam l0 κ t) ^ 2 * ‖(z i).2‖ ^ 2) := by
    rw [hfunV]
    exact gaussC_lap _ _ _
  have hE := ((Hk_hasFDerivAt I N z i hne).const_mul (lam l0 κ t)).exp
  have hprod : HasFDerivAt (fun y : Pos => omegaFac I.geom hk (Function.update z i (y, (z i).2))
      * Real.exp (lam l0 κ t * Hk I N (Function.update z i (y, (z i).2)))) _ (z i).1 := hD.mul hE
  have hxpart : inner ℝ (z i).2
      (gradient (fun y : Pos => wk I N hk l0 κ t (Function.update z i (y, (z i).2))) (z i).1)
      = fderiv ℝ (fun y : Pos => omegaFac I.geom hk (Function.update z i (y, (z i).2))
          * Real.exp (lam l0 κ t * Hk I N (Function.update z i (y, (z i).2)))) (z i).1 (z i).2 := by
    rw [inner_gradient_eq]
    rfl
  have hFRe : omegaFac I.geom hk z * Real.exp (lam l0 κ t * (Hk I N z - ‖(z i).2‖ ^ 2))
      * Real.exp (lam l0 κ t * ‖(z i).2‖ ^ 2) = omegaFac I.geom hk z * Real.exp (lam l0 κ t * Hk I N z) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hF0 : omegaFac I.geom hk z ≠ 0 := hF.ne'
  have hE0 : Real.exp (lam l0 κ t * Hk I N z) ≠ 0 := (Real.exp_pos _).ne'
  rw [hxpart, hprod.fderiv, hgradV, hlapV, real_inner_smul_right, hwz, hupd]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_smul_left, hFRe]
  field_simp
  ring

/-- Moving particle `i` to `(y, v)` keeps the `ρ`-separation when the old one holds and `y` is `ρ`-far from the others. -/
theorem upd_rd_ok (G : Geometry) (ρ : ℝ) {k : ℕ} (z : Fin k → Phase) (i : Fin k)
    (hρ : ∀ a b, a ≠ b → ρ ≤ rd G (z a).1 (z b).1) (y v : Pos)
    (hy : ∀ j, j ≠ i → ρ ≤ rd G y (z j).1 ∧ ρ ≤ rd G (z j).1 y) :
    ∀ a b, a ≠ b → ρ ≤ rd G (Function.update z i (y, v) a).1 (Function.update z i (y, v) b).1 := by
  intro a b hab
  by_cases ha : a = i
  · have hbi : b ≠ i := fun h => hab (ha.trans h.symm)
    simp only [ha, Function.update_self, Function.update_of_ne hbi]
    exact (hy b hbi).1
  · by_cases hb : b = i
    · simp only [hb, Function.update_self, Function.update_of_ne ha]
      exact (hy a ha).2
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb]
      exact hρ a b hab

/-- For `y` near `x_i` the `ρ`-separation persists, so the weight agrees with `wk` near `x_i`. -/
theorem ev_upd (G : Geometry) (ρ : ℝ) {k : ℕ} (z : Fin k → Phase) (i : Fin k)
    (hρlt : ∀ a b, a ≠ b → ρ < rd G (z a).1 (z b).1) (v : Pos) :
    ∀ᶠ y in 𝓝 (z i).1, ∀ a b, a ≠ b →
      ρ ≤ rd G (Function.update z i (y, v) a).1 (Function.update z i (y, v) b).1 := by
  have hev : ∀ j : Fin k, ∀ᶠ y in 𝓝 (z i).1, j ≠ i → ρ ≤ rd G y (z j).1 ∧ ρ ≤ rd G (z j).1 y := by
    intro j
    by_cases hj : j = i
    · exact Filter.Eventually.of_forall fun y h => absurd hj h
    · have hlt1 : ρ < rd G (z i).1 (z j).1 := hρlt i j (Ne.symm hj)
      have hlt2 : ρ < rd G (z j).1 (z i).1 := hρlt j i hj
      have c1 : Continuous fun y : Pos => rd G y (z j).1 :=
        (Metric.continuous_infDist_pt _).comp (continuous_id.sub continuous_const)
      have c2 : Continuous fun y : Pos => rd G (z j).1 y :=
        (Metric.continuous_infDist_pt _).comp (continuous_const.sub continuous_id)
      have e1 := (c1.tendsto (z i).1).eventually (lt_mem_nhds hlt1)
      have e2 := (c2.tendsto (z i).1).eventually (lt_mem_nhds hlt2)
      filter_upwards [e1, e2] with y h1 h2 _
      exact ⟨h1.le, h2.le⟩
  filter_upwards [Filter.eventually_all.2 hev] with y hy
  exact upd_rd_ok G ρ z i (fun a b hab => (hρlt a b hab).le) y v
    (fun j hj => hy j hj)

/-- Non-periodicity of `x - y` when the `ρ`-separation holds with `ρ > 0`. -/
theorem sep_not_mem (G : Geometry) {ρ : ℝ} (hρ : 0 < ρ) {x y : Pos} (h : ρ < rd G x y) :
    x - y ∉ G.periods := by
  intro hm
  have h0 := Metric.infDist_zero_of_mem hm
  unfold rd at h
  linarith

/-- `‖∇_v log(C exp(λ‖v‖²))‖² = 4λ²‖v‖²`. -/
theorem log_grad_sq (C lam' : ℝ) (hC : 0 < C) (v : Pos) :
    ‖gradient (fun u : Pos => Real.log (C * Real.exp (lam' * ‖u‖ ^ 2))) v‖ ^ 2
      = 4 * lam' ^ 2 * ‖v‖ ^ 2 := by
  have hfun : (fun u : Pos => Real.log (C * Real.exp (lam' * ‖u‖ ^ 2)))
      = fun u => Real.log C + lam' * ‖u‖ ^ 2 := by
    funext u
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [hfun, gradient_const_add_mul_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The `wk`-bracket is bounded by the right-hand side of `weight_bracket_bound`. -/
theorem wk_bracket_core (I : Interaction) (N : ℕ) {k : ℕ} (hk : 0 < k) (Cs l0 κ t : ℝ)
    (z : Fin k → Phase) (hnm : ∀ i j, i ≠ j → (z i).1 - (z j).1 ∉ I.geom.periods) :
    (fderiv ℝ (fun r : ℝ => wk I N hk l0 κ r z) t 1 + ∑ i : Fin k,
        (inner ℝ (z i).2 (gradient (fun y : Pos => wk I N hk l0 κ t (Function.update z i (y, (z i).2))) (z i).1)
          + inner ℝ (intForce I N z i)
              (gradient (fun u : Pos => wk I N hk l0 κ t (Function.update z i ((z i).1, u))) (z i).2)
          + I.σ * Laplacian.laplacian (fun u : Pos => wk I N hk l0 κ t (Function.update z i ((z i).1, u)))
              (z i).2)) / wk I N hk l0 κ t z
      + (256 / 2) * ∑ i : Fin k,
          ‖gradient (fun u : Pos => Real.log (wk I N hk l0 κ t (Function.update z i ((z i).1, u)))) (z i).2‖ ^ 2
      - 256 * Wk I.geom N k Cs z
      ≤ -(κ * lam l0 κ t) * Hk I N z + (6 * I.σ * lam l0 κ t) * k
        + (4 * I.σ * lam l0 κ t ^ 2 + 2 * 256 * lam l0 κ t ^ 2) * ∑ i, ‖(z i).2‖ ^ 2
        + ∑ i, ‖(z i).2‖ - 256 * Wk I.geom N k Cs z := by
  have hF : ∀ i : Fin k, 0 < omegaFac I.geom hk z := fun _ => omegaFac_pos I.geom hk z
  have hWpos : 0 < wk I N hk l0 κ t z := by
    unfold wk; exact mul_pos (omegaFac_pos I.geom hk z) (Real.exp_pos _)
  have hW0 : wk I N hk l0 κ t z ≠ 0 := hWpos.ne'
  choose D hD hDb using fun i : Fin k => omegaFac_hasFDerivAt I.geom hk z i
  have hpt : ∀ i : Fin k,
      (inner ℝ (z i).2 (gradient (fun y : Pos => wk I N hk l0 κ t (Function.update z i (y, (z i).2))) (z i).1)
        + inner ℝ (intForce I N z i)
            (gradient (fun u : Pos => wk I N hk l0 κ t (Function.update z i ((z i).1, u))) (z i).2)
        + I.σ * Laplacian.laplacian (fun u : Pos => wk I N hk l0 κ t (Function.update z i ((z i).1, u)))
            (z i).2) / wk I N hk l0 κ t z
      = D i (z i).2 / omegaFac I.geom hk z
        + I.σ * (6 * lam l0 κ t + 4 * (lam l0 κ t) ^ 2 * ‖(z i).2‖ ^ 2) :=
    fun i => particle_term I N hk l0 κ t z i (fun j hj => hnm i j (Ne.symm hj)) (D i) (hD i) (hF i)
  have hupd : ∀ i : Fin k, Function.update z i ((z i).1, (z i).2) = z := fun i => by simp
  have hslice : ∀ i : Fin k, ∀ u : Pos, wk I N hk l0 κ t (Function.update z i ((z i).1, u))
      = (omegaFac I.geom hk z * Real.exp (lam l0 κ t * (Hk I N z - ‖(z i).2‖ ^ 2)))
        * Real.exp (lam l0 κ t * ‖u‖ ^ 2) := by
    intro i u
    rw [wk_update_v, hupd i]
  have hCpos : ∀ i : Fin k, 0 < omegaFac I.geom hk z * Real.exp (lam l0 κ t * (Hk I N z - ‖(z i).2‖ ^ 2)) :=
    fun i => mul_pos (omegaFac_pos I.geom hk z) (Real.exp_pos _)
  have hlogsq : ∀ i : Fin k,
      ‖gradient (fun u : Pos => Real.log (wk I N hk l0 κ t (Function.update z i ((z i).1, u)))) (z i).2‖ ^ 2
        = 4 * (lam l0 κ t) ^ 2 * ‖(z i).2‖ ^ 2 := by
    intro i
    have hfun : (fun u : Pos => Real.log (wk I N hk l0 κ t (Function.update z i ((z i).1, u))))
        = fun u => Real.log ((omegaFac I.geom hk z * Real.exp (lam l0 κ t * (Hk I N z - ‖(z i).2‖ ^ 2))) *
            Real.exp (lam l0 κ t * ‖u‖ ^ 2)) := by
      funext u
      rw [hslice i u]
    rw [hfun]
    exact log_grad_sq _ _ (hCpos i) _
  have hdiv : ∀ i : Fin k, D i (z i).2 / omegaFac I.geom hk z ≤ ‖(z i).2‖ := by
    intro i
    have h1 := le_trans (le_abs_self _) (hDb i (z i).2)
    rw [div_le_iff₀ (hF i)]
    linarith [mul_comm (omegaFac I.geom hk z) ‖(z i).2‖]
  have htime : fderiv ℝ (fun r : ℝ => wk I N hk l0 κ r z) t 1 / wk I N hk l0 κ t z
      = -(κ * lam l0 κ t) * Hk I N z := by
    rw [wk_time_fderiv]
    field_simp
  rw [add_div, Finset.sum_div, htime]
  have hsum1 : ∑ i : Fin k, (inner ℝ (z i).2 (gradient (fun y : Pos => wk I N hk l0 κ t (Function.update z i (y, (z i).2))) (z i).1)
        + inner ℝ (intForce I N z i)
            (gradient (fun u : Pos => wk I N hk l0 κ t (Function.update z i ((z i).1, u))) (z i).2)
        + I.σ * Laplacian.laplacian (fun u : Pos => wk I N hk l0 κ t (Function.update z i ((z i).1, u)))
            (z i).2) / wk I N hk l0 κ t z
      = ∑ i : Fin k, (D i (z i).2 / omegaFac I.geom hk z
        + I.σ * (6 * lam l0 κ t + 4 * (lam l0 κ t) ^ 2 * ‖(z i).2‖ ^ 2)) :=
    Finset.sum_congr rfl fun i _ => hpt i
  rw [hsum1]
  have hlogs : (256 / 2 : ℝ) * ∑ i : Fin k,
      ‖gradient (fun u : Pos => Real.log (wk I N hk l0 κ t (Function.update z i ((z i).1, u)))) (z i).2‖ ^ 2
      = 512 * (lam l0 κ t) ^ 2 * ∑ i, ‖(z i).2‖ ^ 2 := by
    simp only [hlogsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsumD : ∑ i : Fin k, D i (z i).2 / omegaFac I.geom hk z ≤ ∑ i, ‖(z i).2‖ :=
    Finset.sum_le_sum fun i _ => hdiv i
  have hsumσ : ∑ i : Fin k, I.σ * (6 * lam l0 κ t + 4 * (lam l0 κ t) ^ 2 * ‖(z i).2‖ ^ 2)
      = (6 * I.σ * lam l0 κ t) * k + 4 * I.σ * (lam l0 κ t) ^ 2 * ∑ i, ‖(z i).2‖ ^ 2 := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [Finset.sum_add_distrib, hsumσ, hlogs]
  linarith [hsumD]

/-- The bracket of `energy_inequality` for the weight `w_k` on good configurations. -/
theorem wReg_bracket_le (I : Interaction) (A Cs l0 κ : ℝ)
    (hl0 : 0 < l0) (h2c : 2 * I.c * l0 ≤ 1) (hκ : (4 * I.σ + 2 * 256) * l0 + 1 ≤ κ) (hCs : 2 * I.c * κ * l0 ≤ 256 * Cs) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ {k : ℕ} (hk : 0 < k), k ≤ N →
      ∀ (gt : Pos → ℝ), ContDiff ℝ (⊤ : ℕ∞) gt →
      (∀ x, rStarE N I.ε / 2 ≤ Metric.infDist x I.geom.periods → gt x = I.g x) →
      ∀ (t : ℝ), 0 ≤ t → t ≤ Real.log 2 / κ → ∀ (z : Fin k → Phase), GoodConf I A N z →
        (fderiv ℝ (fun r : ℝ => wReg I.geom gt N hk l0 κ r z) t 1 + (∑ i : Fin k,
            (inner ℝ (z i).2 (gradient (fun x => wReg I.geom gt N hk l0 κ t (Function.update z i (x, (z i).2))) (z i).1)
            + inner ℝ (intForce I N z i) (gradient (fun v => wReg I.geom gt N hk l0 κ t (Function.update z i ((z i).1, v))) (z i).2)
            + I.σ * Laplacian.laplacian (fun v => wReg I.geom gt N hk l0 κ t (Function.update z i ((z i).1, v))) (z i).2)))
              / wReg I.geom gt N hk l0 κ t z
          + (256 / 2) * ∑ i : Fin k,
              ‖gradient (fun v => Real.log (wReg I.geom gt N hk l0 κ t (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
          - 256 * Wk I.geom N k Cs z ≤ Cb * k := by
  obtain ⟨Cb, hCb0, hCb⟩ := weight_bracket_bound I A Cs l0 κ hl0 h2c hκ hCs
  refine ⟨Cb, hCb0, ?_⟩
  intro N _ hN2 k hk hkN gt hgt hgtI t ht0 htκ z hG
  obtain ⟨hG1, hG2, hG3⟩ := hG
  have hrpos : 0 < rStarE N I.ε := rStarE_pos N hN2 I.ε
  set ρ : ℝ := rStarE N I.ε / 2 with hρdef
  have hρpos : 0 < ρ := by rw [hρdef]; linarith
  have hρlt : ∀ a b, a ≠ b → ρ < rd I.geom (z a).1 (z b).1 := fun a b hab => by
    have := hG1 a b hab
    rw [hρdef]
    linarith
  have hnm : ∀ i j, i ≠ j → (z i).1 - (z j).1 ∉ I.geom.periods :=
    fun i j hij => sep_not_mem I.geom hρpos (hρlt i j hij)
  have hWr : ∀ r : ℝ, wReg I.geom gt N hk l0 κ r z = wk I N hk l0 κ r z :=
    fun r => wReg_eq I hgtI N hk l0 κ r (fun a b hab => (hρlt a b hab).le)
  have hWk_pt : ∀ (i : Fin k) (v : Pos), wReg I.geom gt N hk l0 κ t (Function.update z i ((z i).1, v))
      = wk I N hk l0 κ t (Function.update z i ((z i).1, v)) := fun i v =>
    wReg_eq I hgtI N hk l0 κ t (upd_rd_ok I.geom ρ z i (fun a b hab => (hρlt a b hab).le) (z i).1 v
      (fun j hj => ⟨(hρlt i j (Ne.symm hj)).le, (hρlt j i hj).le⟩))
  have hgx : ∀ i : Fin k, gradient (fun y : Pos => wReg I.geom gt N hk l0 κ t (Function.update z i (y, (z i).2)))
      (z i).1 = gradient (fun y : Pos => wk I N hk l0 κ t (Function.update z i (y, (z i).2))) (z i).1 := by
    intro i
    have hev : (fun y : Pos => wReg I.geom gt N hk l0 κ t (Function.update z i (y, (z i).2)))
        =ᶠ[𝓝 (z i).1] (fun y : Pos => wk I N hk l0 κ t (Function.update z i (y, (z i).2))) := by
      filter_upwards [ev_upd I.geom ρ z i hρlt (z i).2] with y hy
      exact wReg_eq I hgtI N hk l0 κ t hy
    unfold gradient
    rw [hev.fderiv_eq]
  simp only [hWr, hWk_pt, hgx]
  exact (wk_bracket_core I N hk Cs l0 κ t z hnm).trans
    (hCb N hk hkN t ht0 htκ z hG1 (fun i => row_of_goodConf I A N hkN z hG3 i) hG2)

end VPFPChaos.Hierarchy
