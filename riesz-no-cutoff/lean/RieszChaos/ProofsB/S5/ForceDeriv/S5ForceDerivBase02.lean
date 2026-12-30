module
public import RieszChaos.ProofsB.S1.RadiusDeriv
public import RieszChaos.ProofsB.S1.Scale
public import RieszChaos.ProofsB.S4.S4Faa
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.S1.CurlExplicit
public import RieszChaos.ProofsB.S1.Results
public import RieszChaos.ProofsB.S4.S4S1First
public import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.InnerProductSpace.LinearMap

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase01

/-!
# Recovered auxiliary estimates for the scaled force derivative layer

Compiled auxiliary development recovered from the exhausted S5 higher-order
force member (`smy3c5f10/m1`: `TestScalar3.lean` and `TestForce.lean`):
derivative bounds for `predictionRadius`, `predictionQGamma`,
`predictionQAlpha`, `predictionQL`, the weighted `WB` calculus, the explicit
formula `predictionQ_eq_explicit`, and the kernel/cross-product identities.
It is copied with provenance and mechanical deprecation renames only.
-/

@[expose] public section
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma contDiffAt_predScalar (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (s : ℝ) (hs : 0 ≤ s) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (predScalar row N lval) s := by
  set θ2 := predictionTheta row N lval ^ 2
  have hnum : 0 < θ2 + s := by
    have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
    positivity
  have hden : 0 < 1 + s := by linarith
  have hu_pos : 0 < (θ2 + s) / (1 + s) := div_pos hnum hden
  have hlin1 : ContDiffAt ℝ n (fun r : ℝ => θ2 + r) s := contDiffAt_const.add contDiffAt_id
  have hlin2 : ContDiffAt ℝ n (fun r : ℝ => 1 + r) s := contDiffAt_const.add contDiffAt_id
  have hq : ContDiffAt ℝ n (fun r : ℝ => (θ2 + r) / (1 + r)) s :=
    hlin1.div hlin2 hden.ne'
  have hpow : ContDiffAt ℝ n
      (fun r : ℝ => ((θ2 + r) / (1 + r)) ^ (-(predictionP row) / 2)) s :=
    hq.rpow_const_of_ne hu_pos.ne'
  have hmul : ContDiffAt ℝ n
      (fun r : ℝ => lval * (((θ2 + r) / (1 + r)) ^ (-(predictionP row) / 2))) s :=
    contDiffAt_const.mul hpow
  change ContDiffAt ℝ n (fun r : ℝ =>
    lval * (((predictionTheta row N lval ^ 2 + r) / (1 + r)) ^ (-(predictionP row) / 2))) s
  exact hmul

lemma norm_iteratedFDeriv_id_eq_zero_of_two_le {k : ℕ} (hk : 2 ≤ k) (W : Pos) :
    ‖iteratedFDeriv ℝ k (id : Pos → Pos) W‖ = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := (id : Pos → Pos)) (x := W) (n := n)]
  have hconst : fderiv ℝ (id : Pos → Pos) = fun _ : Pos => ContinuousLinearMap.id ℝ Pos := by
    funext x; exact fderiv_id
  rw [hconst]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [congrFun (iteratedFDeriv_succ_const (𝕜 := ℝ) m (ContinuousLinearMap.id ℝ Pos)) W]
  simp

lemma norm_iteratedFDeriv_norm_sq_le (k : ℕ) (W : Pos) :
    ‖iteratedFDeriv ℝ k (fun W : Pos => ‖W‖ ^ 2) W‖ ≤
      (if k = 0 then ‖W‖ ^ 2 else if k = 1 then 2 * ‖W‖ else if k = 2 then 2 else 0) := by
  have hfun : (fun y : Pos => (innerSL ℝ y) y) = fun y : Pos => ‖y‖ ^ 2 := by
    funext y
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hbil := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_le_one
    (𝕜 := ℝ) (innerSL ℝ) (f := (id : Pos → Pos)) (g := (id : Pos → Pos))
    contDiff_id contDiff_id W (N := (k : WithTop ℕ∞)) (n := k) le_rfl
    (norm_innerSL_le (𝕜 := ℝ) (E := Pos))
  have hbil' : ‖iteratedFDeriv ℝ k (fun y : Pos => ‖y‖ ^ 2) W‖ ≤
      (∑ i ∈ Finset.range (k + 1), ((Nat.choose k i : ℕ) : ℝ) *
        ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
        ‖iteratedFDeriv ℝ (k - i) (id : Pos → Pos) W‖) := by
    simpa [hfun] using hbil
  have hnorm_id0 : ∀ x : Pos, ‖iteratedFDeriv ℝ 0 (id : Pos → Pos) x‖ = ‖x‖ := by
    intro x; simp [norm_iteratedFDeriv_zero]
  have hnorm_id1 : ∀ x : Pos, ‖iteratedFDeriv ℝ 1 (id : Pos → Pos) x‖ = 1 := by
    intro x
    rw [norm_iteratedFDeriv_one, fderiv_id]
    simp
  have hnorm_idge2 : ∀ j : ℕ, 2 ≤ j → ∀ x : Pos,
      ‖iteratedFDeriv ℝ j (id : Pos → Pos) x‖ = 0 :=
    fun j hj x => norm_iteratedFDeriv_id_eq_zero_of_two_le hj x
  rcases k with _ | _ | _ | k
  · simp only [ite_true, mul_one, Nat.choose_zero_right, Nat.cast_one]
    simp [Finset.sum_range_one, pow_two]
  · have hsum : (∑ i ∈ Finset.range (1 + 1), ((Nat.choose 1 i : ℕ) : ℝ) *
        ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
        ‖iteratedFDeriv ℝ (1 - i) (id : Pos → Pos) W‖) = 2 * ‖W‖ := by
      simp [Finset.sum_range_succ, hnorm_id0, hnorm_id1]
      ring
    rw [ite_eq_right (by norm_num), ite_eq_left rfl]
    simpa [hsum] using hbil'
  · have hsum : (∑ i ∈ Finset.range (2 + 1), ((Nat.choose 2 i : ℕ) : ℝ) *
        ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
        ‖iteratedFDeriv ℝ (2 - i) (id : Pos → Pos) W‖) = 2 := by
      simp [Finset.sum_range_succ, hnorm_id0, hnorm_id1, hnorm_idge2 2 (by norm_num) W]
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
    simpa [hsum] using hbil'
  · have hsum : (∑ i ∈ Finset.range ((k + 3) + 1), ((Nat.choose (k+3) i : ℕ) : ℝ) *
        ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
        ‖iteratedFDeriv ℝ ((k + 3) - i) (id : Pos → Pos) W‖) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      by_cases hi2 : 2 ≤ i
      · rw [hnorm_idge2 i hi2 W]; ring
      · have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · have : 2 ≤ (k + 3) - 0 := by omega
          rw [hnorm_idge2 (k+3-0) this W]; ring
        · have : 2 ≤ (k + 3) - 1 := by omega
          rw [hnorm_idge2 (k+3-1) this W]; ring
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    simpa [hsum] using hbil'

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma predictionRadius_iteratedFDeriv_le (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Pos,
      ‖iteratedFDeriv ℝ m (predictionRadius row N lval) W‖ ≤
        C * predictionRadius row N lval W *
          (predictionRho row N lval W) ^ (-(m : ℝ)) := by
  intro m
  choose Cg hCg0 hCg using fun j =>
    iteratedDeriv_predScalar_bound row hd hN hl hlh j
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hθ1 : predictionTheta row N lval ≤ 1 := predictionTheta_le_one_s1 hd hN hl hlh
  rcases m with _ | m
  · refine ⟨1, by norm_num, ?_⟩
    intro W
    rw [norm_iteratedFDeriv_zero]
    have hρ0 : (predictionRho row N lval W) ^ (-((0 : ℕ) : ℝ)) = 1 := by norm_num
    rw [hρ0, mul_one, one_mul]
    rw [Real.norm_eq_abs, abs_of_pos (predictionRadius_pos row hN hl W)]
  · -- total order `M = m + 1`
    let M : ℕ := m + 1
    let Cmax : ℝ := ∑ j ∈ Finset.range (M + 1), Cg j
    have hCmax0 : 0 ≤ Cmax := by
      refine Finset.sum_nonneg ?_
      intro j _
      exact hCg0 j
    have hCg_le : ∀ j ≤ M, Cg j ≤ Cmax := by
      intro j hj
      have hmem : j ∈ Finset.range (M + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      exact Finset.single_le_sum (fun i _ => hCg0 i) hmem
    let Cfin : ℝ := (Fintype.card (OrderedFinpartition M) : ℝ) * (Cmax * (2 : ℝ) ^ M)
    have hCfin0 : 0 ≤ Cfin := by
      have hcard : (0 : ℝ) ≤ (Fintype.card (OrderedFinpartition M) : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ M := by positivity
      exact mul_nonneg hcard (mul_nonneg hCmax0 h2)
    refine ⟨Cfin, hCfin0, ?_⟩
    intro W
    set s : ℝ := ‖W‖ ^ 2 with hsdef
    set θ2 : ℝ := predictionTheta row N lval ^ 2 with hθ2def
    have hs0 : 0 ≤ s := by positivity
    have hθ2le : θ2 ≤ 1 := by
      have hθ2sq : predictionTheta row N lval ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (predictionTheta row N lval)]
      simpa [θ2] using hθ2sq
    have hbasepos : 0 < θ2 + s := by
      have : 0 < θ2 := by simpa [θ2] using pow_pos hθpos 2
      linarith
    have hBpos : 0 < predScalar row N lval s := predScalar_pos row hN hl s hs0
    have hρposW : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθpos
    -- the composition identity and its Faà di Bruno expansion
    have hcomp := iteratedFDeriv_comp (𝕜 := ℝ) (n := (M : WithTop ℕ∞))
      (g := predScalar row N lval) (f := fun W : Pos => ‖W‖ ^ 2) (x := W)
      (contDiffAt_predScalar row hd hN hl hlh s hs0)
      ((contDiff_norm_sq ℝ (n := (M : WithTop ℕ∞))).contDiffAt)
      (i := M) le_rfl
    have hfun_eq : (predScalar row N lval) ∘ (fun W : Pos => ‖W‖ ^ 2) =
        predictionRadius row N lval := by
      funext W
      exact (predictionRadius_eq_predScalar row hN hl W).symm
    rw [hfun_eq] at hcomp
    rw [hcomp]
    set q := ftaylorSeries ℝ (predScalar row N lval) s
    set p := ftaylorSeries ℝ (fun W : Pos => ‖W‖ ^ 2) W
    change ‖FormalMultilinearSeries.taylorComp q p M‖ ≤
      Cfin * predictionRadius row N lval W * (predictionRho row N lval W) ^ (-(M : ℝ))
    rw [FormalMultilinearSeries.taylorComp]
    -- scalar / inner derivative bounds
    have hq_bound : ∀ j : ℕ, j ≤ M →
        ‖q j‖ ≤ Cg j * predScalar row N lval s * (θ2 + s) ^ (-(j : ℝ)) := by
      intro j hj
      change ‖iteratedFDeriv ℝ j (predScalar row N lval) s‖ ≤ _
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      have hscalar := hCg j s hs0
      refine hscalar.trans ?_
      have hpowne : (θ2 + s) ^ j ≠ 0 := pow_ne_zero j (by positivity)
      rw [div_eq_mul_inv, ← Real.rpow_natCast (θ2 + s) j,
        ← Real.rpow_neg (by positivity) (j : ℝ)]
    have hinner_prod : ∀ part : OrderedFinpartition M,
        (∏ i : Fin part.length, ‖p (part.partSize i)‖) ≤
          (2 : ℝ) ^ part.length * (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2) := by
      intro part
      have hfactor : ∀ i : Fin part.length,
          ‖p (part.partSize i)‖ ≤
            2 * (θ2 + s) ^ ((2 - (part.partSize i : ℝ)) / 2) := by
        intro i
        change ‖iteratedFDeriv ℝ (part.partSize i) (fun W : Pos => ‖W‖ ^ 2) W‖ ≤ _
        have hkpos : 0 < part.partSize i := part.partSize_pos i
        have hbound := norm_iteratedFDeriv_norm_sq_le (part.partSize i) W
        by_cases h1 : part.partSize i = 1
        · have hb : ‖iteratedFDeriv ℝ (part.partSize i) (fun W : Pos => ‖W‖ ^ 2) W‖ ≤
              2 * ‖W‖ := by
            simpa [h1] using hbound
          have hWle : ‖W‖ ≤ (θ2 + s) ^ (1 / 2 : ℝ) := by
            have hWsq : ‖W‖ ^ 2 ≤ θ2 + s := by
              simp only [s]
              have : 0 ≤ θ2 := by positivity
              linarith
            have hsqrt := Real.sqrt_le_sqrt hWsq
            have h1 : Real.sqrt (‖W‖ ^ 2) = ‖W‖ := Real.sqrt_sq (norm_nonneg W)
            have h2 : Real.sqrt (θ2 + s) = (θ2 + s) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
            rwa [h1, h2] at hsqrt
          calc ‖iteratedFDeriv ℝ (part.partSize i) (fun W : Pos => ‖W‖ ^ 2) W‖
              ≤ 2 * ‖W‖ := hb
            _ ≤ 2 * (θ2 + s) ^ (1 / 2 : ℝ) := by gcongr
            _ = 2 * (θ2 + s) ^ ((2 - (part.partSize i : ℝ)) / 2) := by
                rw [h1]; norm_num
        · by_cases h2 : part.partSize i = 2
          · have hb : ‖iteratedFDeriv ℝ (part.partSize i) (fun W : Pos => ‖W‖ ^ 2) W‖ ≤ 2 := by
              simpa [h2] using hbound
            have hrhs : 2 * (θ2 + s) ^ ((2 - (part.partSize i : ℝ)) / 2) = 2 := by
              rw [h2]; norm_num
            rw [hrhs]
            exact hb
          · have h3 : 3 ≤ part.partSize i := by omega
            have hb : ‖iteratedFDeriv ℝ (part.partSize i) (fun W : Pos => ‖W‖ ^ 2) W‖ ≤ 0 := by
              have hne1 : part.partSize i ≠ 1 := h1
              have hne2 : part.partSize i ≠ 2 := h2
              have hne0 : part.partSize i ≠ 0 := Nat.pos_iff_ne_zero.mp hkpos
              simpa [hne0, hne1, hne2] using hbound
            exact le_trans hb (by positivity)
      have hsum_e : (∑ i : Fin part.length, ((2 - (part.partSize i : ℝ)) / 2)) =
          (part.length : ℝ) - (M : ℝ) / 2 := by
        calc (∑ i : Fin part.length, ((2 - (part.partSize i : ℝ)) / 2))
            = ∑ i : Fin part.length, ((1 : ℝ) - (part.partSize i : ℝ) / 2) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              ring
          _ = (∑ _i : Fin part.length, (1 : ℝ)) -
                ∑ i : Fin part.length, (part.partSize i : ℝ) / 2 := by
              rw [Finset.sum_sub_distrib]
          _ = (part.length : ℝ) -
                (∑ i : Fin part.length, (part.partSize i : ℝ)) / 2 := by
              rw [Finset.sum_div]
              simp
          _ = (part.length : ℝ) - (M : ℝ) / 2 := by
              have hsum := orderedFinpartition_sum_partSize part
              have hcast : ∑ i : Fin part.length, ((part.partSize i : ℕ) : ℝ) = (M : ℝ) := by
                exact_mod_cast hsum
              rw [hcast]
      calc (∏ i : Fin part.length, ‖p (part.partSize i)‖)
          ≤ ∏ i : Fin part.length, (2 * (θ2 + s) ^ ((2 - (part.partSize i : ℝ)) / 2)) := by
            refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) ?_
            intro i _
            exact hfactor i
        _ = (2 : ℝ) ^ part.length *
              (θ2 + s) ^ (∑ i : Fin part.length, ((2 - (part.partSize i : ℝ)) / 2)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 1
            exact (Real.rpow_sum_of_pos (by positivity : 0 < θ2 + s)
              (fun i : Fin part.length => (2 - (part.partSize i : ℝ)) / 2) Finset.univ).symm
        _ = (2 : ℝ) ^ part.length * (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2) := by
            rw [hsum_e]
    have hpow_le_rho : (θ2 + s) ^ (-(M : ℝ) / 2) ≤
        (predictionRho row N lval W) ^ (-(M : ℝ)) := by
      have hRpos : 0 < (θ2 + s) / (1 + s) := div_pos hbasepos (by linarith)
      have hρeq : predictionRho row N lval W = ((θ2 + s) / (1 + s)) ^ (1 / 2 : ℝ) := by
        simp only [predictionRho, Real.sqrt_eq_rpow]
        rw [hθ2def, hsdef]
      rw [hρeq]
      have hmul : (((θ2 + s) / (1 + s)) ^ (1 / 2 : ℝ)) ^ (-(M : ℝ)) =
          ((θ2 + s) / (1 + s)) ^ ((1 / 2 : ℝ) * -(M : ℝ)) := by
        rw [← Real.rpow_mul (le_of_lt hRpos)]
      rw [hmul]
      have hexp : (1 / 2 : ℝ) * -(M : ℝ) = -(M : ℝ) / 2 := by ring
      rw [hexp]
      have hle : (θ2 + s) / (1 + s) ≤ θ2 + s := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + s)]
        nlinarith [hs0]
      have hneg : -(M : ℝ) / 2 ≤ 0 := by
        have : (0 : ℝ) ≤ M := by positivity
        linarith
      exact Real.rpow_le_rpow_of_nonpos hRpos hle hneg
    have hterm : ∀ part : OrderedFinpartition M,
        ‖q.compAlongOrderedFinpartition p part‖ ≤
          (Cmax * (2 : ℝ) ^ M) * (predScalar row N lval s * (θ2 + s) ^ (-(M : ℝ) / 2)) := by
      intro part
      have hnorm := part.norm_compAlongOrderedFinpartition_le
        (q part.length) (fun i => p (part.partSize i))
      have hjle : part.length ≤ M := part.length_le
      have hlen1 : 1 ≤ part.length := part.length_pos (by omega)
      have hq := hq_bound part.length hjle
      have hp := hinner_prod part
      have hCg_nn : 0 ≤ Cg part.length := hCg0 part.length
      have hCmax_le : Cg part.length ≤ Cmax := hCg_le part.length hjle
      have h2pow_le : (2 : ℝ) ^ part.length ≤ (2 : ℝ) ^ M :=
        pow_le_pow_right₀ (by norm_num) hjle
      have hpow_nonneg : 0 ≤ (θ2 + s) ^ (-(part.length : ℝ)) :=
        Real.rpow_nonneg (by positivity) _
      have hB_nonneg : 0 ≤ predScalar row N lval s := hBpos.le
      have hfinalpow_nonneg : 0 ≤ (θ2 + s) ^ (-(M : ℝ) / 2) :=
        Real.rpow_nonneg (by positivity) _
      calc ‖q.compAlongOrderedFinpartition p part‖
          ≤ ‖q part.length‖ * ∏ i : Fin part.length, ‖p (part.partSize i)‖ := hnorm
        _ ≤ (Cg part.length * predScalar row N lval s * (θ2 + s) ^ (-(part.length : ℝ))) *
              ((2 : ℝ) ^ part.length * (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2)) := by
            refine mul_le_mul hq hp (by positivity) ?_
            exact mul_nonneg (mul_nonneg hCg_nn hB_nonneg) hpow_nonneg
        _ = Cg part.length * (2 : ℝ) ^ part.length * predScalar row N lval s *
              ((θ2 + s) ^ (-(part.length : ℝ)) *
                (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2)) := by ring
        _ = Cg part.length * (2 : ℝ) ^ part.length * predScalar row N lval s *
              (θ2 + s) ^ (-(M : ℝ) / 2) := by
            congr 1
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < θ2 + s)]
            congr 1
            ring
        _ ≤ Cmax * (2 : ℝ) ^ M * predScalar row N lval s *
              (θ2 + s) ^ (-(M : ℝ) / 2) := by
            have h1 : Cg part.length * (2 : ℝ) ^ part.length ≤
                Cmax * (2 : ℝ) ^ M := by
              exact mul_le_mul hCmax_le h2pow_le (by positivity) (by positivity)
            have h2 : 0 ≤ predScalar row N lval s * (θ2 + s) ^ (-(M : ℝ) / 2) :=
              mul_nonneg hB_nonneg hfinalpow_nonneg
            calc Cg part.length * (2 : ℝ) ^ part.length * predScalar row N lval s *
                  (θ2 + s) ^ (-(M : ℝ) / 2)
                = (Cg part.length * (2 : ℝ) ^ part.length) *
                    (predScalar row N lval s * (θ2 + s) ^ (-(M : ℝ) / 2)) := by ring
              _ ≤ (Cmax * (2 : ℝ) ^ M) *
                    (predScalar row N lval s * (θ2 + s) ^ (-(M : ℝ) / 2)) :=
                  mul_le_mul_of_nonneg_right h1 h2
              _ = Cmax * (2 : ℝ) ^ M * predScalar row N lval s *
                    (θ2 + s) ^ (-(M : ℝ) / 2) := by ring
        _ = Cmax * (2 : ℝ) ^ M *
              (predScalar row N lval s * (θ2 + s) ^ (-(M : ℝ) / 2)) := by ring
    calc ‖∑ part : OrderedFinpartition M, q.compAlongOrderedFinpartition p part‖
        ≤ ∑ part : OrderedFinpartition M,
            ‖q.compAlongOrderedFinpartition p part‖ := norm_sum_le _ _
      _ ≤ ∑ part : OrderedFinpartition M,
            (Cmax * (2 : ℝ) ^ M) *
              (predScalar row N lval s * (θ2 + s) ^ (-(M : ℝ) / 2)) :=
            Finset.sum_le_sum (fun part _ => hterm part)
      _ = (Fintype.card (OrderedFinpartition M) : ℝ) *
            ((Cmax * (2 : ℝ) ^ M) *
              (predScalar row N lval s * (θ2 + s) ^ (-(M : ℝ) / 2))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = Cfin * (predScalar row N lval s * (θ2 + s) ^ (-(M : ℝ) / 2)) := by
            simp [Cfin]
            ring
      _ ≤ Cfin * (predictionRadius row N lval W *
            (predictionRho row N lval W) ^ (-(M : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hCfin0
            rw [← predictionRadius_eq_predScalar row hN hl W]
            refine mul_le_mul_of_nonneg_left hpow_le_rho
              (predictionRadius_pos row hN hl W).le
      _ = Cfin * predictionRadius row N lval W *
            (predictionRho row N lval W) ^ (-(M : ℝ)) := by ring

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


noncomputable def wscale (h : ℝ) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ Pos Pos).prod ((h : ℝ) • ContinuousLinearMap.snd ℝ Pos Pos)

noncomputable def wunscale (h : ℝ) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ Pos Pos).prod ((h⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ Pos Pos)

@[simp] lemma wscale_apply (h : ℝ) (p : Phase) : wscale h p = (p.1, h • p.2) := rfl

@[simp] lemma wunscale_apply (h : ℝ) (p : Phase) : wunscale h p = (p.1, h⁻¹ • p.2) := rfl

lemma wscale_fst (h : ℝ) (p : Phase) : (wscale h p).1 = p.1 := rfl
lemma wunscale_fst (h : ℝ) (p : Phase) : (wunscale h p).1 = p.1 := rfl


end RieszChaos
