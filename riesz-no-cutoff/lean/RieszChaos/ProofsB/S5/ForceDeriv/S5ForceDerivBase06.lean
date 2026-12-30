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

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase05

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

lemma WB.norm_fst {p : Phase} {B h : ℝ} {α : ℝ} (hα : 0 < α)
    (hp : p.1 ≠ 0) (hh : 0 < h) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hBY : B ≤ ‖p.1‖) (hY2B : ‖p.1‖ ≤ 2 * B) :
    WB p B h (-1) (fun q : Phase => ‖q.1‖) := by
  choose Cn hCn0 hCn using norm_pos_iteratedFDeriv_le
  let C : ℕ → ℝ := fun k => if k = 0 then 2 * Cn 0 else Cn k
  have hC0 : ∀ k, 0 ≤ C k := by
    intro k; unfold C; split_ifs
    · exact mul_nonneg (by norm_num) (hCn0 0)
    · exact hCn0 k
  refine WB.of_fst (g := fun Y : Pos => ‖Y‖) (C := C) hp hh hB0 hB1
    contDiffOn_norm_UPos ?_ hC0
  intro k
  have hle := hCn k p.1 hp
  cases k with
  | zero =>
    simp only [C, ↓reduceIte]
    have hpow : B ^ (-(-1 : ℝ) - ((0 : ℕ) : ℝ)) = B := by norm_num
    rw [hpow]
    have h1 : ‖p.1‖ ^ ((1 : ℝ) - ((0 : ℕ) : ℝ)) = ‖p.1‖ := by norm_num
    rw [h1] at hle
    calc ‖iteratedFDeriv ℝ 0 (fun Y : Pos => ‖Y‖) p.1‖
        ≤ Cn 0 * ‖p.1‖ := hle
      _ ≤ Cn 0 * (2 * B) := mul_le_mul_of_nonneg_left hY2B (hCn0 0)
      _ = 2 * Cn 0 * B := by ring
  | succ k =>
    simp only [C, Nat.succ_ne_zero, ↓reduceIte]
    have hexpneg : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) ≤ 0 := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      linarith
    have hpowle : ‖p.1‖ ^ ((1 : ℝ) - ((k + 1 : ℕ) : ℝ)) ≤
        B ^ ((1 : ℝ) - ((k + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hB0 hBY hexpneg
    calc ‖iteratedFDeriv ℝ (k + 1) (fun Y : Pos => ‖Y‖) p.1‖
        ≤ Cn (k + 1) * ‖p.1‖ ^ ((1 : ℝ) - ((k + 1 : ℕ) : ℝ)) := hle
      _ ≤ Cn (k + 1) * B ^ ((1 : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hpowle (hCn0 _)
      _ = Cn (k + 1) * B ^ (-(-1 : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
          congr 1; congr 1; ring

lemma WB.kernel_fst {α : ℝ} (hα : 0 < α)
    {p : Phase} {B h : ℝ}
    (hp : p.1 ≠ 0) (hh : 0 < h) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hBY : B ≤ ‖p.1‖) :
    WB p B h α (fun q : Phase => rieszKernel α q.1) := by
  choose CK hCK0 hCK using rieszKernel_iteratedFDeriv_le α
  refine WB.of_fst (g := fun Y : Pos => rieszKernel α Y) (C := CK) hp hh hB0 hB1
    (contDiffOn_rieszKernel_UPos α) ?_ hCK0
  intro k
  have hle := hCK k p.1 hp
  have hexpneg : -α - (k : ℝ) ≤ 0 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    linarith
  have hpowle : ‖p.1‖ ^ (-α - (k : ℝ)) ≤ B ^ (-α - (k : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hB0 hBY hexpneg
  calc ‖iteratedFDeriv ℝ k (fun Y : Pos => rieszKernel α Y) p.1‖
      ≤ CK k * ‖p.1‖ ^ (-α - (k : ℝ)) := hle
    _ ≤ CK k * B ^ (-α - (k : ℝ)) := mul_le_mul_of_nonneg_left hpowle (hCK0 k)

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma predictionRadius_mul_rho_rpow_le (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (W : Pos) (k : ℕ) :
    predictionRadius row N lval W * (predictionRho row N lval W) ^ (-(k : ℝ)) ≤
      (signH row N) ^ k * (predictionRadius row N lval W) ^ (1 - (k : ℝ)) := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hρpos : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθpos
  have hρinv : (predictionRho row N lval W)⁻¹ ≤ signH row N / predictionRadius row N lval W := by
    have h := predictionRadius_div_predictionRho_le (row := row) hd hN hl hlh W
    have hBinv : 0 ≤ (predictionRadius row N lval W)⁻¹ := inv_nonneg.mpr hBpos.le
    calc (predictionRho row N lval W)⁻¹
        = (predictionRadius row N lval W / predictionRho row N lval W) *
            (predictionRadius row N lval W)⁻¹ := by
          field_simp [hBpos.ne', hρpos.ne']
      _ ≤ signH row N * (predictionRadius row N lval W)⁻¹ :=
          mul_le_mul_of_nonneg_right h hBinv
      _ = signH row N / predictionRadius row N lval W := by rw [div_eq_mul_inv]
  have hρpow : (predictionRho row N lval W) ^ (-(k : ℝ)) =
      ((predictionRho row N lval W)⁻¹) ^ k := by
    rw [Real.rpow_neg hρpos.le, Real.rpow_natCast, _root_.inv_pow]
  have hle1 : ((predictionRho row N lval W)⁻¹) ^ k ≤
      (signH row N / predictionRadius row N lval W) ^ k :=
    pow_le_pow_left₀ (inv_nonneg.mpr hρpos.le) hρinv k
  have hdivpow : (signH row N / predictionRadius row N lval W) ^ k =
      (signH row N) ^ k * ((predictionRadius row N lval W) ^ k)⁻¹ := by
    rw [div_pow, div_eq_mul_inv]
  have hBpow : predictionRadius row N lval W *
        ((predictionRadius row N lval W) ^ k)⁻¹ =
      (predictionRadius row N lval W) ^ (1 - (k : ℝ)) := by
    rw [show (1 : ℝ) - (k : ℝ) = 1 - (k : ℝ) by rfl]
    rw [Real.rpow_sub hBpos (1 : ℝ) (k : ℝ), Real.rpow_one, Real.rpow_natCast,
      div_eq_mul_inv]
  calc predictionRadius row N lval W * (predictionRho row N lval W) ^ (-(k : ℝ))
      = predictionRadius row N lval W * ((predictionRho row N lval W)⁻¹) ^ k := by rw [hρpow]
    _ ≤ predictionRadius row N lval W *
          (signH row N / predictionRadius row N lval W) ^ k := by
        exact mul_le_mul_of_nonneg_left hle1 hBpos.le
    _ = predictionRadius row N lval W *
          ((signH row N) ^ k * ((predictionRadius row N lval W) ^ k)⁻¹) := by
        rw [hdivpow]
    _ = (signH row N) ^ k *
          (predictionRadius row N lval W * ((predictionRadius row N lval W) ^ k)⁻¹) := by ring
    _ = (signH row N) ^ k * (predictionRadius row N lval W) ^ (1 - (k : ℝ)) := by
        rw [hBpow]

lemma WB.predictionRadius_snd (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) {p : Phase} (hp : p.1 ≠ 0) :
    WB p (predictionRadius row N lval p.2) (signH row N) (-1)
      (fun q : Phase => predictionRadius row N lval q.2) := by
  choose CR hCR0 hCR using predictionRadius_iteratedFDeriv_le row hd hN hl hlh
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  refine WB.of_snd_smooth (g := fun W : Pos => predictionRadius row N lval W)
    (C := CR) hp hh hB0 hB1
    (contDiff_predictionRadius row N lval (predictionTheta_pos row hN hl)) ?_ hCR0
  intro k
  have hbound := hCR k p.2
  have hstep : predictionRadius row N lval p.2 *
        (predictionRho row N lval p.2) ^ (-(k : ℝ)) ≤
      (signH row N) ^ k * (predictionRadius row N lval p.2) ^ (-(-1 : ℝ) - (k : ℝ)) := by
    have h := predictionRadius_mul_rho_rpow_le row hd hN hl hlh p.2 k
    have hexp : (1 : ℝ) - (k : ℝ) = -(-1 : ℝ) - (k : ℝ) := by ring
    rwa [hexp] at h
  calc ‖iteratedFDeriv ℝ k (fun W : Pos => predictionRadius row N lval W) p.2‖
      ≤ CR k * predictionRadius row N lval p.2 *
          (predictionRho row N lval p.2) ^ (-(k : ℝ)) := hbound
    _ = CR k * (predictionRadius row N lval p.2 *
          (predictionRho row N lval p.2) ^ (-(k : ℝ))) := by ring
    _ ≤ CR k * ((signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(-1 : ℝ) - (k : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hstep (hCR0 k)
    _ = CR k * (signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(-1 : ℝ) - (k : ℝ)) := by ring

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma norm_iteratedFDeriv_comp_norm_sq_rpow
    (g : ℝ → ℝ) (θ2 : ℝ) (hθ2pos : 0 < θ2) (κ : ℝ)
    (hgcd : ∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ (⊤ : ℕ∞) g s)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Pos) (Cg : ℝ),
      0 ≤ Cg →
      (∀ j : ℕ, j ≤ m →
        |iteratedDeriv j g (‖W‖ ^ 2)| ≤
          Cg * (1 + ‖W‖ ^ 2)⁻¹ * (θ2 + ‖W‖ ^ 2) ^ (-((j : ℝ) + κ))) →
      ‖iteratedFDeriv ℝ m (fun W : Pos => g (‖W‖ ^ 2)) W‖ ≤
        C * Cg * ((1 + ‖W‖ ^ 2)⁻¹ * (θ2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2 + κ))) := by
  rcases m with _ | m
  · refine ⟨1, by norm_num, ?_⟩
    intro W Cg hCg hbound
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h0 : |g (‖W‖ ^ 2)| ≤ Cg * (1 + ‖W‖ ^ 2)⁻¹ * (θ2 + ‖W‖ ^ 2) ^ (-κ) := by
      simpa [iteratedDeriv_zero] using hbound 0 (by omega)
    have hpow0 : (θ2 + ‖W‖ ^ 2) ^ (-κ) =
        (θ2 + ‖W‖ ^ 2) ^ (-(((0 : ℕ) : ℝ) / 2 + κ)) := by norm_num
    calc |g (‖W‖ ^ 2)|
        ≤ Cg * (1 + ‖W‖ ^ 2)⁻¹ * (θ2 + ‖W‖ ^ 2) ^ (-κ) := h0
      _ = 1 * Cg * ((1 + ‖W‖ ^ 2)⁻¹ * (θ2 + ‖W‖ ^ 2) ^ (-(((0 : ℕ) : ℝ) / 2 + κ))) := by
          rw [hpow0]; ring
  · -- m+1
    let M := m + 1
    let Cfin : ℝ := (Fintype.card (OrderedFinpartition M) : ℝ) * (2 : ℝ) ^ M
    have hCfin0 : 0 ≤ Cfin := by
      have : (0:ℝ) ≤ (Fintype.card (OrderedFinpartition M) : ℝ) := by positivity
      have h2 : (0:ℝ) ≤ (2:ℝ)^M := by positivity
      exact mul_nonneg this h2
    refine ⟨Cfin, hCfin0, ?_⟩
    intro W Cg hCg hbound
    set s : ℝ := ‖W‖ ^ 2 with hsdef
    have hs0 : 0 ≤ s := by positivity
    have hbasepos : 0 < θ2 + s := by
      have hWsq : (0 : ℝ) ≤ ‖W‖ ^ 2 := sq_nonneg ‖W‖
      simp only [s]
      linarith
    have h1s : 0 < 1 + s := by positivity
    have hcomp := iteratedFDeriv_comp (𝕜 := ℝ) (n := (M : WithTop ℕ∞))
      (g := g) (f := fun W : Pos => ‖W‖ ^ 2) (x := W)
      ((hgcd s hs0).of_le (by exact_mod_cast le_top))
      ((contDiff_norm_sq ℝ (n := (M : WithTop ℕ∞))).contDiffAt)
      (i := M) le_rfl
    set q := ftaylorSeries ℝ g s
    set p := ftaylorSeries ℝ (fun W : Pos => ‖W‖ ^ 2) W
    change ‖iteratedFDeriv ℝ M (g ∘ fun W : Pos => ‖W‖ ^ 2) W‖ ≤
      Cfin * Cg * ((1 + ‖W‖ ^ 2)⁻¹ * (θ2 + ‖W‖ ^ 2) ^ (-((M : ℝ) / 2 + κ)))
    rw [hcomp]
    rw [← hsdef]
    change ‖FormalMultilinearSeries.taylorComp q p M‖ ≤
      Cfin * Cg * ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ)))
    rw [FormalMultilinearSeries.taylorComp]
    have hq_bound : ∀ j : ℕ, j ≤ M →
        ‖q j‖ ≤ Cg * (1 + s)⁻¹ * (θ2 + s) ^ (-((j : ℝ) + κ)) := by
      intro j hj
      change ‖iteratedFDeriv ℝ j g s‖ ≤ _
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      simpa [hsdef] using hbound j hj
    have hinner : ∀ part : OrderedFinpartition M,
        (∏ i : Fin part.length, ‖p (part.partSize i)‖) ≤
          (2 : ℝ) ^ part.length * (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2) := by
      intro part
      have hfactor : ∀ i : Fin part.length,
          ‖p (part.partSize i)‖ ≤
            2 * (θ2 + s) ^ ((2 - (part.partSize i : ℝ)) / 2) := by
        intro i
        change ‖iteratedFDeriv ℝ (part.partSize i) (fun W : Pos => ‖W‖ ^ 2) W‖ ≤ _
        have hkpos : 0 < part.partSize i := part.partSize_pos i
        have hb := norm_iteratedFDeriv_norm_sq_le (part.partSize i) W
        by_cases h1 : part.partSize i = 1
        · have hb' : ‖iteratedFDeriv ℝ (part.partSize i) (fun W : Pos => ‖W‖ ^ 2) W‖ ≤
              2 * ‖W‖ := by simpa [h1] using hb
          have hWle : ‖W‖ ≤ (θ2 + s) ^ (1 / 2 : ℝ) := by
            have hWsq : ‖W‖ ^ 2 ≤ θ2 + s := by
              simp only [s]; linarith [sq_nonneg ‖W‖]
            have hsqrt := Real.sqrt_le_sqrt hWsq
            rw [Real.sqrt_sq (norm_nonneg W), Real.sqrt_eq_rpow] at hsqrt
            exact hsqrt
          calc _ ≤ 2 * ‖W‖ := hb'
            _ ≤ 2 * (θ2 + s) ^ (1 / 2 : ℝ) := by gcongr
            _ = 2 * (θ2 + s) ^ ((2 - (part.partSize i : ℝ)) / 2) := by
                rw [h1]; norm_num
        · by_cases h2 : part.partSize i = 2
          · have hb' : ‖iteratedFDeriv ℝ (part.partSize i) (fun W : Pos => ‖W‖ ^ 2) W‖ ≤ 2 := by
              simpa [h2] using hb
            have hrhs : 2 * (θ2 + s) ^ ((2 - (part.partSize i : ℝ)) / 2) = 2 := by
              rw [h2]; norm_num
            rw [hrhs]; exact hb'
          · have hb' : ‖iteratedFDeriv ℝ (part.partSize i) (fun W : Pos => ‖W‖ ^ 2) W‖ ≤ 0 := by
              have hne0 : part.partSize i ≠ 0 := Nat.pos_iff_ne_zero.mp hkpos
              have hne1 : part.partSize i ≠ 1 := h1
              have hne2 : part.partSize i ≠ 2 := h2
              simpa [hne0, hne1, hne2] using hb
            exact le_trans hb' (by positivity)
      have hsum_e : (∑ i : Fin part.length, ((2 - (part.partSize i : ℝ)) / 2)) =
          (part.length : ℝ) - (M : ℝ) / 2 := by
        calc (∑ i : Fin part.length, ((2 - (part.partSize i : ℝ)) / 2))
            = ∑ i : Fin part.length, ((1 : ℝ) - (part.partSize i : ℝ) / 2) := by
              refine Finset.sum_congr rfl ?_; intro i _; ring
          _ = (∑ _i : Fin part.length, (1 : ℝ)) -
                ∑ i : Fin part.length, (part.partSize i : ℝ) / 2 := by
              rw [Finset.sum_sub_distrib]
          _ = (part.length : ℝ) -
                (∑ i : Fin part.length, (part.partSize i : ℝ)) / 2 := by
              rw [Finset.sum_div]; simp
          _ = (part.length : ℝ) - (M : ℝ) / 2 := by
              have hsum := orderedFinpartition_sum_partSize part
              have hcast : ∑ i : Fin part.length, ((part.partSize i : ℕ) : ℝ) = (M : ℝ) := by
                exact_mod_cast hsum
              rw [hcast]
      calc (∏ i : Fin part.length, ‖p (part.partSize i)‖)
          ≤ ∏ i : Fin part.length, (2 * (θ2 + s) ^ ((2 - (part.partSize i : ℝ)) / 2)) := by
            refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) ?_
            intro i _; exact hfactor i
        _ = (2 : ℝ) ^ part.length *
              (θ2 + s) ^ (∑ i : Fin part.length, ((2 - (part.partSize i : ℝ)) / 2)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 1
            exact (Real.rpow_sum_of_pos hbasepos
              (fun i : Fin part.length => (2 - (part.partSize i : ℝ)) / 2) Finset.univ).symm
        _ = (2 : ℝ) ^ part.length * (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2) := by
            rw [hsum_e]
    have hterm : ∀ part : OrderedFinpartition M,
        ‖q.compAlongOrderedFinpartition p part‖ ≤
          ((2 : ℝ) ^ M * Cg) *
            ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ))) := by
      intro part
      have hnorm := part.norm_compAlongOrderedFinpartition_le
        (q part.length) (fun i => p (part.partSize i))
      have hjle : part.length ≤ M := part.length_le
      have hq := hq_bound part.length hjle
      have hp := hinner part
      have hq_nonneg : 0 ≤ Cg * (1 + s)⁻¹ * (θ2 + s) ^ (-((part.length : ℝ) + κ)) := by
        have h1 : 0 ≤ (1 + s)⁻¹ := by positivity
        have h2 : 0 ≤ (θ2 + s) ^ (-((part.length : ℝ) + κ)) := Real.rpow_nonneg hbasepos.le _
        exact mul_nonneg (mul_nonneg hCg h1) h2
      have hprod : ‖q part.length‖ * ∏ i : Fin part.length, ‖p (part.partSize i)‖ ≤
          (Cg * (1 + s)⁻¹ * (θ2 + s) ^ (-((part.length : ℝ) + κ))) *
            ((2 : ℝ) ^ part.length * (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2)) :=
        mul_le_mul hq hp (Finset.prod_nonneg fun i _ => norm_nonneg _) hq_nonneg
      have h2pow_le : (2 : ℝ) ^ part.length ≤ (2 : ℝ) ^ M :=

        pow_le_pow_right₀ (by norm_num) hjle
      have hpowcombine : (1 + s)⁻¹ * (θ2 + s) ^ (-((part.length : ℝ) + κ)) *
            (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2) =
          (1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ)) := by
        rw [mul_assoc, ← Real.rpow_add hbasepos]
        congr 2
        ring
      have hfinal : ‖q part.length‖ * ∏ i : Fin part.length, ‖p (part.partSize i)‖ ≤
          ((2 : ℝ) ^ M * Cg) * ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ))) := by
        calc ‖q part.length‖ * ∏ i : Fin part.length, ‖p (part.partSize i)‖
            ≤ (Cg * (1 + s)⁻¹ * (θ2 + s) ^ (-((part.length : ℝ) + κ))) *
                ((2 : ℝ) ^ part.length * (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2)) := hprod
          _ = (Cg * ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ)))) * (2 : ℝ) ^ part.length := by
              rw [show Cg * (1 + s)⁻¹ * (θ2 + s) ^ (-((part.length : ℝ) + κ)) *
                    ((2 : ℝ) ^ part.length * (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2)) =
                    Cg * ((1 + s)⁻¹ * (θ2 + s) ^ (-((part.length : ℝ) + κ)) *
                      (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2)) * (2 : ℝ) ^ part.length by ring]
              rw [hpowcombine]
          _ ≤ (Cg * ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ)))) * (2 : ℝ) ^ M := by
              refine mul_le_mul_of_nonneg_left h2pow_le ?_
              exact mul_nonneg hCg (mul_nonneg (by positivity) (Real.rpow_nonneg hbasepos.le _))
          _ = ((2 : ℝ) ^ M * Cg) * ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ))) := by ring
      calc ‖q.compAlongOrderedFinpartition p part‖
          ≤ ‖q part.length‖ * (∏ i : Fin part.length, ‖p (part.partSize i)‖) := hnorm
        _ ≤ _ := hfinal
    calc ‖∑ part : OrderedFinpartition M, q.compAlongOrderedFinpartition p part‖
        ≤ ∑ part : OrderedFinpartition M, ‖q.compAlongOrderedFinpartition p part‖ := norm_sum_le _ _
      _ ≤ ∑ part : OrderedFinpartition M, ((2 : ℝ) ^ M * Cg) *
            ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ))) :=
          Finset.sum_le_sum (fun part _ => hterm part)
      _ = Cfin * Cg * ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp [Cfin]
          ring

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma iteratedDeriv_one_div_const_add (a : ℝ) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun r : ℝ => 1 / (a + r)) s =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * (a + s) ^ (-(1 + (k : ℝ))) := by
  have h := iteratedDeriv_comp_const_add (n := k) (f := fun y : ℝ => 1 / y) (s := a)
  have h' := congrFun h s
  change iteratedDeriv k (fun r : ℝ => 1 / (a + r)) s =
    iteratedDeriv k (fun y : ℝ => 1 / y) (a + s) at h'
  rw [h', iteratedDeriv_one_div_eq' k (a + s)]

lemma contDiffAt_one_div_const_add (a : ℝ) {s : ℝ} (hs : a + s ≠ 0)
    {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun r : ℝ => 1 / (a + r)) s := by
  have hpos : ContDiffAt ℝ n (fun r : ℝ => a + r) s := contDiffAt_const.add contDiffAt_id
  have h := hpos.inv hs
  have hfun : ((fun r : ℝ => a + r)⁻¹) = fun r : ℝ => 1 / (a + r) := by
    funext r; simp [one_div]
  rw [hfun] at h
  exact h

lemma contDiffAt_gammaS (θ2 : ℝ) {s : ℝ} (hs : 0 ≤ s) (hθ2 : 0 < θ2)
    {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun r : ℝ => ((1 + r) * (θ2 + r))⁻¹) s := by
  have h1 : ContDiffAt ℝ n (fun r : ℝ => 1 + r) s := contDiffAt_const.add contDiffAt_id
  have h2 : ContDiffAt ℝ n (fun r : ℝ => θ2 + r) s := contDiffAt_const.add contDiffAt_id
  have hprod := h1.mul h2
  have hne : (1 + s) * (θ2 + s) ≠ 0 := by positivity
  have h := hprod.inv hne
  have hfun : ((fun r : ℝ => (1 + r) * (θ2 + r))⁻¹) =
      fun r : ℝ => ((1 + r) * (θ2 + r))⁻¹ := rfl
  rwa [hfun] at h


end RieszChaos
