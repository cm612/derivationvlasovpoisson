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

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase03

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

lemma WB.comp_bounded {p : Phase} {B h : ℝ} {g : ℝ → E} {r : Phase → ℝ}
    (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_bound : ∀ k : ℕ, ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ u : ℝ,
      ‖iteratedFDeriv ℝ k g u‖ ≤ Cg)
    (hr : WB p B h 0 r) :
    WB p B h 0 (fun q => g (r q)) := by
  rcases hr with ⟨hp, hh, hB0, hB1, hsr, Cr, hCr0, hCr⟩
  have hxU : wscale h p ∈ WBSet := wscale_mem_WBSet (h := h) hp
  choose Cg hCg0 hCg using hg_bound
  have htrans : (fun q : Phase => (fun z => g (r z)) (wunscale h q)) =
      fun q : Phase => g (r (wunscale h q)) := rfl
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun z => g (r z)) (wunscale h q)) WBSet := by
    rw [htrans]
    exact hg_smooth.comp_contDiffOn hsr
  let M : ℕ → ℝ := fun k => 1 + ∑ i ∈ Finset.range (k + 1), Cr i
  have hM1 : ∀ k, 1 ≤ M k := by
    intro k; unfold M; have : 0 ≤ ∑ i ∈ Finset.range (k + 1), Cr i := by
      refine Finset.sum_nonneg ?_; intro i _; exact hCr0 i
    linarith
  have hCr_le : ∀ k i, i ≤ k → Cr i ≤ M k := by
    intro k i hi
    have hmem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    have hsingle := Finset.single_le_sum (fun j _ => hCr0 j) hmem
    unfold M
    have : (0 : ℝ) ≤ 1 := by norm_num
    linarith
  have hCg_sum : ∀ k i, i ≤ k → Cg i ≤ ∑ j ∈ Finset.range (k + 1), Cg j := by
    intro k i hi
    have hmem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    exact Finset.single_le_sum (fun j _ => hCg0 j) hmem
  let Bsum : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), Cg i
  have hBsum0 : ∀ k, 0 ≤ Bsum k := by
    intro k; exact Finset.sum_nonneg (fun i _ => hCg0 i)
  let Cnew : ℕ → ℝ := fun k => (k.factorial : ℝ) * Bsum k * (M k) ^ k
  have hCnew0 : ∀ k, 0 ≤ Cnew k := by
    intro k
    have hM0 : 0 ≤ M k := le_trans (by norm_num) (hM1 k)
    exact mul_nonneg (mul_nonneg (by positivity) (hBsum0 k)) (pow_nonneg hM0 k)
  refine ⟨hp, hh, hB0, hB1, hsmooth, Cnew, hCnew0, ?_⟩
  · intro k
    have hfk : ContDiffOn ℝ (k : WithTop ℕ∞)
        (fun q : Phase => r (wunscale h q)) WBSet :=
      hsr.of_le (by exact_mod_cast le_top)
    have hgk : ContDiffOn ℝ (k : WithTop ℕ∞) g Set.univ := by
      have := hg_smooth.contDiffOn (s := Set.univ)
      exact this.of_le (by exact_mod_cast le_top)
    let D : ℝ := M k / B
    have hinner : ∀ i : ℕ, 1 ≤ i → i ≤ k →
        ‖iteratedFDerivWithin ℝ i (fun q : Phase => r (wunscale h q)) WBSet (wscale h p)‖ ≤
          D ^ i := by
      intro i hi1 hik
      have hwi : iteratedFDerivWithin ℝ i (fun q : Phase => r (wunscale h q)) WBSet
            (wscale h p) =
          iteratedFDeriv ℝ i (fun q : Phase => r (wunscale h q)) (wscale h p) :=
        (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (E := Phase) (F := ℝ)
          (f := fun q : Phase => r (wunscale h q)) i isOpen_WBSet) hxU
      rw [hwi]
      have hbound := hCr i
      -- hbound : ‖D^i r‖ ≤ Cr i * B^(-0-i)
      have hexp : B ^ (-(0 : ℝ) - (i : ℝ)) = (B ^ i)⁻¹ := by
        rw [show -(0 : ℝ) - (i : ℝ) = -(i : ℝ) by ring, Real.rpow_neg hB0.le,
          Real.rpow_natCast]
      have hDpow : D ^ i = (M k) ^ i * (B ^ i)⁻¹ := by
        unfold D; rw [div_pow]; ring
      have hCrpow : Cr i ≤ (M k) ^ i := by
        have h1 : Cr i ≤ M k := hCr_le k i hik
        have h2 : M k ≤ (M k) ^ i := by
          have hM := hM1 k
          calc M k = (M k) ^ 1 := by rw [pow_one]
            _ ≤ (M k) ^ i := pow_le_pow_right₀ hM hi1
        exact h1.trans h2
      calc ‖iteratedFDeriv ℝ i (fun q : Phase => r (wunscale h q)) (wscale h p)‖
          ≤ Cr i * B ^ (-(0 : ℝ) - (i : ℝ)) := hbound
        _ = Cr i * (B ^ i)⁻¹ := by rw [hexp]
        _ ≤ (M k) ^ i * (B ^ i)⁻¹ := by
            exact mul_le_mul_of_nonneg_right hCrpow (by positivity)
        _ = D ^ i := hDpow.symm
    have houter : ∀ i : ℕ, i ≤ k →
        ‖iteratedFDerivWithin ℝ i g Set.univ (r (wunscale h (wscale h p)))‖ ≤ Bsum k := by
      intro i hik
      rw [(iteratedFDerivWithin_of_isOpen i isOpen_univ) (Set.mem_univ _)]
      exact (hCg i (r (wunscale h (wscale h p)))).trans (hCg_sum k i hik)
    have hcomp := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ)
      (g := g) (f := fun q : Phase => r (wunscale h q))
      (s := WBSet) (t := Set.univ) (x := wscale h p) (n := k)
      (N := (k : WithTop ℕ∞)) hgk hfk le_rfl uniqueDiffOn_univ uniqueDiffOn_WBSet
      (fun _ _ => Set.mem_univ _) hxU (C := Bsum k) (D := D) houter hinner
    have hwi : iteratedFDerivWithin ℝ k
        (g ∘ fun q : Phase => r (wunscale h q)) WBSet (wscale h p) =
        iteratedFDeriv ℝ k (fun q : Phase => (fun z => g (r z)) (wunscale h q))
          (wscale h p) := by
      change iteratedFDerivWithin ℝ k (fun q : Phase => g (r (wunscale h q))) WBSet (wscale h p) =
        iteratedFDeriv ℝ k (fun q : Phase => g (r (wunscale h q))) (wscale h p)
      exact (iteratedFDerivWithin_of_isOpen k isOpen_WBSet) hxU
    rw [htrans, ← hwi]
    refine hcomp.trans (le_of_eq ?_)
    have hDpowk : D ^ k = (M k) ^ k * B ^ (-(k : ℝ)) := by
      unfold D
      rw [div_pow]
      rw [show B ^ (-(k : ℝ)) = (B ^ k)⁻¹ by
        rw [Real.rpow_neg hB0.le, Real.rpow_natCast]]
      ring
    rw [hDpowk]
    unfold Cnew
    ring

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma WB.invPow (m : ℕ) (hm : 1 ≤ m) {p : Phase} {B h : ℝ} {f : Phase → ℝ}
    (hf : WB p B h (-1) f) (hfval : f p = B) (hfpos : ∀ q : Phase, 0 < f q) :
    WB p B h (m : ℝ) (fun q => (f q) ^ (-(m : ℝ))) := by
  rcases hf with ⟨hp, hh, hB0, hB1, hsf, Cf, hCf0, hCf⟩
  have hxU : wscale h p ∈ WBSet := wscale_mem_WBSet (h := h) hp
  have htrans : (fun q : Phase => (fun z => (f z) ^ (-(m : ℝ))) (wunscale h q)) =
      fun q : Phase => (f (wunscale h q)) ^ (-(m : ℝ)) := rfl
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun z => (f z) ^ (-(m : ℝ))) (wunscale h q)) WBSet := by
    rw [htrans]
    exact hsf.rpow_const_of_ne (fun q hq => (hfpos _).ne')
  let Cg : ℕ → ℝ := fun j => |∏ i ∈ Finset.range j, ((-(m : ℝ)) - (i : ℝ))|
  have hCg0 : ∀ j, 0 ≤ Cg j := fun j => abs_nonneg _
  let Cnew : ℕ → ℝ := fun k =>
    if k = 0 then 1
    else ∑ part : OrderedFinpartition k, Cg part.length * ∏ i : Fin part.length, Cf (part.partSize i)
  have hCnew0 : ∀ k, 0 ≤ Cnew k := by
    intro k
    unfold Cnew
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ite_false]
      refine Finset.sum_nonneg ?_
      intro part _
      exact mul_nonneg (hCg0 _) (Finset.prod_nonneg (fun i _ => hCf0 _))
  refine ⟨hp, hh, hB0, hB1, hsmooth, Cnew, hCnew0, ?_⟩
  · intro k
    have hfval' : f (wunscale h (wscale h p)) = B := by
      rw [wunscale_wscale hh.ne', hfval]
    cases k with
    | zero =>
      rw [htrans, norm_iteratedFDeriv_zero]
      have hposval : 0 < (f (wunscale h (wscale h p))) ^ (-(m : ℝ)) :=
        Real.rpow_pos_of_pos (hfpos _) _
      rw [Real.norm_eq_abs, abs_of_pos hposval, hfval']
      have hC0 : Cnew 0 = 1 := by unfold Cnew; simp
      rw [hC0, one_mul]
      congr 1
      simp
    | succ k =>
      have hK1 : 1 ≤ k + 1 := by omega
      let g : ℝ → ℝ := fun u => u ^ (-(m : ℝ))
      let ftr : Phase → ℝ := fun q => f (wunscale h q)
      have hftrval : ftr (wscale h p) = B := by
        simp only [ftr]
        rw [wunscale_wscale hh.ne', hfval]
      have hgca : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g (ftr (wscale h p)) := by
        rw [hftrval]
        exact Real.contDiffAt_rpow_const_of_ne (p := -(m : ℝ)) (x := B) hB0.ne'
      have hfca : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) ftr (wscale h p) :=
        WB.contDiffAt_trans ⟨hp, hh, hB0, hB1, hsf, Cf, hCf0, hCf⟩ (k + 1)
      have hpow_eq : ∀ j : ℕ, 1 ≤ j →
          B ^ (-(m : ℝ) - (j : ℝ)) =
            B ^ (-(m + 1 : ℝ)) * (B⁻¹) ^ (j - 1) := by
        intro j hj
        have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          exact_mod_cast (by omega : (j - 1 : ℕ) = j - 1)
        have hinv : (B⁻¹) ^ (j - 1) = B ^ (-((j - 1 : ℕ) : ℝ)) := by
          rw [_root_.inv_pow]
          rw [show B ^ (-((j - 1 : ℕ) : ℝ)) = (B ^ ((j - 1 : ℕ) : ℝ))⁻¹ by
            rw [Real.rpow_neg hB0.le]]
          rw [Real.rpow_natCast]
        rw [hinv, ← Real.rpow_add hB0]
        congr 1
        rw [hj1]
        ring
      have hC : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 →
          ‖iteratedFDeriv ℝ j g (ftr (wscale h p))‖ ≤
            Cg j * B ^ (-(m + 1 : ℝ)) * (B⁻¹) ^ (j - 1) := by
        intro j hj1 hjk
        rw [show ftr (wscale h p) = B from hftrval]
        have hnorm_eq : ‖iteratedFDeriv ℝ j g B‖ = |iteratedDeriv j g B| := by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        rw [hnorm_eq]
        change |iteratedDeriv j (fun u : ℝ => u ^ (-(m : ℝ))) B| ≤ _
        rw [iteratedDeriv_rpow_const_of_pos (-(m : ℝ)) j hB0]
        have hpospow : 0 < B ^ (-(m : ℝ) - (j : ℝ)) := Real.rpow_pos_of_pos hB0 _
        rw [abs_mul, abs_of_pos hpospow]
        rw [hpow_eq j hj1]
        simp only [Cg]
        rw [mul_assoc]
      have hD : ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 →
          ‖iteratedFDeriv ℝ i ftr (wscale h p)‖ ≤ Cf i * (B⁻¹) ^ (i - 1) := by
        intro i hi1 hik
        have hb := hCf i
        refine hb.trans (le_of_eq ?_)
        congr 1
        have hi1' : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
          exact_mod_cast (by omega : (i - 1 : ℕ) = i - 1)
        have h1 : B ^ (-(-1 : ℝ) - (i : ℝ)) = B ^ (-((i - 1 : ℕ) : ℝ)) := by
          congr 1
          rw [hi1']
          ring
        rw [h1]
        rw [show B ^ (-((i - 1 : ℕ) : ℝ)) = (B ^ ((i - 1 : ℕ) : ℝ))⁻¹ by
          rw [Real.rpow_neg hB0.le]]
        rw [Real.rpow_natCast, _root_.inv_pow]
      have hcomp := norm_iteratedFDeriv_comp_scaled (n := k + 1) hK1 hgca hfca
        (c := B⁻¹) (hb := B ^ (-(m + 1 : ℝ))) (C := Cg) (D := Cf) hC hD
      rw [htrans]
      refine hcomp.trans (le_of_eq ?_)
      have hCnew_eq : Cnew (k + 1) =
          ∑ part : OrderedFinpartition (k + 1),
            Cg part.length * ∏ i : Fin part.length, Cf (part.partSize i) := by
        unfold Cnew
        simp [Nat.succ_ne_zero]
      rw [hCnew_eq]
      have hpowk := hpow_eq (k + 1) hK1
      have hk1sub : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by norm_num
      calc (∑ part : OrderedFinpartition (k + 1),
              Cg part.length * ∏ i : Fin part.length, Cf (part.partSize i)) *
            B ^ (-(m + 1 : ℝ)) * (B⁻¹) ^ (k + 1 - 1)
          = (∑ part : OrderedFinpartition (k + 1),
              Cg part.length * ∏ i : Fin part.length, Cf (part.partSize i)) *
              (B ^ (-(m + 1 : ℝ)) * (B⁻¹) ^ (k + 1 - 1)) := by ring
        _ = (∑ part : OrderedFinpartition (k + 1),
              Cg part.length * ∏ i : Fin part.length, Cf (part.partSize i)) *
              B ^ (-(m : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
            rw [← hpowk]
        _ = (∑ part : OrderedFinpartition (k + 1),
              Cg part.length * ∏ i : Fin part.length, Cf (part.partSize i)) *
              B ^ (-(m : ℝ) - ((k + 1 : ℕ) : ℝ)) := rfl

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


noncomputable def UPos : Set Pos := {Y : Pos | Y ≠ 0}

lemma isOpen_UPos : IsOpen UPos := by
  have h : UPos = ({0}ᶜ : Set Pos) := by ext Y; simp [UPos]
  rw [h]
  exact isOpen_compl_singleton

lemma uniqueDiffOn_UPos : UniqueDiffOn ℝ UPos := isOpen_UPos.uniqueDiffOn


end RieszChaos
