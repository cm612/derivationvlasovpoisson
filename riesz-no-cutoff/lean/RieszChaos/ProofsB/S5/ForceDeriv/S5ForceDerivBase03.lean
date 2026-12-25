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

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase02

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

lemma wscale_wunscale {h : ℝ} (hh : h ≠ 0) (p : Phase) : wscale h (wunscale h p) = p := by
  rcases p with ⟨Y, W⟩
  apply Prod.ext
  · rfl
  · change h • (h⁻¹ • W) = W
    rw [smul_smul, mul_inv_cancel₀ hh, one_smul]

lemma wunscale_wscale {h : ℝ} (hh : h ≠ 0) (p : Phase) : wunscale h (wscale h p) = p := by
  rcases p with ⟨Y, W⟩
  apply Prod.ext
  · rfl
  · change h⁻¹ • (h • W) = W
    rw [smul_smul, inv_mul_cancel₀ hh, one_smul]

noncomputable def WBSet : Set Phase := {q : Phase | q.1 ≠ 0}

lemma isOpen_WBSet : IsOpen WBSet := by
  have h : WBSet = (fun q : Phase => q.1) ⁻¹' ({0}ᶜ : Set Pos) := by
    ext q; simp [WBSet]
  rw [h]
  exact isOpen_compl_singleton.preimage continuous_fst

lemma uniqueDiffOn_WBSet : UniqueDiffOn ℝ WBSet := isOpen_WBSet.uniqueDiffOn

lemma wscale_mem_WBSet {p : Phase} {h : ℝ} (hp : p.1 ≠ 0) :
    wscale h p ∈ WBSet := by
  simpa [WBSet, wscale_fst] using hp

lemma wunscale_mem_WBSet {p : Phase} {h : ℝ} (hp : p.1 ≠ 0) :
    wunscale h p ∈ WBSet := by
  simpa [WBSet, wunscale_fst] using hp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def WB (p : Phase) (B h e : ℝ) (f : Phase → E) : Prop :=
  p.1 ≠ 0 ∧ 0 < h ∧ 0 < B ∧ B ≤ 1 ∧
  ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Phase => f (wunscale h q)) WBSet ∧
  ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k (fun q : Phase => f (wunscale h q)) (wscale h p)‖ ≤
        C k * B ^ (-e - (k : ℝ))

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma WB.contDiffAt_trans {p : Phase} {B h e : ℝ} {f : Phase → E}
    (hf : WB p B h e f) (k : ℕ) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (fun q : Phase => f (wunscale h q)) (wscale h p) := by
  rcases hf with ⟨hp, hh, hB0, hB1, hs, C, hC0, hC⟩
  have hxU : wscale h p ∈ WBSet := wscale_mem_WBSet (h := h) hp
  have hca : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Phase => f (wunscale h q)) (wscale h p) :=
    hs.contDiffAt (isOpen_WBSet.mem_nhds hxU)
  exact hca.of_le (by exact_mod_cast le_top)

lemma WB.mono_exp {p : Phase} {B h e e' : ℝ} {f : Phase → E}
    (he : e ≤ e') (hf : WB p B h e f) : WB p B h e' f := by
  rcases hf with ⟨hp, hh, hB0, hB1, hs, C, hC0, hC⟩
  refine ⟨hp, hh, hB0, hB1, hs, C, hC0, fun k => ?_⟩
  refine (hC k).trans ?_
  have h := Real.rpow_le_rpow_of_exponent_ge hB0 hB1 (z := -e' - (k : ℝ))
    (y := -e - (k : ℝ)) (by linarith)
  exact mul_le_mul_of_nonneg_left h (hC0 k)

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma WB.const_smul (c : ℝ) {p : Phase} {B h e : ℝ} {f : Phase → E}
    (hf : WB p B h e f) : WB p B h e (fun q => c • f q) := by
  rcases hf with ⟨hp, hh, hB0, hB1, hs, C, hC0, hC⟩
  have hxU : wscale h p ∈ WBSet := wscale_mem_WBSet (h := h) hp
  have htrans : (fun q : Phase => (fun z => c • f z) (wunscale h q)) =
      fun q : Phase => c • f (wunscale h q) := rfl
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun z => c • f z) (wunscale h q)) WBSet := by
    rw [htrans]
    exact hs.const_smul c
  refine ⟨hp, hh, hB0, hB1, hsmooth, fun k => ‖c‖ * C k, ?_, ?_⟩
  · intro k
    exact mul_nonneg (norm_nonneg c) (hC0 k)
  · intro k
    have hcd : ContDiffAt ℝ (k : WithTop ℕ∞)
        (fun q : Phase => f (wunscale h q)) (wscale h p) :=
      WB.contDiffAt_trans ⟨hp, hh, hB0, hB1, hs, C, hC0, hC⟩ k
    rw [htrans]
    rw [iteratedFDeriv_const_smul_apply' hcd]
    rw [norm_smul]
    calc ‖c‖ * ‖iteratedFDeriv ℝ k (fun q:Phase => f (wunscale h q)) (wscale h p)‖
        ≤ ‖c‖ * (C k * B ^ (-e - (k : ℝ))) := by
          gcongr
          exact hC k
      _ = ‖c‖ * C k * B ^ (-e - (k : ℝ)) := by ring

lemma WB.add {p : Phase} {B h e : ℝ} {f g : Phase → E}
    (hf : WB p B h e f) (hg : WB p B h e g) :
    WB p B h e (fun q => f q + g q) := by
  rcases hf with ⟨hp, hh, hB0, hB1, hsf, Cf, hCf0, hCf⟩
  rcases hg with ⟨_, _, _, _, hsg, Cg, hCg0, hCg⟩
  have hxU : wscale h p ∈ WBSet := wscale_mem_WBSet (h := h) hp
  have htrans : (fun q : Phase => (fun z => f z + g z) (wunscale h q)) =
      fun q : Phase => f (wunscale h q) + g (wunscale h q) := rfl
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun z => f z + g z) (wunscale h q)) WBSet := by
    rw [htrans]
    exact hsf.add hsg
  refine ⟨hp, hh, hB0, hB1, hsmooth, fun k => Cf k + Cg k, ?_, ?_⟩
  · intro k; exact add_nonneg (hCf0 k) (hCg0 k)
  · intro k
    rw [htrans]
    change ‖iteratedFDeriv ℝ k ((fun q : Phase => f (wunscale h q)) +
        (fun q : Phase => g (wunscale h q))) (wscale h p)‖ ≤ _
    rw [iteratedFDeriv_add_apply
      (WB.contDiffAt_trans ⟨hp, hh, hB0, hB1, hsf, Cf, hCf0, hCf⟩ k)
      (WB.contDiffAt_trans ⟨hp, hh, hB0, hB1, hsg, Cg, hCg0, hCg⟩ k)]
    calc ‖iteratedFDeriv ℝ k (fun q:Phase => f (wunscale h q)) (wscale h p) +
            iteratedFDeriv ℝ k (fun q:Phase => g (wunscale h q)) (wscale h p)‖
        ≤ ‖iteratedFDeriv ℝ k (fun q:Phase => f (wunscale h q)) (wscale h p)‖ +
            ‖iteratedFDeriv ℝ k (fun q:Phase => g (wunscale h q)) (wscale h p)‖ :=
          norm_add_le _ _
      _ ≤ Cf k * B ^ (-e - (k : ℝ)) + Cg k * B ^ (-e - (k : ℝ)) :=
          add_le_add (hCf k) (hCg k)
      _ = (Cf k + Cg k) * B ^ (-e - (k : ℝ)) := by ring

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma WB.smul {p : Phase} {B h e1 e2 : ℝ} {f : Phase → ℝ} {g : Phase → E}
    (hf : WB p B h e1 f) (hg : WB p B h e2 g) :
    WB p B h (e1 + e2) (fun q => f q • g q) := by
  rcases hf with ⟨hp, hh, hB0, hB1, hsf, Cf, hCf0, hCf⟩
  rcases hg with ⟨_, _, _, _, hsg, Cg, hCg0, hCg⟩
  have hxU : wscale h p ∈ WBSet := wscale_mem_WBSet (h := h) hp
  have htrans : (fun q : Phase => (fun z => f z • g z) (wunscale h q)) =
      fun q : Phase => f (wunscale h q) • g (wunscale h q) := rfl
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun z => f z • g z) (wunscale h q)) WBSet := by
    rw [htrans]
    exact hsf.smul hsg
  let C : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * Cf i * Cg (k - i)
  refine ⟨hp, hh, hB0, hB1, hsmooth, C, ?_, ?_⟩
  · intro k
    refine Finset.sum_nonneg ?_
    intro i hi
    have h1 : 0 ≤ (Nat.choose k i : ℝ) := by positivity
    exact mul_nonneg (mul_nonneg h1 (hCf0 i)) (hCg0 (k - i))
  · intro k
    have hfk : ContDiffOn ℝ (k : WithTop ℕ∞) (fun q : Phase => f (wunscale h q)) WBSet :=
      hsf.of_le (by exact_mod_cast le_top)
    have hgk : ContDiffOn ℝ (k : WithTop ℕ∞) (fun q : Phase => g (wunscale h q)) WBSet :=
      hsg.of_le (by exact_mod_cast le_top)
    have hwi : iteratedFDerivWithin ℝ k
        (fun q : Phase => f (wunscale h q) • g (wunscale h q)) WBSet (wscale h p) =
        iteratedFDeriv ℝ k (fun q : Phase => f (wunscale h q) • g (wunscale h q))
          (wscale h p) := (iteratedFDerivWithin_of_isOpen k isOpen_WBSet) hxU
    rw [htrans, ← hwi]
    refine (norm_iteratedFDerivWithin_smul_le hfk hgk uniqueDiffOn_WBSet hxU
      (n := k) le_rfl).trans ?_
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun q : Phase => f (wunscale h q)) WBSet (wscale h p)‖ *
          ‖iteratedFDerivWithin ℝ (k - i) (fun q : Phase => g (wunscale h q)) WBSet
            (wscale h p)‖ ≤
        ((Nat.choose k i : ℝ) * Cf i * Cg (k - i)) * B ^ (-(e1 + e2) - (k : ℝ)) := by
      intro i hi
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : ‖iteratedFDerivWithin ℝ i (fun q : Phase => f (wunscale h q)) WBSet
            (wscale h p)‖ ≤ Cf i * B ^ (-e1 - (i : ℝ)) := by
        rw [(iteratedFDerivWithin_of_isOpen i isOpen_WBSet) hxU]
        exact hCf i
      have h2 : ‖iteratedFDerivWithin ℝ (k - i) (fun q : Phase => g (wunscale h q)) WBSet
            (wscale h p)‖ ≤ Cg (k - i) * B ^ (-e2 - ((k - i : ℕ) : ℝ)) := by
        rw [(iteratedFDerivWithin_of_isOpen (k - i) isOpen_WBSet) hxU]
        exact hCg (k - i)
      have hchoose : 0 ≤ (Nat.choose k i : ℝ) := by positivity
      have h1' : 0 ≤ Cf i * B ^ (-e1 - (i : ℝ)) :=
        mul_nonneg (hCf0 i) (Real.rpow_nonneg hB0.le _)
      have h2' : 0 ≤ Cg (k - i) * B ^ (-e2 - ((k - i : ℕ) : ℝ)) :=
        mul_nonneg (hCg0 (k - i)) (Real.rpow_nonneg hB0.le _)
      have hstep : (Nat.choose k i : ℝ) *
            ‖iteratedFDerivWithin ℝ i (fun q : Phase => f (wunscale h q)) WBSet (wscale h p)‖ *
            ‖iteratedFDerivWithin ℝ (k - i) (fun q : Phase => g (wunscale h q)) WBSet
              (wscale h p)‖ ≤
          (Nat.choose k i : ℝ) * (Cf i * B ^ (-e1 - (i : ℝ))) *
            (Cg (k - i) * B ^ (-e2 - ((k - i : ℕ) : ℝ))) := by
        gcongr
      refine hstep.trans (le_of_eq ?_)
      have hexp : (-e1 - (i : ℝ)) + (-e2 - ((k - i : ℕ) : ℝ)) = -(e1 + e2) - (k : ℝ) := by
        have hcast : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := by
          exact_mod_cast (by omega : (k - i : ℕ) = k - i)
        rw [hcast]; ring
      calc (Nat.choose k i : ℝ) * (Cf i * B ^ (-e1 - (i : ℝ))) *
            (Cg (k - i) * B ^ (-e2 - ((k - i : ℕ) : ℝ)))
          = ((Nat.choose k i : ℝ) * Cf i * Cg (k - i)) *
              (B ^ (-e1 - (i : ℝ)) * B ^ (-e2 - ((k - i : ℕ) : ℝ))) := by ring
        _ = ((Nat.choose k i : ℝ) * Cf i * Cg (k - i)) * B ^ (-(e1 + e2) - (k : ℝ)) := by
              rw [← Real.rpow_add hB0, hexp]
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← Finset.sum_mul]

lemma WB.bilinear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) {p : Phase} {B h e1 e2 : ℝ}
    {f : Phase → E} {g : Phase → F}
    (hf : WB p B h e1 f) (hg : WB p B h e2 g) :
    WB p B h (e1 + e2) (fun q => L (f q) (g q)) := by
  rcases hf with ⟨hp, hh, hB0, hB1, hsf, Cf, hCf0, hCf⟩
  rcases hg with ⟨_, _, _, _, hsg, Cg, hCg0, hCg⟩
  have hxU : wscale h p ∈ WBSet := wscale_mem_WBSet (h := h) hp
  have htrans : (fun q : Phase => (fun z => L (f z) (g z)) (wunscale h q)) =
      fun q : Phase => L (f (wunscale h q)) (g (wunscale h q)) := rfl
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun z => L (f z) (g z)) (wunscale h q)) WBSet := by
    rw [htrans]
    exact L.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hsf hsg
  let C : ℕ → ℝ := fun k => ‖L‖ * ∑ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * Cf i * Cg (k - i)
  refine ⟨hp, hh, hB0, hB1, hsmooth, C, ?_, ?_⟩
  · intro k
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) * Cf i * Cg (k - i) := by
      refine Finset.sum_nonneg ?_
      intro i hi
      exact mul_nonneg (mul_nonneg (by positivity) (hCf0 i)) (hCg0 (k - i))
    exact mul_nonneg (norm_nonneg L) hsum0
  · intro k
    have hfk : ContDiffOn ℝ (k : WithTop ℕ∞) (fun q : Phase => f (wunscale h q)) WBSet :=
      hsf.of_le (by exact_mod_cast le_top)
    have hgk : ContDiffOn ℝ (k : WithTop ℕ∞) (fun q : Phase => g (wunscale h q)) WBSet :=
      hsg.of_le (by exact_mod_cast le_top)
    have hwi : iteratedFDerivWithin ℝ k
        (fun q : Phase => L (f (wunscale h q)) (g (wunscale h q))) WBSet (wscale h p) =
        iteratedFDeriv ℝ k (fun q : Phase => L (f (wunscale h q)) (g (wunscale h q)))
          (wscale h p) := (iteratedFDerivWithin_of_isOpen k isOpen_WBSet) hxU
    rw [htrans, ← hwi]
    refine (ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear L hfk hgk
      uniqueDiffOn_WBSet hxU (n := k) le_rfl).trans ?_
    have hterm : ∀ i ∈ Finset.range (k + 1),
        ‖L‖ * ((Nat.choose k i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun q : Phase => f (wunscale h q)) WBSet (wscale h p)‖ *
          ‖iteratedFDerivWithin ℝ (k - i) (fun q : Phase => g (wunscale h q)) WBSet
            (wscale h p)‖) ≤
        ‖L‖ * (((Nat.choose k i : ℝ) * Cf i * Cg (k - i)) *
          B ^ (-(e1 + e2) - (k : ℝ))) := by
      intro i hi
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg L)
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : ‖iteratedFDerivWithin ℝ i (fun q : Phase => f (wunscale h q)) WBSet
            (wscale h p)‖ ≤ Cf i * B ^ (-e1 - (i : ℝ)) := by
        rw [(iteratedFDerivWithin_of_isOpen i isOpen_WBSet) hxU]
        exact hCf i
      have h2 : ‖iteratedFDerivWithin ℝ (k - i) (fun q : Phase => g (wunscale h q)) WBSet
            (wscale h p)‖ ≤ Cg (k - i) * B ^ (-e2 - ((k - i : ℕ) : ℝ)) := by
        rw [(iteratedFDerivWithin_of_isOpen (k - i) isOpen_WBSet) hxU]
        exact hCg (k - i)
      have hstep : (Nat.choose k i : ℝ) *
            ‖iteratedFDerivWithin ℝ i (fun q : Phase => f (wunscale h q)) WBSet (wscale h p)‖ *
            ‖iteratedFDerivWithin ℝ (k - i) (fun q : Phase => g (wunscale h q)) WBSet
              (wscale h p)‖ ≤
          (Nat.choose k i : ℝ) * (Cf i * B ^ (-e1 - (i : ℝ))) *
            (Cg (k - i) * B ^ (-e2 - ((k - i : ℕ) : ℝ))) := by
        gcongr
        exact mul_nonneg (by positivity)
          (mul_nonneg (hCf0 i) (Real.rpow_nonneg hB0.le _))
      refine hstep.trans (le_of_eq ?_)
      have hexp : (-e1 - (i : ℝ)) + (-e2 - ((k - i : ℕ) : ℝ)) = -(e1 + e2) - (k : ℝ) := by
        have hcast : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := by
          exact_mod_cast (by omega : (k - i : ℕ) = k - i)
        rw [hcast]; ring
      calc (Nat.choose k i : ℝ) * (Cf i * B ^ (-e1 - (i : ℝ))) *
            (Cg (k - i) * B ^ (-e2 - ((k - i : ℕ) : ℝ)))
          = ((Nat.choose k i : ℝ) * Cf i * Cg (k - i)) *
              (B ^ (-e1 - (i : ℝ)) * B ^ (-e2 - ((k - i : ℕ) : ℝ))) := by ring
        _ = ((Nat.choose k i : ℝ) * Cf i * Cg (k - i)) * B ^ (-(e1 + e2) - (k : ℝ)) := by
              rw [← Real.rpow_add hB0, hexp]
    -- assemble: move ‖L‖ inside sum
    have hsum := Finset.sum_le_sum hterm
    calc ‖L‖ * ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) *
            ‖iteratedFDerivWithin ℝ i (fun q : Phase => f (wunscale h q)) WBSet (wscale h p)‖ *
            ‖iteratedFDerivWithin ℝ (k - i) (fun q : Phase => g (wunscale h q)) WBSet
              (wscale h p)‖
        = ∑ i ∈ Finset.range (k + 1), ‖L‖ * ((Nat.choose k i : ℝ) *
            ‖iteratedFDerivWithin ℝ i (fun q : Phase => f (wunscale h q)) WBSet (wscale h p)‖ *
            ‖iteratedFDerivWithin ℝ (k - i) (fun q : Phase => g (wunscale h q)) WBSet
              (wscale h p)‖) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range (k + 1), ‖L‖ * (((Nat.choose k i : ℝ) * Cf i * Cg (k - i)) *
            B ^ (-(e1 + e2) - (k : ℝ))) := hsum
      _ = C k * B ^ (-(e1 + e2) - (k : ℝ)) := by
          change (∑ i ∈ Finset.range (k + 1), ‖L‖ * (((Nat.choose k i : ℝ) * Cf i * Cg (k - i)) *
              B ^ (-(e1 + e2) - (k : ℝ)))) =
            (‖L‖ * ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * Cf i * Cg (k - i)) *
              B ^ (-(e1 + e2) - (k : ℝ))
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro i _
          ring

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma WB.const (c : E) {p : Phase} {B h : ℝ}
    (hp : p.1 ≠ 0) (hh : 0 < h) (hB0 : 0 < B) (hB1 : B ≤ 1) :
    WB p B h 0 (fun _ : Phase => c) := by
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun _ : Phase => c) (wunscale h q)) WBSet := by
    simpa using contDiffOn_const (c := c) (s := WBSet) (𝕜 := ℝ) (n := (⊤ : ℕ∞))
  refine ⟨hp, hh, hB0, hB1, hsmooth, fun k => if k = 0 then ‖c‖ else 0, ?_, ?_⟩
  · intro k
    by_cases hk : k = 0 <;> simp [hk]
  · intro k
    cases k with
    | zero =>
      simp [norm_iteratedFDeriv_zero]
    | succ k =>
      simp [iteratedFDeriv_succ_const]


end RieszChaos
