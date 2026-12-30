module
public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivUniform01

/-!
# Uniform weighted bounds for the scaled regularised force

The `WB` calculus keeps its derivative constant inside the predicate.  The
constructor `PredictionScaledForceDerivInput` needs a single constant family
uniform in the phase point.  This module exposes the constant (`WBu`),
proves its closure under sums, products, bilinear maps, smooth reparametrisation
and powers, and constructs the uniform transition-region bound for `Q_l` from
the smooth outer factors of `predictionQ_eq_explicit`.
-/

@[expose] public section

open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma WB_predictionQ {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) {p : Phase} (hp : p.1 ≠ 0)
    (hBY : predictionRadius row N lval p.2 ≤ ‖p.1‖)
    (hY2B : ‖p.1‖ ≤ 2 * predictionRadius row N lval p.2) :
    WB p (predictionRadius row N lval p.2) (signH row N) α
      (fun q : Phase => predictionQ α χ row N lval q.1 q.2) := by
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  have hr := WB_r row hrow hd hα.pos hN hl hlh hp hBY hY2B
  have hS1 := WB_one_sub_smoothExtend hχ hr
  have hK := WB.kernel_fst hα.pos hp hh hB0 hB1 hBY
  have ht1 := WB.smul hS1 hK
  have ht1' : WB p (predictionRadius row N lval p.2) (signH row N) α
      (fun q : Phase =>
        (1 - smoothExtend χ (‖q.1‖ / predictionRadius row N lval q.2)) •
          rieszKernel α q.1) := by
    simpa using ht1
  have hraw := WB_mul_r_deriv_smoothExtend hχ hr
  let c : ℝ := (1 / 2 : ℝ) * (-(predictionP row) *
    (1 - predictionTheta row N lval ^ 2))
  have hS2 := WB.const_smul c hraw
  have hG := WB_predictionQGammaCurl hα row hrow hd hN hl hlh hp hBY hY2B
  have ht2 := WB.smul hS2 hG
  have ht2' : WB p (predictionRadius row N lval p.2) (signH row N) α
      (fun q : Phase =>
        (c * ((‖q.1‖ / predictionRadius row N lval q.2) *
            deriv (smoothExtend χ) (‖q.1‖ / predictionRadius row N lval q.2))) •
          (predictionQAlpha row N lval q.2 • rieszKernel α q.1 -
            predictionQL row N lval q.2 (rieszKernel α q.1))) := by
    simpa [c] using ht2
  have hsum := WB.add ht1' ht2'
  refine WB.congr hsum (fun q => ?_)
  rw [predictionQ_eq_decomp hχ row hN hl q.1 q.2]

end RieszChaos

@[expose] public section

open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `WB` with an explicit constant family `C`. -/
def WBu (p : Phase) (B h e : ℝ) (C : ℕ → ℝ) (f : Phase → E) : Prop :=
  p.1 ≠ 0 ∧ 0 < h ∧ 0 < B ∧ B ≤ 1 ∧
  ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Phase => f (wunscale h q)) WBSet ∧
  (∀ k, 0 ≤ C k) ∧
  ∀ k : ℕ,
    ‖iteratedFDeriv ℝ k (fun q : Phase => f (wunscale h q)) (wscale h p)‖ ≤
      C k * B ^ (-e - (k : ℝ))

lemma WBu.toWB {p : Phase} {B hh e : ℝ} {C : ℕ → ℝ} {f : Phase → E}
    (hW : WBu p B hh e C f) : WB p B hh e f := by
  rcases hW with ⟨hp, hpos, hB0, hB1, hs, hC0, hC⟩
  exact ⟨hp, hpos, hB0, hB1, hs, C, hC0, hC⟩

lemma WBu.congr {p : Phase} {B h e : ℝ} {C : ℕ → ℝ} {f g : Phase → E}
    (hf : WBu p B h e C f) (hfg : ∀ q : Phase, g q = f q) :
    WBu p B h e C g := by
  rcases hf with ⟨hp, hh, hB0, hB1, hs, hC0, hC⟩
  have htrans : (fun q : Phase => g (wunscale h q)) =
      fun q : Phase => f (wunscale h q) := by
    funext q
    exact hfg _
  refine ⟨hp, hh, hB0, hB1, ?_, hC0, ?_⟩
  · rw [htrans]; exact hs
  · intro k; rw [htrans]; exact hC k

lemma WBu.mono_exp {p : Phase} {B h e e' : ℝ} {C : ℕ → ℝ} {f : Phase → E}
    (he : e ≤ e') (hf : WBu p B h e C f) : WBu p B h e' C f := by
  rcases hf with ⟨hp, hh, hB0, hB1, hs, hC0, hC⟩
  refine ⟨hp, hh, hB0, hB1, hs, hC0, fun k => ?_⟩
  refine (hC k).trans ?_
  have h := Real.rpow_le_rpow_of_exponent_ge hB0 hB1 (z := -e' - (k : ℝ))
    (y := -e - (k : ℝ)) (by linarith)
  exact mul_le_mul_of_nonneg_left h (hC0 k)

lemma WBu.add {p : Phase} {B h e : ℝ} {Cf Cg : ℕ → ℝ} {f g : Phase → E}
    (hf : WBu p B h e Cf f) (hg : WBu p B h e Cg g) :
    WBu p B h e (fun k => Cf k + Cg k) (fun q => f q + g q) := by
  rcases hf with ⟨hp, hh, hB0, hB1, hsf, hCf0, hCf⟩
  rcases hg with ⟨_, _, _, _, hsg, hCg0, hCg⟩
  have hxU : wscale h p ∈ WBSet := wscale_mem_WBSet (h := h) hp
  have htrans : (fun q : Phase => (fun z => f z + g z) (wunscale h q)) =
      fun q : Phase => f (wunscale h q) + g (wunscale h q) := rfl
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun z => f z + g z) (wunscale h q)) WBSet := by
    rw [htrans]; exact hsf.add hsg
  refine ⟨hp, hh, hB0, hB1, hsmooth, fun k => add_nonneg (hCf0 k) (hCg0 k), ?_⟩
  intro k
  rw [htrans]
  change ‖iteratedFDeriv ℝ k ((fun q : Phase => f (wunscale h q)) +
      (fun q : Phase => g (wunscale h q))) (wscale h p)‖ ≤ _
  have hd1 : ContDiffAt ℝ (k : WithTop ℕ∞) (fun q : Phase => f (wunscale h q))
      (wscale h p) :=
    hsf.contDiffAt (isOpen_WBSet.mem_nhds hxU) |>.of_le
      (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hd2 : ContDiffAt ℝ (k : WithTop ℕ∞) (fun q : Phase => g (wunscale h q))
      (wscale h p) :=
    hsg.contDiffAt (isOpen_WBSet.mem_nhds hxU) |>.of_le
      (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  rw [iteratedFDeriv_add_apply hd1 hd2]
  calc ‖iteratedFDeriv ℝ k (fun q : Phase => f (wunscale h q)) (wscale h p) +
          iteratedFDeriv ℝ k (fun q : Phase => g (wunscale h q)) (wscale h p)‖
      ≤ ‖iteratedFDeriv ℝ k (fun q : Phase => f (wunscale h q)) (wscale h p)‖ +
          ‖iteratedFDeriv ℝ k (fun q : Phase => g (wunscale h q)) (wscale h p)‖ :=
        norm_add_le _ _
    _ ≤ Cf k * B ^ (-e - (k : ℝ)) + Cg k * B ^ (-e - (k : ℝ)) :=
        add_le_add (hCf k) (hCg k)
    _ = (Cf k + Cg k) * B ^ (-e - (k : ℝ)) := by ring

lemma WBu.const_smul (c : ℝ) {p : Phase} {B h e : ℝ} {C : ℕ → ℝ}
    {f : Phase → E} (hf : WBu p B h e C f) :
    WBu p B h e (fun k => ‖c‖ * C k) (fun q => c • f q) := by
  rcases hf with ⟨hp, hh, hB0, hB1, hs, hC0, hC⟩
  have hxU : wscale h p ∈ WBSet := wscale_mem_WBSet (h := h) hp
  have htrans : (fun q : Phase => (fun z => c • f z) (wunscale h q)) =
      fun q : Phase => c • f (wunscale h q) := rfl
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun z => c • f z) (wunscale h q)) WBSet := by
    rw [htrans]; exact hs.const_smul c
  refine ⟨hp, hh, hB0, hB1, hsmooth, fun k => mul_nonneg (norm_nonneg c) (hC0 k), ?_⟩
  intro k
  have hcd : ContDiffAt ℝ (k : WithTop ℕ∞)
      (fun q : Phase => f (wunscale h q)) (wscale h p) := by
    exact hs.contDiffAt (isOpen_WBSet.mem_nhds hxU) |>.of_le
      (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  rw [htrans, iteratedFDeriv_const_smul_apply' hcd, norm_smul]
  calc ‖c‖ * ‖iteratedFDeriv ℝ k (fun q : Phase => f (wunscale h q)) (wscale h p)‖
      ≤ ‖c‖ * (C k * B ^ (-e - (k : ℝ))) := by
        gcongr; exact hC k
    _ = ‖c‖ * C k * B ^ (-e - (k : ℝ)) := by ring

lemma WBu.neg {p : Phase} {B h e : ℝ} {C : ℕ → ℝ} {f : Phase → E}
    (hf : WBu p B h e C f) :
    WBu p B h e C (fun q => -f q) := by
  have h := WBu.const_smul (-1 : ℝ) (C := C) hf
  have hC : (fun k => ‖(-1 : ℝ)‖ * C k) = C := by
    funext k; simp
  have hfun : (fun q : Phase => (-1 : ℝ) • f q) = fun q => -f q := by
    funext q; exact neg_one_smul ℝ (f q)
  rw [hC, hfun] at h
  exact h

lemma WBu.sub {p : Phase} {B h e : ℝ} {Cf Cg : ℕ → ℝ} {f g : Phase → E}
    (hf : WBu p B h e Cf f) (hg : WBu p B h e Cg g) :
    WBu p B h e (fun k => Cf k + Cg k) (fun q => f q - g q) := by
  have h := WBu.add hf (WBu.neg hg)
  have hfun : (fun q : Phase => f q + -g q) = fun q => f q - g q := by
    funext q; rw [sub_eq_add_neg]
  rw [hfun] at h
  exact h


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma WBu.smul {p : Phase} {B h e1 e2 : ℝ} {Cf Cg : ℕ → ℝ}
    {f : Phase → ℝ} {g : Phase → E}
    (hf : WBu p B h e1 Cf f) (hg : WBu p B h e2 Cg g) :
    WBu p B h (e1 + e2)
      (fun k => ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * Cf i * Cg (k - i))
      (fun q => f q • g q) := by
  rcases hf with ⟨hp, hh, hB0, hB1, hsf, hCf0, hCf⟩
  rcases hg with ⟨_, _, _, _, hsg, hCg0, hCg⟩
  have hxU : wscale h p ∈ WBSet := wscale_mem_WBSet (h := h) hp
  have htrans : (fun q : Phase => (fun z => f z • g z) (wunscale h q)) =
      fun q : Phase => f (wunscale h q) • g (wunscale h q) := rfl
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun z => f z • g z) (wunscale h q)) WBSet := by
    rw [htrans]; exact hsf.smul hsg
  let Cnew : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * Cf i * Cg (k - i)
  have hCnew0 : ∀ k, 0 ≤ Cnew k := by
    intro k; refine Finset.sum_nonneg ?_; intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (hCf0 i)) (hCg0 (k - i))
  refine ⟨hp, hh, hB0, hB1, hsmooth, hCnew0, ?_⟩
  intro k
  have hfk : ContDiffOn ℝ (k : WithTop ℕ∞) (fun q : Phase => f (wunscale h q)) WBSet :=
    hsf.of_le (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hgk : ContDiffOn ℝ (k : WithTop ℕ∞) (fun q : Phase => g (wunscale h q)) WBSet :=
    hsg.of_le (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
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
      (Nat.choose k i : ℝ) * (Cf i * B ^ (-e1 - (i : ℝ))) *
        (Cg (k - i) * B ^ (-e2 - ((k - i : ℕ) : ℝ))) := by
    intro i hi
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : ‖iteratedFDerivWithin ℝ i (fun q : Phase => f (wunscale h q)) WBSet
          (wscale h p)‖ ≤ Cf i * B ^ (-e1 - (i : ℝ)) := by
      rw [(iteratedFDerivWithin_of_isOpen i isOpen_WBSet) hxU]; exact hCf i
    have h2 : ‖iteratedFDerivWithin ℝ (k - i) (fun q : Phase => g (wunscale h q)) WBSet
          (wscale h p)‖ ≤ Cg (k - i) * B ^ (-e2 - ((k - i : ℕ) : ℝ)) := by
      rw [(iteratedFDerivWithin_of_isOpen (k - i) isOpen_WBSet) hxU]; exact hCg (k - i)
    gcongr
    exact mul_nonneg (by positivity) (mul_nonneg (hCf0 i) (Real.rpow_nonneg hB0.le _))
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  have hcast : ∀ i ∈ Finset.range (k + 1), ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := by
    intro i hi
    have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.cast_sub hle]
  calc ∑ i ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) * (Cf i * B ^ (-e1 - (i : ℝ))) *
          (Cg (k - i) * B ^ (-e2 - ((k - i : ℕ) : ℝ)))
      = ∑ i ∈ Finset.range (k + 1),
          ((Nat.choose k i : ℝ) * Cf i * Cg (k - i)) *
            (B ^ (-e1 - (i : ℝ)) * B ^ (-e2 - ((k - i : ℕ) : ℝ))) := by
        refine Finset.sum_congr rfl ?_; intro i _; ring
    _ = ∑ i ∈ Finset.range (k + 1),
          ((Nat.choose k i : ℝ) * Cf i * Cg (k - i)) *
            B ^ (-(e1 + e2) - (k : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        congr 1
        rw [← Real.rpow_add hB0]
        congr 1
        rw [hcast i hi]; ring
    _ = Cnew k * B ^ (-(e1 + e2) - (k : ℝ)) := by
        simp [Cnew, Finset.sum_mul]

lemma WBu.bilinear {E' F' G' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (L : E' →L[ℝ] F' →L[ℝ] G') {p : Phase} {B h e1 e2 : ℝ}
    {Cf Cg : ℕ → ℝ} {f : Phase → E'} {g : Phase → F'}
    (hf : WBu p B h e1 Cf f) (hg : WBu p B h e2 Cg g) :
    WBu p B h (e1 + e2)
      (fun k => ‖L‖ * ∑ i ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) * Cf i * Cg (k - i))
      (fun q => L (f q) (g q)) := by
  rcases hf with ⟨hp, hh, hB0, hB1, hsf, hCf0, hCf⟩
  rcases hg with ⟨_, _, _, _, hsg, hCg0, hCg⟩
  have hxU : wscale h p ∈ WBSet := wscale_mem_WBSet (h := h) hp
  have htrans : (fun q : Phase => (fun z => L (f z) (g z)) (wunscale h q)) =
      fun q : Phase => L (f (wunscale h q)) (g (wunscale h q)) := rfl
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun z => L (f z) (g z)) (wunscale h q)) WBSet := by
    rw [htrans]; exact L.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hsf hsg
  let Cnew : ℕ → ℝ := fun k => ‖L‖ * ∑ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * Cf i * Cg (k - i)
  have hCnew0 : ∀ k, 0 ≤ Cnew k := by
    intro k; refine mul_nonneg (norm_nonneg L) ?_
    refine Finset.sum_nonneg ?_; intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (hCf0 i)) (hCg0 (k - i))
  refine ⟨hp, hh, hB0, hB1, hsmooth, hCnew0, ?_⟩
  intro k
  have hfk : ContDiffOn ℝ (k : WithTop ℕ∞) (fun q : Phase => f (wunscale h q)) WBSet :=
    hsf.of_le (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hgk : ContDiffOn ℝ (k : WithTop ℕ∞) (fun q : Phase => g (wunscale h q)) WBSet :=
    hsg.of_le (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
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
      rw [(iteratedFDerivWithin_of_isOpen i isOpen_WBSet) hxU]; exact hCf i
    have h2 : ‖iteratedFDerivWithin ℝ (k - i) (fun q : Phase => g (wunscale h q)) WBSet
          (wscale h p)‖ ≤ Cg (k - i) * B ^ (-e2 - ((k - i : ℕ) : ℝ)) := by
      rw [(iteratedFDerivWithin_of_isOpen (k - i) isOpen_WBSet) hxU]; exact hCg (k - i)
    have hstep : (Nat.choose k i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun q : Phase => f (wunscale h q)) WBSet (wscale h p)‖ *
          ‖iteratedFDerivWithin ℝ (k - i) (fun q : Phase => g (wunscale h q)) WBSet
            (wscale h p)‖ ≤
        (Nat.choose k i : ℝ) * (Cf i * B ^ (-e1 - (i : ℝ))) *
          (Cg (k - i) * B ^ (-e2 - ((k - i : ℕ) : ℝ))) := by
      gcongr
      exact mul_nonneg (by positivity) (mul_nonneg (hCf0 i) (Real.rpow_nonneg hB0.le _))
    refine hstep.trans (le_of_eq ?_)
    have hcast : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := by
      have hle : i ≤ k := hi_le
      rw [Nat.cast_sub hle]
    calc (Nat.choose k i : ℝ) * (Cf i * B ^ (-e1 - (i : ℝ))) *
          (Cg (k - i) * B ^ (-e2 - ((k - i : ℕ) : ℝ)))
        = ((Nat.choose k i : ℝ) * Cf i * Cg (k - i)) *
            (B ^ (-e1 - (i : ℝ)) * B ^ (-e2 - ((k - i : ℕ) : ℝ))) := by ring
      _ = ((Nat.choose k i : ℝ) * Cf i * Cg (k - i)) * B ^ (-(e1 + e2) - (k : ℝ)) := by
          rw [← Real.rpow_add hB0, hcast]; congr 2; ring
  have hsum := Finset.sum_le_sum hterm
  calc ‖L‖ * ∑ i ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun q : Phase => f (wunscale h q)) WBSet (wscale h p)‖ *
          ‖iteratedFDerivWithin ℝ (k - i) (fun q : Phase => g (wunscale h q)) WBSet
            (wscale h p)‖
      = ∑ i ∈ Finset.range (k + 1), ‖L‖ * ((Nat.choose k i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun q : Phase => f (wunscale h q)) WBSet (wscale h p)‖ *
          ‖iteratedFDerivWithin ℝ (k - i) (fun q : Phase => g (wunscale h q)) WBSet
            (wscale h p)‖) := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range (k + 1), ‖L‖ * (((Nat.choose k i : ℝ) * Cf i * Cg (k - i)) *
          B ^ (-(e1 + e2) - (k : ℝ))) := hsum
    _ = Cnew k * B ^ (-(e1 + e2) - (k : ℝ)) := by
        simp [Cnew, Finset.mul_sum, Finset.sum_mul, mul_assoc]




end RieszChaos
