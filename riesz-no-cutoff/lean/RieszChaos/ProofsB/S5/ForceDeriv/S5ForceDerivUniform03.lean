module
public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivUniform02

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

lemma WBu.invPow (m : ℕ) (_hm : 1 ≤ m) {p : Phase} {B h : ℝ} {Cf : ℕ → ℝ}
    {f : Phase → ℝ}
    (hf : WBu p B h (-1) Cf f) (hfval : f p = B) (hfpos : ∀ q : Phase, 0 < f q) :
    WBu p B h (m : ℝ)
      (fun k => if k = 0 then 1 else
        ∑ part : OrderedFinpartition k,
          (|∏ i ∈ Finset.range part.length, ((-(m : ℝ)) - (i : ℝ))|) *
            ∏ i : Fin part.length, Cf (part.partSize i))
      (fun q => (f q) ^ (-(m : ℝ))) := by
  rcases hf with ⟨hp, hh, hB0, hB1, hsf, hCf0, hCf⟩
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
    else ∑ part : OrderedFinpartition k,
      Cg part.length * ∏ i : Fin part.length, Cf (part.partSize i)
  have hCnew0 : ∀ k, 0 ≤ Cnew k := by
    intro k
    unfold Cnew
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ite_false]
      refine Finset.sum_nonneg ?_
      intro part _
      exact mul_nonneg (hCg0 _) (Finset.prod_nonneg (fun i _ => hCf0 _))
  change WBu p B h (m : ℝ) Cnew (fun q => (f q) ^ (-(m : ℝ)))
  refine ⟨hp, hh, hB0, hB1, hsmooth, hCnew0, ?_⟩
  intro k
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
      (WBu.toWB ⟨hp, hh, hB0, hB1, hsf, hCf0, hCf⟩).contDiffAt_trans (k + 1)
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
      simp
    rw [hCnew_eq]
    have hpowk := hpow_eq (k + 1) hK1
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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma WBu.of_snd_smooth {p : Phase} {B h e : ℝ} {g : Pos → F} {C : ℕ → ℝ}
    (hp : p.1 ≠ 0) (hh : 0 < h) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_bound : ∀ k : ℕ, ‖iteratedFDeriv ℝ k g p.2‖ ≤ C k * h ^ k * B ^ (-e - (k : ℝ)))
    (hC0 : ∀ k, 0 ≤ C k) :
    WBu p B h e C (fun q : Phase => g q.2) := by
  let L : Phase →L[ℝ] Pos := h⁻¹ • ContinuousLinearMap.snd ℝ Pos Pos
  have hLz : ∀ q : Phase, L q = h⁻¹ • q.2 := fun q => rfl
  have htrans : (fun q : Phase => (fun z : Phase => g z.2) (wunscale h q)) =
      g ∘ L := by
    funext q
    change g ((wunscale h q).2) = g (L q)
    rw [hLz q]
    rfl
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun z : Phase => g z.2) (wunscale h q)) WBSet := by
    rw [htrans]
    exact (hg_smooth.comp L.contDiff).contDiffOn
  refine ⟨hp, hh, hB0, hB1, hsmooth, hC0, ?_⟩
  intro k
  rw [htrans]
  have hLx : L (wscale h p) = p.2 := by
    rw [hLz, wscale_apply]
    simp [smul_smul, inv_mul_cancel₀ hh.ne']
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
    (𝕜 := ℝ) (f := g) (g := L) (n := (k : WithTop ℕ∞))
    (hg_smooth.of_le (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
    (wscale h p) (i := k) le_rfl
  rw [hcomp]
  have hLnorm : ‖L‖ = h⁻¹ := by
    change ‖h⁻¹ • (ContinuousLinearMap.snd ℝ Pos Pos : Phase →L[ℝ] Pos)‖ = h⁻¹
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    have hsnd_norm : ‖(ContinuousLinearMap.snd ℝ Pos Pos : Phase →L[ℝ] Pos)‖ = 1 := by
      simp
    rw [hsnd_norm, mul_one]
  calc ‖(iteratedFDeriv ℝ k g (L (wscale h p))).compContinuousLinearMap
          (fun _ : Fin k => L)‖
      ≤ ‖iteratedFDeriv ℝ k g (L (wscale h p))‖ * ∏ _ : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k g p.2‖ * (h⁻¹) ^ k := by
        rw [hLx, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hLnorm]
    _ ≤ (C k * h ^ k * B ^ (-e - (k : ℝ))) * (h⁻¹) ^ k := by
        exact mul_le_mul_of_nonneg_right (hg_bound k) (by positivity)
    _ = C k * B ^ (-e - (k : ℝ)) := by
        have hcancel : h ^ k * (h⁻¹) ^ k = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hh.ne', one_pow]
        calc (C k * h ^ k * B ^ (-e - (k : ℝ))) * (h⁻¹) ^ k
            = C k * B ^ (-e - (k : ℝ)) * (h ^ k * (h⁻¹) ^ k) := by ring
          _ = C k * B ^ (-e - (k : ℝ)) := by rw [hcancel, mul_one]



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma WBu.comp_bounded {p : Phase} {B h : ℝ} {g : ℝ → E} {r : Phase → ℝ}
    {Cr Cg : ℕ → ℝ}
    (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hCg0 : ∀ k, 0 ≤ Cg k)
    (hCg : ∀ k : ℕ, ∀ u : ℝ, ‖iteratedFDeriv ℝ k g u‖ ≤ Cg k)
    (hr : WBu p B h 0 Cr r) :
    WBu p B h 0
      (fun k => (k.factorial : ℝ) * (∑ i ∈ Finset.range (k + 1), Cg i) *
        (1 + ∑ i ∈ Finset.range (k + 1), Cr i) ^ k)
      (fun q => g (r q)) := by
  rcases hr with ⟨hp, hh, hB0, hB1, hsr, hCr0, hCr⟩
  have hxU : wscale h p ∈ WBSet := wscale_mem_WBSet (h := h) hp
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
  change WBu p B h 0 Cnew (fun q => g (r q))
  refine ⟨hp, hh, hB0, hB1, hsmooth, hCnew0, ?_⟩
  intro k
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



variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma WBu.of_fst {p : Phase} {B h e : ℝ} {g : Pos → F} {C : ℕ → ℝ}
    (hp : p.1 ≠ 0) (hh : 0 < h) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g UPos)
    (hg_bound : ∀ k : ℕ, ‖iteratedFDeriv ℝ k g p.1‖ ≤ C k * B ^ (-e - (k : ℝ)))
    (hC0 : ∀ k, 0 ≤ C k) :
    WBu p B h e C (fun q : Phase => g q.1) := by
  have hpre : (ContinuousLinearMap.fst ℝ Pos Pos) ⁻¹' UPos = WBSet := by
    ext q
    simp [UPos, WBSet]
  have htrans : (fun q : Phase => (fun z : Phase => g z.1) (wunscale h q)) =
      fun q : Phase => g q.1 := rfl
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun z : Phase => g z.1) (wunscale h q)) WBSet := by
    rw [htrans]
    have hfst : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Phase => q.1) WBSet := by
      simpa [Function.comp_def] using
        (contDiff_fst (𝕜 := ℝ) (n := (⊤ : ℕ∞)) (E := Pos) (F := Pos)).comp_contDiffOn
          (show ContDiffOn ℝ (⊤ : ℕ∞) (id : Phase → Phase) WBSet from contDiffOn_id)
    exact hg_smooth.comp hfst (fun q hq => hq)
  refine ⟨hp, hh, hB0, hB1, hsmooth, hC0, ?_⟩
  intro k
  have hxU : wscale h p ∈ WBSet := wscale_mem_WBSet (h := h) hp
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right
    (𝕜 := ℝ) (f := g) (g := ContinuousLinearMap.fst ℝ Pos Pos) (s := UPos)
    hg_smooth uniqueDiffOn_UPos (by rw [hpre]; exact uniqueDiffOn_WBSet)
    (x := wscale h p) (by simpa [UPos, wscale_fst] using hp)
    (i := k) (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  rw [hpre] at hcomp
  have hfcongr : (fun q : Phase => g q.1) =
      g ∘ (ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos) := rfl
  rw [htrans]
  have hwi1 : iteratedFDerivWithin ℝ k (fun q : Phase => g q.1) WBSet (wscale h p) =
      iteratedFDeriv ℝ k (fun q : Phase => g q.1) (wscale h p) :=
    (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (E := Phase) (F := F)
      (f := fun q : Phase => g q.1) k isOpen_WBSet) hxU
  rw [← hwi1, hfcongr, hcomp]
  have hwi2 : iteratedFDerivWithin ℝ k g UPos p.1 = iteratedFDeriv ℝ k g p.1 :=
    (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (E := Pos) (F := F)
      (f := g) k isOpen_UPos) hp
  change ‖(iteratedFDerivWithin ℝ k g UPos p.1).compContinuousLinearMap
        (fun _ : Fin k => (ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos))‖ ≤ _
  rw [hwi2]
  calc ‖(iteratedFDeriv ℝ k g p.1).compContinuousLinearMap
          (fun _ : Fin k => (ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos))‖
      ≤ ‖iteratedFDeriv ℝ k g p.1‖ *
          ∏ _ : Fin k, ‖(ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos)‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k g p.1‖ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hfst_norm : ‖(ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos)‖ = 1 := by
          simp
        rw [hfst_norm, one_pow, mul_one]
    _ ≤ C k * B ^ (-e - (k : ℝ)) := hg_bound k



variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


end RieszChaos
