module

public import RieszChaos.ProofsB.S1.CrossAux
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Zero velocity divergence of `Q_l` (TeX 1297-1299)
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators ContDiff

namespace RieszChaos

noncomputable def divSecond (F : Pos × Pos → Pos) (p : Pos × Pos) : ℝ :=
  ∑ i : Fin 3, ((fderiv ℝ F p) ((0 : Pos), sureBasis i)) i

lemma fderiv_pos_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Pos} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) (i : Fin 3) :
    (fderiv ℝ f x v) i = fderiv ℝ (fun q => f q i) x v := by
  let proj : Pos →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i
  have hproj : HasFDerivAt (𝕜 := ℝ) (fun y : Pos => y i) proj (f x) := by
    have h := proj.hasFDerivAt (x := f x)
    simpa [proj] using h
  have hcomp := hproj.comp x hf.hasFDerivAt
  have hcomp' : fderiv ℝ (fun q => f q i) x = proj.comp (fderiv ℝ f x) := by
    simpa [Function.comp_def] using hcomp.fderiv
  rw [hcomp']
  rfl

lemma fderiv_fderiv_coord_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Pos} {p : E} (h : DifferentiableAt ℝ (fderiv ℝ F) p)
    (v z : E) (k : Fin 3) :
    fderiv ℝ (fun q => ((fderiv ℝ F q) z) k) p v =
      (((fderiv ℝ (fderiv ℝ F) p) v) z) k := by
  let proj : Pos →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k
  let evalCoord : (E →L[ℝ] Pos) →L[ℝ] ℝ :=
    proj.comp (ContinuousLinearMap.apply ℝ Pos z)
  have hc : HasFDerivAt (𝕜 := ℝ) (evalCoord ∘ fderiv ℝ F)
      (evalCoord.comp (fderiv ℝ (fderiv ℝ F) p)) p :=
    evalCoord.hasFDerivAt.comp p h.hasFDerivAt
  have hfun : (fun q : E => (((fderiv ℝ F q) z) k)) =
      (evalCoord ∘ fderiv ℝ F) := by
    funext q
    simp [evalCoord, proj]
  have hcomp : HasFDerivAt (𝕜 := ℝ) (fun q : E => (((fderiv ℝ F q) z) k))
      (evalCoord.comp (fderiv ℝ (fderiv ℝ F) p)) p := by
    rw [hfun]
    exact hc
  rw [hcomp.fderiv]
  rfl


lemma curlSecond_differentiableAt {F : Pos × Pos → Pos}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (p : Pos × Pos) :
    DifferentiableAt ℝ (curlSecond F) p := by
  have hF2 : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ F) := by
    have h2 : ContDiff ℝ (2 : ℕ∞) F := hF.of_le (by simp)
    exact h2.fderiv_right (m := (1 : ℕ∞)) (by norm_num)
  have hDdiff : DifferentiableAt ℝ (fderiv ℝ F) p :=
    hF2.contDiffAt.differentiableAt (by simp)
  have hcoord_diff : ∀ (z : Pos × Pos) (k : Fin 3),
      DifferentiableAt ℝ (fun q => ((fderiv ℝ F q) z) k) p := by
    intro z k
    let proj : Pos →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k
    let evalCoord : (Pos × Pos →L[ℝ] Pos) →L[ℝ] ℝ :=
      proj.comp (ContinuousLinearMap.apply ℝ Pos z)
    have hc : HasFDerivAt (𝕜 := ℝ) (evalCoord ∘ fderiv ℝ F)
        (evalCoord.comp (fderiv ℝ (fderiv ℝ F) p)) p :=
      evalCoord.hasFDerivAt.comp p hDdiff.hasFDerivAt
    have hfun : (fun q => ((fderiv ℝ F q) z) k) =
        (evalCoord ∘ fderiv ℝ F) := by
      funext q; simp [evalCoord, proj]
    rw [hfun]
    exact hc.differentiableAt
  rw [differentiableAt_piLp (p := (2 : ENNReal))]
  intro i
  fin_cases i
  · change DifferentiableAt ℝ (fun x => (curlSecond F x).ofLp (0 : Fin 3)) p
    have hfun : (fun q => (curlSecond F q).ofLp 0) =
        fun q => ((fderiv ℝ F q) ((0 : Pos), sureBasis 1)) 2 -
          ((fderiv ℝ F q) ((0 : Pos), sureBasis 2)) 1 := by
      funext q; simp [curlSecond]
    rw [hfun]
    exact (hcoord_diff _ _).sub (hcoord_diff _ _)
  · change DifferentiableAt ℝ (fun x => (curlSecond F x).ofLp (1 : Fin 3)) p
    have hfun : (fun q => (curlSecond F q).ofLp 1) =
        fun q => ((fderiv ℝ F q) ((0 : Pos), sureBasis 2)) 0 -
          ((fderiv ℝ F q) ((0 : Pos), sureBasis 0)) 2 := by
      funext q; simp [curlSecond]
    rw [hfun]
    exact (hcoord_diff _ _).sub (hcoord_diff _ _)
  · change DifferentiableAt ℝ (fun x => (curlSecond F x).ofLp (2 : Fin 3)) p
    have hfun : (fun q => (curlSecond F q).ofLp 2) =
        fun q => ((fderiv ℝ F q) ((0 : Pos), sureBasis 0)) 1 -
          ((fderiv ℝ F q) ((0 : Pos), sureBasis 1)) 0 := by
      funext q; simp [curlSecond]
    rw [hfun]
    exact (hcoord_diff _ _).sub (hcoord_diff _ _)

lemma fderiv_sub_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : E → ℝ} {p : E} (h₁ : DifferentiableAt ℝ g₁ p)
    (h₂ : DifferentiableAt ℝ g₂ p) (v : E) :
    fderiv ℝ (fun q => g₁ q - g₂ q) p v = fderiv ℝ g₁ p v - fderiv ℝ g₂ p v := by
  have h := (h₁.hasFDerivAt.sub h₂.hasFDerivAt)
  have hfun : (fun q => g₁ q - g₂ q) = g₁ - g₂ := by funext q; rfl
  rw [hfun]
  rw [h.fderiv]
  simp

lemma divSecond_curlSecond_eq_zero {F : Pos × Pos → Pos}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (p : Pos × Pos) :
    divSecond (curlSecond F) p = 0 := by
  have hF2 : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ F) := by
    have h2 : ContDiff ℝ (2 : ℕ∞) F := hF.of_le (by simp)
    exact h2.fderiv_right (m := (1 : ℕ∞)) (by norm_num)
  have hDdiff : DifferentiableAt ℝ (fderiv ℝ F) p :=
    hF2.contDiffAt.differentiableAt (by simp)
  let D2 : (Pos × Pos) →L[ℝ] (Pos × Pos →L[ℝ] Pos) := fderiv ℝ (fderiv ℝ F) p
  have hsymm : IsSymmSndFDerivAt ℝ F p :=
    hF.contDiffAt.isSymmSndFDerivAt (by simp)
  have hsymm_apply : ∀ v w : Pos × Pos, D2 v w = D2 w v := fun v w => hsymm.eq v w
  have hcurlDiff := curlSecond_differentiableAt hF p
  let z : Fin 3 → Pos × Pos := fun i => ((0 : Pos), sureBasis i)
  have hcoord_diff : ∀ (zj : Pos × Pos) (k : Fin 3),
      DifferentiableAt ℝ (fun q => ((fderiv ℝ F q) zj) k) p := by
    intro zj k
    let proj : Pos →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k
    let evalCoord : (Pos × Pos →L[ℝ] Pos) →L[ℝ] ℝ :=
      proj.comp (ContinuousLinearMap.apply ℝ Pos zj)
    have hc : HasFDerivAt (𝕜 := ℝ) (evalCoord ∘ fderiv ℝ F)
        (evalCoord.comp (fderiv ℝ (fderiv ℝ F) p)) p :=
      evalCoord.hasFDerivAt.comp p hDdiff.hasFDerivAt
    have hfun : (fun q => ((fderiv ℝ F q) zj) k) =
        (evalCoord ∘ fderiv ℝ F) := by
      funext q; simp [evalCoord, proj]
    rw [hfun]
    exact hc.differentiableAt
  have hterm0 : (fderiv ℝ (curlSecond F) p (z 0)) 0 =
      ((D2 (z 0)) (z 1)) 2 - ((D2 (z 0)) (z 2)) 1 := by
    rw [fderiv_pos_coord hcurlDiff (z 0) 0]
    have hfun : (fun q => (curlSecond F q) 0) =
        fun q => ((fderiv ℝ F q) (z 1)) 2 - ((fderiv ℝ F q) (z 2)) 1 := by
      funext q; simp [curlSecond, z]
    rw [hfun, fderiv_sub_apply (hcoord_diff _ _) (hcoord_diff _ _)]
    rw [fderiv_fderiv_coord_apply hDdiff (z 0) (z 1) 2,
      fderiv_fderiv_coord_apply hDdiff (z 0) (z 2) 1]
  have hterm1 : (fderiv ℝ (curlSecond F) p (z 1)) 1 =
      ((D2 (z 1)) (z 2)) 0 - ((D2 (z 1)) (z 0)) 2 := by
    rw [fderiv_pos_coord hcurlDiff (z 1) 1]
    have hfun : (fun q => (curlSecond F q) 1) =
        fun q => ((fderiv ℝ F q) (z 2)) 0 - ((fderiv ℝ F q) (z 0)) 2 := by
      funext q; simp [curlSecond, z]
    rw [hfun, fderiv_sub_apply (hcoord_diff _ _) (hcoord_diff _ _)]
    rw [fderiv_fderiv_coord_apply hDdiff (z 1) (z 2) 0,
      fderiv_fderiv_coord_apply hDdiff (z 1) (z 0) 2]
  have hterm2 : (fderiv ℝ (curlSecond F) p (z 2)) 2 =
      ((D2 (z 2)) (z 0)) 1 - ((D2 (z 2)) (z 1)) 0 := by
    rw [fderiv_pos_coord hcurlDiff (z 2) 2]
    have hfun : (fun q => (curlSecond F q) 2) =
        fun q => ((fderiv ℝ F q) (z 0)) 1 - ((fderiv ℝ F q) (z 1)) 0 := by
      funext q; simp [curlSecond, z]
    rw [hfun, fderiv_sub_apply (hcoord_diff _ _) (hcoord_diff _ _)]
    rw [fderiv_fderiv_coord_apply hDdiff (z 2) (z 0) 1,
      fderiv_fderiv_coord_apply hDdiff (z 2) (z 1) 0]
  have hs10 : ((D2 (z 1)) (z 0)) 2 = ((D2 (z 0)) (z 1)) 2 := by
    rw [hsymm_apply (z 1) (z 0)]
  have hs20 : ((D2 (z 2)) (z 0)) 1 = ((D2 (z 0)) (z 2)) 1 := by
    rw [hsymm_apply (z 2) (z 0)]
  have hs21 : ((D2 (z 2)) (z 1)) 0 = ((D2 (z 1)) (z 2)) 0 := by
    rw [hsymm_apply (z 2) (z 1)]
  rw [divSecond, Fin.sum_univ_three]
  rw [hterm0, hterm1, hterm2, hs10, hs20, hs21]
  ring


lemma divSecond_const_smul {F : Pos × Pos → Pos} {p : Pos × Pos}
    (hF : DifferentiableAt ℝ F p) (c : ℝ) :
    divSecond (fun q => c • F q) p = c * divSecond F p := by
  unfold divSecond
  have hfd : HasFDerivAt (fun q => c • F q) (c • fderiv ℝ F p) p :=
    hF.hasFDerivAt.const_smul c
  rw [hfd.fderiv]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

lemma predictionQ_div_velocity_zero {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) (Y W : Pos) :
    divSecond (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2) (Y, W) = 0 := by
  by_cases h : 0 < lval ∧ 1 ≤ N
  · have hN : 1 ≤ N := h.2
    have hl : 0 < lval := h.1
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (predictionQField α χ row N lval) :=
      contDiff_predictionQField hχ row hN hl
    have hfun : (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2) =
        fun p : Pos × Pos => (1 / 2 : ℝ) • curlSecond (predictionQField α χ row N lval) p := by
      funext p
      rcases p with ⟨Y', W'⟩
      simp [predictionQ, h]
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (curlSecond (predictionQField α χ row N lval)) (Y, W) :=
      curlSecond_differentiableAt hcd (Y, W)
    rw [divSecond_const_smul hdiff (1 / 2 : ℝ), divSecond_curlSecond_eq_zero hcd (Y, W)]
    ring
  · have hfun : (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2) =
        fun _ : Pos × Pos => (0 : Pos) := by
      funext p
      rcases p with ⟨Y', W'⟩
      simp [predictionQ, h]
    rw [hfun]
    unfold divSecond
    simp

end RieszChaos
