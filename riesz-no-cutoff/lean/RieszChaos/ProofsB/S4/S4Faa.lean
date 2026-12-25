module

public import RieszChaos.ProofsB.S4.S4Defs
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Scaled Faà di Bruno bound and derivative bound for `scaledRelativePath`

The combinatorial lemma `norm_iteratedFDeriv_comp_scaled` records the scaling
used in `eq:links` (TeX 1426–1432): if every `k`-th derivative of the outer
map `g` is bounded by `C_k (b'/l)^{k-1} h M` and every `m`-th derivative of
the inner map `f` by `D_m (b'/l)^{m-1}`, then the `n`-th derivative of
`g ∘ f` is bounded by `(∑_part C_{|part|} ∏ D_{|B|}) h (b'/l)^{n-1} M`.  The
exponent `n - 1` is exact: for an ordered partition `part` of `Fin n`, the power
of `b'/l` is `(|part| - 1) + ∑_B (|B| - 1) = n - 1`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff

namespace RieszChaos

lemma orderedFinpartition_sum_partSize {n : ℕ} (part : OrderedFinpartition n) :
    ∑ m : Fin part.length, part.partSize m = n := by
  have hcard := Fintype.card_congr part.equivSigma
  simpa [Fintype.card_sigma, Fintype.card_fin] using hcard

lemma orderedFinpartition_exp_identity {n : ℕ} (hn : 1 ≤ n) (part : OrderedFinpartition n) :
    (∑ m : Fin part.length, (part.partSize m - 1)) + (part.length - 1) = n - 1 := by
  have hsum := orderedFinpartition_sum_partSize part
  have hlen : 1 ≤ part.length := part.length_pos (by omega)
  have h1 : (∑ m : Fin part.length, (part.partSize m - 1)) + part.length = n := by
    have haux : ∑ m : Fin part.length, ((part.partSize m - 1) + 1) = n := by
      rw [show (∑ m : Fin part.length, ((part.partSize m - 1) + 1)) =
          ∑ m : Fin part.length, part.partSize m from ?_, hsum]
      refine Finset.sum_congr rfl ?_
      intro m _
      have := part.partSize_pos m
      omega
    rw [Finset.sum_add_distrib] at haux
    simpa using haux
  omega

/-- Faà di Bruno with the exact `(b'/l)^{n-1}` scaling of `eq:links`.
If the `k`-th derivative of `g` at `f x` is at most `C k * hb * c^(k-1)` and
the `m`-th derivative of `f` at `x` is at most `D m * c^(m-1)`, then the
`n`-th derivative of `g ∘ f` at `x` is at most
`(∑ part : OrderedFinpartition n, C part.length * ∏ m, D (part.partSize m)) * hb * c^(n-1)`. -/
theorem norm_iteratedFDeriv_comp_scaled
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} {n : ℕ} (hn : 1 ≤ n)
    (hg : ContDiffAt ℝ (n : WithTop ℕ∞) g (f x))
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f x)
    {c hb : ℝ} {C D : ℕ → ℝ}
    (hC : ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k g (f x)‖ ≤ C k * hb * c ^ (k - 1))
    (hD : ∀ m, 1 ≤ m → m ≤ n → ‖iteratedFDeriv ℝ m f x‖ ≤ D m * c ^ (m - 1)) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤
      (∑ part : OrderedFinpartition n,
        C part.length * (∏ m : Fin part.length, D (part.partSize m))) * hb * c ^ (n - 1) := by
  rw [iteratedFDeriv_comp hg hf (le_rfl : (n : WithTop ℕ∞) ≤ (n : WithTop ℕ∞))]
  set q : FormalMultilinearSeries ℝ F G := ftaylorSeries ℝ g (f x) with hqdef
  set p : FormalMultilinearSeries ℝ E F := ftaylorSeries ℝ f x with hpdef
  change ‖FormalMultilinearSeries.taylorComp q p n‖ ≤ _
  rw [FormalMultilinearSeries.taylorComp]
  calc ‖∑ part : OrderedFinpartition n, q.compAlongOrderedFinpartition p part‖
      ≤ ∑ part : OrderedFinpartition n, ‖q.compAlongOrderedFinpartition p part‖ :=
        norm_sum_le _ _
    _ ≤ ∑ part : OrderedFinpartition n,
          ‖q part.length‖ * ∏ m : Fin part.length, ‖p (part.partSize m)‖ := by
        refine Finset.sum_le_sum ?_
        intro part _
        exact part.norm_compAlongOrderedFinpartition_le _ _
    _ ≤ ∑ part : OrderedFinpartition n,
          (C part.length * hb * c ^ (part.length - 1)) *
            ∏ m : Fin part.length, (D (part.partSize m) * c ^ (part.partSize m - 1)) := by
        refine Finset.sum_le_sum ?_
        intro part _
        have hlen1 : 1 ≤ part.length := part.length_pos (by omega)
        have hlen : part.length ≤ n := part.length_le
        have hqle : ‖q part.length‖ ≤ C part.length * hb * c ^ (part.length - 1) := by
          change ‖iteratedFDeriv ℝ part.length g (f x)‖ ≤ _
          exact hC part.length hlen1 hlen
        have hp : ∀ m : Fin part.length,
            ‖p (part.partSize m)‖ ≤ D (part.partSize m) * c ^ (part.partSize m - 1) := by
          intro m
          have h1 : 1 ≤ part.partSize m := part.partSize_pos m
          have h2 : part.partSize m ≤ n := part.partSize_le m
          change ‖iteratedFDeriv ℝ (part.partSize m) f x‖ ≤ _
          exact hD (part.partSize m) h1 h2
        exact mul_le_mul hqle
          (Finset.prod_le_prod₀ (fun m _ => norm_nonneg _) (fun m _ => hp m))
          (Finset.prod_nonneg fun m _ => norm_nonneg _)
          (le_trans (norm_nonneg _) hqle)
    _ = (∑ part : OrderedFinpartition n,
          C part.length * (∏ m : Fin part.length, D (part.partSize m))) * hb * c ^ (n - 1) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro part _
        rw [Finset.prod_mul_distrib]
        have hprod_pow : (∏ x : Fin part.length, c ^ (part.partSize x - 1)) =
            c ^ (∑ x : Fin part.length, (part.partSize x - 1)) := by
          simpa using (Finset.prod_pow_eq_pow_sum Finset.univ
            (fun x : Fin part.length => part.partSize x - 1) c)
        rw [hprod_pow]
        have hexp := orderedFinpartition_exp_identity hn part
        have hpow : c ^ (part.length - 1) * c ^ (∑ x : Fin part.length, (part.partSize x - 1)) =
            c ^ (n - 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc C part.length * hb * c ^ (part.length - 1) *
              ((∏ x : Fin part.length, D (part.partSize x)) * c ^ (∑ x, (part.partSize x - 1)))
            = (C part.length * (∏ x : Fin part.length, D (part.partSize x)) * hb) *
                (c ^ (part.length - 1) * c ^ (∑ x, (part.partSize x - 1))) := by ring
          _ = (C part.length * (∏ x : Fin part.length, D (part.partSize x)) * hb) * c ^ (n - 1) := by
                rw [hpow]
          _ = (C part.length * (∏ x : Fin part.length, D (part.partSize x))) * hb * c ^ (n - 1) := by
                ring

/-- `scaledRelativePath` is `C^j` when both path families are. -/
lemma contDiff_scaledRelativePath
    {b h lval : ℝ} {γ₁ γ₂ : ℝ → Phase → Phase} {j : ℕ}
    (h₁ : ScaledPathDerivInput b h lval γ₁ j)
    (h₂ : ScaledPathDerivInput b h lval γ₂ j)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) h) :
    ContDiff ℝ (j : WithTop ℕ∞) (scaledRelativePath b h γ₁ γ₂ r) := by
  have h1 := h₁.contDiff r hr
  have h2 := h₂.contDiff r hr
  have hsub : ContDiff ℝ (j : WithTop ℕ∞)
      ((fun w : Phase × Phase => scaledPath b h γ₁ r w.1) -
        (fun w : Phase × Phase => scaledPath b h γ₂ r w.2)) :=
    (h1.comp contDiff_fst).sub (h2.comp contDiff_snd)
  convert hsub using 1
  funext w
  rfl

/-- Derivative bound for `scaledRelativePath` obtained from the two path inputs. -/
lemma scaledRelativePath_deriv_bound
    {b h lval : ℝ} {γ₁ γ₂ : ℝ → Phase → Phase} {j : ℕ}
    (h₁ : ScaledPathDerivInput b h lval γ₁ j)
    (h₂ : ScaledPathDerivInput b h lval γ₂ j)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) h)
    {m : ℕ} (hm1 : 1 ≤ m) (hmj : m ≤ j) (w : Phase × Phase) :
    ‖iteratedFDeriv ℝ m (scaledRelativePath b h γ₁ γ₂ r) w‖ ≤
      (h₁.D m + h₂.D m) * (b / lval) ^ (m - 1) := by
  set f₁ := scaledPath b h γ₁ r
  set f₂ := scaledPath b h γ₂ r
  have hmle : (m : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hmj
  have hcd₁m : ContDiff ℝ (m : WithTop ℕ∞) f₁ := (h₁.contDiff r hr).of_le hmle
  have hcd₂m : ContDiff ℝ (m : WithTop ℕ∞) f₂ := (h₂.contDiff r hr).of_le hmle
  have hg₁cd : ContDiff ℝ (m : WithTop ℕ∞) (fun w : Phase × Phase => f₁ w.1) :=
    hcd₁m.comp contDiff_fst
  have hg₂cd : ContDiff ℝ (m : WithTop ℕ∞) (fun w : Phase × Phase => f₂ w.2) :=
    hcd₂m.comp contDiff_snd
  have hsub := iteratedFDeriv_sub hg₁cd hg₂cd
  have heq : scaledRelativePath b h γ₁ γ₂ r =
      (fun w : Phase × Phase => f₁ w.1) - (fun w : Phase × Phase => f₂ w.2) := rfl
  rw [heq, hsub]
  refine (norm_sub_le _ _).trans ?_
  have hbound₁ : ‖iteratedFDeriv ℝ m (fun w : Phase × Phase => f₁ w.1) w‖ ≤
      h₁.D m * (b / lval) ^ (m - 1) := by
    have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
      (ContinuousLinearMap.fst ℝ Phase Phase) hcd₁m w
      (le_rfl : (m : WithTop ℕ∞) ≤ (m : WithTop ℕ∞))
    change ‖iteratedFDeriv ℝ m (f₁ ∘ (ContinuousLinearMap.fst ℝ Phase Phase)) w‖ ≤ _
    rw [hcomp]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : (∏ _ : Fin m, ‖ContinuousLinearMap.fst ℝ Phase Phase‖) ≤ 1 := by
      calc (∏ _ : Fin m, ‖ContinuousLinearMap.fst ℝ Phase Phase‖)
          ≤ ∏ _ : Fin m, (1 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
            intro i _
            exact ContinuousLinearMap.norm_fst_le ℝ Phase Phase
        _ = 1 := by simp
    calc ‖iteratedFDeriv ℝ m f₁ w.1‖ *
            ∏ _ : Fin m, ‖ContinuousLinearMap.fst ℝ Phase Phase‖
        ≤ ‖iteratedFDeriv ℝ m f₁ w.1‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ m f₁ w.1‖ := mul_one _
      _ ≤ h₁.D m * (b / lval) ^ (m - 1) := h₁.deriv r hr m hm1 hmj w.1
  have hbound₂ : ‖iteratedFDeriv ℝ m (fun w : Phase × Phase => f₂ w.2) w‖ ≤
      h₂.D m * (b / lval) ^ (m - 1) := by
    have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
      (ContinuousLinearMap.snd ℝ Phase Phase) hcd₂m w
      (le_rfl : (m : WithTop ℕ∞) ≤ (m : WithTop ℕ∞))
    change ‖iteratedFDeriv ℝ m (f₂ ∘ (ContinuousLinearMap.snd ℝ Phase Phase)) w‖ ≤ _
    rw [hcomp]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : (∏ _ : Fin m, ‖ContinuousLinearMap.snd ℝ Phase Phase‖) ≤ 1 := by
      calc (∏ _ : Fin m, ‖ContinuousLinearMap.snd ℝ Phase Phase‖)
          ≤ ∏ _ : Fin m, (1 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
            intro i _
            exact ContinuousLinearMap.norm_snd_le ℝ Phase Phase
        _ = 1 := by simp
    calc ‖iteratedFDeriv ℝ m f₂ w.2‖ *
            ∏ _ : Fin m, ‖ContinuousLinearMap.snd ℝ Phase Phase‖
        ≤ ‖iteratedFDeriv ℝ m f₂ w.2‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ m f₂ w.2‖ := mul_one _
      _ ≤ h₂.D m * (b / lval) ^ (m - 1) := h₂.deriv r hr m hm1 hmj w.2
  calc ‖iteratedFDeriv ℝ m (fun w : Phase × Phase => f₁ w.1) w‖ +
          ‖iteratedFDeriv ℝ m (fun w : Phase × Phase => f₂ w.2) w‖
      ≤ h₁.D m * (b / lval) ^ (m - 1) + h₂.D m * (b / lval) ^ (m - 1) :=
          add_le_add hbound₁ hbound₂
    _ = (h₁.D m + h₂.D m) * (b / lval) ^ (m - 1) := by ring

/-- Composition bound for the scaled force along the scaled relative path:
the `j`-th derivative of `w ↦ Q̃(scaledRelativePath r w)` is at most
`predictionLinkConstant * h * M * (b'/l)^{j-1}`, evaluated pointwise. -/
lemma scaledRelative_comp_deriv_bound
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ} {j : ℕ} (hj : 1 ≤ j)
    {γ₁ γ₂ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (h₂ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₂ j)
    (hQsmooth : ContDiff ℝ (j : ℕ∞)
      (fun q : Phase =>
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (signH row N)) (w : Phase × Phase) :
    ‖iteratedFDeriv ℝ j
      (fun w' : Phase × Phase =>
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
          (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w')) w‖ ≤
      predictionLinkConstant hQ h₁ h₂ *
        (signH row N *
          predictionMScaled row N lval (signBPrime row N) (signH row N)
            (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w)) *
        (signBPrime row N / lval) ^ (j - 1) := by
  set p := scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w
  have hcomp := norm_iteratedFDeriv_comp_scaled
    (E := Phase × Phase) (F := Phase) (G := Pos) (n := j) (hn := hj)
    (g := fun q : Phase =>
      scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q)
    (f := scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r)
    (x := w)
    (c := signBPrime row N / lval)
    (hb := signH row N * predictionMScaled row N lval (signBPrime row N) (signH row N) p)
    (C := hQ.C)
    (D := fun m => h₁.D m + h₂.D m)
    hQsmooth.contDiffAt
    ((contDiff_scaledRelativePath (b := signBPrime row N) (h := signH row N)
      (lval := lval) h₁ h₂ hr).contDiffAt) ?_ ?_
  · simpa only [predictionLinkConstant, Function.comp_def] using hcomp
  · intro k hk1 hkj
    have h := hQ.deriv k hk1 hkj p
    calc ‖iteratedFDeriv ℝ k
          (fun q : Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q) p‖
        ≤ hQ.C k * (signBPrime row N / lval) ^ (k - 1) *
            signH row N * predictionMScaled row N lval (signBPrime row N) (signH row N) p := h
      _ = hQ.C k * (signH row N *
            predictionMScaled row N lval (signBPrime row N) (signH row N) p) *
            (signBPrime row N / lval) ^ (k - 1) := by ring
  · intro m hm1 hmj
    exact scaledRelativePath_deriv_bound h₁ h₂ hr hm1 hmj w

end RieszChaos
