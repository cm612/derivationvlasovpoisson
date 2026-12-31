module

public import RieszChaos.ProofsB.SignCore.SgmCDefs
public import RieszChaos.ProofsB.SignCore.SgmB2

/-! C1 (`sgmc_meas`): measurability of the dominating function and of the good set. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

lemma sgmm_ite {α : Type*} [MeasurableSpace α] {p : Prop} [Decidable p] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => if p then f x else g x) := by
  by_cases h : p
  · simpa [h] using hf
  · simpa [h] using hg

lemma sgmm_linkWeight (D : CutTrial) {N : ℕ} (s : ℝ) (i k : Fin N) :
    Measurable (fun Z : Config N => G.linkWeight D.row N D.flow.Φ s Z i k) := by
  have hH := measurable_predictionH D.row N (signB D.row N) (flow := D.flow) s i k
  have hHp := measurable_predictionH D.row N (signBPrime D.row N) (flow := D.flow) s i k
  unfold G.linkWeight G.linkH G.linkHPrime
  exact (hH.add (hHp.div_const _)).add (hH.const_mul _)

lemma sgmm_link (D : CutTrial) {N : ℕ} (s κ : ℝ) (q : Sym2 (Fin N)) :
    Measurable (fun Z : Config N => sgmLink D N s κ Z q) := by
  refine Sym2.ind (motive := fun q : Sym2 (Fin N) => Measurable (fun Z : Config N => sgmLink D N s κ Z q))
    (fun i k => ?_) q
  show Measurable (fun Z : Config N => (N : ℝ) ^ κ *
    (G.linkWeight D.row N D.flow.Φ s Z i k + G.linkWeight D.row N D.flow.Φ s Z k i))
  exact ((sgmm_linkWeight D s i k).add (sgmm_linkWeight D s k i)).const_mul _

lemma sgmm_sgtW {ι : Type} {N : ℕ} (lam : ι → Finset (Fin N)) (w : Config N → Sym2 (Fin N) → ℝ)
    (hw : ∀ q, Measurable (fun Z => w Z q)) (q : Sym2 (ι ⊕ SgtOut lam)) :
    Measurable (fun Z => sgtW lam (w Z) q) := by
  refine Sym2.ind (motive := fun q : Sym2 (ι ⊕ SgtOut lam) => Measurable (fun Z => sgtW lam (w Z) q))
    (fun a b => ?_) q
  by_cases h : a = b
  · simp [sgtW, h]
  · simp only [sgtW, Sym2.lift_mk, h, if_false]
    exact Finset.measurable_sum _ (fun p _ => Finset.measurable_sum _ (fun q' _ => hw _))

lemma sgmm_sgwAn {V : Type*} [Fintype V] {N : ℕ} (ω : Config N → Sym2 V → ℝ) (m : ℕ)
    (A : Finset V) (hω : ∀ e, Measurable (fun Z => ω Z e)) :
    Measurable (fun Z => sgwAn (ω Z) m A) := by
  unfold sgwAn
  by_cases hA : A.card ≤ 1
  · simp only [if_pos hA]
    exact measurable_const
  · simp only [if_neg hA]
    refine Finset.measurable_sum _ (fun G _ => ?_)
    by_cases hc : G.card ≤ m ∧ SgwConn G ∧ A ⊆ sgwVerts G
    · simp only [if_pos hc]
      exact Finset.measurable_prod _ (fun e _ => hω e)
    · simp only [if_neg hc]
      exact measurable_const

lemma sgmm_sgwBlock {ι L : Type} [Fintype ι] [Fintype L] {N : ℕ}
    (ω : Config N → Sym2 (ι ⊕ L) → ℝ) (hω : ∀ q, Measurable (fun Z => ω Z q)) (m : ℕ)
    (E : Finset ι) : Measurable (fun Z => sgwBlock (ω Z) m E) := by
  unfold sgwBlock
  exact sgmm_sgwAn ω m _ hω

lemma sgmm_sgqHull {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (W : Config N → Finset ι → ℝ) (hW : ∀ F, Measurable (fun Z => W Z F)) (E : Finset ι) :
    Measurable (fun Z => sgqHull (W Z) E) := by
  unfold sgqHull
  by_cases hE : E.card ≤ 1
  · simp only [if_pos hE]
    exact measurable_const
  · simp only [if_neg hE]
    refine Finset.measurable_sum _ (fun 𝓕 _ => ?_)
    by_cases hc : SgqConn 𝓕 ∧ E ⊆ 𝓕.sup id
    · simp only [if_pos hc]
      exact Finset.measurable_prod _ (fun F _ => hW F)
    · simp only [if_neg hc]
      exact measurable_const

lemma sgmm_sgqPrice {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (W : Config N → Finset ι → ℝ) (hW : ∀ E, Measurable (fun Z => W Z E)) (β : ℝ) :
    Measurable (fun Z => sgqPrice (W Z) β) := by
  unfold sgqPrice
  refine Finset.measurable_sum _ (fun Q _ => ?_)
  refine Finset.measurable_prod _ (fun E _ => ?_)
  by_cases hE : E.card = 1
  · simp only [if_pos hE]
    exact measurable_const
  · simp only [if_neg hE]
    exact hW E

lemma sgmm_cutW (D : CutTrial) {r N : ℕ} (κ : ℝ) (blocks : Fin r → SignBlock N) (s : ℝ) :
    ∀ q, Measurable (fun Z : Config N => sgmcW₀ D κ blocks s Z q) := fun q =>
  sgmm_sgtW (fun e => (blocks e).indices) (fun Z => sgmLink D N s κ Z)
    (fun q' => sgmm_link D s κ q') q

lemma sgmm_T {r N : ℕ} (blocks : Fin r → SignBlock N) (hv : ∀ e, (blocks e).valid) :
    Measurable (fun Z : Config N => sgmcT blocks Z) := by
  unfold sgmcT
  exact Finset.measurable_prod _ (fun e _ =>
    continuous_abs.measurable.comp (measurable_multiplierApply (blocks e) (hv e)))

lemma sgmm_V (D : CutTrial) {r N : ℕ} (hN : 1 ≤ N) (n : ℕ) {s : ℝ}
    (blocks : Fin r → SignBlock N) (u : Fin r → ℝ) :
    Measurable (fun Z : Config N => sgmcV D n blocks s u Z) := by
  unfold sgmcV
  refine Finset.measurable_prod _ (fun e _ => ?_)
  have hsc : Continuous (fun z : Phase => scalePhase (signBPrime D.row N) (signH D.row N) z) := by
    have h1 : Continuous fun z : Phase => z.1 := continuous_fst
    have h2 : Continuous fun z : Phase => z.2 := continuous_snd
    exact (h1.const_smul ((signBPrime D.row N)⁻¹)).prodMk
      (h2.const_smul ((signH D.row N) / (signBPrime D.row N)))
  have hend : Measurable (fun Z : Config N => scalePhase (signBPrime D.row N) (signH D.row N)
      (predictedPath D.α D.χ D.row D.flow.Φ n s N (sgaLeft (blocks e)) (sgaRight (blocks e))
        (sgaRight (blocks e)) (u e) Z -
      predictedPath D.α D.χ D.row D.flow.Φ n s N (sgaLeft (blocks e)) (sgaRight (blocks e))
        (sgaLeft (blocks e)) (u e) Z)) :=
    hsc.measurable.comp ((measurable_predictedPath_fixed D.hχ D.row D.flow n s N
      (sgaLeft (blocks e)) (sgaRight (blocks e)) (sgaRight (blocks e)) (u e)).sub
      (measurable_predictedPath_fixed D.hχ D.row D.flow n s N
        (sgaLeft (blocks e)) (sgaRight (blocks e)) (sgaLeft (blocks e)) (u e)))
  exact continuous_abs.measurable.comp ((sgmb_smooth D hN).continuous.measurable.comp hend)

end RieszChaos.ProofsB
