module

public import RieszChaos.ProofsB.SignCore.SgmC3Count

/-! # The hypothesis of the counting lemma, from the forest estimate T4 -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

variable {N : ℕ}

/-- The constant factors of the forest bound, in the order used by the counting lemma. -/
theorem sgmc3_ofReal_factor (N : ℕ) (κ η' L : ℝ) (m : ℕ) (A4 : ℝ≥0∞) (hA4 : A4 ≠ ⊤)
    (hL : 0 ≤ L) (hN : 1 ≤ N) :
    ENNReal.ofReal (2 * (N : ℝ) ^ κ * (4 : ℝ) ^ (3 * (m + 1)) * A4.toReal * (N : ℝ) ^ η' * L) =
      ENNReal.ofReal (2 * (N : ℝ) ^ κ) * (4 : ℝ≥0∞) ^ (3 * (m + 1)) * A4 *
        ENNReal.ofReal ((N : ℝ) ^ η') * ENNReal.ofReal L := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_toReal hA4]
  norm_num

/-- The bound for one forest with links on `T'` and the seed, the hypothesis of the counting
lemma `sgt_count`. -/
theorem sgmc3_count_hyp (D : CutTrial) (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (n : ℕ) {r : ℕ}
    (blocks : Fin r → SignBlock N) (hM : SgmcMult D blocks) (hd : SignBlocksDisjoint blocks)
    (u : Fin r → ℝ) (hu : ∀ e, u e ∈ Icc 0 (signH D.row N)) (κ δ₀ δ : ℝ) (m K : ℕ)
    (hm : K + 2 * r ≤ m) (A4 : ℝ≥0∞) (hA4 : A4 ≠ ⊤) (η' : ℝ)
    (hsub : sgmcSet D κ δ₀ blocks s ⊆ cut_tri_good_marks D s N δ)
    (hS' : MeasurableSet (cut_tri_good_marks D s N δ))
    (hT : ∀ (ι : Type) [Fintype ι] (F : CutForest (N := N) ι m) (κ' : ι → SgtKind),
      (∀ a t S, κ' a = SgtKind.potential t S → t ∈ Icc 0 (signH D.row N) ∧ Measurable S) →
      (∫⁻ Z in cut_tri_good_marks D s N δ,
          ∏ a, sgtVal D n N s (F.child a) (F.parent (F.child a)) Z (κ' a)
            ∂productLaw (D.F N) s N) ≤
        (4 : ℝ≥0∞) ^ ((m + 1) * 3 * Fintype.card ι) *
          ∏ a, (A4 * ENNReal.ofReal ((N : ℝ) ^ η') * sgtCost D.row N (κ' a)))
    (T' : Finset (Sym2 (Fin N))) (hcard : T'.card ≤ K) (hdiag : ∀ e ∈ T', ¬ e.IsDiag)
    (hdis : Disjoint T' (sgmc3_seed blocks))
    (hac : (SimpleGraph.fromEdgeSet ((T' ∪ sgmc3_seed blocks : Finset (Sym2 (Fin N))) :
      Set (Sym2 (Fin N)))).IsAcyclic) :
    (∫⁻ Z, (sgmcSet D κ δ₀ blocks s).indicator
        (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z *
        ∏ e ∈ T', ENNReal.ofReal (sgmLink D N s κ Z e) ∂productLaw (D.F N) s N) ≤
      ((4 : ℝ≥0∞) ^ (3 * (m + 1) * (sgmc3_seed blocks).card) *
        ∏ x ∈ sgmc3_seed blocks,
          (A4 * ENNReal.ofReal ((N : ℝ) ^ η') * sgtCost D.row N (sgmc3_kind D blocks u x))) *
      ENNReal.ofReal (2 * (N : ℝ) ^ κ * (4 : ℝ) ^ (3 * (m + 1)) * A4.toReal * (N : ℝ) ^ η' *
        (G.linkD D.row N * signH D.row N ^ 2 / N)) ^ T'.card := by
  classical
  have hFdiag : ∀ e ∈ T' ∪ sgmc3_seed blocks, ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · exact hdiag e h
    · obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.1 h
      exact sgmc3_blockEdges_nondiag _ e hf
  have hFcard : (T' ∪ sgmc3_seed blocks).card ≤ m := by
    rw [Finset.card_union_of_disjoint hdis]
    have := sgmc3_seed_card blocks
    omega
  obtain ⟨ι, instι, Fo, hG1, hG2, hG3⟩ :=
    sgmc3_forest_of_edges (T' ∪ sgmc3_seed blocks) hFdiag hac m hFcard
  -- the kinds of the forest edges
  have hκ' : ∀ a t S, sgmc3_kind D blocks u s(Fo.child a, Fo.parent (Fo.child a)) =
      SgtKind.potential t S → t ∈ Icc 0 (signH D.row N) ∧ Measurable S := by
    intro a t S h
    obtain ⟨e, ht, hS⟩ := sgmc3_kind_pot_inv D blocks u _ t S h
    refine ⟨?_, ?_⟩
    · rw [ht]
      exact hu e
    · rw [hS]
      exact sgmc3_S_measurable D hN
  have hT4 := hT ι Fo (fun a => sgmc3_kind D blocks u s(Fo.child a, Fo.parent (Fo.child a))) hκ'
  -- the pointwise bound
  have hpt : ∀ Z : Config N,
      (sgmcSet D κ δ₀ blocks s).indicator
          (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z *
        ∏ e ∈ T', ENNReal.ofReal (sgmLink D N s κ Z e) ≤
      (cut_tri_good_marks D s N δ).indicator
        (fun Z => ENNReal.ofReal (2 * (N : ℝ) ^ κ) ^ T'.card *
          ∏ x ∈ T' ∪ sgmc3_seed blocks, sgmc3_val D n s blocks u Z x) Z := by
    intro Z
    by_cases hZ : Z ∈ sgmcSet D κ δ₀ blocks s
    · rw [Set.indicator_apply, if_pos hZ, Set.indicator_apply, if_pos (hsub hZ)]
      have hlink : ∏ e ∈ T', ENNReal.ofReal (sgmLink D N s κ Z e) =
          ENNReal.ofReal (2 * (N : ℝ) ^ κ) ^ T'.card * ∏ x ∈ T', sgmc3_val D n s blocks u Z x := by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e he => ?_
        exact sgmc3_link_fact D n s κ blocks u Z e
          (fun h => Finset.disjoint_left.1 hdis he h)
      rw [hlink, Finset.prod_union hdis]
      calc ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z) *
            (ENNReal.ofReal (2 * (N : ℝ) ^ κ) ^ T'.card * (∏ x ∈ T', sgmc3_val D n s blocks u Z x))
          = ENNReal.ofReal (2 * (N : ℝ) ^ κ) ^ T'.card *
            (∏ x ∈ T', sgmc3_val D n s blocks u Z x) *
            ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z) := by ring
        _ ≤ ENNReal.ofReal (2 * (N : ℝ) ^ κ) ^ T'.card *
            (∏ x ∈ T', sgmc3_val D n s blocks u Z x) *
            (∏ x ∈ sgmc3_seed blocks, sgmc3_val D n s blocks u Z x) :=
          by gcongr; exact sgmc3_seed_bound D n hN s blocks u Z hd hM
        _ = ENNReal.ofReal (2 * (N : ℝ) ^ κ) ^ T'.card *
            ((∏ x ∈ T', sgmc3_val D n s blocks u Z x) *
              (∏ x ∈ sgmc3_seed blocks, sgmc3_val D n s blocks u Z x)) := by ring
    · rw [Set.indicator_apply, if_neg hZ, zero_mul]
      simp
  beta_reduce at hT4
  have hfun : ∀ Z : Config N, ∏ x ∈ T' ∪ sgmc3_seed blocks, sgmc3_val D n s blocks u Z x =
      ∏ a, sgmc3_val D n s blocks u Z s(Fo.child a, Fo.parent (Fo.child a)) := fun Z =>
    (sgmc3_prod_image (T' ∪ sgmc3_seed blocks) (fun a => s(Fo.child a, Fo.parent (Fo.child a)))
      hG1 hG2 hG3 (fun x => sgmc3_val D n s blocks u Z x)).symm
  have hint : ∫⁻ Z, (cut_tri_good_marks D s N δ).indicator
      (fun Z => ENNReal.ofReal (2 * (N : ℝ) ^ κ) ^ T'.card *
        ∏ x ∈ T' ∪ sgmc3_seed blocks, sgmc3_val D n s blocks u Z x) Z ∂productLaw (D.F N) s N =
      ENNReal.ofReal (2 * (N : ℝ) ^ κ) ^ T'.card * ∫⁻ Z in cut_tri_good_marks D s N δ,
        ∏ a, sgmc3_val D n s blocks u Z s(Fo.child a, Fo.parent (Fo.child a))
          ∂productLaw (D.F N) s N := by
    rw [lintegral_indicator hS', ← lintegral_const_mul' _ _
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun Z => ?_
    rw [hfun Z]
  have hcardι : Fintype.card ι = T'.card + (sgmc3_seed blocks).card := by
    have hinj : Function.Injective (fun a => s(Fo.child a, Fo.parent (Fo.child a))) :=
      fun a b h => hG3 a b h
    rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hinj, ← Finset.card_union_of_disjoint hdis]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact hG1 a
    · intro hx
      exact hG2 x hx
  have hprodF := sgmc3_prod_image (T' ∪ sgmc3_seed blocks)
    (fun a => s(Fo.child a, Fo.parent (Fo.child a))) hG1 hG2 hG3
    (fun x => A4 * ENNReal.ofReal ((N : ℝ) ^ η') * sgtCost D.row N (sgmc3_kind D blocks u x))
  have hprodT : ∏ x ∈ T', (A4 * ENNReal.ofReal ((N : ℝ) ^ η') *
      sgtCost D.row N (sgmc3_kind D blocks u x)) =
      (A4 * ENNReal.ofReal ((N : ℝ) ^ η') * ENNReal.ofReal (G.linkD D.row N * signH D.row N ^ 2 / N)) ^
        T'.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [sgmc3_kind_link D blocks u (fun h => Finset.disjoint_left.1 hdis hx h)]
    rfl
  have hexp : (m + 1) * 3 * (T'.card + (sgmc3_seed blocks).card) =
      3 * (m + 1) * T'.card + 3 * (m + 1) * (sgmc3_seed blocks).card := by ring
  calc ∫⁻ Z, (sgmcSet D κ δ₀ blocks s).indicator
          (fun Z => ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z)) Z *
          ∏ e ∈ T', ENNReal.ofReal (sgmLink D N s κ Z e) ∂productLaw (D.F N) s N
      ≤ ∫⁻ Z, (cut_tri_good_marks D s N δ).indicator
          (fun Z => ENNReal.ofReal (2 * (N : ℝ) ^ κ) ^ T'.card *
            ∏ x ∈ T' ∪ sgmc3_seed blocks, sgmc3_val D n s blocks u Z x) Z ∂productLaw (D.F N) s N :=
        lintegral_mono fun Z => hpt Z
    _ = ENNReal.ofReal (2 * (N : ℝ) ^ κ) ^ T'.card * ∫⁻ Z in cut_tri_good_marks D s N δ,
        ∏ a, sgmc3_val D n s blocks u Z s(Fo.child a, Fo.parent (Fo.child a))
          ∂productLaw (D.F N) s N := hint
    _ ≤ ENNReal.ofReal (2 * (N : ℝ) ^ κ) ^ T'.card *
        ((4 : ℝ≥0∞) ^ ((m + 1) * 3 * Fintype.card ι) *
          ∏ a, (A4 * ENNReal.ofReal ((N : ℝ) ^ η') *
            sgtCost D.row N (sgmc3_kind D blocks u s(Fo.child a, Fo.parent (Fo.child a))))) := by
        gcongr
        exact hT4
    _ = ((4 : ℝ≥0∞) ^ (3 * (m + 1) * (sgmc3_seed blocks).card) *
        ∏ x ∈ sgmc3_seed blocks,
          (A4 * ENNReal.ofReal ((N : ℝ) ^ η') * sgtCost D.row N (sgmc3_kind D blocks u x))) *
      ENNReal.ofReal (2 * (N : ℝ) ^ κ * (4 : ℝ) ^ (3 * (m + 1)) * A4.toReal * (N : ℝ) ^ η' *
        (G.linkD D.row N * signH D.row N ^ 2 / N)) ^ T'.card := by
        rw [hcardι, hprodF, Finset.prod_union hdis, hprodT, hexp, pow_add, pow_mul,
          sgmc3_ofReal_factor N κ η' _ m A4 hA4
            (div_nonneg (mul_nonneg (by unfold G.linkD; positivity) (sq_nonneg _))
              (by positivity)) hN]
        ring

end RieszChaos.ProofsB
