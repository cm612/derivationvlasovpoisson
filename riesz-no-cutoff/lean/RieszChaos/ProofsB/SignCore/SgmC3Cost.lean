module

public import RieszChaos.ProofsB.SignCore.SgmC3Kind
public import RieszChaos.ProofsB.SignCore.SgmB2

/-! # The cost of the seeds (C3.2) -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

variable {N : ℕ}

/-- The product over the seed is the product over the blocks of the products over their edges. -/
theorem sgmc3f_seed_prod_gen {r : ℕ} (blocks : Fin r → SignBlock N) (hd : SignBlocksDisjoint blocks)
    (f : Sym2 (Fin N) → ℝ≥0∞) :
    ∏ x ∈ sgmc3_seed blocks, f x = ∏ e, ∏ x ∈ sgmc3_blockEdges (blocks e), f x := by
  classical
  rw [sgmc3_seed, Finset.prod_biUnion]
  intro e _ e' _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx hx'
  refine Sym2.ind (fun a b hx hx' => ?_) x hx hx'
  exact Finset.disjoint_left.1 (hd hne) (sgmc3_blockEdges_mem _ _ hx a (Sym2.mem_mk_left a b))
    (sgmc3_blockEdges_mem _ _ hx' a (Sym2.mem_mk_left a b))

/-- The product of the bounds of the blocks, in the form of one `ofReal`. -/
theorem sgmc3f_prod_bound {r : ℕ} (blocks : Fin r → SignBlock N) (Q M : ℝ) (hQ : 0 ≤ Q)
    (hM : 0 ≤ M) :
    ∏ e, ENNReal.ofReal (Q * (if (blocks e).isTriple then M else 1)) =
      ENNReal.ofReal (Q ^ r * M ^ signTripleCount blocks) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun e _ => by
    split_ifs
    · exact mul_nonneg hQ hM
    · simpa using hQ)]
  congr 1
  have hg : ∏ e, (if (blocks e).isTriple then M else 1) =
      ∏ e : Fin r, M ^ (if (blocks e).isTriple then 1 else 0) :=
    Finset.prod_congr rfl fun e _ => by split_ifs <;> simp
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hg,
    Finset.prod_pow_eq_pow_sum]
  rfl

/-- One block of the seed: the cost of its potential and of its visit, bounded by the
constant `Q` of the block, times the factor of the triple. -/
theorem sgmc3f_block_le (p : Prop) [Decidable p] (A4 : ℝ≥0∞) (a x W M b : ℝ) (P V : ℝ≥0∞)
    (hA : A4 = ENNReal.ofReal a) (ha : 0 ≤ a) (hx : 1 ≤ x) (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hab : a ≤ b) (hb1 : 1 ≤ b) (hP : P ≤ ENNReal.ofReal W) (hV : p → V = ENNReal.ofReal M) :
    A4 * ENNReal.ofReal x * P * (if p then A4 * ENNReal.ofReal x * V else 1) ≤
      ENNReal.ofReal ((b * x) * (b * x) * W * (if p then M else 1)) := by
  have hx0 : 0 ≤ x := by linarith
  subst hA
  have hax : 0 ≤ a * x := mul_nonneg ha hx0
  have hbx0 : 0 ≤ b * x := mul_nonneg (by linarith) hx0
  have hax' : a * x ≤ b * x := mul_le_mul_of_nonneg_right hab hx0
  have hbx1 : b * x ≤ (b * x) * (b * x) := by
    have h1 : 1 ≤ b * x := by nlinarith
    nlinarith
  have hbx : a * x ≤ (b * x) * (b * x) := hax'.trans hbx1
  have hAx : ENNReal.ofReal a * ENNReal.ofReal x = ENNReal.ofReal (a * x) :=
    (ENNReal.ofReal_mul ha).symm
  have hPW : ENNReal.ofReal (a * x) * P ≤ ENNReal.ofReal (a * x * W) := by
    rw [ENNReal.ofReal_mul hax]
    gcongr
  by_cases hp : p
  · have hax2 : (a * x) * (a * x) ≤ (b * x) * (b * x) := mul_le_mul hax' hax' hax hbx0
    have hle : a * x * W * (a * x * M) ≤ (b * x) * (b * x) * W * M := by
      have h2 : a * x * W * (a * x * M) = ((a * x) * (a * x)) * (W * M) := by ring
      have h3 : (b * x) * (b * x) * W * M = ((b * x) * (b * x)) * (W * M) := by ring
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_right hax2 (mul_nonneg hW hM)
    simp only [if_pos hp, hV hp]
    calc ENNReal.ofReal a * ENNReal.ofReal x * P *
          (ENNReal.ofReal a * ENNReal.ofReal x * ENNReal.ofReal M)
        = (ENNReal.ofReal (a * x) * P) * (ENNReal.ofReal (a * x) * ENNReal.ofReal M) := by
          rw [hAx]
      _ ≤ ENNReal.ofReal (a * x * W) * (ENNReal.ofReal (a * x) * ENNReal.ofReal M) := by gcongr
      _ = ENNReal.ofReal (a * x * W * (a * x * M)) := by
          rw [← ENNReal.ofReal_mul hax, ← ENNReal.ofReal_mul (mul_nonneg hax hW)]
      _ ≤ ENNReal.ofReal ((b * x) * (b * x) * W * M) := ENNReal.ofReal_le_ofReal hle
  · simp only [if_neg hp, mul_one]
    calc ENNReal.ofReal a * ENNReal.ofReal x * P
        = ENNReal.ofReal (a * x) * P := by rw [hAx]
      _ ≤ ENNReal.ofReal (a * x * W) := hPW
      _ ≤ ENNReal.ofReal ((b * x) * (b * x) * W) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbx hW)

/-- C3.2 The cost of the seeds. -/
theorem sgmc3_seed_cost (D : CutTrial) (r : ℕ) (A4 : ℝ≥0∞) (hA4 : A4 ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η' : ℝ), 0 ≤ η' → ∀ (N : ℕ), 1 ≤ N → ∀ (blocks : Fin r → SignBlock N),
      SignBlocksDisjoint blocks → (∀ e, (blocks e).valid) → ∀ (u : Fin r → ℝ),
      (∏ x ∈ sgmc3_seed blocks,
          (A4 * ENNReal.ofReal ((N : ℝ) ^ η') * sgtCost D.row N (sgmc3_kind D blocks u x))) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (2 * r * η') *
          (signRstar D.row N ^ (2 + (D.row.d : ℝ))) ^ r * signM D.row N ^ signTripleCount blocks) := by
  obtain ⟨CV, hCV0, hpot⟩ := (sgm_potential D).2.2
  set a : ℝ := A4.toReal with ha_def
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hA : A4 = ENNReal.ofReal a := (ENNReal.ofReal_toReal hA4).symm
  set b : ℝ := max a 1 with hb_def
  have hb1 : 1 ≤ b := le_max_right _ _
  have hab : a ≤ b := le_max_left _ _
  refine ⟨(b ^ 2) ^ r * CV ^ r, by positivity, ?_⟩
  intro η' hη' N hN blocks hd _ u
  have hx1 : (1 : ℝ) ≤ (N : ℝ) ^ η' := Real.one_le_rpow (by exact_mod_cast hN) hη'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hxpow : ((N : ℝ) ^ η') ^ (2 * r) = (N : ℝ) ^ (2 * r * η') := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    push_cast
    ring
  have hR0 : 0 ≤ signRstar D.row N ^ (2 + (D.row.d : ℝ)) :=
    Real.rpow_nonneg (lengthScale_nonneg _ hN) _
  have hM0 : 0 ≤ signM D.row N := by
    unfold signM signm signB
    exact mul_nonneg (lengthScale_nonneg _ hN) (sq_nonneg _)
  have hW0 : 0 ≤ CV * signRstar D.row N ^ (2 + (D.row.d : ℝ)) := mul_nonneg hCV0 hR0
  have hPot : ∀ e : Fin r, sgtCost D.row N (sgmc3_kind D blocks u s(sgaLeft (blocks e), sgaRight (blocks e)))
      ≤ ENNReal.ofReal (CV * signRstar D.row N ^ (2 + (D.row.d : ℝ))) := by
    intro e
    rw [sgmc3_kind_pot D blocks u hd e]
    exact (hpot N hN).2
  have hVis : ∀ e : Fin r, (blocks e).isTriple = true →
      sgtCost D.row N (sgmc3_kind D blocks u s(sgaLeft (blocks e), sgmc3_third (blocks e))) =
        ENNReal.ofReal (signM D.row N) := by
    intro e hB
    rw [sgmc3_kind_vis D blocks u hd e hB]
    rfl
  rw [sgmc3f_seed_prod_gen blocks hd (fun x => A4 * ENNReal.ofReal ((N : ℝ) ^ η') *
    sgtCost D.row N (sgmc3_kind D blocks u x))]
  have hblock : ∀ e : Fin r,
      ∏ y ∈ sgmc3_blockEdges (blocks e), (A4 * ENNReal.ofReal ((N : ℝ) ^ η') *
        sgtCost D.row N (sgmc3_kind D blocks u y)) ≤
      ENNReal.ofReal ((b * (N : ℝ) ^ η') * (b * (N : ℝ) ^ η') *
        (CV * signRstar D.row N ^ (2 + (D.row.d : ℝ))) * (if (blocks e).isTriple then signM D.row N else 1)) := by
    intro e
    rw [sgmc3_blockEdges_prod (blocks e) (fun y => A4 * ENNReal.ofReal ((N : ℝ) ^ η') *
      sgtCost D.row N (sgmc3_kind D blocks u y))]
    refine sgmc3f_block_le ((blocks e).isTriple = true) A4 a ((N : ℝ) ^ η')
      (CV * signRstar D.row N ^ (2 + (D.row.d : ℝ))) (signM D.row N) b _ _ hA ha0 hx1 hW0 hM0 hab hb1
      (hPot e) ?_
    intro hB
    exact hVis e hB
  have hbx0 : 0 ≤ b * (N : ℝ) ^ η' := mul_nonneg (by linarith) (by linarith)
  have hQ : 0 ≤ (b * (N : ℝ) ^ η') * (b * (N : ℝ) ^ η') *
      (CV * signRstar D.row N ^ (2 + (D.row.d : ℝ))) :=
    mul_nonneg (mul_nonneg hbx0 hbx0) hW0
  calc ∏ e, ∏ y ∈ sgmc3_blockEdges (blocks e), (A4 * ENNReal.ofReal ((N : ℝ) ^ η') *
          sgtCost D.row N (sgmc3_kind D blocks u y))
      ≤ ∏ e, ENNReal.ofReal ((b * (N : ℝ) ^ η') * (b * (N : ℝ) ^ η') *
          (CV * signRstar D.row N ^ (2 + (D.row.d : ℝ))) *
            (if (blocks e).isTriple then signM D.row N else 1)) :=
        Finset.prod_le_prod' fun e _ => hblock e
    _ = ENNReal.ofReal (((b * (N : ℝ) ^ η') * (b * (N : ℝ) ^ η') *
          (CV * signRstar D.row N ^ (2 + (D.row.d : ℝ)))) ^ r *
            signM D.row N ^ signTripleCount blocks) :=
        sgmc3f_prod_bound blocks _ _ hQ hM0
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply le_of_eq
        rw [← hxpow]
        ring

end RieszChaos.ProofsB
