module

public import CoulombCutoff.Long.S4Pair.ShortAverageTube
public import CoulombCutoff.Long.S2Law.Delete
public import CoulombCutoff.Long.S3Shift.TwoAux

/-!
# Sparse block-start encounter graph for rev3 §4.7

At a fixed deterministic start, apply symmetric deletion to the zero-one indicator of
a reference encounter. The retained set has full degree at most `L^0.1`; even an omitted
centre has at most `L^0.1` retained neighbours. There are at most `C_A p` omitted marks,
with reference product-law exception `e^{-A p}`. Transfer to the particle law at deterministic
starts and union over blocks are separate steps.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- All graph conditions at one block start, stated as indicator sums. -/
def ShortAvgSparseRows {N : ℕ} (H : Phase → Phase → ℝ) (D C p : ℝ) (Z : Config N) : Prop :=
  let G := omitGood H D Z
  (Gᶜ.card : ℝ) ≤ C * p ∧
  (∀ i, ∑ j ∈ G.erase i, H (Z i) (Z j) ≤ D) ∧
  (∀ i ∈ G, ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j) ≤ D)

open Classical in
theorem shortAvgBlockVisit_degree {N : ℕ} (X : ℝ → Phase → Pos) (J D r : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (i : Fin N) :
    (∑ j ∈ S, shortAvgBlockVisit X J D r (Z i) (Z j)) =
      ((S.filter (fun j => (Z i, Z j) ∈ shortAvgTubeRel X J D r)).card : ℝ) := by
  classical
  simp [shortAvgBlockVisit, Set.indicator, Finset.sum_boole]

/-- Fixed-block sparsity under the product reference law. The block may end after `T`
but before `T+1`. Its deterministic start is in `[0,T]`. -/
theorem shortAvgVp_block_delete {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
    (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {Cr Cd : ℝ} (hr : 0 < Cr) (hd : 0 < Cd) {A : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
      {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}, PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N →
      ∀ {b J : ℝ}, b ∈ Set.Icc (0 : ℝ) T → 0 ≤ J → b + J ≤ T + 1 →
      J ≤ 2 * lScale N ^ (-(13 : ℝ)) →
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) b)
        {Z | ¬ ShortAvgSparseRows (shortAvgBlockVisit (shortAvgRefPos φ b) J
          (Cd * lScale N ^ (11 / 10 : ℝ)) (Cr * lScale N ^ (-(20 : ℝ))))
          (lScale N ^ (1 / 10 : ℝ)) C (pLong β κ N) Z} ≤
        ENNReal.ofReal (Real.exp (-(A * pLong β κ N))) := by
  have hθ : 0 < (1 / 420 : ℝ) := by norm_num
  obtain ⟨Cm, hCm, hmass⟩ := shortAvgVp_block_mass hP hr hd
  obtain ⟨σ₀, hσ₀, c₁, C₁, hc₁, hdel⟩ := delete_lemma_symmetric (1 / 420) hθ
  obtain ⟨N₁, hdel⟩ := hdel Cm
  obtain ⟨_, _, _, hRD⟩ := referenceDensity_bounds hP.ω_mem hP.T_pos
    hP.datum hP.mollifier hP.moll_const
  refine ⟨max C₁ 0, le_max_right _ _, max N₁ ⌈Real.exp (A / c₁)⌉₊, ?_⟩
  intro f φ N Kε ob hS hN b J hb hJ hJT hJscale
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hposN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) hS.two_le)
  have honeN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) hS.two_le)
  have hL : 1 ≤ lScale N := Real.one_le_rpow honeN (by norm_num)
  have hLpos : 0 < lScale N := zero_lt_one.trans_le hL
  let X := shortAvgRefPos φ b
  let d := Cd * lScale N ^ (11 / 10 : ℝ)
  let r := Cr * lScale N ^ (-(20 : ℝ))
  let H := shortAvgBlockVisit X J d r
  let μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) b
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hX : Continuous (Function.uncurry X) := by
    have hc := IsVlasovCharacteristic.continuous hω hS.sol hS.char
    exact continuous_fst.comp (hc.comp (by fun_prop : Continuous
      (fun p : ℝ × Phase => (b + p.1, b, p.2))))
  obtain ⟨-, hμpos, hμint, -⟩ :=
    (hRD f hS.sol hS.init φ hS.char N hS.two_le).2.2 b
      ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hprob : IsProbabilityMeasure μ := vlasovMeasure_isProbability_of
    (fun z => (hμpos z).le) hμint
  have hNrepr : lScale N ^ (42 : ℝ) = N := by
    rw [lScale, ← Real.rpow_mul hposN.le]
    norm_num
  have hDrepr : lScale N ^ (1 / 10 : ℝ) = (N : ℝ) ^ (1 / 420 : ℝ) := by
    rw [lScale, ← Real.rpow_mul hposN.le]
    congr 1
    norm_num
  have hbudget : (N : ℝ) ^ (1 / 420 : ℝ) ≤ pLong β κ N := by
    rw [← hDrepr, pLong]
    refine Real.rpow_le_rpow_of_exponent_le hL ?_
    have hy : 0 ≤ yExp β := by unfold yExp; linarith [hP.β_mem.1]
    have hκ := hP.κ_mem.1
    have hz : aStar β ≤ aZero β := le_max_left _ _
    unfold aExp aStar at *
    linarith
  have hrow z : (N : ℝ) * ∫ z', H z z' ∂μ ≤ Cm * (N : ℝ) ^ σ₀ := by
    rw [shortAvgBlockVisit_integral μ hX]
    have h0 := hmass hS hb.1 hJ hJT hJscale z
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h0
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    calc _ ≤ (N : ℝ) * (Cm * lScale N ^ (-(519 / 10 : ℝ))) :=
          mul_le_mul_of_nonneg_left hreal hposN.le
      _ = Cm * lScale N ^ (-(99 / 10 : ℝ)) := by
          conv_lhs => rw [← hNrepr]
          rw [mul_left_comm, ← Real.rpow_add hLpos]
          congr 2
          norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
          ((Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)).trans
            (Real.one_le_rpow honeN hσ₀.le)) hCm
  have hd_sparse := hdel N hN₁ μ hprob H (shortAvgBlockVisit_measurable hX J d r)
    (shortAvgBlockVisit_symm X J d r) (shortAvgBlockVisit_bounds X J d r)
    hrow (pLong β κ N) hbudget
  have he : A ≤ c₁ * Real.log N := by
    have hbnd : Real.exp (A / c₁) ≤ (N : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right N₁ _) |>.trans hN))
    have := (Real.le_log_iff_exp_le hposN).2 hbnd
    rwa [div_le_iff₀ hc₁, mul_comm] at this
  have hp0 : 0 ≤ pLong β κ N := Real.rpow_nonneg hLpos.le _
  refine (measure_mono ?_).trans (hd_sparse.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
  · intro Z hZ hgood
    apply hZ
    unfold ShortAvgSparseRows
    rw [hDrepr]
    exact ⟨hgood.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp0), hgood.2⟩
  · have := mul_le_mul_of_nonneg_right he hp0
    rw [mul_right_comm] at this
    linarith

end CoulombCutoff
