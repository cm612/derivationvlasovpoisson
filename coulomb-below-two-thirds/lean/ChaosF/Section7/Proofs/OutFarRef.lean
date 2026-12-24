module

public import ChaosF.Section7.Proofs.OutFarGrid
public import ChaosF.Section7.Proofs.OutFarChange

/-! # A centred far row at every time of the reference step -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- Confidence decrement as in Section 5, canon_inter_good. -/
private lemma out_grid_inter {N : ℕ} (hN : 2≤N) (a : ℝ) (μ : Measure (Config N)) (G H : Set (Config N))
    (hG : SampleGood (a+1) 1 μ G) (hH : SampleGood (a+1) 1 μ H) :
    SampleGood a 1 μ (G∩H) := by
  refine ⟨hG.1.inter hH.1,?_⟩
  rw [compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add hG.2 hH.2).trans ?_)
  simp only [one_mul]
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  let p := likelihoodScale N
  have hp : 1≤p := by unfold p likelihoodScale; exact Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have he : 2≤Real.exp p := by linarith [Real.add_one_le_exp p]
  have heq : Real.exp (-(a+1)*p)*Real.exp p=Real.exp (-a*p) := by rw [← Real.exp_add]; congr 1; ring
  exact (by nlinarith [mul_le_mul_of_nonneg_left he (Real.exp_pos (-(a+1)*p)).le] :
      Real.exp (-(a+1)*p)+Real.exp (-(a+1)*p)≤Real.exp (-(a+1)*p)*Real.exp p).trans_eq heq

lemma out_bad_cube {N : ℕ} (hN : 2 ≤ N) {a d : ℝ}
    (hpoly : (N : ℝ) ^ (3 : ℕ) ≤ Real.exp ((a+1) * likelihoodScale N))
    (hd : charge N ≤ d) {μ : Measure (Config N)} {G : Set (Config N)}
    (hG : SampleGood (a+1) 1 μ G) : μ.real Gᶜ ≤ d ^ 3 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hG.2).trans ?_
  rw [one_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, neg_mul, Real.exp_neg]
  refine (inv_anti₀ (by positivity) hpoly).trans ?_
  rw [← inv_pow]
  exact pow_le_pow_left₀ (by unfold charge; positivity) hd 3

theorem out_far_centred_ref (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∀ u ∈ Icc I.a I.b, ∀ i, let r₀ := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
        ‖∑ k ∈ Finset.univ.erase i, charge N • outForce χ E.ζ (E.ε N) r₀ ((I.path E back u (Z i)).1 - (I.path E back u (Z k)).1) - ChaosF.E E.f u (I.path E back u (Z i)).1‖ ≤ C * r₀ := by
  obtain ⟨C, hC, N₁, hgrid⟩ := out_ref_grid χ hχ T pad Cf cf a ha
  obtain ⟨N₂, hspeed⟩ := out_speed_good T pad Cf cf a ha
  obtain ⟨N₃, hpoly⟩ := polynomial_paid_by_confidence 3 (a+1) (by linarith)
  obtain ⟨N₄, hthreshold⟩ := out_far_threshold
  obtain ⟨L, hL, hlip⟩ := out_far_lip hχ
  let B := 4 * out_bias_constant Cf cf + 4 * L + 32
  have hb : 0 < B := by unfold B out_bias_constant; positivity
  refine ⟨B + C, add_pos hb hC, N₁ + N₂ + N₃ + N₄ + ⌈1 + Cf * T⌉₊, ?_⟩
  intro E hE hT N hlarge hN I _ ht back
  have hs : I.from' back ∈ Icc 0 T := by
    unfold Step.from'
    split
    · exact ⟨ht.start.trans ht.order, ht.stop⟩
    · exact ⟨ht.start, ht.order.trans ht.stop⟩
  obtain ⟨G, hG, hg⟩ := hgrid E hE hT N (by omega) hN I ht back
  obtain ⟨H, hH, hh⟩ := hspeed E hE hT N (by omega) hN _ hs
  have hn : 1 + Cf * E.T ≤ (N : ℝ) := by
    rw [hT]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  let d := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
  obtain ⟨hε, hεr, _, hqd⟩ := out_radius hE.beta hN
  have hd : 0 < d := hε.trans_le hεr
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow (by exact_mod_cast
    (show 1 ≤ N by omega)) (by norm_num [eta])
  have hD : scD N ≤ d := le_mul_of_one_le_right (Real.rpow_nonneg (by positivity) _)
    (Real.one_le_rpow hp (by norm_num))
  have hεd : E.ε N ≤ d / 16 :=
    ((hthreshold N (by omega) hN).2 _ hE.beta).trans (div_le_div_of_nonneg_right hD (by norm_num))
  have hin {u : ℝ} (hu : u ∈ Icc I.a I.b) : u ∈ Icc 0 E.T := by
    rw [hT]
    exact ⟨ht.start.trans hu.1, hu.2.trans ht.stop⟩
  refine ⟨G ∩ H, out_grid_inter hN a _ G H hG hH, ?_⟩
  intro Z hZ u hu i
  obtain ⟨v, hv, huv, hrow⟩ := hg Z hZ.1 u hu
  have hchange := out_far_change hχ hE (by rw [hT]; exact hs) (hin hu) (hin hv) huv hN hn
    hqd hεd hL.le (hlip _ hE.cut _ _ hε hεd) hH.1
    (out_bad_cube hN (hpoly N (by omega)) hqd hH) hh Z hZ.2 i
  let R := fun t => outRow (outForce χ E.ζ (E.ε N) d) E.f t
    (fun j => I.path E back t (Z j)) Finset.univ i
  have hRv : ‖R v‖ ≤ C * d := by
    unfold R
    rw [out_univ_row hN]
    exact hrow i
  have hRu : ‖R u‖ ≤ (B + C) * d := by
    rw [add_mul]
    calc
      _ = ‖(R u - R v) + R v‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hchange hRv)
  unfold R at hRu
  rw [out_univ_row hN] at hRu
  exact hRu

end ChaosF.Proofs
