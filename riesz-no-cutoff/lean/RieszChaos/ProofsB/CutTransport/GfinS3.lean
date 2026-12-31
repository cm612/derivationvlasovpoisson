module

public import RieszChaos.ProofsB.CutTransport.GfinS1
public import RieszChaos.ProofsB.CutTransport.GfinS2
public import RieszChaos.ProofsB.S11Main02

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.GfsSplit

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly

/-! ## Item 6 of PART S: the good part of a symbol trial, assembled

`gfsSlice Aph δ N` is the cut symbol `t ↦ gfs_sym (Aph t) (N^δ)` at scale `N`.
On the ball of radius `N^δ` it agrees with `Aph` (`gfs_slice_eq_on_ball`), so the
ball part of the good integrand of `D.a` is the good integrand of the cut symbol
(`gfs_split_inner`), and the rest is the off-ball part. -/

/-- The cut symbol slice at scale `N`, radius `N^δ`. -/
noncomputable def gfsSlice (Aph : ℝ → Phase → Pos) (δ : ℝ) (N : ℕ) : ℝ → Phase → Pos :=
  fun t => gfs_sym (Aph t) ((N : ℝ) ^ δ)

/-- The cut symbol agrees with the original symbol on the ball of radius `R`. -/
lemma gfs_slice_eq_on_ball {Aph : ℝ → Phase → Pos} {R : ℝ} (hR : 0 < R) (t : ℝ) (w : Phase)
    (h : ‖w‖ < R) : gfs_sym (Aph t) R w = Aph t w := by
  have h1 : gfs_bump ((R⁻¹) • w) = 1 := by
    have hr : gfs_bump.rIn = 1 := rfl
    apply gfs_bump.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      inv_mul_le_iff₀ hR, hr, mul_one]
    exact h.le
  unfold gfs_sym gfs_cut
  rw [h1, one_smul]

/-- The good integrand is nonnegative when the gate is. -/
lemma gfsGoodIntegrand_nonneg (D : CutTrial) {b : ℝ → Phase → Pos} {n : ℕ} {s : ℝ}
    {N : ℕ} {i j : Fin N} {u : ℝ} {Z : Config N}
    (hg : 0 ≤ goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
      (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z)) :
    0 ≤ gfsGoodIntegrand D b n s i j u Z := by
  have e : gfsGoodIntegrand D b n s i j u Z =
      (goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
        (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z)) *
        |cut_LT D.flow b D.χ D.row n s i j u Z| := by
    unfold gfsGoodIntegrand; ring
  rw [e]
  exact mul_nonneg hg (abs_nonneg _)

/-- The inner split: the good integral of `Aph` is at most the good integral of the cut
symbol `a` plus the off-ball integral of `Aph`. -/
lemma gfs_split_inner (D : CutTrial) {R : ℝ} {Aph a : ℝ → Phase → Pos}
    (hAa : ∀ t : ℝ, ∀ w : Phase, ‖w‖ < R → Aph t w = a t w)
    (n : ℕ) (s : ℝ) {N : ℕ} (i j : Fin N) {H : ℝ} (hH : 0 ≤ H)
    (hgate : ∀ u ∈ Icc (0 : ℝ) H, ∀ Z : Config N,
      0 ≤ goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
        (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z))
    (hA : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
        gfsGoodIntegrand D Aph n s i j u Z ∂(productLaw (D.F N) s N)) volume 0 H)
    (hZa : ∀ u ∈ Icc (0 : ℝ) H, Integrable (fun Z : Config N =>
        gfsGoodIntegrand D a n s i j u Z) (productLaw (D.F N) s N))
    (hZo : ∀ u ∈ Icc (0 : ℝ) H, Integrable (fun Z : Config N =>
        gfsOffIntegrand D R Aph n s i j u Z) (productLaw (D.F N) s N))
    (haI : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
        gfsGoodIntegrand D a n s i j u Z ∂(productLaw (D.F N) s N)) volume 0 H)
    (hoI : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
        gfsOffIntegrand D R Aph n s i j u Z ∂(productLaw (D.F N) s N)) volume 0 H) :
    ∫ u in (0 : ℝ)..H, ∫ Z : Config N, gfsGoodIntegrand D Aph n s i j u Z
        ∂(productLaw (D.F N) s N)
      ≤ (∫ u in (0 : ℝ)..H, ∫ Z : Config N, gfsGoodIntegrand D a n s i j u Z
          ∂(productLaw (D.F N) s N)) +
        ∫ u in (0 : ℝ)..H, ∫ Z : Config N, gfsOffIntegrand D R Aph n s i j u Z
          ∂(productLaw (D.F N) s N) := by
  have hpt : ∀ u ∈ Icc (0 : ℝ) H,
      ∫ Z : Config N, gfsGoodIntegrand D Aph n s i j u Z ∂(productLaw (D.F N) s N) ≤
        (∫ Z : Config N, gfsGoodIntegrand D a n s i j u Z ∂(productLaw (D.F N) s N)) +
        ∫ Z : Config N, gfsOffIntegrand D R Aph n s i j u Z ∂(productLaw (D.F N) s N) := by
    intro u hu
    rw [← integral_add (hZa u hu) (hZo u hu)]
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun Z =>
        gfsGoodIntegrand_nonneg D (hgate u hu Z))
    · exact (hZa u hu).add (hZo u hu)
    · refine Filter.Eventually.of_forall (fun Z => ?_)
      show gfsGoodIntegrand D Aph n s i j u Z ≤
        gfsGoodIntegrand D a n s i j u Z + gfsOffIntegrand D R Aph n s i j u Z
      by_cases hb : gfsBall D R n s i j u Z
      · have hoff : gfsOffIntegrand D R Aph n s i j u Z = 0 := by
          unfold gfsOffIntegrand; rw [if_pos hb]
        have hcut : cut_LT D.flow Aph D.χ D.row n s i j u Z =
            cut_LT D.flow a D.χ D.row n s i j u Z :=
          gfs_cut_LT_congr_ball D hAa n s i j u Z hb
        rw [hoff, add_zero]
        unfold gfsGoodIntegrand
        rw [hcut]
      · have hoff : gfsOffIntegrand D R Aph n s i j u Z =
            gfsGoodIntegrand D Aph n s i j u Z := by
          unfold gfsOffIntegrand; rw [if_neg hb]
        have hxa := gfsGoodIntegrand_nonneg (b := a) (n := n) D (hgate u hu Z)
        rw [hoff]
        linarith
  calc ∫ u in (0 : ℝ)..H, ∫ Z : Config N, gfsGoodIntegrand D Aph n s i j u Z
        ∂(productLaw (D.F N) s N)
      ≤ ∫ u in (0 : ℝ)..H,
          ((∫ Z : Config N, gfsGoodIntegrand D a n s i j u Z ∂(productLaw (D.F N) s N)) +
          ∫ Z : Config N, gfsOffIntegrand D R Aph n s i j u Z ∂(productLaw (D.F N) s N)) :=
        intervalIntegral.integral_mono_on hH hA (haI.add hoI) hpt
    _ = _ := intervalIntegral.integral_add haI hoI

end RieszChaos.ProofsB.GfsSplit
