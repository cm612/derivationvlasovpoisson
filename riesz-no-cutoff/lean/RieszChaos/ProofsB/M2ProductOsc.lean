module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal BigOperators

namespace RieszChaos.ProofsB.Mixture

/-- Fubini splitting of an integral on a finite product at one coordinate. -/
lemma integral_pi_split {X : Type*} [MeasurableSpace X] {n : ℕ} (j : Fin (n + 1))
    (lam : Fin (n + 1) → Measure X) [∀ i, IsProbabilityMeasure (lam i)]
    (g : (Fin (n + 1) → X) → ℝ) (hg : Measurable g)
    {B : ℝ} (hgb : ∀ x, |g x| ≤ B) :
    ∫ x, g x ∂(Measure.pi lam) =
      ∫ z, ∫ r, g (Fin.insertNth j z r)
        ∂(Measure.pi (fun t : Fin n => lam (j.succAbove t))) ∂(lam j) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) j
  let ρr : Measure (Fin n → X) :=
    Measure.pi (fun t : Fin n => lam (j.succAbove t))
  let G : X × (Fin n → X) → ℝ := fun p => g (e.symm p)
  have hGmeas : Measurable G := hg.comp e.symm.measurable
  have hGint : Integrable G ((lam j).prod ρr) := by
    refine Integrable.of_bound hGmeas.aestronglyMeasurable B ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]
    exact hgb (e.symm p)
  have hmp := measurePreserving_piFinSuccAbove lam j
  have hsplit : (∫ x, g x ∂(Measure.pi lam)) =
      ∫ p : X × (Fin n → X), G p ∂((lam j).prod ρr) := by
    rw [← hmp.symm.integral_comp' (g := g)]
  rw [hsplit, integral_prod G hGint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp [G, e]
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact congrArg g (Fin.insertNthEquiv_apply (fun _ : Fin (n + 1) => X) j (z, r))

/-- A convex combination of two probability measures is a probability measure. -/
lemma isProbabilityMeasure_convex {X : Type*} [MeasurableSpace X]
    {μ W : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure W]
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure (ENNReal.ofReal a • μ + ENNReal.ofReal b • W) := by
  constructor
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
  simp only [smul_eq_mul, mul_one, ← ENNReal.ofReal_add ha0 hb0, hab, ENNReal.ofReal_one]

/-- Two probability integrals of a function with oscillation at most `δ`
differ by at most `δ`. -/
lemma abs_integral_sub_le_of_osc {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {H : X → ℝ} (hH : Measurable H) {B δ : ℝ}
    (hHb : ∀ x, |H x| ≤ B) (hHosc : ∀ x y, |H x - H y| ≤ δ) :
    |(∫ x, H x ∂μ) - (∫ x, H x ∂ν)| ≤ δ := by
  classical
  have hHμ : Integrable H μ :=
    Integrable.of_bound hH.aestronglyMeasurable B
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hHb x)
  have hHν : Integrable H ν :=
    Integrable.of_bound hH.aestronglyMeasurable B
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hHb x)
  let F : X × X → ℝ := fun p => H p.1 - H p.2
  have hFmeas : Measurable F := (hH.comp measurable_fst).sub (hH.comp measurable_snd)
  have hFint : Integrable F (μ.prod ν) := by
    refine Integrable.of_bound hFmeas.aestronglyMeasurable (2 * B) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]
    have h1 := hHb p.1
    have h2 := hHb p.2
    calc |H p.1 - H p.2| ≤ |H p.1| + |H p.2| := abs_sub _ _
      _ ≤ B + B := add_le_add h1 h2
      _ = 2 * B := by ring
  have hprod : (∫ p, F p ∂(μ.prod ν)) =
      (∫ x, H x ∂μ) - (∫ x, H x ∂ν) := by
    rw [integral_prod F hFint]
    have hinner : ∀ x : X, (∫ y, F (x, y) ∂ν) = H x - ∫ y, H y ∂ν := by
      intro x
      have hsub := integral_sub (integrable_const (μ := ν) (H x)) hHν
      have hfun : (fun y => F (x, y)) = fun y => H x - H y := rfl
      rw [hfun, hsub, integral_const]
      simp
    simp_rw [hinner]
    rw [integral_sub hHμ (integrable_const (μ := μ) (∫ y, H y ∂ν))]
    rw [integral_const]
    simp
  have hFabs : Integrable (fun p => |F p|) (μ.prod ν) := hFint.abs
  have hconstint : Integrable (fun _ : X × X => δ) (μ.prod ν) := integrable_const δ
  calc |(∫ x, H x ∂μ) - (∫ x, H x ∂ν)|
      = |∫ p, F p ∂(μ.prod ν)| := by rw [hprod]
    _ ≤ ∫ p, |F p| ∂(μ.prod ν) := abs_integral_le_integral_abs
    _ ≤ ∫ _p : X × X, δ ∂(μ.prod ν) := by
        refine integral_mono hFabs hconstint (fun p => ?_)
        exact hHosc p.1 p.2
    _ = δ := by
        rw [integral_const]
        simp

/-- Changing one coordinate measure in a finite product to a convex combination
costs at most `b * δ`, where `δ` bounds the coordinate oscillation. -/
lemma integral_pi_update_convex_le {X : Type*} [MeasurableSpace X] {n : ℕ}
    (j : Fin (n + 1)) (lam : Fin (n + 1) → Measure X) [∀ i, IsProbabilityMeasure (lam i)]
    {W : Measure X} [IsProbabilityMeasure W]
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a + b = 1)
    {g : (Fin (n + 1) → X) → ℝ} (hg : Measurable g)
    {B δ : ℝ} (hgb : ∀ x, |g x| ≤ B) (hδ : 0 ≤ δ)
    (hosc : ∀ (x y : Fin (n + 1) → X), (∀ i : Fin (n + 1), i ≠ j → x i = y i) →
      |g x - g y| ≤ δ) :
    |(∫ x, g x ∂(Measure.pi (Function.update lam j
          (ENNReal.ofReal a • lam j + ENNReal.ofReal b • W)))) -
      (∫ x, g x ∂(Measure.pi lam))| ≤ b * δ := by
  classical
  let q : Measure X := ENNReal.ofReal a • lam j + ENNReal.ofReal b • W
  haveI hqprob : IsProbabilityMeasure q := isProbabilityMeasure_convex ha0 hb0 hab
  let lamq : Fin (n + 1) → Measure X := Function.update lam j q
  haveI hlamqprob : ∀ i, IsProbabilityMeasure (lamq i) := by
    intro i
    by_cases hi : i = j
    · subst hi
      have hval : lamq i = q := by simp [lamq]
      rw [hval]; infer_instance
    · have hval : lamq i = lam i := by simp [lamq, Function.update, hi]
      rw [hval]; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) j
  let ρr : Measure (Fin n → X) :=
    Measure.pi (fun t : Fin n => lam (j.succAbove t))
  let G : X × (Fin n → X) → ℝ := fun p => g (e.symm p)
  have hGmeas : Measurable G := hg.comp e.symm.measurable
  let H : X → ℝ := fun z => ∫ r : Fin n → X, G (z, r) ∂ρr
  have hHmeas : Measurable H := by
    have hswap : StronglyMeasurable (fun p : (Fin n → X) × X => G (p.2, p.1)) :=
      hGmeas.stronglyMeasurable.comp_measurable measurable_swap
    exact (hswap.integral_prod_left' (μ := ρr)).measurable
  have hHbound : ∀ z : X, |H z| ≤ B := by
    intro z
    have hzmeas : AEStronglyMeasurable (fun r : Fin n → X => G (z, r)) ρr :=
      (hGmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hzint : Integrable (fun r : Fin n → X => |G (z, r)|) ρr := by
      refine Integrable.of_bound hzmeas.norm B ?_
      filter_upwards with r
      rw [Real.norm_eq_abs, abs_abs]
      exact hgb _
    have hconst : Integrable (fun _ : Fin n → X => B) ρr := integrable_const B
    calc |H z| ≤ ∫ r : Fin n → X, |G (z, r)| ∂ρr := abs_integral_le_integral_abs
      _ ≤ ∫ _r : Fin n → X, B ∂ρr := integral_mono hzint hconst (fun r => hgb _)
      _ = B := by rw [integral_const]; simp
  have hHosc : ∀ z z' : X, |H z - H z'| ≤ δ := by
    intro z z'
    have hzmeas : AEStronglyMeasurable (fun r : Fin n → X => G (z, r)) ρr :=
      (hGmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hz'meas : AEStronglyMeasurable (fun r : Fin n → X => G (z', r)) ρr :=
      (hGmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hGz : Integrable (fun r : Fin n → X => G (z, r)) ρr := by
      refine Integrable.of_bound hzmeas B ?_
      filter_upwards with r
      rw [Real.norm_eq_abs]
      exact hgb _
    have hGz' : Integrable (fun r : Fin n → X => G (z', r)) ρr := by
      refine Integrable.of_bound hz'meas B ?_
      filter_upwards with r
      rw [Real.norm_eq_abs]
      exact hgb _
    have hsub : H z - H z' = ∫ r : Fin n → X, (G (z, r) - G (z', r)) ∂ρr := by
      dsimp [H]
      rw [integral_sub hGz hGz']
    have hint_abs : Integrable (fun r : Fin n → X => |G (z, r) - G (z', r)|) ρr :=
      (hGz.sub hGz').abs
    have hins : ∀ (w : X) (q : Fin n → X), e.symm (w, q) = Fin.insertNth j w q := by
      intro w q
      dsimp [e]
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact Fin.insertNthEquiv_apply (fun _ : Fin (n + 1) => X) j (w, q)
    calc |H z - H z'|
        = |∫ r : Fin n → X, (G (z, r) - G (z', r)) ∂ρr| := by rw [hsub]
      _ ≤ ∫ r : Fin n → X, |G (z, r) - G (z', r)| ∂ρr :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _r : Fin n → X, δ ∂ρr := by
          refine integral_mono hint_abs (integrable_const δ) (fun r => ?_)
          refine hosc _ _ ?_
          intro i hij
          change e.symm (z, r) i = e.symm (z', r) i
          rw [hins z r, hins z' r]
          obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hij
          simp only [Fin.insertNth_apply_succAbove]
      _ = δ := by rw [integral_const]; simp
  have hHexact : (∫ x, g x ∂(Measure.pi lam)) = ∫ z, H z ∂(lam j) := by
    have h := integral_pi_split j lam g hg hgb
    refine h.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only [H, G]
    have hsymm : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) j).symm (z, r) =
        Fin.insertNth j z r := by
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact Fin.insertNthEquiv_apply (fun _ : Fin (n + 1) => X) j (z, r)
    rw [hsymm]
  have hHexactq : (∫ x, g x ∂(Measure.pi lamq)) = ∫ z, H z ∂q := by
    have h := integral_pi_split j lamq g hg hgb
    refine h.trans ?_
    have hrest : (fun t : Fin n => lamq (j.succAbove t)) =
        fun t : Fin n => lam (j.succAbove t) := by
      funext t
      have hne : j.succAbove t ≠ j := Fin.succAbove_ne j t
      simp [lamq, Function.update, hne]
    have hρr : (Measure.pi (fun t : Fin n => lamq (j.succAbove t))) = ρr := by rw [hrest]
    have hqj : lamq j = q := by simp [lamq]
    rw [hρr, hqj]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only [H, G]
    have hsymm : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) j).symm (z, r) =
        Fin.insertNth j z r := by
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact Fin.insertNthEquiv_apply (fun _ : Fin (n + 1) => X) j (z, r)
    rw [hsymm]
  have hH_lam : Integrable H (lam j) :=
    Integrable.of_bound hHmeas.aestronglyMeasurable B
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hHbound z)
  have hH_W : Integrable H W :=
    Integrable.of_bound hHmeas.aestronglyMeasurable B
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hHbound z)
  have hH_smul1 : Integrable H (ENNReal.ofReal a • lam j) :=
    hH_lam.smul_measure ENNReal.ofReal_ne_top
  have hH_smul2 : Integrable H (ENNReal.ofReal b • W) :=
    hH_W.smul_measure ENNReal.ofReal_ne_top
  have hq_int : (∫ z, H z ∂q) =
      a * (∫ z, H z ∂lam j) + b * (∫ z, H z ∂W) := by
    dsimp [q]
    rw [integral_add_measure hH_smul1 hH_smul2, integral_smul_measure,
      integral_smul_measure]
    rw [ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal hb0]
    simp [smul_eq_mul]
  have hrange : |(∫ z, H z ∂W) - (∫ z, H z ∂lam j)| ≤ δ :=
    abs_integral_sub_le_of_osc hHmeas hHbound hHosc
  have hdiff : (∫ z, H z ∂q) - (∫ z, H z ∂lam j) =
      b * ((∫ z, H z ∂W) - (∫ z, H z ∂lam j)) := by
    rw [hq_int]
    have ha : a = 1 - b := by linarith
    rw [ha]; ring
  have h1 : (∫ x, g x ∂(Measure.pi (Function.update lam j
        (ENNReal.ofReal a • lam j + ENNReal.ofReal b • W)))) =
      ∫ z, H z ∂q := by
    simpa [lamq, q] using hHexactq
  calc |(∫ x, g x ∂(Measure.pi (Function.update lam j
            (ENNReal.ofReal a • lam j + ENNReal.ofReal b • W)))) -
          (∫ x, g x ∂(Measure.pi lam))|
      = |(∫ z, H z ∂q) - (∫ z, H z ∂lam j)| := by rw [h1, hHexact]
    _ = |b * ((∫ z, H z ∂W) - (∫ z, H z ∂lam j))| := by rw [hdiff]
    _ = |b| * |(∫ z, H z ∂W) - (∫ z, H z ∂lam j)| := abs_mul _ _
    _ = b * |(∫ z, H z ∂W) - (∫ z, H z ∂lam j)| := by rw [abs_of_nonneg hb0]
    _ ≤ b * δ := mul_le_mul_of_nonneg_left hrange hb0

/-- Telescoping replacement of all coordinates by the same convex combination. -/
lemma integral_pi_convex_le {X : Type*} [MeasurableSpace X] :
    ∀ (N : ℕ) {μ W : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure W]
    {g : (Fin N → X) → ℝ} (hg : Measurable g) {B δ : ℝ}
    (hgb : ∀ x, |g x| ≤ B) (hδ : 0 ≤ δ)
    (hosc : ∀ (j : Fin N) (x y : Fin N → X),
      (∀ i : Fin N, i ≠ j → x i = y i) → |g x - g y| ≤ δ),
    |(∫ x, g x ∂(Measure.pi (fun _ : Fin N =>
        ENNReal.ofReal (1 - (N : ℝ)⁻¹) • μ + ENNReal.ofReal ((N : ℝ)⁻¹) • W))) -
      (∫ x, g x ∂(Measure.pi (fun _ : Fin N => μ)))| ≤ δ := by
  intro N
  cases N with
  | zero =>
      intro μ W _ _ g hg B δ hgb hδ hosc
      have hq : ENNReal.ofReal (1 - ((0 : ℕ) : ℝ)⁻¹) • μ +
          ENNReal.ofReal (((0 : ℕ) : ℝ)⁻¹) • W = μ := by
        norm_num
      have hfun : (fun _ : Fin 0 => ENNReal.ofReal (1 - ((0 : ℕ) : ℝ)⁻¹) • μ +
          ENNReal.ofReal (((0 : ℕ) : ℝ)⁻¹) • W) = fun _ : Fin 0 => μ := by
        funext i; exact hq
      rw [hfun]
      simpa using hδ
  | succ n =>
      intro μ W _ _ g hg B δ hgb hδ hosc
      let q : Measure X :=
        ENNReal.ofReal (1 - ((n + 1 : ℕ) : ℝ)⁻¹) • μ +
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹) • W
      have hNreal : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have ha0 : 0 ≤ 1 - ((n + 1 : ℕ) : ℝ)⁻¹ := by
        have hNge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hNge1)
      have hb0 : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      have hab : (1 - ((n + 1 : ℕ) : ℝ)⁻¹) + ((n + 1 : ℕ) : ℝ)⁻¹ = 1 := by ring
      haveI hqprob : IsProbabilityMeasure q := isProbabilityMeasure_convex ha0 hb0 hab
      let lam : ℕ → Fin (n + 1) → Measure X := fun k i => if (i : ℕ) < k then q else μ
      have hlamprob : ∀ k : ℕ, ∀ i : Fin (n + 1), IsProbabilityMeasure (lam k i) := by
        intro k i
        dsimp [lam]
        split_ifs
        · exact hqprob
        · infer_instance
      let I : ℕ → ℝ := fun k => ∫ x, g x ∂(Measure.pi (lam k))
      have hstep : ∀ k : ℕ, k < n + 1 → |I (k + 1) - I k| ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * δ := by
        intro k hk
        let j : Fin (n + 1) := ⟨k, hk⟩
        have hlamk1 : lam (k + 1) = Function.update (lam k) j q := by
          funext i
          by_cases hi : i = j
          · subst hi
            simp [lam, j]
          · have hvalne : (i : ℕ) ≠ k := by
              intro h
              exact hi (Fin.ext h)
            have hlt : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
            simp [lam, hi, hvalne, hlt]
        have hlamj : lam k j = μ := by simp [lam, j]
        have hle := integral_pi_update_convex_le (j := j) (lam := lam k)
          (W := W) ha0 hb0 hab hg hgb hδ (hosc j)
        have hupdate : Function.update (lam k) j
            (ENNReal.ofReal (1 - ((n + 1 : ℕ) : ℝ)⁻¹) • lam k j +
              ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹) • W) =
            Function.update (lam k) j q := by
          rw [hlamj]
        have hle' : |I (k + 1) - I k| ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * δ := by
          dsimp [I]
          rw [hlamk1, ← hupdate]
          haveI := hlamprob k
          exact hle
        exact hle'
      have htelescope : I (n + 1) - I 0 =
          Finset.sum (Finset.range (n + 1)) (fun k => I (k + 1) - I k) := by
        exact (Finset.sum_range_sub I (n + 1)).symm
      have hIN : I (n + 1) = ∫ x, g x ∂(Measure.pi (fun _ : Fin (n + 1) => q)) := by
        have hlamN : lam (n + 1) = fun _ : Fin (n + 1) => q := by
          funext i
          simp [lam, i.isLt]
        dsimp [I]
        rw [hlamN]
      have hI0 : I 0 = ∫ x, g x ∂(Measure.pi (fun _ : Fin (n + 1) => μ)) := by
        have hlam0 : lam 0 = fun _ : Fin (n + 1) => μ := by
          funext i
          simp [lam]
        dsimp [I]
        rw [hlam0]
      have hsum_abs : |I (n + 1) - I 0| ≤
          Finset.sum (Finset.range (n + 1)) (fun k => |I (k + 1) - I k|) := by
        rw [htelescope]
        exact Finset.abs_sum_le_sum_abs (fun k => I (k + 1) - I k) (Finset.range (n + 1))
      have hsum_le : Finset.sum (Finset.range (n + 1)) (fun k => |I (k + 1) - I k|) ≤
          Finset.sum (Finset.range (n + 1)) (fun _k => ((n + 1 : ℕ) : ℝ)⁻¹ * δ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact hstep k (Finset.mem_range.mp hk)
      have hsum_val : Finset.sum (Finset.range (n + 1))
            (fun _k => ((n + 1 : ℕ) : ℝ)⁻¹ * δ) = δ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hNreal.ne']
      calc |(∫ x, g x ∂(Measure.pi (fun _ : Fin (n + 1) => q))) -
            (∫ x, g x ∂(Measure.pi (fun _ : Fin (n + 1) => μ)))|
          = |I (n + 1) - I 0| := by rw [hIN, hI0]
        _ ≤ Finset.sum (Finset.range (n + 1)) (fun k => |I (k + 1) - I k|) := hsum_abs
        _ ≤ Finset.sum (Finset.range (n + 1)) (fun _k => ((n + 1 : ℕ) : ℝ)⁻¹ * δ) := hsum_le
        _ = δ := hsum_val

end RieszChaos.ProofsB.Mixture
