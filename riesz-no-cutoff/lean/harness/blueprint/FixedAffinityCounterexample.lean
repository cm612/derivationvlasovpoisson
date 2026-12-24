module

public import RieszChaos.Information.Fixed
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Filter Topology
open scoped Pointwise ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

section PhaseCounterexample

local instance instPhaseAddHaar : Measure.IsAddHaarMeasure (volume : Measure Phase) := by
  change Measure.IsAddHaarMeasure (Measure.prod (volume : Measure Pos) (volume : Measure Pos))
  infer_instance

local instance instPhaseSigmaFinite : SigmaFinite (volume : Measure Phase) := inferInstance

local instance instPhaseInnerRegular : Measure.InnerRegular (volume : Measure Phase) := inferInstance

local instance instPhaseOpenPos : Measure.IsOpenPosMeasure (volume : Measure Phase) := by
  change Measure.IsOpenPosMeasure (Measure.prod (volume : Measure Pos) (volume : Measure Pos))
  infer_instance

lemma x0_ne_zero : ((EuclideanSpace.single 0 (1 : ℝ), 0) : Phase) ≠ 0 := by
  intro h
  have h1 : (EuclideanSpace.single 0 (1 : ℝ) : Pos) = 0 := by
    have := congrArg Prod.fst h
    simpa using this
  have h2 : (EuclideanSpace.single 0 (1 : ℝ) : Pos) 0 = (0 : Pos) 0 := by rw [h1]
  simp [EuclideanSpace.single] at h2

noncomputable def ell0 : Phase →ₗ[ℚ] ℚ :=
  Classical.choose (Module.Projective.exists_dual_eq_one ℚ (x := ((EuclideanSpace.single 0 (1 : ℝ), 0) : Phase)) x0_ne_zero)

lemma ell0_x0 : ell0 ((EuclideanSpace.single 0 (1 : ℝ), 0) : Phase) = 1 :=
  Classical.choose_spec (Module.Projective.exists_dual_eq_one ℚ (x := ((EuclideanSpace.single 0 (1 : ℝ), 0) : Phase)) x0_ne_zero)

lemma ell0_ne_zero : ell0 ≠ 0 := by
  intro h
  have := congrArg (fun f : Phase →ₗ[ℚ] ℚ => f ((EuclideanSpace.single 0 (1 : ℝ), 0) : Phase)) h
  simp [ell0_x0] at this

lemma ell0_surjective : Function.Surjective ell0 := by
  intro q
  obtain ⟨y, hy⟩ : ∃ y : Phase, ell0 y ≠ 0 := by
    by_contra h
    push_neg at h
    exact ell0_ne_zero (LinearMap.ext h)
  refine ⟨(q / ell0 y) • y, ?_⟩
  rw [map_smul, smul_eq_mul]
  field_simp [hy]

noncomputable def H : AddSubgroup Phase where
  carrier := {x | ell0 x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add] at ha hb ⊢
    rw [ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, map_neg] at ha ⊢
    rw [ha, neg_zero]

lemma H_coe : (H : Set Phase) = {x | ell0 x = 0} := rfl

/-- Any proper closed `ℚ`-submodule of `Phase` has Lebesgue measure zero. -/
lemma volume_eq_zero_of_closed_submodule_proper (K : Submodule ℚ Phase)
    (hKclosed : IsClosed (K : Set Phase)) (hKproper : (K : Set Phase) ≠ Set.univ) :
    volume (K : Set Phase) = 0 := by
  have hKmeas : MeasurableSet (K : Set Phase) := hKclosed.measurableSet
  have hball_null : volume ((K : Set Phase) ∩ Metric.closedBall (0 : Phase) 1) = 0 := by
    by_contra hne
    have hpos : 0 < volume ((K : Set Phase) ∩ Metric.closedBall (0 : Phase) 1) :=
      pos_iff_ne_zero.mpr hne
    have hfin : volume ((K : Set Phase) ∩ Metric.closedBall (0 : Phase) 1) ≠ ⊤ := by
      refine ne_top_of_le_ne_top
        (measure_closedBall_lt_top (μ := (volume : Measure Phase)) (x := 0) (r := 1)).ne ?_
      exact measure_mono (Set.inter_subset_right)
    have hmeas : MeasurableSet ((K : Set Phase) ∩ Metric.closedBall (0 : Phase) 1) :=
      hKmeas.inter Metric.isClosed_closedBall.measurableSet
    have hstein := Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top (volume : Measure Phase)
      ((K : Set Phase) ∩ Metric.closedBall (0 : Phase) 1) hmeas hpos hfin
    have hsub : ((K : Set Phase) ∩ Metric.closedBall (0 : Phase) 1) -
          ((K : Set Phase) ∩ Metric.closedBall (0 : Phase) 1) ⊆ (K : Set Phase) := by
      rintro x ⟨a, ha, b, hb, rfl⟩
      exact K.sub_mem ha.1 hb.1
    have hKnhds : (K : Set Phase) ∈ 𝓝 (0 : Phase) := Filter.mem_of_superset hstein hsub
    obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp hKnhds
    apply hKproper
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ / r)
    have hn1 : ‖x‖ / r < ((n : ℝ) + 1) := by linarith
    have hxnorm_lt : ‖x‖ < ((n : ℝ) + 1) * r := (div_lt_iff₀ hrpos).mp hn1
    have hcoefpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let q : ℚ := ((n + 1 : ℕ) : ℚ)⁻¹
    have hqcast : (q : ℝ) = ((n : ℝ) + 1)⁻¹ := by
      dsimp [q]; norm_num [Rat.cast_inv]
    have hnorm : ‖q • x‖ < r := by
      rw [show q • x = (q : ℝ) • x from (ratCast_smul_eq ℝ ℚ q x).symm]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by rw [hqcast]; positivity), hqcast]
      rw [inv_mul_lt_iff₀ hcoefpos]
      simpa [mul_comm] using hxnorm_lt
    have hmem_ball : q • x ∈ Metric.ball (0 : Phase) r := by
      rw [Metric.mem_ball]
      simpa using hnorm
    have hmemK : q • x ∈ (K : Set Phase) := hrsub hmem_ball
    have hsmulK : (((n + 1 : ℕ) : ℚ)) • (q • x) ∈ (K : Set Phase) :=
      K.smul_mem _ hmemK
    have hqinv : (((n + 1 : ℕ) : ℚ)) * q = 1 := by
      dsimp [q]
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
    have hback : (((n + 1 : ℕ) : ℚ)) • (q • x) = x := by
      rw [← mul_smul, hqinv, one_smul]
    rwa [hback] at hsmulK
  have hnull_n : ∀ n : ℕ, volume ((K : Set Phase) ∩ Metric.closedBall (0 : Phase) n) = 0 := by
    intro n
    let q : ℚ := ((n + 1 : ℕ) : ℚ)
    have hsub : ((K : Set Phase) ∩ Metric.closedBall (0 : Phase) n) ⊆
        (q : ℝ) • ((K : Set Phase) ∩ Metric.closedBall (0 : Phase) 1) := by
      rintro x ⟨hxK, hxball⟩
      refine ⟨q⁻¹ • x, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · exact K.smul_mem q⁻¹ hxK
        · rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hxball ⊢
          rw [show q⁻¹ • x = ((q⁻¹ : ℚ) : ℝ) • x from (ratCast_smul_eq ℝ ℚ q⁻¹ x).symm]
          rw [norm_smul, Real.norm_eq_abs]
          have hcast : ((q⁻¹ : ℚ) : ℝ) = ((n : ℝ) + 1)⁻¹ := by
            dsimp [q]; norm_num [Rat.cast_inv]
          have hinvpos : (0 : ℝ) < ((q⁻¹ : ℚ) : ℝ) := by rw [hcast]; positivity
          rw [abs_of_pos hinvpos, hcast]
          rw [inv_mul_le_iff₀ (by positivity : (0:ℝ) < (n : ℝ) + 1)]
          have hle : ‖x‖ ≤ (n : ℝ) := by exact_mod_cast hxball
          have hnle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
          nlinarith
      · rw [show q⁻¹ • x = ((q⁻¹ : ℚ) : ℝ) • x from (ratCast_smul_eq ℝ ℚ q⁻¹ x).symm]
        change (q : ℝ) • (((q⁻¹ : ℚ) : ℝ) • x) = x
        rw [smul_smul]
        have hcoef : (q : ℝ) * ((q⁻¹ : ℚ) : ℝ) = 1 := by
          rw [Rat.cast_inv]
          exact mul_inv_cancel₀ (by dsimp [q]; positivity)
        rw [hcoef, one_smul]
    have hscale : volume ((q : ℝ) • ((K : Set Phase) ∩ Metric.closedBall (0 : Phase) 1)) = 0 := by
      rw [Measure.addHaar_smul (volume : Measure Phase) (q : ℝ)
        ((K : Set Phase) ∩ Metric.closedBall (0 : Phase) 1)]
      rw [hball_null, mul_zero]
    exact measure_mono_null hsub hscale
  have hcover : (K : Set Phase) ⊆ ⋃ n : ℕ, ((K : Set Phase) ∩ Metric.closedBall (0 : Phase) n) := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⌈‖x‖⌉₊, ?_⟩
    refine ⟨hx, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact Nat.le_ceil ‖x‖
  apply le_antisymm ?_ bot_le
  calc volume (K : Set Phase)
      ≤ volume (⋃ n : ℕ, ((K : Set Phase) ∩ Metric.closedBall (0 : Phase) n)) :=
        measure_mono hcover
    _ = 0 := measure_iUnion_null hnull_n


noncomputable def ratEnum : ℕ → ℚ := fun n => (Denumerable.eqv ℚ).symm n

lemma ratEnum_surjective : Function.Surjective ratEnum :=
  (Denumerable.eqv ℚ).symm.surjective

lemma ker_ell0_dense : Dense ((LinearMap.ker ell0 : Submodule ℚ Phase) : Set Phase) := by
  set Hsub : Submodule ℚ Phase := LinearMap.ker ell0 with hHsub
  set K : Submodule ℚ Phase := Hsub.topologicalClosure with hK
  have hKclosed : IsClosed (K : Set Phase) := Submodule.isClosed_topologicalClosure _
  -- show K = top by contradiction
  have hKtop : K = ⊤ := by
    by_contra hne
    have hproper : (K : Set Phase) ≠ Set.univ := by
      intro h
      apply hne
      ext x
      constructor
      · intro _; trivial
      · intro _
        have hx : x ∈ (K : Set Phase) := by rw [h]; trivial
        exact hx
    have hKnull : volume (K : Set Phase) = 0 :=
      volume_eq_zero_of_closed_submodule_proper K hKclosed hproper
    -- the cosets of Hsub cover Phase and are contained in translates of K
    let a : ℕ → Phase := fun n => Classical.choose (ell0_surjective (ratEnum n))
    have ha : ∀ n, ell0 (a n) = ratEnum n := fun n => Classical.choose_spec (ell0_surjective (ratEnum n))
    have hcover : (Set.univ : Set Phase) ⊆ ⋃ n : ℕ, {x : Phase | ell0 x = ratEnum n} := by
      intro x _
      obtain ⟨n, hn⟩ := ratEnum_surjective (ell0 x)
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      exact hn.symm
    have hnull_coset : ∀ n : ℕ, volume {x : Phase | ell0 x = ratEnum n} = 0 := by
      intro n
      have hsub : {x : Phase | ell0 x = ratEnum n} ⊆
          (fun h => a n + h) '' (K : Set Phase) := by
        intro x hx
        refine ⟨x - a n, ?_, ?_⟩
        · have hmemH : x - a n ∈ Hsub := by
            change ell0 (x - a n) = 0
            rw [map_sub, hx, ha n, sub_self]
          exact Submodule.le_topologicalClosure Hsub hmemH
        · simp [add_sub_cancel]
      have hmeas : volume ((fun h => a n + h) '' (K : Set Phase)) = 0 := by
        have heq : (fun h => a n + h) '' (K : Set Phase) =
            (fun x : Phase => -a n + x) ⁻¹' (K : Set Phase) := by
          ext y; constructor
          · rintro ⟨h, hh, rfl⟩
            simp [hh]
          · intro hy
            refine ⟨-a n + y, hy, ?_⟩
            abel
        rw [heq, measure_preimage_add, hKnull]
      exact measure_mono_null hsub hmeas
    have huniv_null : volume (Set.univ : Set Phase) = 0 := by
      have hle : volume (Set.univ : Set Phase) ≤
          volume (⋃ n : ℕ, {x : Phase | ell0 x = ratEnum n}) := measure_mono hcover
      have hzero : volume (⋃ n : ℕ, {x : Phase | ell0 x = ratEnum n}) = 0 :=
        measure_iUnion_null hnull_coset
      exact le_antisymm (hle.trans_eq hzero) bot_le
    have hpos : 0 < volume (Set.univ : Set Phase) :=
      IsOpen.measure_pos (volume : Measure Phase) isOpen_univ Set.univ_nonempty
    exact hpos.ne' huniv_null
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe Hsub]
  change (K : Set Phase) = Set.univ
  rw [hKtop]
  simp


/-- Every measurable subset of a finite union of `ell0`-cosets has volume zero. -/
lemma volume_eq_zero_of_subset_finset_cosets (F : Finset ℕ) {S : Set Phase}
    (hS : MeasurableSet S)
    (hsub : S ⊆ ⋃ n ∈ F, {x : Phase | ell0 x = ratEnum n}) :
    volume S = 0 := by
  set U : Set Phase := ⋃ n ∈ F, {x : Phase | ell0 x = ratEnum n} with hU
  have hno_nbhd : ¬ (U - U ∈ 𝓝 (0 : Phase)) := by
    intro hnh
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnh
    let R : Finset ℚ := F.image ratEnum
    let D : Finset ℚ := R.biUnion fun a => R.image fun b => a - b
    have hDmem : ∀ a ∈ R, ∀ b ∈ R, a - b ∈ D := by
      intro a ha b hb
      simp only [D, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨a, ha, b, hb, rfl⟩
    have hR_of_mem_U : ∀ x ∈ U, ell0 x ∈ R := by
      intro x hx
      simp only [U, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop] at hx
      obtain ⟨n, hnF, hxn⟩ := hx
      refine Finset.mem_image.mpr ⟨n, hnF, ?_⟩
      exact hxn.symm
    have h_range : ∀ y : Phase, ell0 y ∈ (D : Set ℚ) := by
      intro y
      let V : Set Phase := (fun h : Phase => y - h) ⁻¹' Metric.ball (0 : Phase) ε
      have hVopen : IsOpen V := Metric.isOpen_ball.preimage (continuous_const.sub continuous_id)
      have hVnonempty : V.Nonempty := by
        refine ⟨y, ?_⟩
        simp only [V, Set.mem_preimage, sub_self]
        rw [Metric.mem_ball, dist_self]
        exact hε
      obtain ⟨h, hhH, hyhV⟩ := ker_ell0_dense.exists_mem_open hVopen hVnonempty
      have hh0 : ell0 h = 0 := by
        have : h ∈ (LinearMap.ker ell0 : Submodule ℚ Phase) := hhH
        simpa using this
      have hd : y - h ∈ U - U := hball hyhV
      obtain ⟨a, haU, b, hbU, hab⟩ := Set.mem_sub.mp hd
      have hda : ell0 (y - h) = ell0 a - ell0 b := by
        rw [← hab, map_sub]
      have hy : ell0 y = ell0 a - ell0 b := by
        rw [map_sub, hh0, sub_zero] at hda
        exact hda
      have haR : ell0 a ∈ R := hR_of_mem_U a haU
      have hbR : ell0 b ∈ R := hR_of_mem_U b hbU
      have hdiff : ell0 a - ell0 b ∈ D := hDmem _ haR _ hbR
      rw [hy]
      exact hdiff
    have hDuniv : ∀ q : ℚ, q ∈ (D : Set ℚ) := by
      intro q
      obtain ⟨y, rfl⟩ := ell0_surjective q
      exact h_range y
    obtain ⟨q, hq⟩ := D.finite_toSet.exists_notMem
    exact hq (hDuniv q)
  by_contra hne
  have hposS : 0 < volume S := pos_iff_ne_zero.mpr hne
  have hcover : S ⊆ ⋃ k : ℕ, S ∩ Metric.closedBall (0 : Phase) k := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⌈‖x‖⌉₊, ?_⟩
    refine ⟨hx, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact Nat.le_ceil ‖x‖
  obtain ⟨k, hkpos⟩ : ∃ k : ℕ, 0 < volume (S ∩ Metric.closedBall (0 : Phase) k) := by
    by_contra h
    push_neg at h
    have hzero_union : volume (⋃ k : ℕ, S ∩ Metric.closedBall (0 : Phase) k) = 0 :=
      measure_iUnion_null fun k => le_antisymm (h k) bot_le
    have hSzero : volume S = 0 := measure_mono_null hcover hzero_union
    exact hne hSzero
  have hEmeas : MeasurableSet (S ∩ Metric.closedBall (0 : Phase) k) :=
    hS.inter Metric.isClosed_closedBall.measurableSet
  have hEfin : volume (S ∩ Metric.closedBall (0 : Phase) k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (measure_closedBall_lt_top (μ := (volume : Measure Phase)) (x := 0) (r := k)).ne ?_
    exact measure_mono (Set.inter_subset_right)
  have hstein := Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top (volume : Measure Phase)
    (S ∩ Metric.closedBall (0 : Phase) k) hEmeas hkpos hEfin
  have hsubE : (S ∩ Metric.closedBall (0 : Phase) k) - (S ∩ Metric.closedBall (0 : Phase) k) ⊆ U - U := by
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact Set.sub_mem_sub (hsub ha.1) (hsub hb.1)
  exact hno_nbhd (Filter.mem_of_superset hstein hsubE)


noncomputable def qIdx (x : Phase) : ℕ :=
  Classical.choose (ratEnum_surjective (ell0 x))

lemma ratEnum_qIdx (x : Phase) : ratEnum (qIdx x) = ell0 x :=
  Classical.choose_spec (ratEnum_surjective (ell0 x))

noncomputable def qPath (x : Phase) : ℝ := (2 : ℝ)⁻¹ ^ (qIdx x + 1)

lemma qPath_pos (x : Phase) : 0 < qPath x := by
  dsimp [qPath]
  positivity

lemma qIdx_le_of_qPath_ge (x : Phase) (n : ℕ)
    (h : ((n : ℝ) + 1)⁻¹ ≤ qPath x) : qIdx x ≤ n := by
  have hq : ((n : ℝ) + 1)⁻¹ ≤ ((2 : ℝ) ^ (qIdx x + 1))⁻¹ := by
    have hqeq : qPath x = ((2 : ℝ) ^ (qIdx x + 1))⁻¹ := by
      dsimp [qPath]
      rw [inv_pow]
    rw [hqeq] at h
    exact h
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (qIdx x + 1) := by positivity
  have hposn : (0 : ℝ) < ((n : ℝ) + 1) := by positivity
  have hle : (2 : ℝ) ^ (qIdx x + 1) ≤ ((n : ℝ) + 1) :=
    (inv_le_inv₀ hposn hpos2).mp hq
  have h1 : ((qIdx x + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (qIdx x + 1) := by
    have hnat : qIdx x + 1 < 2 ^ (qIdx x + 1) := Nat.lt_two_pow_self
    exact_mod_cast hnat.le
  have h2 : ((qIdx x + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) := le_trans h1 hle
  have h2' : ((qIdx x + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using h2
  have h3 : qIdx x + 1 ≤ n + 1 := by exact_mod_cast h2'
  omega


lemma exists_nat_inv_le_of_ennreal_pos {a : ℝ≥0∞} (ha : a ≠ 0) :
    ∃ n : ℕ, ENNReal.ofReal (((n : ℝ) + 1)⁻¹) ≤ a := by
  by_cases htop : a = ⊤
  · exact ⟨0, by rw [htop]; exact le_top⟩
  · have hpos : 0 < a.toReal := ENNReal.toReal_pos ha htop
    obtain ⟨n, hn⟩ := exists_nat_gt (a.toReal)⁻¹
    refine ⟨n, ?_⟩
    have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hlt : (a.toReal)⁻¹ < (n : ℝ) + 1 := lt_trans hn (by linarith)
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : ((n : ℝ) + 1)⁻¹ ≤ a.toReal := le_of_lt ((inv_lt_comm₀ hpos1 hpos).2 hlt)
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal hle

lemma ae_ofReal_qPath_eq_zero_of_measurable_le {g : Phase → ℝ≥0∞} (hg : Measurable g)
    (hgf : ∀ x, g x ≤ ENNReal.ofReal (qPath x)) :
    g =ᵐ[volume] 0 := by
  have hTnull : ∀ n : ℕ, volume {x : Phase | ENNReal.ofReal ((n : ℝ) + 1)⁻¹ ≤ g x} = 0 := by
    intro n
    apply volume_eq_zero_of_subset_finset_cosets (Finset.range (n + 1))
    · exact measurableSet_le measurable_const hg
    · intro x hx
      have hx' : ENNReal.ofReal ((n : ℝ) + 1)⁻¹ ≤ ENNReal.ofReal (qPath x) :=
        le_trans hx (hgf x)
      have hq : ((n : ℝ) + 1)⁻¹ ≤ qPath x :=
        (ENNReal.ofReal_le_ofReal_iff (qPath_pos x).le).1 hx'
      have hk : qIdx x ≤ n := qIdx_le_of_qPath_ge x n hq
      exact Set.mem_iUnion₂.mpr ⟨qIdx x, Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
        (ratEnum_qIdx x).symm⟩
  have hnull : volume {x : Phase | g x ≠ 0} = 0 := by
    have hsub : {x : Phase | g x ≠ 0} ⊆
        ⋃ n : ℕ, {x : Phase | ENNReal.ofReal ((n : ℝ) + 1)⁻¹ ≤ g x} := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_inv_le_of_ennreal_pos hx
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    exact measure_mono_null hsub (measure_iUnion_null hTnull)
  change ∀ᵐ x ∂(volume : Measure Phase), g x = 0
  rw [ae_iff]
  simpa [ne_eq] using hnull

lemma setLIntegral_ofReal_qPath_eq_zero (S : Set Phase) (hS : MeasurableSet S) :
    ∫⁻ x in S, ENNReal.ofReal (qPath x) ∂volume = 0 := by
  apply le_antisymm ?_ bot_le
  have hsup := iSup_lintegral_measurable_le_eq_lintegral (μ := volume.restrict S)
    (f := fun x : Phase => ENNReal.ofReal (qPath x))
  rw [← hsup]
  apply iSup_le
  intro g
  apply iSup_le
  intro hg
  apply iSup_le
  intro hgf
  have hgd : g ≤ fun x => ENNReal.ofReal (qPath x) := hgf
  have hg_ae : g =ᵐ[volume.restrict S] 0 := by
    exact ae_restrict_of_ae (ae_ofReal_qPath_eq_zero_of_measurable_le hg hgd)
  exact le_of_eq ((lintegral_eq_zero_iff (μ := volume.restrict S) hg).2 hg_ae)


lemma finrank_phase : Module.finrank ℝ Phase = 6 := by
  dsimp [Phase, Pos]
  rw [Module.finrank_prod]
  simp

noncomputable def ballSet : Set Phase := Metric.closedBall (0 : Phase) 1
noncomputable def bigBallSet : Set Phase := Metric.closedBall (0 : Phase) 2
noncomputable def ringSet : Set Phase := bigBallSet \ ballSet

lemma measurable_ballSet : MeasurableSet ballSet := Metric.isClosed_closedBall.measurableSet
lemma measurable_bigBallSet : MeasurableSet bigBallSet := Metric.isClosed_closedBall.measurableSet
lemma measurable_ringSet : MeasurableSet ringSet :=
  measurable_bigBallSet.diff measurable_ballSet

lemma volume_ballSet_pos : 0 < volume ballSet :=
  Metric.measure_closedBall_pos (volume : Measure Phase) 0 (by norm_num)

lemma volume_ballSet_lt_top : volume ballSet < ⊤ :=
  measure_closedBall_lt_top (μ := (volume : Measure Phase)) (x := 0) (r := 1)

lemma volume_bigBallSet_lt_top : volume bigBallSet < ⊤ :=
  measure_closedBall_lt_top (μ := (volume : Measure Phase)) (x := 0) (r := 2)

lemma volume_ringSet_pos : 0 < volume ringSet := by
  have hBrealpos : 0 < volume.real ballSet :=
    ENNReal.toReal_pos volume_ballSet_pos.ne' volume_ballSet_lt_top.ne
  have hBbigreal : volume.real bigBallSet =
      (2 : ℝ) ^ 6 * volume.real ballSet := by
    have h := Measure.addHaar_real_closedBall' (μ := (volume : Measure Phase))
      (x := (0 : Phase)) (r := 2) (by norm_num)
    simpa [bigBallSet, ballSet, finrank_phase] using h
  have hsub : ballSet ⊆ bigBallSet :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hRreal : volume.real ringSet = volume.real bigBallSet - volume.real ballSet := by
    dsimp [ringSet]
    exact measureReal_sdiff hsub measurable_ballSet volume_bigBallSet_lt_top.ne
  have hRrealpos : 0 < volume.real ringSet := by
    rw [hRreal, hBbigreal]
    nlinarith [hBrealpos]
  rw [pos_iff_ne_zero]
  intro h0
  have hz : volume.real ringSet = 0 := by
    rw [measureReal_def, h0]
    simp
  rw [hz] at hRrealpos
  exact lt_irrefl 0 hRrealpos

lemma volume_ringSet_lt_top : volume ringSet < ⊤ :=
  lt_of_le_of_lt (measure_mono Set.diff_subset) volume_bigBallSet_lt_top


lemma volume_ballSet_real_pos : 0 < volume.real ballSet :=
  ENNReal.toReal_pos volume_ballSet_pos.ne' volume_ballSet_lt_top.ne

lemma volume_ballSet_real_ne_zero : volume.real ballSet ≠ 0 :=
  ne_of_gt volume_ballSet_real_pos

lemma volume_ringSet_real_pos : 0 < volume.real ringSet :=
  ENNReal.toReal_pos volume_ringSet_pos.ne' volume_ringSet_lt_top.ne

lemma volume_ringSet_real_ne_zero : volume.real ringSet ≠ 0 :=
  ne_of_gt volume_ringSet_real_pos

noncomputable def cB : ℝ := (volume.real ballSet)⁻¹
noncomputable def cR : ℝ := (volume.real ringSet)⁻¹

lemma cB_pos : 0 < cB := inv_pos.mpr volume_ballSet_real_pos

lemma cR_pos : 0 < cR := inv_pos.mpr volume_ringSet_real_pos

noncomputable def densB : Phase → ℝ := ballSet.indicator (fun _ => cB)

noncomputable def densQ : Phase → ℝ := by
  classical
  exact fun x => if x ∈ ringSet then cR else qPath x

lemma densB_measurable : Measurable densB :=
  measurable_const.indicator measurable_ballSet

lemma densQ_pos (x : Phase) : 0 < densQ x := by
  classical
  dsimp [densQ]
  split_ifs with h
  · exact cR_pos
  · exact qPath_pos x

lemma densQ_pos_ae : ∀ᵐ x ∂(volume : Measure Phase), 0 < densQ x :=
  Filter.Eventually.of_forall densQ_pos

lemma lintegral_ofReal_densB : ∫⁻ x, ENNReal.ofReal (densB x) ∂volume = 1 := by
  have hfun : (fun x : Phase => ENNReal.ofReal (densB x)) =
      ballSet.indicator (fun _ => ENNReal.ofReal cB) := by
    funext x
    by_cases h : x ∈ ballSet <;> simp [densB, Set.indicator, h]
  rw [hfun, lintegral_indicator measurable_ballSet, setLIntegral_const]
  have hreal : (volume ballSet) = ENNReal.ofReal (volume.real ballSet) :=
    (ENNReal.ofReal_toReal volume_ballSet_lt_top.ne).symm
  rw [hreal, ← ENNReal.ofReal_mul cB_pos.le]
  have hcoef : cB * volume.real ballSet = 1 := by
    dsimp [cB]
    field_simp [volume_ballSet_real_ne_zero]
  rw [hcoef, ENNReal.ofReal_one]

lemma lintegral_ofReal_densQ :
    ∫⁻ x, ENNReal.ofReal (densQ x) ∂volume = 1 := by
  rw [← lintegral_add_compl (μ := volume)
    (f := fun x => ENNReal.ofReal (densQ x)) measurable_ringSet]
  have h1 : ∫⁻ x in ringSet, ENNReal.ofReal (densQ x) ∂volume =
      ∫⁻ x in ringSet, ENNReal.ofReal cR ∂volume := by
    apply setLIntegral_congr_fun measurable_ringSet
    intro x hx
    classical
    simp [densQ, hx]
  have h2 : ∫⁻ x in ringSetᶜ, ENNReal.ofReal (densQ x) ∂volume =
      ∫⁻ x in ringSetᶜ, ENNReal.ofReal (qPath x) ∂volume := by
    apply setLIntegral_congr_fun measurable_ringSet.compl
    intro x hx
    classical
    have hx' : x ∉ ringSet := hx
    simp [densQ, hx']
  rw [h1, h2, setLIntegral_ofReal_qPath_eq_zero ringSetᶜ measurable_ringSet.compl]
  rw [setLIntegral_const, add_zero]
  have hreal : (volume ringSet) = ENNReal.ofReal (volume.real ringSet) :=
    (ENNReal.ofReal_toReal volume_ringSet_lt_top.ne).symm
  rw [hreal, ← ENNReal.ofReal_mul cR_pos.le]
  have hcoef : cR * volume.real ringSet = 1 := by
    dsimp [cR]
    field_simp [volume_ringSet_real_ne_zero]
  rw [hcoef, ENNReal.ofReal_one]


noncomputable def densR : Phase → ℝ≥0∞ :=
  ringSet.indicator (fun _ => ENNReal.ofReal cR)

lemma measurable_densR : Measurable densR :=
  measurable_const.indicator measurable_ringSet

lemma withDensity_ofReal_densB_eq :
    volume.withDensity (fun x : Phase => ENNReal.ofReal (densB x)) =
      volume.withDensity (ballSet.indicator (fun _ => ENNReal.ofReal cB)) := by
  congr 1
  funext x
  by_cases h : x ∈ ballSet <;> simp [densB, Set.indicator, h]

lemma withDensity_ofReal_densQ_eq :
    volume.withDensity (fun x : Phase => ENNReal.ofReal (densQ x)) =
      volume.withDensity densR := by
  apply Measure.ext
  intro S hS
  rw [withDensity_apply _ hS, withDensity_apply _ hS]
  have hsplit := lintegral_inter_add_sdiff (μ := volume)
    (f := fun x : Phase => ENNReal.ofReal (densQ x)) S measurable_ringSet
  have hA : ∫⁻ x in S ∩ ringSet, ENNReal.ofReal (densQ x) ∂volume =
      ENNReal.ofReal cR * volume (S ∩ ringSet) := by
    have hcongr : ∫⁻ x in S ∩ ringSet, ENNReal.ofReal (densQ x) ∂volume =
        ∫⁻ x in S ∩ ringSet, ENNReal.ofReal cR ∂volume := by
      apply setLIntegral_congr_fun (hS.inter measurable_ringSet)
      intro x hx
      classical
      have hx' : x ∈ ringSet := hx.2
      simp [densQ, hx']
    rw [hcongr, setLIntegral_const]
  have hB : ∫⁻ x in S \ ringSet, ENNReal.ofReal (densQ x) ∂volume = 0 := by
    have hcongr : ∫⁻ x in S \ ringSet, ENNReal.ofReal (densQ x) ∂volume =
        ∫⁻ x in S \ ringSet, ENNReal.ofReal (qPath x) ∂volume := by
      apply setLIntegral_congr_fun (hS.diff measurable_ringSet)
      intro x hx
      classical
      have hx' : x ∉ ringSet := hx.2
      simp [densQ, hx']
    rw [hcongr, setLIntegral_ofReal_qPath_eq_zero (S \ ringSet) (hS.diff measurable_ringSet)]
  have hRHS : ∫⁻ x in S, densR x ∂volume =
      ENNReal.ofReal cR * volume (S ∩ ringSet) := by
    dsimp [densR]
    rw [setLIntegral_indicator measurable_ringSet, setLIntegral_const, Set.inter_comm]
  calc ∫⁻ x in S, ENNReal.ofReal (densQ x) ∂volume
      = (∫⁻ x in S ∩ ringSet, ENNReal.ofReal (densQ x) ∂volume) +
          (∫⁻ x in S \ ringSet, ENNReal.ofReal (densQ x) ∂volume) := hsplit.symm
    _ = ENNReal.ofReal cR * volume (S ∩ ringSet) := by rw [hA, hB, add_zero]
    _ = ∫⁻ x in S, densR x ∂volume := hRHS.symm

lemma volume_withDensity_ofReal_densB_univ :
    (volume.withDensity (fun x : Phase => ENNReal.ofReal (densB x))) Set.univ = 1 := by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_ofReal_densB

lemma volume_withDensity_ofReal_densQ_univ :
    (volume.withDensity (fun x : Phase => ENNReal.ofReal (densQ x))) Set.univ = 1 := by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_ofReal_densQ

lemma ringSet_disjoint_ballSet : Disjoint ringSet ballSet := by
  rw [Set.disjoint_left]
  intro x hxR hxB
  exact hxR.2 hxB

lemma volume_withDensity_ofReal_densQ_ballSet :
    (volume.withDensity (fun x : Phase => ENNReal.ofReal (densQ x))) ballSet = 0 := by
  rw [withDensity_ofReal_densQ_eq, withDensity_apply _ measurable_ballSet]
  dsimp [densR]
  rw [setLIntegral_indicator measurable_ringSet, setLIntegral_const]
  have hinter : ringSet ∩ ballSet = ∅ := Set.disjoint_iff_inter_eq_empty.mp ringSet_disjoint_ballSet
  rw [hinter, measure_empty, mul_zero]

lemma volume_withDensity_ofReal_densQ_ringSet :
    (volume.withDensity (fun x : Phase => ENNReal.ofReal (densQ x))) ringSet = 1 := by
  rw [withDensity_ofReal_densQ_eq, withDensity_apply _ measurable_ringSet]
  dsimp [densR]
  rw [setLIntegral_indicator measurable_ringSet, setLIntegral_const, Set.inter_self]
  have hreal : (volume ringSet) = ENNReal.ofReal (volume.real ringSet) :=
    (ENNReal.ofReal_toReal volume_ringSet_lt_top.ne).symm
  rw [hreal, ← ENNReal.ofReal_mul cR_pos.le]
  have hcoef : cR * volume.real ringSet = 1 := by
    dsimp [cR]
    field_simp [volume_ringSet_real_ne_zero]
  rw [hcoef, ENNReal.ofReal_one]


lemma map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) :
    Measure.map e (μ.withDensity f) =
      (Measure.map e μ).withDensity (fun b => f (e.symm b)) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  calc ∫⁻ a in e ⁻¹' s, f a ∂μ
      = ∫⁻ a, (e ⁻¹' s).indicator f a ∂μ := by rw [lintegral_indicator (e.measurable hs)]
    _ = ∫⁻ a, s.indicator (fun b => f (e.symm b)) (e a) ∂μ := by
        apply lintegral_congr
        intro a
        by_cases h : e a ∈ s
        · have h' : a ∈ e ⁻¹' s := h
          simp [Set.indicator, h, h']
        · have h' : a ∉ e ⁻¹' s := h
          simp [Set.indicator, h, h']
    _ = ∫⁻ b, s.indicator (fun b => f (e.symm b)) b ∂(Measure.map e μ) :=
        (lintegral_map_equiv _ e).symm
    _ = ∫⁻ b in s, f (e.symm b) ∂(Measure.map e μ) := by rw [lintegral_indicator hs]

noncomputable def e1 : Config 1 ≃ᵐ Phase := MeasurableEquiv.piUnique (fun _ : Fin 1 => Phase)

lemma e1_apply (Z : Config 1) : e1 Z = Z 0 := by
  dsimp [e1, MeasurableEquiv.piUnique]
  simp

lemma e1_symm_zero (z : Phase) : (e1.symm z) 0 = z := by
  have h := e1.apply_symm_apply z
  rw [e1_apply] at h
  exact h

lemma productMeasure_one_eq_withDensity (g : Phase → ℝ) :
    productMeasure (volume.withDensity (fun z : Phase => ENNReal.ofReal (g z))) 1 =
      (volume : Measure (Config 1)).withDensity
        (fun Z : Config 1 => ENNReal.ofReal (g (Z 0))) := by
  apply e1.measurableEmbedding.map_injective
  have hmp := measurePreserving_piUnique
    (fun _ : Fin 1 => (volume : Measure Phase).withDensity (fun z => ENNReal.ofReal (g z)))
  have hvol_pres : MeasurePreserving e1 (volume : Measure (Config 1)) (volume : Measure Phase) := by
    dsimp [e1]
    exact volume_preserving_piUnique (fun _ : Fin 1 => Phase)
  have hL : Measure.map e1 (productMeasure
      (volume.withDensity (fun z : Phase => ENNReal.ofReal (g z))) 1) =
      (volume : Measure Phase).withDensity (fun z => ENNReal.ofReal (g z)) := by
    dsimp [productMeasure]
    exact hmp.map_eq
  have hR : Measure.map e1 ((volume : Measure (Config 1)).withDensity
      (fun Z : Config 1 => ENNReal.ofReal (g (Z 0)))) =
      (volume : Measure Phase).withDensity (fun z => ENNReal.ofReal (g z)) := by
    rw [map_withDensity_measurableEquiv]
    rw [hvol_pres.map_eq]
    congr 1
  rw [hL, hR]


noncomputable def fCounter : ℝ → Phase → ℝ := fun r z =>
  if r = 0 then densB z else if r = 1 then densQ z else 0

noncomputable def SCounter : ℝ → Config 1 → Config 1 := fun _ Z => Z

lemma fCounter_zero : fCounter 0 = densB := by
  funext z; simp [fCounter]

lemma fCounter_one : fCounter 1 = densQ := by
  funext z; simp [fCounter]

lemma SCounter_apply (r : ℝ) (Z : Config 1) : SCounter r Z = Z := rfl

lemma jointDensity_counter (Z : Config 1) :
    jointDensity SCounter (fCounter 0) 1 Z = densB (Z 0) := by
  simp [jointDensity, SCounter, fCounter, Fin.prod_univ_one]

lemma jointDensity_counter_densB (Z : Config 1) :
    jointDensity SCounter densB 1 Z = densB (Z 0) := by
  simp [jointDensity, SCounter, Fin.prod_univ_one]

lemma productDensity_counter (Z : Config 1) :
    productDensity (fixedQ FixedQChoice.pure fCounter 1 1) Z = densQ (Z 0) := by
  simp [productDensity, fCounter, Fin.prod_univ_one]

lemma volume_config_one_lintegral_densB :
    ∫⁻ Z : Config 1, ENNReal.ofReal (densB (Z 0)) ∂(volume : Measure (Config 1)) = 1 := by
  have hvp : MeasurePreserving e1 (volume : Measure (Config 1)) (volume : Measure Phase) := by
    dsimp [e1]
    exact volume_preserving_piUnique (fun _ : Fin 1 => Phase)
  have hmap := hvp.lintegral_map_equiv (fun z : Phase => ENNReal.ofReal (densB z)) e1
  have hleft : ∫⁻ z : Phase, ENNReal.ofReal (densB z) ∂(volume : Measure Phase) = 1 :=
    lintegral_ofReal_densB
  rw [hleft] at hmap
  simpa [e1_apply] using hmap.symm

lemma volume_config_one_lintegral_densQ :
    ∫⁻ Z : Config 1, ENNReal.ofReal (densQ (Z 0)) ∂(volume : Measure (Config 1)) = 1 := by
  have hvp : MeasurePreserving e1 (volume : Measure (Config 1)) (volume : Measure Phase) := by
    dsimp [e1]
    exact volume_preserving_piUnique (fun _ : Fin 1 => Phase)
  have hmap := hvp.lintegral_map_equiv (fun z : Phase => ENNReal.ofReal (densQ z)) e1
  have hleft : ∫⁻ z : Phase, ENNReal.ofReal (densQ z) ∂(volume : Measure Phase) = 1 :=
    lintegral_ofReal_densQ
  rw [hleft] at hmap
  simpa [e1_apply] using hmap.symm

lemma particleLaw_counter_eq :
    particleLaw SCounter (fCounter 0) 1 =
      (volume : Measure (Config 1)).withDensity
        (fun Z : Config 1 => ENNReal.ofReal (jointDensity SCounter (fCounter 0) 1 Z)) := by
  have hpart : particleLaw SCounter (fCounter 0) 1 =
      initialProductLaw (fCounter 0) 1 := by
    dsimp [particleLaw, pushforwardLaw]
    change Measure.map id (initialProductLaw (fCounter 0) 1) = initialProductLaw (fCounter 0) 1
    rw [Measure.map_id]
  rw [hpart, initialProductLaw, fCounter_zero]
  dsimp [oneParticleMeasure]
  have hprod := productMeasure_one_eq_withDensity densB
  rw [hprod]
  congr 1
  funext Z
  rw [jointDensity_counter_densB]

lemma fixedReferenceLaw_counter_eq :
    fixedReferenceLaw FixedQChoice.pure fCounter 1 1 =
      (volume : Measure (Config 1)).withDensity
        (fun Z : Config 1 =>
          ENNReal.ofReal (productDensity (fixedQ FixedQChoice.pure fCounter 1 1) Z)) := by
  have hlaw : fixedReferenceLaw FixedQChoice.pure fCounter 1 1 =
      productMeasure (oneParticleMeasure densQ) 1 := by
    dsimp [fixedReferenceLaw, fixedReferenceMeasure]
    have hq : fixedQ FixedQChoice.pure fCounter 1 1 = fCounter 1 := by
      funext z; simp [fixedQ_pure]
    rw [hq, fCounter_one]
  rw [hlaw]
  dsimp [oneParticleMeasure]
  have hprod := productMeasure_one_eq_withDensity densQ
  rw [hprod]
  congr 1
  funext Z
  rw [productDensity_counter]

lemma isProbability_particleLaw_counter :
    IsProbabilityMeasure (particleLaw SCounter (fCounter 0) 1) := by
  constructor
  rw [particleLaw_counter_eq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hcongr : ∫⁻ Z : Config 1,
        ENNReal.ofReal (jointDensity SCounter (fCounter 0) 1 Z) ∂volume =
      ∫⁻ Z : Config 1, ENNReal.ofReal (densB (Z 0)) ∂volume := by
    apply lintegral_congr
    intro Z
    rw [jointDensity_counter]
  rw [hcongr]
  exact volume_config_one_lintegral_densB

lemma isProbability_fixedReferenceLaw_counter :
    IsProbabilityMeasure (fixedReferenceLaw FixedQChoice.pure fCounter 1 1) := by
  constructor
  rw [fixedReferenceLaw_counter_eq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hcongr : ∫⁻ Z : Config 1,
        ENNReal.ofReal (productDensity (fixedQ FixedQChoice.pure fCounter 1 1) Z) ∂volume =
      ∫⁻ Z : Config 1, ENNReal.ofReal (densQ (Z 0)) ∂volume := by
    apply lintegral_congr
    intro Z
    rw [productDensity_counter]
  rw [hcongr]
  exact volume_config_one_lintegral_densQ


lemma config_one_withDensity_eval (f : Phase → ℝ≥0∞) :
    Measure.map e1 ((volume : Measure (Config 1)).withDensity (fun Z : Config 1 => f (Z 0))) =
      (volume : Measure Phase).withDensity f := by
  rw [map_withDensity_measurableEquiv]
  have hvp : MeasurePreserving e1 (volume : Measure (Config 1)) (volume : Measure Phase) := by
    dsimp [e1]
    exact volume_preserving_piUnique (fun _ : Fin 1 => Phase)
  rw [hvp.map_eq]
  congr 1

lemma config_one_withDensity_eval_eq {f g : Phase → ℝ≥0∞}
    (h : (volume : Measure Phase).withDensity f = (volume : Measure Phase).withDensity g) :
    (volume : Measure (Config 1)).withDensity (fun Z : Config 1 => f (Z 0)) =
      (volume : Measure (Config 1)).withDensity (fun Z : Config 1 => g (Z 0)) := by
  apply e1.measurableEmbedding.map_injective
  rw [config_one_withDensity_eval f, config_one_withDensity_eval g, h]

lemma particleLaw_counter_eq_densB :
    particleLaw SCounter (fCounter 0) 1 =
      (volume : Measure (Config 1)).withDensity
        (fun Z : Config 1 => ENNReal.ofReal (densB (Z 0))) := by
  rw [particleLaw_counter_eq]
  congr 1
  funext Z
  rw [jointDensity_counter]

lemma fixedReferenceLaw_counter_eq_densR :
    fixedReferenceLaw FixedQChoice.pure fCounter 1 1 =
      (volume : Measure (Config 1)).withDensity
        (fun Z : Config 1 => densR (Z 0)) := by
  rw [fixedReferenceLaw_counter_eq]
  have hfun : (fun Z : Config 1 =>
      ENNReal.ofReal (productDensity (fixedQ FixedQChoice.pure fCounter 1 1) Z)) =
      fun Z : Config 1 => ENNReal.ofReal (densQ (Z 0)) := by
    funext Z
    rw [productDensity_counter]
  rw [hfun]
  exact config_one_withDensity_eval_eq
    (f := fun z : Phase => ENNReal.ofReal (densQ z)) (g := densR)
    withDensity_ofReal_densQ_eq

lemma fixedAffinity_counter_eq_zero :
    fixedAffinity 1 FixedQChoice.pure SCounter fCounter 1 = 0 := by
  have hF_eq := particleLaw_counter_eq_densB
  have hQ_eq := fixedReferenceLaw_counter_eq_densR
  have hmeas_j : Measurable (fun Z : Config 1 => ENNReal.ofReal (densB (Z 0))) :=
    ENNReal.measurable_ofReal.comp (densB_measurable.comp (measurable_pi_apply (0 : Fin 1)))
  have hmeas_R : Measurable (fun Z : Config 1 => densR (Z 0)) :=
    measurable_densR.comp (measurable_pi_apply (0 : Fin 1))
  have hFrn : (particleLaw SCounter (fCounter 0) 1).rnDeriv (volume : Measure (Config 1))
      =ᵐ[volume] fun Z : Config 1 => ENNReal.ofReal (densB (Z 0)) := by
    rw [hF_eq]
    exact Measure.rnDeriv_withDensity _ hmeas_j
  have hQrn : (fixedReferenceLaw FixedQChoice.pure fCounter 1 1).rnDeriv
        (volume : Measure (Config 1)) =ᵐ[volume] fun Z : Config 1 => densR (Z 0) := by
    rw [hQ_eq]
    exact Measure.rnDeriv_withDensity _ hmeas_R
  have hprod0 : ∀ Z : Config 1,
      (ENNReal.ofReal (densB (Z 0))).toReal * (densR (Z 0)).toReal = 0 := by
    intro Z
    by_cases h : Z 0 ∈ ballSet
    · have hnot : Z 0 ∉ ringSet := fun hR => hR.2 h
      have hR0 : densR (Z 0) = 0 := by
        dsimp [densR, Set.indicator]
        simp [hnot]
      rw [hR0]
      simp
    · have hB0 : densB (Z 0) = 0 := by
        dsimp [densB, Set.indicator]
        simp [h]
      rw [hB0]
      simp
  have hae : ∀ᵐ Z ∂(volume : Measure (Config 1)),
      ENNReal.ofReal (Real.sqrt
        (((particleLaw SCounter (fCounter 0) 1).rnDeriv (volume : Measure (Config 1)) Z).toReal *
         ((fixedReferenceLaw FixedQChoice.pure fCounter 1 1).rnDeriv
            (volume : Measure (Config 1)) Z).toReal)) = 0 := by
    filter_upwards [hFrn, hQrn] with Z h1 h2
    rw [h1, h2, hprod0 Z]
    simp
  dsimp [fixedAffinity, rnAffinityReal, rnAffinity]
  rw [lintegral_congr_ae hae, lintegral_zero]
  simp


lemma measurable_ballSet_config :
    MeasurableSet {Z : Config 1 | Z 0 ∈ ballSet} :=
  measurable_ballSet.preimage (measurable_pi_apply (0 : Fin 1))

lemma particleLaw_counter_mem_ballSet :
    particleLaw SCounter (fCounter 0) 1 {Z : Config 1 | Z 0 ∈ ballSet} = 1 := by
  set Bc : Set (Config 1) := {Z : Config 1 | Z 0 ∈ ballSet} with hBcdef
  have hBc_meas : MeasurableSet Bc := measurable_ballSet_config
  rw [particleLaw_counter_eq_densB, withDensity_apply _ hBc_meas]
  rw [← lintegral_indicator hBc_meas]
  let fP : Phase → ℝ≥0∞ := ballSet.indicator (fun z => ENNReal.ofReal (densB z))
  have hEq : ∀ Z : Config 1,
      fP (e1 Z) = Bc.indicator (fun Z : Config 1 => ENNReal.ofReal (densB (Z 0))) Z := by
    intro Z
    have h1 : e1 Z = Z 0 := e1_apply Z
    by_cases h : Z 0 ∈ ballSet
    · have hBc : Z ∈ Bc := h
      simp [fP, Set.indicator, h1, hBc, h]
    · have hBc : Z ∉ Bc := h
      simp [fP, Set.indicator, h1, hBc, h]
  have hvp : MeasurePreserving e1 (volume : Measure (Config 1)) (volume : Measure Phase) := by
    dsimp [e1]
    exact volume_preserving_piUnique (fun _ : Fin 1 => Phase)
  have hmap := hvp.lintegral_map_equiv fP e1
  have hphase : ∫⁻ z : Phase, fP z ∂(volume : Measure Phase) = 1 := by
    have hfP : fP = ballSet.indicator (fun _ => ENNReal.ofReal cB) := by
      funext z
      by_cases h : z ∈ ballSet <;> simp [fP, densB, Set.indicator, h]
    rw [hfP, lintegral_indicator measurable_ballSet, setLIntegral_const]
    have hreal : (volume ballSet) = ENNReal.ofReal (volume.real ballSet) :=
      (ENNReal.ofReal_toReal volume_ballSet_lt_top.ne).symm
    rw [hreal, ← ENNReal.ofReal_mul cB_pos.le]
    have hcoef : cB * volume.real ballSet = 1 := by
      dsimp [cB]
      field_simp [volume_ballSet_real_ne_zero]
    rw [hcoef, ENNReal.ofReal_one]
  calc ∫⁻ Z, Bc.indicator (fun Z : Config 1 => ENNReal.ofReal (densB (Z 0))) Z
        ∂(volume : Measure (Config 1))
      = ∫⁻ Z, fP (e1 Z) ∂(volume : Measure (Config 1)) := by
        apply lintegral_congr
        intro Z
        exact (hEq Z).symm
    _ = ∫⁻ z, fP z ∂(volume : Measure Phase) := hmap.symm
    _ = 1 := hphase

lemma exists_positive_fixedEvent_counter :
    ∃ x : ℝ,
      fixedAffinity 1 FixedQChoice.pure SCounter fCounter 1 = 0 ∧
        0 < fixedEventProbability 1 FixedQChoice.pure SCounter fCounter 1 x := by
  classical
  letI hprob : IsProbabilityMeasure (particleLaw SCounter (fCounter 0) 1) :=
    isProbability_particleLaw_counter
  set F : Measure (Config 1) := particleLaw SCounter (fCounter 0) 1 with hFdef
  set Bc : Set (Config 1) := {Z : Config 1 | Z 0 ∈ ballSet} with hBcdef
  let hfun : Config 1 → ℝ := fun Z =>
    fixedLogLikelihood 1 FixedQChoice.pure SCounter fCounter 1 Z
  have hhmeas : Measurable hfun :=
    fixedLogLikelihood_measurable 1 FixedQChoice.pure SCounter fCounter 1
  let En : ℕ → Set (Config 1) := fun n => {Z : Config 1 | Z ∈ Bc ∧ hfun Z ≤ (n : ℝ)}
  have hcover : Bc = ⋃ n : ℕ, En n := by
    ext Z
    constructor
    · intro hZ
      obtain ⟨n, hn⟩ := exists_nat_ge (hfun Z)
      exact Set.mem_iUnion.mpr ⟨n, ⟨hZ, hn⟩⟩
    · intro h
      rw [Set.mem_iUnion] at h
      obtain ⟨n, hZ⟩ := h
      exact hZ.1
  obtain ⟨n, hnpos⟩ : ∃ n : ℕ, 0 < F (En n) := by
    by_contra hno
    push_neg at hno
    have hzero : F (⋃ n : ℕ, En n) = 0 :=
      measure_iUnion_null fun n => le_antisymm (hno n) bot_le
    rw [← hcover] at hzero
    have hFB : F Bc = 1 := by
      dsimp [F, Bc]
      exact particleLaw_counter_mem_ballSet
    rw [hFB] at hzero
    norm_num at hzero
  let x : ℝ := (n : ℝ)
  have hEn_meas : MeasurableSet (En n) := by
    dsimp [En]
    exact measurable_ballSet_config.inter (measurableSet_le hhmeas measurable_const)
  have hevent_meas : MeasurableSet {Z : Config 1 | hfun Z ≤ x} :=
    measurableSet_le hhmeas measurable_const
  have hsub : En n ⊆ {Z : Config 1 | hfun Z ≤ x} := by
    intro Z hZ
    exact hZ.2
  have hEn_realpos : 0 < F.real (En n) := by
    rw [measureReal_def]
    refine ENNReal.toReal_pos hnpos.ne' ?_
    exact (measure_lt_top F (En n)).ne
  have hle : F.real (En n) ≤ F.real {Z : Config 1 | hfun Z ≤ x} :=
    measureReal_mono hsub (measure_lt_top F _).ne
  have hevent_pos : 0 < fixedEventProbability 1 FixedQChoice.pure SCounter fCounter 1 x := by
    dsimp [fixedEventProbability]
    change 0 < F.real {Z : Config 1 | fixedLogLikelihood 1 FixedQChoice.pure SCounter fCounter 1 Z ≤ x}
    exact lt_of_lt_of_le hEn_realpos hle
  exact ⟨x, fixedAffinity_counter_eq_zero, hevent_pos⟩

theorem frozen_fixedEventProbability_le_exp_mul_affinity_counterexample :
    ∃ x : ℝ,
      ¬ (fixedEventProbability 1 FixedQChoice.pure SCounter fCounter 1 x ≤
          Real.exp (x / 2) * fixedAffinity 1 FixedQChoice.pure SCounter fCounter 1) := by
  obtain ⟨x, hzero, hpos⟩ := exists_positive_fixedEvent_counter
  refine ⟨x, ?_⟩
  rw [hzero, mul_zero]
  intro hle
  linarith


lemma hq_pos_counter :
    ∀ᵐ Z ∂(volume : Measure (Config 1)),
      0 < productDensity (fixedQ FixedQChoice.pure fCounter 1 1) Z := by
  filter_upwards with Z
  rw [productDensity_counter]
  exact densQ_pos (Z 0)

/-- **Compiled counterexample to the frozen statement
`RieszChaos.fixedEventProbability_le_exp_mul_affinity`.**

All four hypotheses of the frozen theorem hold at
`N = 1`, `choice = .pure`, `S = SCounter`, `f = fCounter`, `t = 1`, yet for
the exhibited `x` the inequality fails (the affinity is `0` while the event
probability is positive). -/
theorem frozen_fixedEventProbability_le_exp_mul_affinity_counterexample_package :
    ∃ x : ℝ,
      (particleLaw SCounter (fCounter 0) 1 =
        (volume : Measure (Config 1)).withDensity
          (fun Z : Config 1 =>
            ENNReal.ofReal (jointDensity SCounter (fCounter 0) 1 Z))) ∧
      (fixedReferenceLaw FixedQChoice.pure fCounter 1 1 =
        (volume : Measure (Config 1)).withDensity
          (fun Z : Config 1 =>
            ENNReal.ofReal
              (productDensity (fixedQ FixedQChoice.pure fCounter 1 1) Z))) ∧
      (∀ᵐ Z ∂(volume : Measure (Config 1)),
        0 < productDensity (fixedQ FixedQChoice.pure fCounter 1 1) Z) ∧
      IsProbabilityMeasure (particleLaw SCounter (fCounter 0) 1) ∧
      IsProbabilityMeasure (fixedReferenceLaw FixedQChoice.pure fCounter 1 1) ∧
      ¬ (fixedEventProbability 1 FixedQChoice.pure SCounter fCounter 1 x ≤
          Real.exp (x / 2) *
            fixedAffinity 1 FixedQChoice.pure SCounter fCounter 1) := by
  obtain ⟨x, -, hpos⟩ := exists_positive_fixedEvent_counter
  refine ⟨x, particleLaw_counter_eq, fixedReferenceLaw_counter_eq,
    hq_pos_counter, isProbability_particleLaw_counter,
    isProbability_fixedReferenceLaw_counter, ?_⟩
  rw [fixedAffinity_counter_eq_zero, mul_zero]
  intro hle
  linarith


/-- The frozen conclusion, read as a universal statement at the fixed
parameters, is false: every hypothesis holds but one threshold `x` violates it. -/
theorem frozen_conclusion_not_universal :
    ¬ (∀ x : ℝ,
        (particleLaw SCounter (fCounter 0) 1 =
          (volume : Measure (Config 1)).withDensity
            (fun Z : Config 1 =>
              ENNReal.ofReal (jointDensity SCounter (fCounter 0) 1 Z))) →
        (fixedReferenceLaw FixedQChoice.pure fCounter 1 1 =
          (volume : Measure (Config 1)).withDensity
            (fun Z : Config 1 =>
              ENNReal.ofReal
                (productDensity (fixedQ FixedQChoice.pure fCounter 1 1) Z))) →
        (∀ᵐ Z ∂(volume : Measure (Config 1)),
          0 < productDensity (fixedQ FixedQChoice.pure fCounter 1 1) Z) →
        fixedEventProbability 1 FixedQChoice.pure SCounter fCounter 1 x ≤
          Real.exp (x / 2) *
            fixedAffinity 1 FixedQChoice.pure SCounter fCounter 1) := by
  intro h
  obtain ⟨x, hF, hQ, hq, -, -, hnot⟩ :=
    frozen_fixedEventProbability_le_exp_mul_affinity_counterexample_package
  exact hnot (h x hF hQ hq)


/-- The exact statement of the frozen node
`RieszChaos.fixedEventProbability_le_exp_mul_affinity`, packaged as a
proposition. -/
noncomputable def frozenStatement : Prop :=
  ∀ (N : ℕ) (choice : FixedQChoice) (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (t x : ℝ)
    [IsProbabilityMeasure (particleLaw S (f 0) t)]
    [IsProbabilityMeasure (fixedReferenceLaw choice f N t)],
    (particleLaw S (f 0) t =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (jointDensity S (f 0) t Z))) →
    (fixedReferenceLaw choice f N t =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (productDensity (fixedQ choice f N t) Z))) →
    (∀ᵐ Z ∂(volume : Measure (Config N)),
      0 < productDensity (fixedQ choice f N t) Z) →
    fixedEventProbability N choice S f t x ≤
      Real.exp (x / 2) * fixedAffinity N choice S f t

/-- **The frozen statement is formally refuted in Lean.** -/
theorem not_frozenStatement : ¬ frozenStatement := by
  intro h
  letI : IsProbabilityMeasure (particleLaw SCounter (fCounter 0) 1) :=
    isProbability_particleLaw_counter
  letI : IsProbabilityMeasure (fixedReferenceLaw FixedQChoice.pure fCounter 1 1) :=
    isProbability_fixedReferenceLaw_counter
  obtain ⟨x, hzero, hpos⟩ := exists_positive_fixedEvent_counter
  have hineq := h 1 FixedQChoice.pure SCounter fCounter 1 x
    particleLaw_counter_eq fixedReferenceLaw_counter_eq hq_pos_counter
  rw [hzero, mul_zero] at hineq
  linarith

end PhaseCounterexample

end RieszChaos.ProofsB