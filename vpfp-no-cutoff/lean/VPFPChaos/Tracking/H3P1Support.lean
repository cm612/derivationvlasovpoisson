module

public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.H3ProjectionCore
public import VPFPChaos.Tracking.H3ProjectionHolder
public import VPFPChaos.Tracking.A1.PotentialGradient
public import VPFPChaos.Tracking.A1.Mollifier
public import VPFPChaos.Tracking.S1.CollisionNull
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# P1 support: monotonicity of `lam`, measurability and nonnegativity of `g`

Support lemmas for the repaired H3 projection estimate.  The repair replaces the
left exponential `exp (lam s * Hk (k + j) (append z y))` by `exp (lam s * Hk k z)`
and assumes the backward ODE `trkH4_lamODE lam T`, which makes `lam` antitone on
`[0,T]`.  The pointwise comparison then uses `g >= 0` (A1) and Hölder in the
projected variables.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- A H3 mollifier is an A1 mollifier. -/
lemma trkH3_p1_mollifierA1 {φ : Pos → ℝ} (hφ : VPFPChaos.Tracking.Interface.trkH3_Mollifier φ) :
    VPFPChaos.Tracking.Interface.trkA1_Mollifier φ :=
  ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩

/-- The H3 and A1 definitions of the Newton defect agree. -/
lemma trkH3_p1_g_eq_A1 (φ : Pos → ℝ) (a : ℝ) :
    VPFPChaos.Tracking.Interface.trkH3_g φ a =
      VPFPChaos.Tracking.Interface.trkA1_g φ a := by
  funext x
  unfold VPFPChaos.Tracking.Interface.trkH3_g VPFPChaos.Tracking.Interface.trkA1_g
    VPFPChaos.Tracking.Interface.trkH3_phi2 VPFPChaos.Tracking.Interface.trkA1_phi2
    VPFPChaos.Tracking.Interface.trkH3_phiA VPFPChaos.Tracking.Interface.trkA1_phiA
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  ring

/-- Nonnegativity of `g` away from the origin, from A1. -/
lemma trkH3_p1_g_nonneg {φ : Pos → ℝ}
    (hφ : VPFPChaos.Tracking.Interface.trkH3_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∀ x : Pos, x ≠ 0 → 0 ≤ VPFPChaos.Tracking.Interface.trkH3_g φ a x := by
  intro x hx
  rw [trkH3_p1_g_eq_A1]
  exact VPFPChaos.Tracking.A1.trkA1_g_nonneg (trkH3_p1_mollifierA1 hφ) ha x hx

/-- `trkH3_g` is measurable as a function of its spatial argument. -/
lemma trkH3_p1_g_measurable {φ : Pos → ℝ}
    (hφ : VPFPChaos.Tracking.Interface.trkH3_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    Measurable (VPFPChaos.Tracking.Interface.trkH3_g φ a) := by
  have hA1 := trkH3_p1_mollifierA1 hφ
  have hHcont : ContinuousOn (fun r : ℝ => VPFPChaos.Tracking.A1.trkA1_H φ a r) (Ioi 0) := by
    intro r hr
    exact (VPFPChaos.Tracking.A1.trkA1_H_hasDerivAt hA1 ha hr).continuousAt.continuousWithinAt
  have hcont_nz : ContinuousOn (VPFPChaos.Tracking.Interface.trkA1_g φ a) {x : Pos | x ≠ 0} := by
    have hcomp : ContinuousOn (fun x : Pos => ‖x‖) {x : Pos | x ≠ 0} := continuous_norm.continuousOn
    have hmaps : MapsTo (fun x : Pos => ‖x‖) {x : Pos | x ≠ 0} (Ioi 0) := by
      intro x hx
      exact norm_pos_iff.mpr hx
    have h1 := hHcont.comp hcomp hmaps
    refine h1.congr fun x hx => ?_
    exact (VPFPChaos.Tracking.A1.trkA1_g_eq_H hA1 ha hx)
  have hmeasA1 : Measurable (VPFPChaos.Tracking.Interface.trkA1_g φ a) := by
    refine hcont_nz.measurable_of_countable_compl ?_
    have hcompl : ({x : Pos | x ≠ 0}ᶜ) = {0} := by
      ext x
      simp
    rw [hcompl]
    exact Set.countable_singleton 0
  rw [trkH3_p1_g_eq_A1]
  exact hmeasA1

/-- `a = (L^2/N)^{1/3}` is positive for `N >= 1`. -/
lemma trkH3_p1_a_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < VPFPChaos.Tracking.Interface.trkH3_a N := by
  unfold VPFPChaos.Tracking.Interface.trkH3_a VPFPChaos.Tracking.Interface.trkH3_L
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (Real.exp 1 + (N : ℝ)) := by
    refine Real.log_pos ?_
    have : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have : (0 : ℝ) ≤ (N : ℝ) := hNpos.le
    linarith
  exact Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hlog) hNpos) _

/-- The kinetic kernel `Hk` is measurable in the phase configuration. -/
lemma trkH3_p1_Hk_measurable {φ : Pos → ℝ}
    (hφ : VPFPChaos.Tracking.Interface.trkH3_Mollifier φ) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) :
    Measurable (VPFPChaos.Tracking.Interface.trkH3_Hk φ N k) := by
  have ha : 0 < VPFPChaos.Tracking.Interface.trkH3_a N := trkH3_p1_a_pos hN
  have hg : Measurable (VPFPChaos.Tracking.Interface.trkH3_g φ
      (VPFPChaos.Tracking.Interface.trkH3_a N)) := trkH3_p1_g_measurable hφ ha
  unfold VPFPChaos.Tracking.Interface.trkH3_Hk
  refine Measurable.add ?_ (Measurable.mul measurable_const ?_)
  · refine Finset.measurable_sum _ fun i _ => ?_
    have hcoord : Measurable (fun z : Fin k → Phase => (z i).2) :=
      measurable_snd.comp (measurable_pi_apply i)
    exact (continuous_norm.measurable.comp hcoord).pow_const 2
  · refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have harg : Measurable (fun z : Fin k → Phase => (z i).1 - (z j).1) :=
        (measurable_fst.comp (measurable_pi_apply i)).sub
          (measurable_fst.comp (measurable_pi_apply j))
      exact hg.comp harg
    · simp only [hij, ↓reduceIte]
      exact measurable_const

/-- `trkH3_hdens` is measurable. -/
lemma trkH3_p1_hdens_measurable (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) :
    Measurable (VPFPChaos.Tracking.Interface.trkH3_hdens φ m N b M0 T E k hk α
      u Gfun mfun fIn W Z t s) := by
  unfold VPFPChaos.Tracking.Interface.trkH3_hdens
  exact (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- `trkH3_hdens` is nonnegative. -/
lemma trkH3_p1_hdens_nonneg (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) (z : Fin k → Phase) :
    0 ≤ VPFPChaos.Tracking.Interface.trkH3_hdens φ m N b M0 T E k hk α
      u Gfun mfun fIn W Z t s z :=
  ENNReal.toReal_nonneg

/-- `lam` satisfying the backward ODE is antitone on `[0,T]`. -/
lemma trkH3_p1_lam_antitone {lam : ℝ → ℝ} {T : ℝ}
    (hlam : VPFPChaos.Tracking.Interface.trkH4_lamODE lam T) :
    AntitoneOn lam (Icc (0 : ℝ) T) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
  · intro x hx
    exact (hlam.2 x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hxT : x ∈ Icc (0 : ℝ) T := interior_subset hx
    exact (hlam.2 x hxT).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxT : x ∈ Icc (0 : ℝ) T := interior_subset hx
    rw [(hlam.2 x hxT).deriv]
    nlinarith [sq_nonneg (lam x)]

/-- `lam T <= lam s` for `s in [0,T]`. -/
lemma trkH3_p1_lam_T_le {lam : ℝ → ℝ} {T s : ℝ}
    (hlam : VPFPChaos.Tracking.Interface.trkH4_lamODE lam T)
    (hs : s ∈ Icc (0 : ℝ) T) :
    lam T ≤ lam s := by
  have hanti := trkH3_p1_lam_antitone hlam
  exact hanti hs ⟨hs.1.trans hs.2, le_rfl⟩ hs.2

/-- The spatial position slice at a fixed position is null in phase space. -/
lemma trkH3_p1_volume_position_slice_null (x : Pos) :
    (volume : Measure Phase) {y : Phase | y.1 = x} = 0 :=
  VPFPChaos.Tracking.S1.trkS1_volume_position_slice_null x

/-- A coordinate-position equality is null in a product of phases. -/
lemma trkH3_p1_volume_coord_position_eq_null {j : ℕ} (l : Fin j) (c : Pos) :
    (volume : Measure (Fin j → Phase)) {y | (y l).1 = c} = 0 := by
  rw [show (volume : Measure (Fin j → Phase)) =
      Measure.pi (fun _ : Fin j => (volume : Measure Phase)) from volume_pi]
  have h := Measure.pi_eval_preimage_null
    (μ := fun _ : Fin j => (volume : Measure Phase)) (i := l)
    (s := {p : Phase | p.1 = c}) (trkH3_p1_volume_position_slice_null c)
  simpa using h

/-- For `j = 2`, the event that the two projected positions coincide is null. -/
lemma trkH3_p1_volume_pair_position_eq_null_fin2 :
    (volume : Measure (Fin 2 → Phase)) {y | (y 0).1 = (y 1).1} = 0 := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Phase)
  let D : Set (Phase × Phase) := {p | p.1.1 = p.2.1}
  have hDm : MeasurableSet D := by
    have hcont : Continuous fun p : Phase × Phase => p.1.1 - p.2.1 :=
      (continuous_fst.fst).sub (continuous_snd.fst)
    have hDeq : D = (fun p : Phase × Phase => p.1.1 - p.2.1) ⁻¹' {0} := by
      ext p
      simp [D, sub_eq_zero]
    rw [hDeq]
    exact MeasurableSet.preimage (isClosed_singleton.measurableSet) hcont.measurable
  have hE : e ⁻¹' D = {y : Fin 2 → Phase | (y 0).1 = (y 1).1} := by
    ext y
    simp [e, D, MeasurableEquiv.piFinTwo_apply]
  have hmp := volume_preserving_piFinTwo (fun _ : Fin 2 => Phase)
  have hmap : (volume : Measure (Fin 2 → Phase)).map e =
      (volume : Measure Phase).prod (volume : Measure Phase) := by
    simpa [e, Measure.volume_eq_prod] using hmp.map_eq
  rw [← hE, ← Measure.map_apply e.measurable hDm, hmap, Measure.prod_apply hDm]
  have hzero : ∀ x : Phase,
      (volume : Measure Phase) (Prod.mk x ⁻¹' D : Set Phase) = 0 := by
    intro x
    have hslice : (Prod.mk x ⁻¹' D : Set Phase) =
        {y : Phase | y.1 = x.1} := by
      ext y
      simp [D, eq_comm]
    rw [hslice, trkH3_p1_volume_position_slice_null x.1]
  simp [hzero]

/-- Algebraic splitting of `Hk` along `Fin.append`. -/
lemma trkH3_p1_Hk_append_decomp (φ : Pos → ℝ) (N k j : ℕ)
    (z : Fin k → Phase) (y : Fin j → Phase) :
    VPFPChaos.Tracking.Interface.trkH3_Hk φ N (k + j) (Fin.append z y) =
      VPFPChaos.Tracking.Interface.trkH3_Hk φ N k z +
        VPFPChaos.Tracking.Interface.trkH3_Hk φ N j y +
        (2 / (N : ℝ)) * ∑ i : Fin k, ∑ l : Fin j,
          VPFPChaos.Tracking.Interface.trkH3_g φ
            (VPFPChaos.Tracking.Interface.trkH3_a N)
            ((z i).1 - (y l).1) := by
  unfold VPFPChaos.Tracking.Interface.trkH3_Hk
  have hvel : (∑ i : Fin (k + j),
      ‖(Fin.append z y i).2‖ ^ 2) =
      (∑ i : Fin k, ‖(z i).2‖ ^ 2) + ∑ l : Fin j, ‖(y l).2‖ ^ 2 := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.append_left]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fin.append_right]
  let F : Fin (k + j) → Fin (k + j) → ℝ := fun i l =>
    if i < l then VPFPChaos.Tracking.Interface.trkH3_g φ
      (VPFPChaos.Tracking.Interface.trkH3_a N)
      ((Fin.append z y i).1 - (Fin.append z y l).1) else 0
  have hinnerA : ∀ i : Fin k,
      (∑ l : Fin (k + j), F (Fin.castAdd j i) l) =
        (∑ l : Fin k,
          if i < l then VPFPChaos.Tracking.Interface.trkH3_g φ
            (VPFPChaos.Tracking.Interface.trkH3_a N) ((z i).1 - (z l).1) else 0)
        + ∑ l : Fin j, VPFPChaos.Tracking.Interface.trkH3_g φ
            (VPFPChaos.Tracking.Interface.trkH3_a N) ((z i).1 - (y l).1) := by
    intro i
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp only [F]
      rw [Fin.append_left, Fin.append_left]
      have hlt : (Fin.castAdd j i < Fin.castAdd j l) ↔ i < l := by
        rw [Fin.lt_def, Fin.lt_def]
        simp [Fin.castAdd, Fin.castLE]
      by_cases h : i < l
      · have h' : Fin.castAdd j i < Fin.castAdd j l := hlt.mpr h
        simp [h, h']
      · have h' : ¬ Fin.castAdd j i < Fin.castAdd j l := fun hh => h (hlt.mp hh)
        simp [h, h']
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp only [F]
      rw [Fin.append_left, Fin.append_right]
      have hlt : Fin.castAdd j i < Fin.natAdd k l := by
        rw [Fin.lt_def]
        simp [Fin.castAdd, Fin.castLE, Fin.natAdd]
        omega
      simp [hlt]
  have hinnerB : ∀ i : Fin j,
      (∑ l : Fin (k + j), F (Fin.natAdd k i) l) =
        ∑ l : Fin j,
          if i < l then VPFPChaos.Tracking.Interface.trkH3_g φ
            (VPFPChaos.Tracking.Interface.trkH3_a N) ((y i).1 - (y l).1) else 0 := by
    intro i
    rw [Fin.sum_univ_add]
    have hleft : (∑ l : Fin k, F (Fin.natAdd k i) (Fin.castAdd j l)) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      simp only [F]
      have hnot : ¬ Fin.natAdd k i < Fin.castAdd j l := by
        rw [Fin.lt_def]
        simp [Fin.castAdd, Fin.castLE, Fin.natAdd]
        omega
      simp [hnot]
    rw [hleft, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [F]
    rw [Fin.append_right, Fin.append_right]
    simp only [Fin.natAdd_lt_natAdd_iff]
  have hcross :
      (∑ i : Fin (k + j), ∑ l : Fin (k + j), F i l) =
        (∑ i : Fin k, ∑ l : Fin k,
          if i < l then VPFPChaos.Tracking.Interface.trkH3_g φ
            (VPFPChaos.Tracking.Interface.trkH3_a N) ((z i).1 - (z l).1) else 0)
        + (∑ i : Fin j, ∑ l : Fin j,
          if i < l then VPFPChaos.Tracking.Interface.trkH3_g φ
            (VPFPChaos.Tracking.Interface.trkH3_a N) ((y i).1 - (y l).1) else 0)
        + ∑ i : Fin k, ∑ l : Fin j,
          VPFPChaos.Tracking.Interface.trkH3_g φ
            (VPFPChaos.Tracking.Interface.trkH3_a N) ((z i).1 - (y l).1) := by
    rw [Fin.sum_univ_add]
    rw [Finset.sum_congr rfl fun i _ => hinnerA i]
    rw [Finset.sum_congr rfl fun i _ => hinnerB i]
    rw [Finset.sum_add_distrib]
    ring
  rw [hvel]
  change (∑ i : Fin k, ‖(z i).2‖ ^ 2) + (∑ l : Fin j, ‖(y l).2‖ ^ 2) +
      (2 / (N : ℝ)) * (∑ i : Fin (k + j), ∑ l : Fin (k + j), F i l) = _
  rw [hcross]
  ring

end VPFPChaos.Tracking.H3
