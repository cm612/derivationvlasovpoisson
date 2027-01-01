module

public import VPFPChaos.Tracking.R1.Basic
public import VPFPChaos.Tracking.R1.ConvBound
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Block R1: the adapted mollified empirical measure

For a configuration `X` and the stopping radii `trkR1Radius M ℓ N X i`, this file
defines the mollified empirical density `trkR1_eta` (a mixture of the rescaled
fixed mollifier at scale `r_i/4`) and proves that it is a probability density,
that its density is uniformly bounded by a constant times `M`, and that its
associated measure is a probability measure.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1

/-- The mollified empirical density of the configuration `X`, with the stopping
radii `trkR1Radius M ℓ N X i` and mollifier scale `r_i / 4`. -/
noncomputable def trkR1_eta {N : ℕ} (φ : Pos → ℝ) (M : ℝ) (X : Fin N → Pos) (x : Pos) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)

/-- The measure with density `trkR1_eta`. -/
noncomputable def trkR1_etaMeasure {N : ℕ} (φ : Pos → ℝ) (M : ℝ)
    (X : Fin N → Pos) : Measure Pos :=
  (volume : Measure Pos).withDensity fun x => ENNReal.ofReal (trkR1_eta φ M X x)

/-- Nonnegativity of the adapted density. -/
lemma trkR1_eta_nonneg {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {N : ℕ} (hN : 1 ≤ N)
    (M : ℝ) (X : Fin N → Pos) (x : Pos) : 0 ≤ trkR1_eta φ M X x := by
  have hNpos : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  refine mul_nonneg hNpos ?_
  refine Finset.sum_nonneg fun i _ => ?_
  have ha : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
    linarith [trkR1_radius_pos (M := M) hN X i]
  unfold trkR1Mollify
  exact mul_nonneg (by positivity) (hφ.2.1 _)

/-- Measurability of the adapted density. -/
lemma trkR1_eta_measurable {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {N : ℕ} (hN : 1 ≤ N)
    (M : ℝ) (X : Fin N → Pos) : Measurable (trkR1_eta φ M X) := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  have hcont : Continuous (trkR1_eta φ M X) := by
    unfold trkR1_eta
    refine continuous_const.mul (continuous_finsetSum Finset.univ ?_)
    intro i _
    have ha : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
      linarith [trkR1_radius_pos (M := M) hN X i]
    have hphi_cont : Continuous (trkA1_phiA φ (trkR1Radius M (trkR1Ell N) N X i / 4)) :=
      trkA1_phiA_continuous hA1 _
    have hsub : Continuous fun x : Pos => x - X i := continuous_id.sub continuous_const
    have hcomp : Continuous (fun x : Pos =>
        trkA1_phiA φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)) :=
      hphi_cont.comp hsub
    simpa [trkR1_mollify_eq_phiA] using hcomp
  exact hcont.measurable

/-- Each adapted mollifier term is integrable. -/
lemma trkR1_eta_term_integrable {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {N : ℕ}
    (hN : 1 ≤ N) (M : ℝ) (X : Fin N → Pos) (i : Fin N) :
    Integrable (fun x : Pos =>
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)) volume := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  have ha : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
    linarith [trkR1_radius_pos (M := M) hN X i]
  have hi : Integrable (trkA1_phiA φ (trkR1Radius M (trkR1Ell N) N X i / 4)) volume :=
    trkA1_phiA_integrable hA1 ha
  have hcomp := hi.comp_sub_right (X i)
  simpa [trkR1_mollify_eq_phiA] using hcomp

/-- Each adapted mollifier term has integral one. -/
lemma trkR1_eta_term_integral {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {N : ℕ}
    (hN : 1 ≤ N) (M : ℝ) (X : Fin N → Pos) (i : Fin N) :
    (∫ x : Pos, trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)) = 1 := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  have ha : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
    linarith [trkR1_radius_pos (M := M) hN X i]
  rw [trkR1_mollify_eq_phiA, integral_sub_right_eq_self]
  exact trkA1_phiA_integral hA1 ha

/-- Integrability of the adapted density. -/
lemma trkR1_eta_integrable {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {N : ℕ}
    (hN : 1 ≤ N) (M : ℝ) (X : Fin N → Pos) :
    Integrable (trkR1_eta φ M X) volume := by
  have hsum : Integrable (fun x : Pos => ∑ i : Fin N,
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)) volume :=
    integrable_finsetSum Finset.univ (fun i _ => trkR1_eta_term_integrable hφ hN M X i)
  have hconst := hsum.const_mul (N : ℝ)⁻¹
  unfold trkR1_eta
  exact hconst

/-- The adapted density has total integral one. -/
lemma trkR1_eta_integral {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {N : ℕ}
    (hN : 1 ≤ N) (M : ℝ) (X : Fin N → Pos) :
    (∫ x : Pos, trkR1_eta φ M X x) = 1 := by
  have hNne : (N : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : N ≠ 0)
  unfold trkR1_eta
  rw [integral_const_mul]
  have hsum_int :
      (∫ x : Pos, ∑ i : Fin N,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)) =
        ∑ i : Fin N, ∫ x : Pos,
          trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) :=
    integral_finsetSum Finset.univ (fun i _ => trkR1_eta_term_integrable hφ hN M X i)
  rw [hsum_int]
  simp_rw [trkR1_eta_term_integral hφ hN M X]
  simp [hNne]

/-- The measure with density `trkR1_eta` is a probability measure. -/
lemma trkR1_etaMeasure_isProbability {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {N : ℕ}
    (hN : 1 ≤ N) (M : ℝ) (X : Fin N → Pos) :
    IsProbabilityMeasure (trkR1_etaMeasure φ M X) := by
  rw [isProbabilityMeasure_iff]
  unfold trkR1_etaMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := trkR1_eta_integrable hφ hN M X
  have hnonneg : 0 ≤ᵐ[volume] trkR1_eta φ M X :=
    Filter.Eventually.of_forall (trkR1_eta_nonneg hφ hN M X)
  have hlin := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  rw [trkR1_eta_integral hφ hN M X] at hlin
  simpa using hlin.symm

/-- Uniform pointwise bound for the adapted density: some constant depending only on
the fixed mollifier bounds the density by `C * M`. -/
lemma trkR1_eta_density_bound {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ}, 0 < M → ∀ {N : ℕ}, 1 ≤ N →
      ∀ (X : Fin N → Pos) (x : Pos), trkR1_eta φ M X x ≤ C * M := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  obtain ⟨B, hBpos, hB⟩ := trkR1_mollifier_bound hφ
  let K : ℝ := B * (64 / 15) ^ 3
  have hKpos : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨8 * K, by positivity, ?_⟩
  intro M hM N hN X x
  let r : Fin N → ℝ := fun i => trkR1Radius M (trkR1Ell N) N X i
  let I : Finset (Fin N) := Finset.univ.filter fun j => ‖x - X j‖ ≤ r j / 8
  have hterm_zero : ∀ j ∉ I, trkR1Mollify φ (r j / 4) (x - X j) = 0 := by
    intro j hj
    by_contra hne
    have ha : 0 < r j / 4 := by
      dsimp [r]
      linarith [trkR1_radius_pos (M := M) hN X j]
    have hle : ‖x - X j‖ ≤ (r j / 4) / 2 := by
      have hA := trkA1_phiA_support hA1 ha (by simpa [trkR1_mollify_eq_phiA] using hne)
      simpa [trkR1_mollify_eq_phiA] using hA
    have hmem : j ∈ I := by
      simp [I, r]
      linarith
    exact hj hmem
  have hsum_eq : (∑ j : Fin N, trkR1Mollify φ (r j / 4) (x - X j)) =
      ∑ j ∈ I, trkR1Mollify φ (r j / 4) (x - X j) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ I) ?_
    intro j hj_univ hjI
    exact hterm_zero j hjI
  have hterm_bound : ∀ j ∈ I,
      trkR1Mollify φ (r j / 4) (x - X j) ≤ 64 * B * (r j)⁻¹ ^ 3 := by
    intro j hj
    have ha : 0 < r j / 4 := by
      dsimp [r]
      linarith [trkR1_radius_pos (M := M) hN X j]
    have hphi_le : φ ((r j / 4)⁻¹ • (x - X j)) ≤ B := hB _
    calc trkR1Mollify φ (r j / 4) (x - X j)
        = ((r j / 4) ^ 3)⁻¹ * φ ((r j / 4)⁻¹ • (x - X j)) := rfl
      _ ≤ ((r j / 4) ^ 3)⁻¹ * B := by
          exact mul_le_mul_of_nonneg_left hphi_le (by positivity)
      _ = 64 * B * (r j)⁻¹ ^ 3 := by
          field_simp [ha.ne']
          ring
  have hNne : (N : ℝ)⁻¹ ≥ 0 := by positivity
  have hNne' : (N : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : N ≠ 0)
  by_cases hIempty : I = ∅
  · have hsum0 : (∑ j ∈ I,
        trkR1Mollify φ (r j / 4) (x - X j)) = 0 := by simp [hIempty]
    have heta0 : trkR1_eta φ M X x = 0 := by
      unfold trkR1_eta
      rw [show (∑ j : Fin N,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j)) =
        ∑ j ∈ I, trkR1Mollify φ (r j / 4) (x - X j) from hsum_eq, hsum0]
      simp
    rw [heta0]
    positivity
  · have hIne : I.Nonempty := Finset.ne_empty_iff_nonempty.mp hIempty
    obtain ⟨j0, hj0I, hmax⟩ := Finset.exists_max_image I (fun j => r j) hIne
    let R : ℝ := r j0
    have hRpos : 0 < R := by
      dsimp [R, r]
      exact trkR1_radius_pos (M := M) hN X j0
    have hx0 : ‖x - X j0‖ ≤ R / 8 := by
      simpa [I, r, R] using hj0I
    have hdist : ∀ j ∈ I, ‖X j - X j0‖ ≤ R / 4 := by
      intro j hj
      have hxj : ‖x - X j‖ ≤ r j / 8 := by simpa [I, r] using hj
      have hrle : r j ≤ R := hmax j hj
      calc ‖X j - X j0‖ = ‖(x - X j0) - (x - X j)‖ := by congr 1 <;> abel
        _ ≤ ‖x - X j0‖ + ‖x - X j‖ := norm_sub_le _ _
        _ ≤ R / 8 + (r j) / 8 := add_le_add hx0 (by linarith [hxj])
        _ ≤ R / 8 + R / 8 := by linarith
        _ = R / 4 := by ring
    have hI_sub : I ⊆ Finset.univ.filter (fun j : Fin N => ‖X j - X j0‖ < 2 * R) := by
      intro j hj
      have hd := hdist j hj
      have : ‖X j - X j0‖ < 2 * R := by linarith
      simpa using this
    have hcard_I : (I.card : ℝ) ≤ 8 * M * (N : ℝ) * R ^ 3 := by
      have hcard_le : I.card ≤
          (Finset.univ.filter fun j : Fin N => ‖X j - X j0‖ < 2 * R).card :=
        Finset.card_le_card hI_sub
      have hcard_le_real : (I.card : ℝ) ≤
          ((Finset.univ.filter fun j : Fin N => ‖X j - X j0‖ < 2 * R).card : ℝ) := by
        exact_mod_cast hcard_le
      have hcount := trkR1_count_le_of_radius_lt hM hN X j0 (h := 2 * R) (by
        dsimp [R, r]
        linarith)
      have hcount' : ((Finset.univ.filter fun j : Fin N => ‖X j - X j0‖ < 2 * R).card : ℝ) ≤
          8 * M * (N : ℝ) * R ^ 3 := by
        calc ((Finset.univ.filter fun j : Fin N => ‖X j - X j0‖ < 2 * R).card : ℝ)
            ≤ M * (N : ℝ) * (2 * R) ^ 3 := hcount
          _ = 8 * M * (N : ℝ) * R ^ 3 := by ring
      exact le_trans hcard_le_real hcount'
    have hterm_all : ∀ j ∈ I, trkR1Mollify φ (r j / 4) (x - X j) ≤ K * R⁻¹ ^ 3 := by
      intro j hj
      have hle := hterm_bound j hj
      have hrj_ge : (15 / 16 : ℝ) * R ≤ r j := by
        have hlip := trkR1_radius_lipschitz hM hN X j j0
        have hd := hdist j hj
        have habs : |r j - R| ≤ R / 16 := by
          have hlip' : |r j - R| ≤ ‖X j - X j0‖ / 4 := by simpa [r, R] using hlip
          calc |r j - R| ≤ ‖X j - X j0‖ / 4 := hlip'
            _ ≤ (R / 4) / 4 := by linarith
            _ = R / 16 := by ring
        have hlow : -(R / 16) ≤ r j - R := (abs_le.mp habs).1
        linarith
      have hrjpos : 0 < r j := by
        dsimp [r]
        exact trkR1_radius_pos (M := M) hN X j
      have hgepos : 0 < (15 / 16 : ℝ) * R := by positivity
      have hrpow : ((15 / 16 : ℝ) * R) ^ 3 ≤ (r j) ^ 3 :=
        pow_le_pow_left₀ hgepos.le hrj_ge 3
      have hinvpow : ((r j) ^ 3)⁻¹ ≤ (((15 / 16 : ℝ) * R) ^ 3)⁻¹ :=
        inv_anti₀ (pow_pos hgepos 3) hrpow
      have hinv_eq : (r j)⁻¹ ^ 3 = ((r j) ^ 3)⁻¹ := by rw [inv_pow]
      have hRinv_eq : (((15 / 16 : ℝ) * R) ^ 3)⁻¹ = (16 / 15 : ℝ) ^ 3 * R⁻¹ ^ 3 := by
        field_simp [hRpos.ne']
      have hmul := mul_le_mul_of_nonneg_left hinvpow (by positivity : (0 : ℝ) ≤ 64 * B)
      have hle' : trkR1Mollify φ (r j / 4) (x - X j) ≤
          64 * B * ((r j) ^ 3)⁻¹ := by
        calc trkR1Mollify φ (r j / 4) (x - X j)
            ≤ 64 * B * (r j)⁻¹ ^ 3 := hle
          _ = 64 * B * ((r j) ^ 3)⁻¹ := by rw [hinv_eq]
      calc trkR1Mollify φ (r j / 4) (x - X j)
          ≤ 64 * B * ((r j) ^ 3)⁻¹ := hle'
        _ ≤ 64 * B * (((15 / 16 : ℝ) * R) ^ 3)⁻¹ := hmul
        _ = 64 * B * ((16 / 15 : ℝ) ^ 3 * R⁻¹ ^ 3) := by rw [hRinv_eq]
        _ = K * R⁻¹ ^ 3 := by
            dsimp [K]
            ring
    have hsum_le : (∑ j ∈ I, trkR1Mollify φ (r j / 4) (x - X j)) ≤
        ∑ j ∈ I, K * R⁻¹ ^ 3 := Finset.sum_le_sum hterm_all
    have hsum_const : (∑ j ∈ I, K * R⁻¹ ^ 3) = (I.card : ℝ) * (K * R⁻¹ ^ 3) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have heta_le : trkR1_eta φ M X x ≤
        (N : ℝ)⁻¹ * ((I.card : ℝ) * (K * R⁻¹ ^ 3)) := by
      unfold trkR1_eta
      rw [show (∑ j : Fin N,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j)) =
        ∑ j ∈ I, trkR1Mollify φ (r j / 4) (x - X j) from hsum_eq]
      calc (N : ℝ)⁻¹ * (∑ j ∈ I, trkR1Mollify φ (r j / 4) (x - X j))
          ≤ (N : ℝ)⁻¹ * (∑ j ∈ I, K * R⁻¹ ^ 3) :=
            mul_le_mul_of_nonneg_left hsum_le hNne
        _ = (N : ℝ)⁻¹ * ((I.card : ℝ) * (K * R⁻¹ ^ 3)) := by rw [hsum_const]
    calc trkR1_eta φ M X x
        ≤ (N : ℝ)⁻¹ * ((I.card : ℝ) * (K * R⁻¹ ^ 3)) := heta_le
      _ ≤ (N : ℝ)⁻¹ * ((8 * M * (N : ℝ) * R ^ 3) * (K * R⁻¹ ^ 3)) := by
          refine mul_le_mul_of_nonneg_left ?_ hNne
          exact mul_le_mul_of_nonneg_right hcard_I (by positivity)
      _ = 8 * K * M := by
          field_simp [hNne', hRpos.ne']

end VPFPChaos.Tracking.R1

end
