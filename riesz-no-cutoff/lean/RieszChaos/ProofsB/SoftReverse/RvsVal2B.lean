module

public import RieszChaos.ProofsB.SoftReverse.RvsFinR
public import RieszChaos.ProofsB.SoftReverse.RvsLindGauss
public import RieszChaos.ProofsB.SoftReverse.RvsLindFour
public import RieszChaos.ProofsB.SoftReverse.RvsLindMoment
public import RieszChaos.ProofsB.SoftReverse.RvsGauFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace RieszChaos.ProofsB

/-- Sum over `univ.erase i` written as a sum over `univ` with the diagonal removed. -/
lemma rvsVal_erase_sum {k : ℕ} (f : Fin k → ℝ) (i : Fin k) :
    ∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, f j = ∑ j, if i = j then 0 else f j := by
  rw [← Finset.sum_erase (Finset.univ : Finset (Fin k)) (f := fun j => if i = j then 0 else f j)
    (a := i) (by simp)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hj))]

/-- Almost surely every coordinate of a product sample lies in the ball of radius `R`. -/
lemma rvsVal_ae_pi {m : ℕ} {P : Measure (RvsV m)} [IsProbabilityMeasure P] {R : ℝ}
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (k : ℕ) :
    ∀ᵐ Z ∂(Measure.pi fun _ : Fin k => P), ∀ i, ‖Z i‖ ≤ R := by
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => P) i).ae hPR

/-- Covariance identity: `∫ ⟪x, h y⟫² dP(y) = ‖h x‖²` for a symmetric `h` under `RvsMom`. -/
lemma rvsVal_inner_sq_int {m : ℕ} {P : Measure (RvsV m)} [IsProbabilityMeasure P]
    (hP : RvsMom P) (h : RvsV m →L[ℝ] RvsV m) (hs : h.IsSymmetric) (x : RvsV m) :
    ∫ y, inner ℝ x (h y) ^ 2 ∂P = ‖h x‖ ^ 2 := by
  have hsym : ∀ a b : RvsV m, inner ℝ (h a) b = inner ℝ a (h b) := fun a b => hs a b
  have e : (fun y => inner ℝ x (h y) ^ 2) = fun y => inner ℝ (h x) y ^ 2 :=
    funext fun y => by rw [hsym x y]
  rw [e]
  simp only [sq]
  rw [hP.2.1 (h x) (h x), real_inner_self_eq_norm_sq]
  ring

/-- **Second moment of the normalised form.** Under `RvsMom P` with `P` a.s. bounded, for `k ≥ 1`,
`∫ (rvsForm h univ x)² dPᵏ ≤ rvsHS h / 2`. -/
lemma rvsVal_second_moment {m : ℕ} {P : Measure (RvsV m)} [IsProbabilityMeasure P]
    (hP : RvsMom P) (h : RvsV m →L[ℝ] RvsV m) (hs : h.IsSymmetric) {R : ℝ} (hR : 0 ≤ R)
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) {k : ℕ} (hk : 1 ≤ k) :
    ∫ Z, rvsForm h Finset.univ Z ^ 2 ∂(Measure.pi fun _ : Fin k => P) ≤ rvsHS h / 2 := by
  obtain ⟨K, hKdef⟩ : ∃ K : RvsV m → RvsV m → ℝ, ∀ z w, K z w =
      if ‖z‖ ≤ R ∧ ‖w‖ ≤ R then inner ℝ z (h w) else 0 := ⟨_, fun _ _ => rfl⟩
  have hsym : ∀ a b : RvsV m, inner ℝ (h a) b = inner ℝ a (h b) := fun a b => hs a b
  have hKm : Measurable (fun p : RvsV m × RvsV m => K p.1 p.2) := by
    have e : (fun p : RvsV m × RvsV m => K p.1 p.2)
        = fun p => if ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R then inner ℝ p.1 (h p.2) else 0 :=
      funext fun p => hKdef _ _
    rw [e]
    have hf : Measurable (fun p : RvsV m × RvsV m => inner ℝ p.1 (h p.2)) :=
      (continuous_fst.inner (h.continuous.comp continuous_snd)).measurable
    have hset : MeasurableSet {p : RvsV m × RvsV m | ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R} :=
      (measurableSet_le (measurable_norm.comp measurable_fst) measurable_const).inter
        (measurableSet_le (measurable_norm.comp measurable_snd) measurable_const)
    exact Measurable.ite hset hf measurable_const
  have hKb : ∃ C : ℝ, ∀ z w : RvsV m, |K z w| ≤ C := by
    refine ⟨R * R * ‖h‖, fun z w => ?_⟩
    rw [hKdef]
    split_ifs with hc
    · have h1 : ‖h w‖ ≤ ‖h‖ * R := (h.le_opNorm w).trans (mul_le_mul_of_nonneg_left hc.2 (norm_nonneg _))
      calc |inner ℝ z (h w)| ≤ ‖z‖ * ‖h w‖ := abs_real_inner_le_norm _ _
        _ ≤ R * (‖h‖ * R) := mul_le_mul hc.1 h1 (norm_nonneg _) hR
        _ = R * R * ‖h‖ := by ring
    · simp only [abs_zero]
      positivity
  have hKs : ∀ z w, K z w = K w z := by
    intro z w
    rw [hKdef, hKdef]
    have hinner : inner ℝ z (h w) = inner ℝ w (h z) := by
      rw [← hsym z w]
      exact real_inner_comm _ _
    by_cases h1 : ‖z‖ ≤ R <;> by_cases h2 : ‖w‖ ≤ R <;> simp [h1, h2, hinner]
  have hKc : ∀ z, ∫ w, K z w ∂P = 0 := by
    intro z
    by_cases hz : ‖z‖ ≤ R
    · have e : ∫ w, K z w ∂P = ∫ w, inner ℝ (h z) w ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hPR] with w hw
        rw [hKdef, if_pos ⟨hz, hw⟩, hsym z w]
      rw [e]
      exact hP.1 (h z)
    · have e : ∀ w, K z w = 0 := fun w => by rw [hKdef, if_neg (fun hc => hz hc.1)]
      simp [e]
  have hpair := rvs_pair_l2 K hKm hKb hKs hKc Finset.univ
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
  have hform : ∀ Z : Fin k → RvsV m, (∀ i, ‖Z i‖ ≤ R) → rvsForm h Finset.univ Z
      = (1 / 2 : ℝ) * (((Finset.univ : Finset (Fin k)).card : ℝ)⁻¹) * ∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else K (Z i) (Z j) := by
    intro Z hZ
    unfold rvsForm
    rw [← mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rvsVal_erase_sum (fun j => inner ℝ (Z i) (h (Z j))) i]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, hKdef, hZ i, hZ j]
  have hL : ∫ Z, rvsForm h Finset.univ Z ^ 2 ∂(Measure.pi fun _ : Fin k => P)
      = ∫ Z, ((1 / 2 : ℝ) * (((Finset.univ : Finset (Fin k)).card : ℝ)⁻¹)
          * ∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else K (Z i) (Z j)) ^ 2 ∂(Measure.pi fun _ : Fin k => P) := by
    refine integral_congr_ae ?_
    filter_upwards [rvsVal_ae_pi hPR k] with Z hZ
    rw [hform Z hZ]
  have hint : ∀ c : RvsV m, Integrable (fun y => inner ℝ c y ^ 2) P := fun c =>
    rvs_integrable_pow (by fun_prop) (hP.2.2 c) (by norm_num)
  have hint' : ∀ x : RvsV m, Integrable (fun y => inner ℝ x (h y) ^ 2) P := by
    intro x
    have hsym : ∀ a b : RvsV m, inner ℝ (h a) b = inner ℝ a (h b) := fun a b => hs a b
    have e : (fun y => inner ℝ x (h y) ^ 2) = fun y => inner ℝ (h x) y ^ 2 :=
      funext fun y => by rw [hsym x y]
    rw [e]
    exact hint (h x)
  have hKint : ∀ x : RvsV m, Integrable (fun y => K x y ^ 2) P := by
    intro x
    obtain ⟨C, hC⟩ := hKb
    have hKx : Measurable fun y => K x y ^ 2 :=
      (hKm.comp (measurable_const.prodMk measurable_id)).pow_const 2
    refine (integrable_const (C ^ 2)).mono' hKx.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x y) 2
  have hR2 : ∫ x, ∫ y, K x y ^ 2 ∂P ∂P ≤ rvsHS h := by
    have hnormint : Integrable (fun x => ‖h x‖ ^ 2) P := by
      refine rvs_bdd_sq_int (R := ‖h‖ * R) h ?_
      filter_upwards [hPR] with x hx
      calc ‖h x‖ ≤ ‖h‖ * ‖x‖ := (h.le_opNorm x)
        _ ≤ ‖h‖ * R := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    have hHS : ∫ x, ‖h x‖ ^ 2 ∂P = rvsHS h := by
      rw [rvs_norm_sq_integral P hs (fun c => hint c) hP.2.1]
      simp [rvsHS, EuclideanSpace.basisFun_apply]
    rw [← hHS]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => integral_nonneg fun y => sq_nonneg _)
      hnormint (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← rvsVal_inner_sq_int hP h hs x]
    refine integral_mono (hKint x) (hint' x) fun y => ?_
    dsimp only
    rw [hKdef]
    split_ifs
    · exact le_rfl
    · simpa using sq_nonneg (inner ℝ x (h y))
  calc ∫ Z, rvsForm h Finset.univ Z ^ 2 ∂(Measure.pi fun _ : Fin k => P)
      = ∫ Z, ((1 / 2 : ℝ) * (((Finset.univ : Finset (Fin k)).card : ℝ)⁻¹)
          * ∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else K (Z i) (Z j)) ^ 2 ∂(Measure.pi fun _ : Fin k => P) := hL
    _ ≤ (1 / 2 : ℝ) * ∫ x, ∫ y, K x y ^ 2 ∂P ∂P := hpair
    _ ≤ (1 / 2 : ℝ) * rvsHS h := mul_le_mul_of_nonneg_left hR2 (by norm_num)
    _ = rvsHS h / 2 := by ring

end RieszChaos.ProofsB
