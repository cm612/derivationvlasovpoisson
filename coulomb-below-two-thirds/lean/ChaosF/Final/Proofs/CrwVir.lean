module

public import ChaosF.Final.Proofs.TrjNearA
public import ChaosF.Section2.Virial
public import ChaosF.Section2.Proofs.VirialSoftened
public import ChaosF.Section3.Proofs.HistoryCont
public import ChaosF.Barrier.Flow.Kernel

/-! # Part F, `crw_virial` (K1): the virial bound for the pairs of a set of labels, weighted by `min 1 (r + w)` (prefix `crv_`).

Route: `projected_virial` (flow form, Section2/Virial) applied to the trajectory `Z` from `Z 0`; the flow is `Z` by uniqueness
(`crv_flow`). The pointwise algebra is `crv_pair`: `F min(1, r + w) <= 8 q/eps + s F (1 + w/s)` with `s = sqrt(q/eps)`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open ChaosF
open RepulsiveChaos (activeLabels)

lemma crv_radius {q ε r F : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (hr : 0 ≤ r)
    (hF : F ≤ q * (8 / (ε + r) ^ 2)) : F * r ≤ 8 * (q / ε) := by
  have hden : 0 < (ε + r) ^ 2 := by positivity
  have hgeom : r * ε ≤ (ε + r) ^ 2 := by
    nlinarith [mul_nonneg hr hε.le, sq_nonneg ε, sq_nonneg r]
  calc
    F * r ≤ (q * (8 / (ε + r) ^ 2)) * r := mul_le_mul_of_nonneg_right hF hr
    _ = (8 * q * r) / (ε + r) ^ 2 := by ring
    _ ≤ (8 * q) / ε := by
      rw [div_le_div_iff₀ hden hε]
      calc
        8 * q * r * ε = (8 * q) * (r * ε) := by ring
        _ ≤ (8 * q) * (ε + r) ^ 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 8 * (q / ε) := by ring

lemma crv_pair {q ε r w F : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (hr : 0 ≤ r)
    (hF₀ : 0 ≤ F) (hF : F ≤ q * (8 / (ε + r) ^ 2)) (hs : 0 < Real.sqrt (q / ε)) :
    F * min 1 (r + w) ≤ 8 * (q / ε) + Real.sqrt (q / ε) * (F * (1 + w / Real.sqrt (q / ε))) := by
  let s := Real.sqrt (q / ε)
  change 0 < s at hs
  change F * min 1 (r + w) ≤ 8 * (q / ε) + s * (F * (1 + w / s))
  calc
    F * min 1 (r + w) ≤ F * (r + w) := mul_le_mul_of_nonneg_left (min_le_right _ _) hF₀
    _ = F * r + F * w := mul_add _ _ _
    _ ≤ 8 * (q / ε) + F * w := add_le_add (crv_radius hq hε hr hF) le_rfl
    _ ≤ 8 * (q / ε) + (s * F + F * w) := by linarith [mul_nonneg hs.le hF₀]
    _ = 8 * (q / ε) + s * (F * (1 + w / s)) := by field_simp [hs.ne']

lemma crv_flowKernel {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    General.FlowKernel (coreForce ζ ε) :=
  ChaosF.BarrierProofs.bf_barrierForce_of_formula (coreForce ζ ε) sigmaStar
    (by unfold sigmaStar eta; norm_num) (by unfold sigmaStar eta; norm_num) ζ hζ ε hε.le
    (fun x => by
      rw [ite_eq_right hε.ne']
      unfold coreForce coreProfile
      rfl)

lemma crv_active {N : ℕ} (A : Finset (Fin N)) {a b t : ℝ} (ht : t ∈ Icc a b) :
    activeLabels (fun i => if i ∈ A then a else b + 1) t = A := by
  ext i
  have hlate : ¬ b + 1 ≤ t := by linarith [ht.2]
  by_cases hi : i ∈ A <;> simp [activeLabels, hi, ht.1, hlate]

lemma crv_good {ζ : ℝ → ℝ} {ε : ℝ} {N : ℕ} (Z : ℝ → Config N)
    (hZ : ∀ t, HasDerivAt Z (CoulombCutoff.particleField (coreForce ζ ε) (Z t)) t)
    (hdist : ∀ t, ∀ i j : Fin N, i ≠ j → (Z t i).1 ≠ (Z t j).1) :
    Z 0 ∈ General.goodInitial (coreForce ζ ε) :=
  ⟨Z, rfl, fun s => hdist s, hZ⟩

lemma crv_flow {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) (Z : ℝ → Config N)
    (hZ : ∀ t, HasDerivAt Z (CoulombCutoff.particleField (coreForce ζ ε) (Z t)) t)
    (hdist : ∀ t, ∀ i j : Fin N, i ≠ j → (Z t i).1 ≠ (Z t j).1) (t : ℝ) :
    General.flow (coreForce ζ ε) t (Z 0) = Z t := by
  have hg := crv_good (ζ := ζ) (ε := ε) Z hZ hdist
  obtain ⟨_, _, huniq⟩ :=
    (ChaosF.BarrierProofs.bf_flow_general (coreForce ζ ε) (crv_flowKernel hζ hε) N hN).2.2.1 (Z 0) hg
  have hcs := Classical.choose_spec hg
  have hEq : Classical.choose hg = Z :=
    (huniq _ hcs).trans (huniq Z ⟨rfl, fun s => hdist s, hZ⟩).symm
  have hflow : General.flow (coreForce ζ ε) t (Z 0) = Classical.choose hg t := by
    unfold General.flow
    rw [dif_pos hg]
  rw [hflow, hEq]

/-- The weighted pair sum of `crw_virial`, `F_ij min(1, r_ij + w_ij)`. -/
noncomputable def crvW {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (Z : ℝ → Config N) (A : Finset (Fin N)) (u : ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
    charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ *
      min 1 (‖(Z u i).1 - (Z u j).1‖ + ‖(Z u i).2 - (Z u j).2‖)

/-- The velocity-weighted pair sum `F_ij (1 + w_ij / s)`. -/
noncomputable def crvV {N : ℕ} (ζ : ℝ → ℝ) (ε s : ℝ) (Z : ℝ → Config N) (A : Finset (Fin N)) (u : ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
    charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ * (1 + ‖(Z u i).2 - (Z u j).2‖ / s)

lemma crv_cont_pair {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (Z : ℝ → Config N)
    (hZ : ∀ t, HasDerivAt Z (CoulombCutoff.particleField (coreForce ζ ε) (Z t)) t)
    (hdist : ∀ t, ∀ i j : Fin N, i ≠ j → (Z t i).1 ≠ (Z t j).1) (i j : Fin N) (hij : i ≠ j) :
    Continuous fun u => charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ := by
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hZ t).continuousAt
  have hx : Continuous fun u => (Z u i).1 - (Z u j).1 :=
    (((continuous_apply i).comp hZc).fst).sub (((continuous_apply j).comp hZc).fst)
  refine continuous_iff_continuousAt.2 fun u => ?_
  have hc : ContinuousAt (coreForce ζ ε) ((Z u i).1 - (Z u j).1) :=
    coreForce_contAt hζ.smooth.continuousOn hε (sub_ne_zero.2 (hdist u i j hij))
  exact continuousAt_const.mul
    (ContinuousAt.comp (x := u) (f := fun v => (Z v i).1 - (Z v j).1) hc hx.continuousAt).norm

lemma crv_cont_all {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (Z : ℝ → Config N)
    (hZ : ∀ t, HasDerivAt Z (CoulombCutoff.particleField (coreForce ζ ε) (Z t)) t)
    (hdist : ∀ t, ∀ i j : Fin N, i ≠ j → (Z t i).1 ≠ (Z t j).1) (A : Finset (Fin N)) (s : ℝ) :
    Continuous (crvW ζ ε Z A) ∧ Continuous (crvV ζ ε s Z A) := by
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hZ t).continuousAt
  have hXc (i : Fin N) : Continuous fun u => (Z u i).1 := ((continuous_apply i).comp hZc).fst
  have hVc (i : Fin N) : Continuous fun u => (Z u i).2 := ((continuous_apply i).comp hZc).snd
  constructor
  · unfold crvW
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj =>
      (crv_cont_pair hζ hε Z hZ hdist i j (ne_of_lt (Finset.mem_filter.1 hj).2)).mul
        (continuous_const.min (((hXc i).sub (hXc j)).norm.add ((hVc i).sub (hVc j)).norm))
  · unfold crvV
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj =>
      (crv_cont_pair hζ hε Z hZ hdist i j (ne_of_lt (Finset.mem_filter.1 hj).2)).mul
        (continuous_const.add (((hVc i).sub (hVc j)).norm.div_const s))

lemma crv_pointwise {N : ℕ} (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (hq : 0 < charge N)
    (Z : ℝ → Config N) (A : Finset (Fin N)) (k : ℕ) (hAk' : A.card ≤ k) (u : ℝ) :
    crvW ζ ε Z A u ≤ 8 * (k : ℝ) ^ 2 * (charge N / ε) +
      Real.sqrt (charge N / ε) * crvV ζ ε (Real.sqrt (charge N / ε)) Z A u := by
  have hp0 : 0 ≤ charge N / ε := (div_pos hq hε).le
  have hs : 0 < Real.sqrt (charge N / ε) := Real.sqrt_pos.2 (div_pos hq hε)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hterm : ∀ i ∈ A, ∀ j ∈ A.filter (fun j => i < j),
      charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ *
          min 1 (‖(Z u i).1 - (Z u j).1‖ + ‖(Z u i).2 - (Z u j).2‖)
        ≤ 8 * (charge N / ε) + Real.sqrt (charge N / ε) *
          (charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ *
            (1 + ‖(Z u i).2 - (Z u j).2‖ / Real.sqrt (charge N / ε))) := by
    intro i _ j _
    have hF : charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ ≤
        charge N * (8 / (ε + ‖(Z u i).1 - (Z u j).1‖) ^ 2) :=
      mul_le_mul_of_nonneg_left (coreForce_le_softened_proof ζ hζ hε _) hq.le
    exact crv_pair hq.le hε (norm_nonneg _) (mul_nonneg hq.le (norm_nonneg _)) hF hs
  have hM : ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), 8 * (charge N / ε) ≤
      8 * (k : ℝ) ^ 2 * (charge N / ε) := by
    calc ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), 8 * (charge N / ε)
        = ∑ i ∈ A, ((A.filter (fun j => i < j)).card : ℝ) * (8 * (charge N / ε)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ A, (k : ℝ) * (8 * (charge N / ε)) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) hp0)
          exact_mod_cast (Finset.card_filter_le _ _).trans hAk'
      _ = (A.card : ℝ) * ((k : ℝ) * (8 * (charge N / ε))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (8 * (charge N / ε))) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hk0 (mul_nonneg (by norm_num) hp0))
          exact_mod_cast hAk'
      _ = 8 * (k : ℝ) ^ 2 * (charge N / ε) := by ring
  calc crvW ζ ε Z A u
      ≤ ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), (8 * (charge N / ε) +
          Real.sqrt (charge N / ε) * (charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ *
            (1 + ‖(Z u i).2 - (Z u j).2‖ / Real.sqrt (charge N / ε)))) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
    _ = (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), 8 * (charge N / ε)) +
          Real.sqrt (charge N / ε) * crvV ζ ε (Real.sqrt (charge N / ε)) Z A u := by
        simp only [crvV, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 8 * (k : ℝ) ^ 2 * (charge N / ε) +
          Real.sqrt (charge N / ε) * crvV ζ ε (Real.sqrt (charge N / ε)) Z A u :=
        add_le_add hM le_rfl

theorem crw_virial : ∃ C : ℝ, 0 < C ∧
    ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 1 ≤ N)
    (Z : ℝ → Config N) (hZ : ∀ t, HasDerivAt Z (CoulombCutoff.particleField (coreForce ζ ε) (Z t)) t)
    (hdist : ∀ t, ∀ i j : Fin N, i ≠ j → (Z t i).1 ≠ (Z t j).1)
    (A : Finset (Fin N)) (k : ℕ) (hk : 1 ≤ k) (hAk : (A.card : ℝ) ≤ k)
    (a b : ℝ) (hab : a ≤ b) (d Cf : ℝ) (hCf : 0 ≤ Cf) (hεd : ε ≤ d)
    (hsep : ∀ l ∈ A, ∀ j ∉ A, ∀ u ∈ Icc a b, d < ‖(Z u l).1 - (Z u j).1‖)
    (hfar : ∀ u ∈ Icc a b, ∀ l ∈ A, ∑ j ∈ univ.erase l, charge N / max d ‖(Z u l).1 - (Z u j).1‖ ^ 2 ≤ Cf),
    (∫ u in a..b, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
        charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ * min 1 (‖(Z u i).1 - (Z u j).1‖ + ‖(Z u i).2 - (Z u j).2‖)) ≤
      C * ((k : ℝ) ^ 3 * (charge N / ε) + Real.sqrt (charge N / ε) * k * ((k : ℝ) * Cf * (b - a)) +
        (k : ℝ) ^ 2 * (charge N / ε) * (b - a)) := by
  obtain ⟨C, hC, hpv⟩ := projected_virial 8 (by norm_num)
  refine ⟨C + 8, by linarith, ?_⟩
  intro ζ hζ ε hε N hN Z hZ hdist A k hk hAk a b hab d Cf hCf hεd hsep hfar
  have hq : 0 < charge N := sv_charge_pos hN
  have hp0 : 0 ≤ charge N / ε := (div_pos hq hε).le
  have hs : 0 < Real.sqrt (charge N / ε) := Real.sqrt_pos.2 (div_pos hq hε)
  have hs2 : Real.sqrt (charge N / ε) * Real.sqrt (charge N / ε) = charge N / ε :=
    Real.mul_self_sqrt hp0
  have hAk' : A.card ≤ k := by exact_mod_cast hAk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hab' : 0 ≤ b - a := sub_nonneg.2 hab
  have hKb : ∀ x : Pos, ‖coreForce ζ ε x‖ ≤ 8 / (ε + ‖x‖) ^ 2 :=
    fun x => coreForce_le_softened_proof ζ hζ hε x
  have hflow := crv_flow hζ hε hN Z hZ hdist
  -- the exterior acceleration of the labels of `A` is at most `Cf`
  have hbd : ∀ u ∈ Icc a b, ∀ i ∈ A, ‖exteriorAcceleration (coreForce ζ ε) A (Z u) i‖ ≤ Cf := by
    intro u hu i hi
    have hc0 : 0 ≤ charge N := hq.le
    have hterm : ∀ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
        ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ = (‖(Z u i).1 - (Z u j).1‖ ^ 2)⁻¹ := fun j hj =>
      trn_norm_far hζ hε (le_of_lt (lt_of_le_of_lt hεd (hsep i hi j (Finset.mem_filter.1 hj).2 u hu)))
    have hsub : (univ : Finset (Fin N)).filter (fun j => j ∉ A) ⊆ univ.erase i := by
      intro j hj
      rw [Finset.mem_erase]
      exact ⟨fun e => (Finset.mem_filter.1 hj).2 (by rw [e]; exact hi), Finset.mem_univ _⟩
    have hterm2 : ∀ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
        charge N * (‖(Z u i).1 - (Z u j).1‖ ^ 2)⁻¹ = charge N / max d ‖(Z u i).1 - (Z u j).1‖ ^ 2 := by
      intro j hj
      have hgt := hsep i hi j (Finset.mem_filter.1 hj).2 u hu
      rw [max_eq_right hgt.le]
      ring
    unfold exteriorAcceleration
    rw [norm_smul, Real.norm_of_nonneg hc0]
    calc charge N * ‖∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
          coreForce ζ ε ((Z u i).1 - (Z u j).1)‖
        ≤ charge N * ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
            (‖(Z u i).1 - (Z u j).1‖ ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ hc0
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl hterm
      _ = ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j ∉ A),
            charge N / max d ‖(Z u i).1 - (Z u j).1‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl hterm2
      _ ≤ ∑ j ∈ univ.erase i, charge N / max d ‖(Z u i).1 - (Z u j).1‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro j _ _
          exact div_nonneg hc0 (by positivity)
      _ ≤ Cf := hfar u hu i hi
  have hE : ∀ u ∈ Icc a b, ∑ i ∈ A, ‖exteriorAcceleration (coreForce ζ ε) A (Z u) i‖ ≤ (k : ℝ) * Cf := by
    intro u hu
    calc ∑ i ∈ A, ‖exteriorAcceleration (coreForce ζ ε) A (Z u) i‖
        ≤ ∑ i ∈ A, Cf := Finset.sum_le_sum fun i hi => hbd u hu i hi
      _ = (A.card : ℝ) * Cf := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * Cf := mul_le_mul_of_nonneg_right hAk hCf
  have hEb : ∫ t in Icc a b, ∑ i ∈ activeLabels (fun i => if i ∈ A then a else b + 1) t,
      ‖exteriorAcceleration (coreForce ζ ε) (activeLabels (fun i => if i ∈ A then a else b + 1) t)
        (General.flow (coreForce ζ ε) t (Z 0)) i‖ ≤ (k : ℝ) * Cf * (b - a) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := (k : ℝ) * Cf) measure_Icc_lt_top ?_).trans
      (le_of_eq ?_)
    · intro u hu
      rw [crv_active A hu, hflow u, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
      exact hE u hu
    · rw [Real.volume_real_Icc_of_le hab]
  have hP := hpv (coreForce ζ ε) (crv_flowKernel hζ hε) ε hε hKb N hN (Z 0)
    (crv_good Z hZ hdist) a b hab k hk (fun i => if i ∈ A then a else b + 1)
    (fun t ht => by rw [crv_active A ht]; exact hAk')
  -- the velocity-weighted virial bound on `[a, b]`
  have S4 : ∫ u in Icc a b, crvV ζ ε (Real.sqrt (charge N / ε)) Z A u ≤
      C * ((k : ℝ) ^ 3 * Real.sqrt (charge N / ε) + (k : ℝ) * ((k : ℝ) * Cf * (b - a))) := by
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_))) (hP.trans ?_)
    · simp only [crvV, crv_active A hu, hflow u, pairAcceleration]
    · have h1 := mul_le_mul_of_nonneg_left hEb hk0
      exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  have hWc := (crv_cont_all hζ hε Z hZ hdist A (Real.sqrt (charge N / ε))).1
  have hVc := (crv_cont_all hζ hε Z hZ hdist A (Real.sqrt (charge N / ε))).2
  have S1 : ∫ u in a..b, crvW ζ ε Z A u ≤ ∫ u in a..b, (8 * (k : ℝ) ^ 2 * (charge N / ε) +
      Real.sqrt (charge N / ε) * crvV ζ ε (Real.sqrt (charge N / ε)) Z A u) :=
    intervalIntegral.integral_mono_on hab (hWc.intervalIntegrable a b)
      (intervalIntegrable_const.add ((hVc.intervalIntegrable a b).const_mul _))
      (fun u _ => crv_pointwise ζ hζ hε hq Z A k hAk' u)
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hVc.intervalIntegrable a b).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at S1
  have S3 : ∫ u in a..b, crvV ζ ε (Real.sqrt (charge N / ε)) Z A u =
      ∫ u in Icc a b, crvV ζ ε (Real.sqrt (charge N / ε)) Z A u := by
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  rw [S3] at S1
  have S6 := mul_le_mul_of_nonneg_left S4 hs.le
  have hid : Real.sqrt (charge N / ε) * (C * ((k : ℝ) ^ 3 * Real.sqrt (charge N / ε) +
      (k : ℝ) * ((k : ℝ) * Cf * (b - a)))) =
      C * ((k : ℝ) ^ 3 * (charge N / ε)) +
        C * (Real.sqrt (charge N / ε) * ((k : ℝ) * ((k : ℝ) * Cf * (b - a)))) := by
    linear_combination (C * (k : ℝ) ^ 3) * hs2
  have T1 : 0 ≤ (k : ℝ) ^ 3 * (charge N / ε) := mul_nonneg (pow_nonneg hk0 3) hp0
  have T2 : 0 ≤ Real.sqrt (charge N / ε) * (k : ℝ) * ((k : ℝ) * Cf * (b - a)) :=
    mul_nonneg (mul_nonneg hs.le hk0) (mul_nonneg (mul_nonneg hk0 hCf) hab')
  have T3 : 0 ≤ (k : ℝ) ^ 2 * (charge N / ε) * (b - a) :=
    mul_nonneg (mul_nonneg (pow_nonneg hk0 2) hp0) hab'
  change ∫ u in a..b, crvW ζ ε Z A u ≤ _
  nlinarith [S1, S6, hid, mul_nonneg hC.le T3, mul_nonneg hC.le T2, T1, T2, T3, hC]

end ChaosF.Proofs
