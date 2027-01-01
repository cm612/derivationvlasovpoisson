module

public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.H3.FluxH3
public import VPFPChaos.Tracking.A1.PotentialGradient
public import VPFPChaos.Tracking.A1.FieldTools
public import VPFPChaos.Tracking.Kit.KitGeo
public import VPFPChaos.Tracking.H3.ANorm
public import VPFPChaos.Tracking.H3.FluxClause
public import VPFPChaos.Tracking.Support.SupportMeas

/-!
# H3 closing: auxiliary analytic lemmas

Monotonicity of `InRange` in the lower-cutoff parameter, measurability of the
Newton kernel `A`, and the pointwise stopped bounds for the `c`-part and the
exterior `A`-part of the H3 flux.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.Support

/-- `InRange` is monotone: increasing `L0` decreases the set of admissible
`(N, ν)`. -/
lemma trkH3Close_inRange_mono {L0 L0' ν : ℝ} {N : ℕ}
    (h : L0 ≤ L0') (hr : InRange L0' ν N) : InRange L0 ν N := by
  constructor
  · have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hpow : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg hN0 _
    have hlogpos : (0 : ℝ) < Real.log (Real.exp 1 + (N : ℝ)) := by
      apply Real.log_pos
      have h1 : (1 : ℝ) < Real.exp 1 := by
        have h := Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num)
        simpa using h
      linarith
    have hroot : (0 : ℝ) ≤ Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg hlogpos.le _
    have hexp : Real.exp (L0 * Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ)) ≤
        Real.exp (L0' * Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hroot)
    calc (N : ℝ) ^ (-(2 / 3 : ℝ)) *
          Real.exp (L0 * Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ))
        ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) *
          Real.exp (L0' * Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp hpow
      _ ≤ ν := hr.1
  · exact hr.2

/-- The H3 Newton kernel `A = K - K_a` is measurable in its spatial argument. -/
lemma trkH3Close_A_measurable {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {a : ℝ}
    (ha : 0 < a) :
    Measurable (fun x : Pos => trkH3_A φ a x) := by
  have hA1 : trkA1_Mollifier φ :=
    ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩
  have hρ := VPFPChaos.Tracking.A1.trkA1_phi2_radialDensity hA1 ha
  have hfcont : Continuous (fun s : ℝ => s ^ 2 * VPFPChaos.Tracking.A1.trkA1_prof (trkA1_phi2 φ a) s) :=
    (continuous_pow 2).mul hρ.prof_continuous
  have hθcont : Continuous (fun r : ℝ => VPFPChaos.Tracking.A1.trkA1_theta (trkA1_phi2 φ a) r) := by
    unfold VPFPChaos.Tracking.A1.trkA1_theta
    exact continuous_const.mul
      (intervalIntegral.continuous_primitive (fun x y => hfcont.intervalIntegrable x y) 0)
  have hAeq : ∀ x : Pos, trkH3_A φ a x =
      (1 - VPFPChaos.Tracking.A1.trkA1_theta (trkA1_phi2 φ a) ‖x‖) • kC x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have hA0 : trkH3_A φ a 0 = 0 := by
        have hAdef : trkH3_A φ a 0 = trkA1_A φ a 0 := rfl
        rw [hAdef]
        unfold trkA1_A
        have hKa0 : trkA1_Ka φ a 0 = 0 := by
          unfold trkA1_Ka
          rw [VPFPChaos.Tracking.A1.trkA1_convK_zero hρ.radial]
        rw [hKa0]
        simp [kC]
      rw [hA0]
      simp [kC]
    · have hAdef : trkH3_A φ a x = trkA1_A φ a x := rfl
      rw [hAdef]
      exact VPFPChaos.Tracking.A1.trkA1_A_eq_smul hA1 ha hx
  rw [show (fun x : Pos => trkH3_A φ a x) =
      fun x : Pos => (1 - VPFPChaos.Tracking.A1.trkA1_theta (trkA1_phi2 φ a) ‖x‖) • kC x by
        funext x; exact hAeq x]
  have hcoef : Measurable (fun x : Pos => (1 - VPFPChaos.Tracking.A1.trkA1_theta (trkA1_phi2 φ a) ‖x‖)) :=
    measurable_const.sub (hθcont.measurable.comp continuous_norm.measurable)
  exact hcoef.smul VPFPChaos.Tracking.A1.trkA1_measurable_kC

/-- If the stopping indicator is one at a time in `[0,T]`, then no stop
condition holds at that time. -/
lemma trkH3Close_not_bad_of_chi {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z : ℝ → Config n} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) T)
    (hchi : trkH3_chi φ m N b M0 T E Z s = 1) :
    ¬ trkH3_bad φ m N b E Z s := by
  intro hbad
  unfold trkH3_chi at hchi
  by_cases hτ : s < trkH3_tau φ m N b M0 T E Z
  · -- the stopping time is the infimum of the bad set and that set contains `s`
    have hmem : s ∈ {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH3_bad φ m N b E Z t} :=
      ⟨hs.1, hs.2, hbad⟩
    have hne : ({t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH3_bad φ m N b E Z t}).Nonempty :=
      ⟨s, hmem⟩
    have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH3_bad φ m N b E Z t} :=
      ⟨0, fun t ht => ht.1⟩
    unfold trkH3_tau at hτ
    by_cases hinit : trkH3_initOK N M0 (fun i : Fin n => (Z 0 i).1)
    · simp [hinit, hne] at hτ
      have hle : sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH3_bad φ m N b E Z t} ≤ s :=
        csInf_le hbdd hmem
      linarith
    · simp [hinit] at hτ
      linarith [hs.1]
  · simp [hτ] at hchi

/-- On the stopped event the `c`-part of the H3 flux is bounded by `B`. -/
lemma trkH3Close_c_bound_of_chi {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z : ℝ → Config n} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) T)
    (hchi : trkH3_chi φ m N b M0 T E Z s = 1) (i : Fin n) :
    ‖trkH3_c φ (trkH3_a N) N E Z s i‖ ≤ trkH3_B b N := by
  have hnb := trkH3Close_not_bad_of_chi (φ := φ) (m := m) (N := N) (b := b)
    (M0 := M0) (T := T) (E := E) (Z := Z) hs hchi
  unfold trkH3_bad at hnb
  push_neg at hnb
  exact le_of_lt (hnb.1 i)

/-- A crude pointwise bound for `A` away from the origin. -/
lemma trkH3Close_A_norm_le {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {N : ℕ}
    (hN : 2 ≤ N) {x : Pos} (hx : (N : ℝ) ^ (-4 : ℝ) ≤ ‖x‖) :
    ‖trkH3_A φ (trkH3_a N) x‖ ≤ (N : ℝ) ^ 8 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha := trkH3_a_pos hN
  have hA1 : trkA1_Mollifier φ :=
    ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩
  have hbound := VPFPChaos.Tracking.A1.trkA1_A_norm_bound hA1 ha x
  have hdef : trkH3_A φ (trkH3_a N) x = trkA1_A φ (trkH3_a N) x := rfl
  rw [hdef]
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hx
  by_cases hle : ‖x‖ ≤ trkH3_a N
  · rw [if_pos hle] at hbound
    refine hbound.trans ?_
    have h1 : (‖x‖ ^ 2)⁻¹ = ‖x‖ ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg (norm_nonneg x), Real.rpow_two]
    rw [h1]
    have hdec : ‖x‖ ^ (-(2 : ℝ)) ≤ ((N : ℝ) ^ (-4 : ℝ)) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos _) hx (by norm_num)
    refine hdec.trans_eq ?_
    rw [← Real.rpow_mul hNpos.le]
    norm_num
  · rw [if_neg hle] at hbound
    exact hbound.trans (pow_nonneg hNpos.le 8)

/-- On the stopped event the exterior `A`-part of the H3 flux is bounded by
`N^8`. -/
lemma trkH3Close_ext_bound_of_chi {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ)
    {m : ℝ} {N : ℕ} (hN : 2 ≤ N) {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {k : ℕ} (hk : k ≤ n)
    (hnhi : (n : ℝ) ≤ (N : ℝ))
    {Z : Config n × Noise n → ℝ → Config n} {s : ℝ}
    (ω : Config n × Noise n)
    (hs : s ∈ Icc (0 : ℝ) T)
    (hchi : trkH3_chi φ m N b M0 T E (fun t => Z ω t) s = 1)
    (i : Fin k) :
    ‖trkH3_m6_fluxExt φ N k Z s hk ω i‖ ≤ (N : ℝ) ^ 8 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hnb := trkH3Close_not_bad_of_chi (φ := φ) (m := m) (N := N) (b := b)
    (M0 := M0) (T := T) (E := E) (Z := fun t => Z ω t) hs hchi
  unfold trkH3_bad at hnb
  have hsep : ∀ i j : Fin n, i ≠ j →
      (N : ℝ) ^ (-4 : ℝ) < ‖(Z ω s i).1 - (Z ω s j).1‖ := by
    intro i j hij
    exact lt_of_not_ge (fun hle => hnb (Or.inr (Or.inr (Or.inr ⟨i, j, hij, hle⟩))))
  unfold trkH3_m6_fluxExt
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
  have hS : ‖∑ j : Fin n, (if k ≤ (j : ℕ) then
      trkH3_A φ (trkH3_a N)
        ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0)‖ ≤
      (n : ℝ) * (N : ℝ) ^ 8 := by
    refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ j : Fin n, ‖if k ≤ (j : ℕ) then
          trkH3_A φ (trkH3_a N)
            ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0‖
        ≤ ∑ _j : Fin n, (N : ℝ) ^ 8 := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : k ≤ (j : ℕ)
          · rw [if_pos hj]
            have hne : j ≠ Fin.castLE hk i := by
              intro heq
              have hlt : (Fin.castLE hk i : ℕ) < k := i.isLt
              have hval : (j : ℕ) = (Fin.castLE hk i : ℕ) := by rw [heq]
              omega
            have hgt : (N : ℝ) ^ (-4 : ℝ) ≤
                ‖(Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1‖ := by
              rw [norm_sub_rev]
              exact le_of_lt (hsep j (Fin.castLE hk i) hne)
            exact trkH3Close_A_norm_le hφ hN hgt
          · rw [if_neg hj]
            simpa using (pow_nonneg hNpos.le 8 : (0 : ℝ) ≤ (N : ℝ) ^ 8)
      _ = (n : ℝ) * (N : ℝ) ^ 8 := by
          simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hS' : ‖∑ j : Fin n, (if k ≤ (j : ℕ) then
      trkH3_A φ (trkH3_a N)
        ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0)‖ ≤
      (N : ℝ) * (N : ℝ) ^ 8 :=
    hS.trans (mul_le_mul_of_nonneg_right hnhi (pow_nonneg hNpos.le 8))
  calc (N : ℝ)⁻¹ * ‖∑ j : Fin n, (if k ≤ (j : ℕ) then
        trkH3_A φ (trkH3_a N)
          ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0)‖
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (N : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_left hS' (inv_nonneg.mpr hNpos.le)
    _ = (N : ℝ) ^ 8 := by
        rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]

/-- Integrability of the `q`-th weighted flux integrand of a sum of two
vector fields from the integrability of the two summands. -/
lemma trkH3Close_integrable_flux_add
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {m : ℝ} {N k q : ℕ} (hN : 1 ≤ N)
    (hq2 : 2 ≤ q) {lam : ℝ → ℝ} {s : ℝ}
    {J1 J2 : (Fin k → Phase) → Pos}
    (hJ1m : Measurable J1) (hJ2m : Measurable J2)
    (hInt1 : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J1 z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase)))
    (hInt2 : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J2 z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase))) :
    Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J1 z + J2 z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase)) := by
  have hHk_meas : Measurable (trkH3_Hk φ N k) :=
    trkSupport_trkH3_Hk_measurable hφ hN k
  have hEfac_meas : Measurable (fun z : Fin k → Phase =>
      Real.exp (lam s * trkH3_Hk φ N k z)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hHk_meas)
  have hmeas : Measurable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J1 z + J2 z‖) ^ q *
        trkH3_Wcal m q k z) :=
    (((hEfac_meas.mul (continuous_norm.measurable.comp (hJ1m.add hJ2m))).pow_const q)).mul
      (trkH3_m6_Wcal_measurable m q k)
  have hle : ∀ z : Fin k → Phase,
      ‖(Real.exp (lam s * trkH3_Hk φ N k z) * ‖J1 z + J2 z‖) ^ q *
          trkH3_Wcal m q k z‖ ≤
        (2 : ℝ) ^ q *
          (((Real.exp (lam s * trkH3_Hk φ N k z) * ‖J1 z‖) ^ q *
              trkH3_Wcal m q k z) +
            ((Real.exp (lam s * trkH3_Hk φ N k z) * ‖J2 z‖) ^ q *
              trkH3_Wcal m q k z)) := by
    intro z
    let E : ℝ := Real.exp (lam s * trkH3_Hk φ N k z)
    let W : ℝ := trkH3_Wcal m q k z
    have hE : 0 < E := Real.exp_pos _
    have hW : 0 ≤ W := trkH3_m6_Wcal_nonneg m q k z
    have hnn : 0 ≤ (E * ‖J1 z + J2 z‖) ^ q * W :=
      mul_nonneg (pow_nonneg (mul_nonneg hE.le (norm_nonneg _)) q) hW
    have h1 : E * ‖J1 z + J2 z‖ ≤ E * (‖J1 z‖ + ‖J2 z‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hE.le
    have h2 : (E * ‖J1 z + J2 z‖) ^ q ≤ (E * (‖J1 z‖ + ‖J2 z‖)) ^ q :=
      pow_le_pow_left₀ (mul_nonneg hE.le (norm_nonneg _)) h1 q
    have h3 : (E * (‖J1 z‖ + ‖J2 z‖)) ^ q ≤
        E ^ q * ((2 : ℝ) ^ q * (‖J1 z‖ ^ q + ‖J2 z‖ ^ q)) := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hE.le q)
      exact trkH3_m6_add_pow_le_two_pow (norm_nonneg (J1 z)) (norm_nonneg (J2 z)) q
    have h4 : E ^ q * ((2 : ℝ) ^ q * (‖J1 z‖ ^ q + ‖J2 z‖ ^ q)) * W =
        (2 : ℝ) ^ q * ((E * ‖J1 z‖) ^ q * W + (E * ‖J2 z‖) ^ q * W) := by
      rw [mul_pow E (‖J1 z‖) q, mul_pow E (‖J2 z‖) q]
      ring
    rw [Real.norm_of_nonneg hnn]
    calc (E * ‖J1 z + J2 z‖) ^ q * W
        ≤ (E * (‖J1 z‖ + ‖J2 z‖)) ^ q * W :=
          mul_le_mul_of_nonneg_right h2 hW
      _ ≤ (E ^ q * ((2 : ℝ) ^ q * (‖J1 z‖ ^ q + ‖J2 z‖ ^ q))) * W :=
          mul_le_mul_of_nonneg_right h3 hW
      _ = (2 : ℝ) ^ q * ((E * ‖J1 z‖) ^ q * W + (E * ‖J2 z‖) ^ q * W) := h4
  exact Integrable.mono' ((hInt1.add hInt2).const_mul ((2 : ℝ) ^ q))
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hle)

end VPFPChaos.Tracking.H3Close
