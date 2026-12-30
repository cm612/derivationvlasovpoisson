module

public import RieszChaos.ProofsB.S10.OneRow.M1MomentBounds
public import RieszChaos.ProofsB.S5.SharpScale.SharpRemainderMoment
public import RieszChaos.ProofsB.S10.AllR.S10AllRMeas
public import RieszChaos.ProofsB.S11.GoodComplement.Crude7

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S5Additive

lemma measurable_velocity_sum {N : ℕ} :
    Measurable (fun Z : Config N => ∑ k : Fin N, ‖velocity (Z k)‖) := by
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (continuous_snd.measurable.comp (measurable_pi_apply k)).norm

lemma measurable_accelSum {α : ℝ} {N : ℕ} :
    Measurable (fun Z : Config N => ∑ k : Fin N, ‖newtonAccel α N Z k‖) := by
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (RieszChaos.ProofsB.S10.measurable_newtonAccel (α := α) N k).norm

lemma measurable_crudeH {α : ℝ} {N : ℕ} :
    Measurable (fun Z : Config N => crudeH α Z) := by
  unfold crudeH
  refine measurable_const.add (Finset.measurable_sum _ fun k _ => ?_)
  exact ((continuous_snd.measurable.comp (measurable_pi_apply k)).norm).add
    ((RieszChaos.ProofsB.S10.measurable_newtonAccel (α := α) N k).norm)

lemma rpow43_three_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x + y + z) ^ (4 / 3 : ℝ) ≤
      (3 : ℝ) ^ (1 / 3 : ℝ) *
        (x ^ (4 / 3 : ℝ) + y ^ (4 / 3 : ℝ) + z ^ (4 / 3 : ℝ)) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := (Finset.univ : Finset (Fin 3)))
    (f := fun i : Fin 3 => if i = 0 then x else if i = 1 then y else z)
    (p := (4 / 3 : ℝ)) (by norm_num) (by
      intro i _
      fin_cases i <;> simp [hx, hy, hz])
  have h1 : ((4 / 3 : ℝ) - 1) = 1 / 3 := by norm_num
  rw [h1] at h
  simpa [Fin.sum_univ_three, add_assoc] using h

lemma norm_newtonAccel_le_sum_Kforce {α : ℝ} {N : ℕ} (Z : Config N) (k : Fin N) :
    ‖newtonAccel α N Z k‖ ≤
      (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k,
        RieszChaos.ProofsB.S10.R1.Kforce α (Z k) (Z j) := by
  unfold newtonAccel
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∑ j ∈ Finset.univ.erase k,
        rieszKernel α (position (Z k) - position (Z j))‖
      ≤ ∑ j ∈ Finset.univ.erase k,
          ‖rieszKernel α (position (Z k) - position (Z j))‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.univ.erase k,
          RieszChaos.ProofsB.S10.R1.Kforce α (Z k) (Z j) := rfl

lemma norm_newtonAccel_rpow43_lintegral_le
    {α : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (k : Fin N) {Kr : ℝ} (hKr0 : 0 ≤ Kr)
    (hpair : ∀ a b : Fin N, a ≠ b →
      ∫⁻ Z : Config N,
          ENNReal.ofReal ((RieszChaos.ProofsB.S10.R1.Kforce α (Z a) (Z b)) ^
            (4 / 3 : ℝ)) ∂(productLaw f s N) ≤ ENNReal.ofReal Kr) :
    ∫⁻ Z : Config N,
        ENNReal.ofReal ((‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ))
        ∂(productLaw f s N) ≤ ENNReal.ofReal Kr := by
  classical
  let μ := productLaw f s N
  let I := Finset.univ.erase k
  let K : Fin N → Fin N → Config N → ℝ := fun a b Z =>
    RieszChaos.ProofsB.S10.R1.Kforce α (Z a) (Z b)
  let S : Config N → ℝ := fun Z =>
    (1 / (N : ℝ)) * ∑ j ∈ I, K k j Z
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hKnn : ∀ a b Z, 0 ≤ K a b Z := fun a b Z =>
    RieszChaos.ProofsB.S10.R1.Kforce_nonneg α (Z a) (Z b)
  have hSnn : ∀ Z, 0 ≤ S Z := by
    intro Z
    refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun j _ => hKnn k j Z
  have hacc_le_S : ∀ Z, ‖newtonAccel α N Z k‖ ≤ S Z := by
    intro Z
    simpa [S, I, K] using norm_newtonAccel_le_sum_Kforce (α := α) Z k
  have hpow_le_S : ∀ Z,
      (‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ) ≤ S Z ^ (4 / 3 : ℝ) := by
    intro Z
    exact Real.rpow_le_rpow (norm_nonneg _) (hacc_le_S Z) (by norm_num)
  have hS43 : ∀ Z, S Z ^ (4 / 3 : ℝ) ≤
      (1 / (N : ℝ)) * ∑ j ∈ I, (K k j Z) ^ (4 / 3 : ℝ) := by
    intro Z
    have hsum_nn : 0 ≤ ∑ j ∈ I, K k j Z :=
      Finset.sum_nonneg fun j _ => hKnn k j Z
    have hstep : S Z ^ (4 / 3 : ℝ) =
        (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
          (∑ j ∈ I, K k j Z) ^ (4 / 3 : ℝ) := by
      dsimp [S]
      exact Real.mul_rpow (by positivity) hsum_nn
    have hc := RieszChaos.ProofsB.S10.R1.rpow43_finset_sum_le I
      (fun j => K k j Z) (fun j _ => hKnn k j Z)
    have hcard : (I.card : ℝ) ≤ (N : ℝ) := by
      have h1 := Finset.card_le_univ I
      have h2 : (I.card : ℝ) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ) := by
        exact_mod_cast h1
      simpa using h2
    have hd : (I.card : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcard (by norm_num)
    have hsum43_nn : 0 ≤ ∑ j ∈ I, (K k j Z) ^ (4 / 3 : ℝ) :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hKnn k j Z) _
    have hbound : (∑ j ∈ I, K k j Z) ^ (4 / 3 : ℝ) ≤
        (N : ℝ) ^ (1 / 3 : ℝ) * ∑ j ∈ I, (K k j Z) ^ (4 / 3 : ℝ) :=
      le_trans hc (mul_le_mul_of_nonneg_right hd hsum43_nn)
    have hpow : (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) =
        (N : ℝ)⁻¹ := by
      rw [one_div, Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le (4 / 3 : ℝ),
        ← Real.rpow_add hNpos]
      norm_num
      exact Real.rpow_neg_one _
    calc S Z ^ (4 / 3 : ℝ)
        = (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
            (∑ j ∈ I, K k j Z) ^ (4 / 3 : ℝ) := hstep
      _ ≤ (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
            ((N : ℝ) ^ (1 / 3 : ℝ) * ∑ j ∈ I, (K k j Z) ^ (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) *
            ∑ j ∈ I, (K k j Z) ^ (4 / 3 : ℝ) := by ring
      _ = (1 / (N : ℝ)) * ∑ j ∈ I, (K k j Z) ^ (4 / 3 : ℝ) := by
          rw [hpow, one_div]
  have hmeasK : ∀ a b : Fin N, Measurable (fun Z : Config N =>
      ENNReal.ofReal ((K a b Z) ^ (4 / 3 : ℝ))) := by
    intro a b
    have hcont : Continuous (fun x : ℝ => x ^ (4 / 3 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    exact (hcont.measurable.comp
      (RieszChaos.ProofsB.S10.R1.measurable_config_Kforce_real α a b)).ennreal_ofReal
  have hsum_meas : Measurable (fun Z : Config N =>
      ∑ j ∈ I, ENNReal.ofReal ((K k j Z) ^ (4 / 3 : ℝ))) :=
    Finset.measurable_sum I fun j _ => hmeasK k j
  have hpair_sum_eq :
      ∫⁻ Z : Config N, ENNReal.ofReal
          (∑ j ∈ I, (K k j Z) ^ (4 / 3 : ℝ)) ∂μ =
        ∑ j ∈ I, ∫⁻ Z : Config N,
          ENNReal.ofReal ((K k j Z) ^ (4 / 3 : ℝ)) ∂μ := by
    have hEq : (fun Z : Config N => ENNReal.ofReal
        (∑ j ∈ I, (K k j Z) ^ (4 / 3 : ℝ))) =
        fun Z => ∑ j ∈ I, ENNReal.ofReal ((K k j Z) ^ (4 / 3 : ℝ)) := by
      funext Z
      exact ENNReal.ofReal_sum_of_nonneg
        (fun j _ => Real.rpow_nonneg (hKnn k j Z) _)
    rw [hEq]
    exact lintegral_finsetSum I (fun j _ => hmeasK k j)
  have hsum_le : ∫⁻ Z : Config N, ENNReal.ofReal
        (∑ j ∈ I, (K k j Z) ^ (4 / 3 : ℝ)) ∂μ ≤ ENNReal.ofReal ((N : ℝ) * Kr) := by
    rw [hpair_sum_eq]
    calc ∑ j ∈ I, ∫⁻ Z : Config N,
          ENNReal.ofReal ((K k j Z) ^ (4 / 3 : ℝ)) ∂μ
        ≤ ∑ _j ∈ I, ENNReal.ofReal Kr := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact hpair k j (Finset.mem_erase.mp hj).1.symm
      _ = ENNReal.ofReal ((I.card : ℝ) * Kr) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((N : ℝ) * Kr) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard : (I.card : ℝ) ≤ (N : ℝ) := by
            have h1 := Finset.card_le_univ I
            have h2 : (I.card : ℝ) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ) := by
              exact_mod_cast h1
            simpa using h2
          exact mul_le_mul_of_nonneg_right hcard hKr0
  have hEq_scalar : (fun Z : Config N => ENNReal.ofReal
        ((1 / (N : ℝ)) * ∑ j ∈ I, (K k j Z) ^ (4 / 3 : ℝ))) =
      fun Z => ENNReal.ofReal ((1 / (N : ℝ))) *
        ∑ j ∈ I, ENNReal.ofReal ((K k j Z) ^ (4 / 3 : ℝ)) := by
    funext Z
    rw [ENNReal.ofReal_mul (by positivity)]
    congr 1
    exact ENNReal.ofReal_sum_of_nonneg
      (fun j _ => Real.rpow_nonneg (hKnn k j Z) _)
  calc ∫⁻ Z : Config N,
        ENNReal.ofReal ((‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ)) ∂μ
      ≤ ∫⁻ Z : Config N, ENNReal.ofReal (S Z ^ (4 / 3 : ℝ)) ∂μ :=
        lintegral_mono fun Z => ENNReal.ofReal_le_ofReal (hpow_le_S Z)
    _ ≤ ∫⁻ Z : Config N, ENNReal.ofReal
          ((1 / (N : ℝ)) * ∑ j ∈ I, (K k j Z) ^ (4 / 3 : ℝ)) ∂μ :=
        lintegral_mono fun Z => ENNReal.ofReal_le_ofReal (hS43 Z)
    _ = ENNReal.ofReal ((1 / (N : ℝ))) *
          ∫⁻ Z : Config N, ∑ j ∈ I,
            ENNReal.ofReal ((K k j Z) ^ (4 / 3 : ℝ)) ∂μ := by
        rw [hEq_scalar]
        exact lintegral_const_mul _ hsum_meas
    _ = ENNReal.ofReal ((1 / (N : ℝ))) *
          ∫⁻ Z : Config N, ENNReal.ofReal
            (∑ j ∈ I, (K k j Z) ^ (4 / 3 : ℝ)) ∂μ := by
        congr 1
        exact lintegral_congr fun Z => (ENNReal.ofReal_sum_of_nonneg
          (fun j _ => Real.rpow_nonneg (hKnn k j Z) _)).symm
    _ ≤ ENNReal.ofReal ((1 / (N : ℝ))) * ENNReal.ofReal ((N : ℝ) * Kr) :=
        mul_le_mul_of_nonneg_left hsum_le zero_le
    _ = ENNReal.ofReal Kr := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hNpos.ne']


end RieszChaos.ProofsB.S11
