module

public import ChaosF.Section7.Proofs.OutSmallForce
public import ChaosF.Section7.Proofs.OutLongOn
public import ChaosF.Section4.Proofs.SquareImpulsePrefix

/-! # Integrating the exterior force estimates on a longer step -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset S7

private lemma out_small_disp_prefix {N : ℕ} (I : Step N) {T : ℝ}
    (ht : I.InTime T) (hh : 0 < I.h) (b : Bool) (t : ℝ) (hu : t ∈ Icc I.a I.b)
    (F : ℝ → Pos) (hF : ContinuousOn F (Icc I.a I.b)) :
    ‖∫ u in (I.from' b)..t, (t - u) • F u‖ ≤ I.h * ∫ u in I.a..I.b, ‖F u‖ := by
  have h := (norm_fst_le (impulseVec I.h (I.from' b) t F)).trans
    (square_impulse_prefix_norm I ht hh b t hu F hF)
  have heq : (impulseVec I.h (I.from' b) t F).1 =
      I.h⁻¹ • (∫ u in (I.from' b)..t, (t - u) • F u) := by
    unfold impulseVec
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [smul_smul, div_eq_mul_inv, mul_comm]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), ← div_eq_inv_mul] at h
  exact ((div_le_iff₀ hh).mp h).trans_eq (mul_comm _ _)

/-- The packing, omitted-source, and near-pair terms contribute the three
terms of the exterior displacement estimate. -/
theorem out_small_disp (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl c₀ : ℝ)
    (hc₀ : 0 < c₀) (hCl : 1 ≤ Cl) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T →
        I.P ≤ Cl * logScale N ^ ml * pPlus I.h N →
        ∀ Z : ℝ → Config N, E.Solution Z → ∀ S : Finset (Fin N),
          I.IsContactList E Z ((N : ℝ) ^ (-c₀) * I.d) (Cl * logScale N ^ ml) m₁ S →
          ∀ b, SmallTests E I b (Cl * logScale N ^ ml) S (Z (I.from' b)) →
          (∀ u ∈ Icc I.a I.b, ∀ i, let r := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
            ‖∑ k ∈ univ.erase i, charge N • outForce χ E.ζ (E.ε N) r
              ((I.ref E Z b u i).1 - (I.ref E Z b u k).1) - ChaosF.E E.f u (I.ref E Z b u i).1‖ ≤ Cl * r) →
          ∀ i ∈ S, ∀ j ∈ S, i ≠ j → S7.Small E I b (Z (I.from' b) i) (Z (I.from' b) j) →
            Isolated E I Z S i → ∀ t ∈ Icc I.a I.b,
              ‖extDisp E I χ b Z t i‖ ≤ C * logScale N ^ m *
                (I.h ^ 2 * (scD N * likelihoodScale N ^ (1 / 3 : ℝ) + charge N / scDprime N ^ 2) +
                  pPlus I.h N * charge N + I.h * charge N /
                    (I.d * Uof E I b (Z (I.from' b) i) (Z (I.from' b) j))) := by
  classical
  obtain ⟨Cf₀, hCf₀, hforce⟩ := out_small_force χ hχ
  obtain ⟨Cn, hCn, mn, Nn, hnear⟩ := out_small_near pad Cf cf Cl (zero_lt_one.trans_le hCl) ml
  obtain ⟨Nc, hcore⟩ := miss_core_small
  obtain ⟨Nd, hsmall⟩ := cap_small_power c₀ (1 / 8) hc₀ (by norm_num)
  let C := Cf₀ * Cl + Cl + Cf₀ * Cl ^ 2 + Cf₀ * Cn
  let m := 2 * ml + 1 + mn
  have hCl0 : 0 < Cl := zero_lt_one.trans_le hCl
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, m, Nn + Nc + Nd, ?_⟩
  intro E hE hET N hN hN2 I hI hd1 ht hP Z hZ S hlist b htest hfar i hi j hj hij hsmallPair hiso t htt
  have htE : I.InTime E.T := hET.symm ▸ ht
  obtain ⟨hh, _, hd, _, _⟩ := miss_step_scales I hN2 hI
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL1 := mid_logScale_one_le N hN2
  let L := logScale N
  let Λ := Cl * L ^ ml
  have hL : 0 ≤ L := zero_le_one.trans hL1
  have hΛ : 0 ≤ Λ := by unfold Λ; positivity
  have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le hCl (one_le_pow₀ hL1)
  let q := charge N
  have hq : 0 ≤ q := by unfold q charge; positivity
  let r := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
  have hDp : 0 < scD N := by unfold scD; positivity
  have hDr : scD N ≤ r := le_mul_of_one_le_right hDp.le
    (Real.one_le_rpow (Real.one_le_rpow hn (by norm_num [eta])) (by norm_num))
  have hr := hDp.trans_le hDr
  have hd' : I.d ≤ scDprime N := by
    rw [hd1]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hdr := hd'.trans ((show scDprime N ≤ scD N from
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])).trans hDr)
  have hε : 0 < E.ε N := by unfold Env.ε coreRadius; positivity
  have hed : E.ε N ≤ I.d / 4 :=
    (hcore N (by omega) hN2 E.β hE.beta I hI).trans (by linarith only [hd])
  have herr (u : ℝ) (hu : u ∈ Icc I.a I.b) (k : Fin N) (hk : k ∈ S) :
      ‖(Z u k).1 - (I.ref E Z b u k).1‖ ≤ I.d / 8 := by
    refine (hlist.error k hk u hu b).trans ?_
    exact (mul_le_mul_of_nonneg_right (hsmall N (by omega)) hd.le).trans_eq (by ring)
  let K := (S.erase i).filter (fun k =>
    I.pr E b (Z (I.from' b) i) (Z (I.from' b) k) ≤ scDprime N)
  let U := Uof E I b (Z (I.from' b) i) (Z (I.from' b) j)
  have hU : 0 < U := by
    have hp := (ratio_price_min I E hE htE hN2 b (Z (I.from' b) i) (Z (I.from' b) j)).2.1
    unfold U Uof scu0 powScale
    positivity
  let g := fun k u => q / max I.d ‖(I.ref E Z b u i).1 - (I.ref E Z b u k).1‖ ^ 2
  let F := fun u => (∑ k ∈ univ.erase i, q • outForce χ E.ζ (E.ε N) I.d ((Z u i).1 - (Z u k).1)) -
    ChaosF.E E.f u (I.ref E Z b u i).1
  let B := Cf₀ * (Λ * L * (r + q / scDprime N ^ 2) + (Sᶜ.card : ℝ) * q / I.h ^ 2) + Cl * r
  have hB : 0 ≤ B := by unfold B; positivity
  have hFn (u : ℝ) (hu : u ∈ Icc I.a I.b) : ‖F u‖ ≤ B + Cf₀ * ∑ k ∈ K, g k u := by
    have hsplit :
        F u = (∑ k ∈ univ.erase i, q •
          (outForce χ E.ζ (E.ε N) I.d ((Z u i).1 - (Z u k).1) -
            outForce χ E.ζ (E.ε N) r ((I.ref E Z b u i).1 - (I.ref E Z b u k).1))) +
          ((∑ k ∈ univ.erase i, q •
            outForce χ E.ζ (E.ε N) r ((I.ref E Z b u i).1 - (I.ref E Z b u k).1)) -
            ChaosF.E E.f u (I.ref E Z b u i).1) := by
      unfold F
      simp_rw [smul_sub, sum_sub_distrib]
      abel
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add
      (hforce N hN2 E I Z b S Λ r hE.cut hε hed hd' hDr hdr hΛ1 htE i hi hiso u hu
        (herr u hu) (fun x => (hlist.ball u hu x).2 b) hh) (hfar u hu i)).trans_eq (by unfold B; ring))
  have hY (k : Fin N) : ContinuousOn (fun u => (I.ref E Z b u k).1) (Icc I.a I.b) :=
    (miss_ref_cont I E Z hE htE b k).fst
  have hX (k : Fin N) : ContinuousOn (fun u => (Z u k).1) (Icc I.a I.b) := by
    have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun s => (hZ.2 s).continuousAt
    exact (continuous_fst.comp ((continuous_apply k).comp hZc)).continuousOn
  have hF : ContinuousOn F (Icc I.a I.b) := by
    refine (continuousOn_finsetSum _ fun k _ => ?_).sub (pointwise_field_cont hE I htE b Z i)
    exact ((miss_out_cont χ E.ζ hχ hE.cut _ _ hε hd).comp_continuousOn
      ((hX i).sub (hX k))).const_smul q
  have hg (k : Fin N) : IntervalIntegrable (g k) volume I.a I.b := by
    have hgc : ContinuousOn (g k) (Icc I.a I.b) :=
      continuousOn_const.div ((continuousOn_const.sup' ((hY i).sub (hY k)).norm).pow 2)
        (fun _ _ => pow_ne_zero _ (hd.trans_le (le_max_left _ _)).ne')
    exact hgc.intervalIntegrable_of_Icc ht.order
  have hsum : IntervalIntegrable (fun u => ∑ k ∈ K, g k u) volume I.a I.b := by
    convert IntervalIntegrable.sum K (fun k _ => hg k) using 1
    funext u
    rw [Finset.sum_apply]
  have hInt := intervalIntegral.integral_mono_on ht.order (hF.norm.intervalIntegrable_of_Icc ht.order)
    (intervalIntegrable_const.add (hsum.const_mul Cf₀)) hFn
  rw [intervalIntegral.integral_add intervalIntegrable_const (hsum.const_mul Cf₀),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun k _ => hg k)] at hInt
  have hnear' := hnear N (by omega) hN2 I hI hd1 E hE htE b (Z (I.from' b)) S
    (fun k hk => hlist.list.speed k hk (I.from' b) (miss_from_mem htE b)) htest i hi j hj hij hsmallPair
  have hCount : (Sᶜ.card : ℝ) ≤ Λ ^ 2 * pPlus I.h N :=
    hlist.list.missing.trans ((mul_le_mul_of_nonneg_left hP hΛ).trans_eq (by ring))
  let Q₁ := I.h ^ 2 * (r + q / scDprime N ^ 2)
  let Q₂ := pPlus I.h N * q
  let Q₃ := I.h * q / (I.d * U)
  have hQ₁ : 0 ≤ Q₁ := by unfold Q₁; positivity
  have hQ₂ : 0 ≤ Q₂ := mul_nonneg (out_long_pp hh) hq
  have hQ₃ : 0 ≤ Q₃ := by unfold Q₃; positivity
  have hBnd : I.h * (I.h * B) ≤ (Cf₀ * Cl * L ^ (ml + 1) + Cl) * Q₁ +
      (Cf₀ * Cl ^ 2 * L ^ (2 * ml)) * Q₂ := by
    have hdq : 0 ≤ q / I.h ^ 2 := by positivity
    have hCountCost : Λ * L * (r + q / scDprime N ^ 2) + (Sᶜ.card : ℝ) * (q / I.h ^ 2) ≤
        Λ * L * (r + q / scDprime N ^ 2) + Λ ^ 2 * pPlus I.h N * (q / I.h ^ 2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hCount hdq)
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCountCost hCf₀.le) (sq_nonneg I.h)
    have hrq : Cl * r ≤ Cl * (r + q / scDprime N ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hCl0.le
    unfold B
    calc
      _ = I.h ^ 2 * (Cf₀ * (Λ * L * (r + q / scDprime N ^ 2) + (Sᶜ.card : ℝ) * (q / I.h ^ 2))) +
          I.h ^ 2 * (Cl * r) := by ring
      _ ≤ I.h ^ 2 * (Cf₀ * (Λ * L * (r + q / scDprime N ^ 2) +
          Λ ^ 2 * pPlus I.h N * (q / I.h ^ 2))) + I.h ^ 2 * (Cl * (r + q / scDprime N ^ 2)) :=
        add_le_add h (mul_le_mul_of_nonneg_left hrq (sq_nonneg _))
      _ = _ := by
        unfold Q₁ Q₂ Λ
        rw [pow_succ, two_mul, pow_add]
        field_simp [hh.ne']
        ring
  have hNbd : I.h * (Cf₀ * ∑ k ∈ K, ∫ u in I.a..I.b, g k u) ≤
      (Cf₀ * Cn * L ^ mn) * (Q₁ + Q₃) := by
    have hHr : I.h ^ 2 * scD N ≤ Q₁ := mul_le_mul_of_nonneg_left
      (hDr.trans (le_add_of_nonneg_right (by positivity))) (sq_nonneg _)
    calc
      _ ≤ I.h * (Cf₀ * (Cn * L ^ mn * (q / (I.d * U) + I.h * scD N))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnear' hCf₀.le) hh.le
      _ = (Cf₀ * Cn * L ^ mn) * (I.h ^ 2 * scD N + Q₃) := by unfold Q₃; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hHr le_rfl) (by positivity)
  have hMain : ‖extDisp E I χ b Z t i‖ ≤
      (Cf₀ * Cl * L ^ (ml + 1) + Cl) * Q₁ + (Cf₀ * Cl ^ 2 * L ^ (2 * ml)) * Q₂ +
        (Cf₀ * Cn * L ^ mn) * (Q₁ + Q₃) := by
    have h := out_small_disp_prefix I ht hh b t htt F hF
    change ‖extDisp E I χ b Z t i‖ ≤ _ at h
    calc
      _ ≤ I.h * ((I.b - I.a) * B + Cf₀ * ∑ k ∈ K, ∫ u in I.a..I.b, g k u) :=
        h.trans (mul_le_mul_of_nonneg_left hInt hh.le)
      _ ≤ I.h * (I.h * B) + I.h * (Cf₀ * ∑ k ∈ K, ∫ u in I.a..I.b, g k u) := by
        rw [mul_add I.h]
        exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.length hB) hh.le) le_rfl
      _ ≤ _ := add_le_add hBnd hNbd
  have hmono (A : ℝ) (hA : 0 ≤ A) (k : ℕ) (hk : k ≤ m) :
      A * L ^ k ≤ A * L ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hk) hA
  have h₁ : Cf₀ * Cl * L ^ (ml + 1) + Cl ≤ (Cf₀ * Cl + Cl) * L ^ m := by
    rw [add_mul]
    exact add_le_add (hmono _ (by positivity) _ (by dsimp [m]; omega))
      (le_mul_of_one_le_right hCl0.le (one_le_pow₀ hL1))
  have h₂ := hmono (Cf₀ * Cl ^ 2) (by positivity) (2 * ml) (by dsimp [m]; omega)
  have h₃ := hmono (Cf₀ * Cn) (by positivity) mn (by dsimp [m]; omega)
  change ‖extDisp E I χ b Z t i‖ ≤ C * L ^ m * (Q₁ + Q₂ + Q₃)
  refine hMain.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ hQ₁)
    (mul_le_mul_of_nonneg_right h₂ hQ₂)) (mul_le_mul_of_nonneg_right h₃ (add_nonneg hQ₁ hQ₃))).trans ?_)
  unfold C
  have hpow : 0 ≤ L ^ m := by positivity
  have hCoeff₁ : 0 ≤ Cf₀ * Cl + Cl := by positivity
  have hCoeff₂ : 0 ≤ Cf₀ * Cl ^ 2 := by positivity
  have hCoeff₃ : 0 ≤ Cf₀ * Cn := by positivity
  nlinarith only [mul_nonneg hCoeff₁ (mul_nonneg hpow (add_nonneg hQ₂ hQ₃)),
    mul_nonneg hCoeff₂ (mul_nonneg hpow (add_nonneg hQ₁ hQ₃)), mul_nonneg hCoeff₃ (mul_nonneg hpow hQ₂)]

end ChaosF.Proofs
