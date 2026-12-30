module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.TrpBounds
public import ChaosF.Section4.Proofs.TrpRowsA
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelTime

/-! # `triple_sum_test`: symmetry and measurability of the kernel `trpV` (helper prefix `trp_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- An odd map has an even derivative (at all points, differentiability or not). -/
theorem trp_fderiv_odd {K : Pos → Pos} (hodd : ∀ x, K (-x) = -K x) (x : Pos) :
    fderiv ℝ K (-x) = fderiv ℝ K x := by
  have hsym : ∀ y, DifferentiableAt ℝ K y → DifferentiableAt ℝ K (-y) := by
    intro y hy
    have h1 : DifferentiableAt ℝ K (-(-y)) := by rwa [neg_neg]
    have negD : HasFDerivAt (fun z : Pos => -z) (-ContinuousLinearMap.id ℝ Pos) (-y) :=
      (hasFDerivAt_id (-y)).neg
    have h2 : DifferentiableAt ℝ (fun z => K (-z)) (-y) :=
      h1.comp (-y) negD.differentiableAt
    have e : (fun z => K (-z)) = fun z => -K z := funext fun z => hodd z
    rw [e] at h2
    simpa using h2.neg
  by_cases hd : DifferentiableAt ℝ K (-x)
  · have hd' : DifferentiableAt ℝ K x := by simpa using hsym (-x) hd
    have negD : HasFDerivAt (fun z : Pos => -z) (-ContinuousLinearMap.id ℝ Pos) x :=
      (hasFDerivAt_id x).neg
    have hA : HasFDerivAt (fun y => K (-y)) ((fderiv ℝ K (-x)).comp (-ContinuousLinearMap.id ℝ Pos)) x :=
      hd.hasFDerivAt.comp x negD
    have hB : HasFDerivAt (fun y => K (-y)) (-(fderiv ℝ K x)) x := by
      have e : (fun y => K (-y)) = fun y => -K y := funext fun y => hodd y
      rw [e]
      exact hd'.hasFDerivAt.neg
    have heq := hA.unique hB
    have : fderiv ℝ K (-x) = -(-(fderiv ℝ K (-x))) := by simp
    refine ContinuousLinearMap.ext fun v => ?_
    have hv := congrArg (fun L => L v) heq
    simp at hv
    exact hv
  · have hd' : ¬ DifferentiableAt ℝ K x := fun h => hd (by simpa using hsym x h)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']

/-- The kernel `trpM` is antisymmetric under exchange of its marks. -/
theorem trp_M_neg {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool)
    (g : Phase → Phase → ℝ) (hodd : ∀ x, K (-x) = -K x) (hg : ∀ z z', g z z' = g z' z) (t : ℝ)
    (z z' : Phase) : trpM I E χ K back g t z' z = -trpM I E χ K back g t z z' := by
  rw [trpM_eq_vel, trpM_eq_vel]
  simp only []
  set τ := ro_cl (I.from' back) (I.to' back) t with hτ
  set x := I.path E back τ z with hx
  set y := I.path E back τ z' with hy
  have e1 : y.1 - x.1 = -(x.1 - y.1) := (neg_sub _ _).symm
  have e3 : E.s τ y - E.s τ x = -(E.s τ x - E.s τ y) := (neg_sub _ _).symm
  rw [hg z' z, norm_sub_rev y.1 x.1, e1, trp_fderiv_odd hodd, e3, map_neg, ContinuousLinearMap.neg_comp,
    smul_neg]

/-- The kernel `trpV` is symmetric. -/
theorem trp_V_symm {N : ℕ} {I : Step N} {E : Env} {T CK : ℝ} {χ : ℝ → ℝ} {K : Pos → Pos} {back : Bool}
    {g : Phase → Phase → ℝ} (hH : TrpHyp I E T CK K g) (z z' : Phase) :
    trpV I E χ K back g z' z = trpV I E χ K back g z z' := by
  obtain ⟨G, hG⟩ := hH.kernel.radial
  have hodd : ∀ x, K (-x) = -K x := fun x => by rw [hG, hG, norm_neg, smul_neg]
  have key : ∀ t, ‖trpM I E χ K back g t z' z‖ = ‖trpM I E χ K back g t z z'‖ := fun t => by
    rw [trp_M_neg I E χ K back g hodd (fun a b => hH.symm a b) t z z', norm_neg]
  unfold trpV
  simp only [key]

set_option maxHeartbeats 800000 in
/-- Joint measurability of `trpV`. -/
theorem trp_V_meas {N : ℕ} {I : Step N} {E : Env} {pad Cf cf : ℝ} {χ : ℝ → ℝ} {K : Pos → Pos}
    {back : Bool} {g : Phase → Phase → ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T)
    (hχ : RadialCutoff χ) (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry fun z z' => trpV I E χ K back g z z') := by
  have hM := trpM_meas (I := I) (E := E) (χ := χ) (K := K) (g := g) hE ht hχ back hg
  have hN : Measurable fun x : ℝ × Phase × Phase => ‖trpM I E χ K back g x.1 x.2.1 x.2.2‖ := hM.norm
  have hR : Measurable fun q : (Phase × Phase) × ℝ => trpM I E χ K back g q.2 q.1.1 q.1.2 :=
    hM.comp (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst))))
  have hF : Measurable fun q : (Phase × Phase) × ℝ => ‖trpM I E χ K back g q.2 q.1.1 q.1.2‖ := hR.norm
  have hI : Measurable fun p : Phase × Phase => ∫ t, ‖trpM I E χ K back g t p.1 p.2‖ ∂(trpNu I) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := trpNu I)).measurable
  exact hI.const_mul I.h

set_option maxHeartbeats 800000 in
/-- The mean of `trpV` in the second mark, from the time-uniform mean bound of `trpM`. -/
theorem trp_V_mean {N : ℕ} {I : Step N} {E : Env} {pad Cf cf T CK : ℝ} {χ : ℝ → ℝ} {K : Pos → Pos}
    {back : Bool} {g : Phase → Phase → ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T)
    (hχ : RadialCutoff χ) (hH : TrpHyp I E T CK K g) (CM MB : ℝ) (hCM : 0 ≤ CM)
    (hMB : ∀ t z z', ‖trpM I E χ K back g t z z'‖ ≤ MB)
    (hM : ∀ t z, ∫ w, ‖trpM I E χ K back g t z w‖ ∂(RepulsiveChaos.markLaw E.f (I.from' back)) ≤ CM)
    (z : Phase) :
    ∫ z', trpV I E χ K back g z z' ∂(RepulsiveChaos.markLaw E.f (I.from' back)) ≤ I.h * (CM * I.h) := by
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) :=
    (dns_markLaw_facts hE.data.toDensData _ (miss_padded hE ht (miss_from_mem ht back))).1
  have hh : 0 ≤ I.h := by rw [hH.inner.1]; unfold scH powScale; positivity
  have hM' := trpM_meas (I := I) (E := E) (χ := χ) (K := K) (g := g) hE ht hχ back hH.meas
  have hR1 : Measurable fun q : Phase × ℝ => trpM I E χ K back g q.2 z q.1 :=
    hM'.comp (measurable_snd.prodMk ((measurable_const).prodMk measurable_fst))
  have hF : Measurable fun q : Phase × ℝ => ‖trpM I E χ K back g q.2 z q.1‖ := hR1.norm
  have hint : Integrable (fun p : Phase × ℝ => ‖trpM I E χ K back g p.2 z p.1‖)
      ((RepulsiveChaos.markLaw E.f (I.from' back)).prod (trpNu I)) :=
    trp_int_bdd hF (C := MB) fun p => by rw [norm_norm]; exact hMB _ _ _
  have hν : (trpNu I).real Set.univ ≤ I.h := by
    unfold trpNu
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.2 ht.order)]
    linarith [ht.length]
  unfold trpV
  rw [integral_const_mul, integral_integral_swap (f := fun z' t => ‖trpM I E χ K back g t z z'‖) hint]
  apply mul_le_mul_of_nonneg_left _ hh
  calc ∫ t, ∫ z', ‖trpM I E χ K back g t z z'‖ ∂(RepulsiveChaos.markLaw E.f (I.from' back)) ∂(trpNu I)
      ≤ ∫ _t, CM ∂(trpNu I) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun t => integral_nonneg fun z' => norm_nonneg _)
          (integrable_const CM) (ae_of_all _ fun t => hM t z)
    _ = (trpNu I).real Set.univ * CM := by rw [integral_const, smul_eq_mul]
    _ ≤ I.h * CM := mul_le_mul_of_nonneg_right hν hCM
    _ = CM * I.h := mul_comm _ _

/-- The scalar comparison `N · m ≤ w` (exponent `1 - 0.26088 - 0.7(2 - 10⁻⁴) = -0.66081`). -/
theorem trp_ratio (Cm CV : ℝ) (hCm : 0 < Cm) (hCV : 0 < CV) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N → ∀ (I : Step N) (E : Env), BetaRange E.β → I.Inner →
      ∀ X : ℝ, 1 ≤ X → (N : ℝ) * (Cm * |charge N| * (I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))))
        ≤ CV * X * trpW I E := by
  obtain ⟨N₀, hN₀⟩ := cap_small_power (0.66081:ℝ) (CV / Cm) (by norm_num) (div_pos hCV hCm)
  refine ⟨N₀, fun N hN hN2 I E hβ hI X hX => ?_⟩
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hεeq : E.ε N = (N:ℝ) ^ (-E.β) := rfl
  have hε0 : 0 < E.ε N := by rw [hεeq]; exact Real.rpow_pos_of_pos hn _
  have hεN : E.ε N ≤ (N:ℝ) ^ (-(7 / 10 : ℝ)) := by
    rw [hεeq]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hβ.1])
  have hh : I.h = (N:ℝ) ^ (-(260880 * eta)) := by
    rw [hI.1]; unfold scH powScale; push_cast; ring_nf
  have hpow1 : powScale (-10350) N ≤ 1 := by
    unfold powScale; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hpow0 : 0 < powScale (-10350) N := by unfold powScale; exact Real.rpow_pos_of_pos hn _
  have hrs : trpRs E N = E.ε N * powScale (-10350) N := rfl
  have hrs0 : 0 < trpRs E N := by rw [hrs]; exact mul_pos hε0 hpow0
  have hrs_le : trpRs E N ≤ E.ε N := by rw [hrs]; exact mul_le_of_le_one_right hε0.le hpow1
  have hratio : 1 ≤ (E.ε N / trpRs E N) ^ sigmaStar :=
    Real.one_le_rpow ((one_le_div hrs0).2 hrs_le) (by unfold sigmaStar; norm_num [eta])
  have hh0 : 0 ≤ I.h := by rw [hh]; exact Real.rpow_nonneg hn.le _
  have hkey : (N:ℝ) * Cm * I.h * (E.ε N) ^ (-(1 / 10000 : ℝ)) * (E.ε N) ^ 2 ≤ CV := by
    have hsplit : (E.ε N) ^ ((2:ℝ) + -(1 / 10000 : ℝ)) = (E.ε N) ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) := by
      rw [Real.rpow_add hε0, Real.rpow_two]
    have hpowle : (E.ε N) ^ ((2:ℝ) + -(1 / 10000 : ℝ))
        ≤ (N:ℝ) ^ (-(7 / 10 : ℝ) * ((2:ℝ) + -(1 / 10000 : ℝ))) := by
      calc (E.ε N) ^ ((2:ℝ) + -(1 / 10000 : ℝ)) ≤ ((N:ℝ) ^ (-(7 / 10 : ℝ))) ^ ((2:ℝ) + -(1 / 10000 : ℝ)) :=
            Real.rpow_le_rpow hε0.le hεN (by norm_num)
        _ = (N:ℝ) ^ (-(7 / 10 : ℝ) * ((2:ℝ) + -(1 / 10000 : ℝ))) := (Real.rpow_mul hn.le _ _).symm
    have harith : (N:ℝ) * (N:ℝ) ^ (-(260880 * eta)) * (N:ℝ) ^ (-(7 / 10 : ℝ) * ((2:ℝ) + -(1 / 10000 : ℝ)))
        = (N:ℝ) ^ (-(0.66081 : ℝ)) := by
      have e : (N:ℝ) ^ ((1:ℝ) + -(260880 * eta) + -(7 / 10 : ℝ) * ((2:ℝ) + -(1 / 10000 : ℝ)))
          = (N:ℝ) * (N:ℝ) ^ (-(260880 * eta)) * (N:ℝ) ^ (-(7 / 10 : ℝ) * ((2:ℝ) + -(1 / 10000 : ℝ))) := by
        rw [Real.rpow_add hn, Real.rpow_add hn, Real.rpow_one]
      rw [← e]
      congr 1
      norm_num [eta]
    calc (N:ℝ) * Cm * I.h * (E.ε N) ^ (-(1 / 10000 : ℝ)) * (E.ε N) ^ 2
        = Cm * ((N:ℝ) * I.h * (E.ε N) ^ ((2:ℝ) + -(1 / 10000 : ℝ))) := by rw [hsplit]; ring
      _ ≤ Cm * ((N:ℝ) * I.h * (N:ℝ) ^ (-(7 / 10 : ℝ) * ((2:ℝ) + -(1 / 10000 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowle (mul_nonneg hn.le hh0)) hCm.le
      _ = Cm * (N:ℝ) ^ (-(0.66081 : ℝ)) := by rw [hh, harith]
      _ ≤ Cm * (CV / Cm) := mul_le_mul_of_nonneg_left (hN₀ N hN) hCm.le
      _ = CV := by field_simp
  have hA0 : 0 ≤ |charge N| * I.h * (E.ε N ^ 2)⁻¹ := by positivity
  have hLHS : (N:ℝ) * (Cm * |charge N| * (I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))))
      = (|charge N| * I.h * (E.ε N ^ 2)⁻¹) * ((N:ℝ) * Cm * I.h * (E.ε N) ^ (-(1 / 10000 : ℝ)) * (E.ε N) ^ 2) := by
    field_simp
  rw [hLHS]
  calc (|charge N| * I.h * (E.ε N ^ 2)⁻¹) * ((N:ℝ) * Cm * I.h * (E.ε N) ^ (-(1 / 10000 : ℝ)) * (E.ε N) ^ 2)
      ≤ (|charge N| * I.h * (E.ε N ^ 2)⁻¹) * CV := mul_le_mul_of_nonneg_left hkey hA0
    _ ≤ CV * X * trpW I E := by
        unfold trpW
        have h1 : (1:ℝ) ≤ X * (E.ε N / trpRs E N) ^ sigmaStar := one_le_mul_of_one_le_of_one_le hX hratio
        have h2 : 0 ≤ |charge N| * I.h * (E.ε N ^ 2)⁻¹ * CV := by positivity
        calc (|charge N| * I.h * (E.ε N ^ 2)⁻¹) * CV
            = (|charge N| * I.h * (E.ε N ^ 2)⁻¹ * CV) * 1 := by ring
          _ ≤ (|charge N| * I.h * (E.ε N ^ 2)⁻¹ * CV) * (X * (E.ε N / trpRs E N) ^ sigmaStar) :=
              mul_le_mul_of_nonneg_left h1 h2
          _ = CV * X * (|charge N| * I.h * (E.ε N ^ 2)⁻¹ * (E.ε N / trpRs E N) ^ sigmaStar) := by ring

end ChaosF.Proofs
