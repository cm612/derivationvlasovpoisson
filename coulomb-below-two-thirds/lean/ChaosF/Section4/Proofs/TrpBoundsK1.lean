module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.TrpBoundsK2
public import ChaosF.Section4.Proofs.PrcProbB
public import ChaosF.Section4.Proofs.TrpKer
public import ChaosF.Section4.Proofs.PrcNum
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelTime

/-! # `triple_sum_test`: helpers for the sup bound `trp_sup` (K1, prefix `trp_`)

The pointwise bound of `trpM` by the position difference `X` and the velocity difference `V`
of the two characteristics, and the time integral through `trp_log_time`. -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- On the step the clamp of the time is the identity. -/
lemma trp_ro_id {a b t : ℝ} (ht : t ∈ uIcc a b) : ro_cl a b t = t := by
  rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · unfold ro_cl
    rw [min_eq_left (h1.trans h2), max_eq_right (h1.trans h2), min_eq_right h2, max_eq_right h1]
  · unfold ro_cl
    rw [min_eq_right (h1.trans h2), max_eq_left (h1.trans h2), min_eq_right h2, max_eq_right h1]

/-- The step lies in the padded window. -/
lemma trp_step_pad {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {I : Step N}
    (ht : I.InTime E.T) (back : Bool) {s : ℝ} (hs : s ∈ uIcc (I.from' back) (I.to' back)) :
    s ∈ paddedWindow E.T pad := by
  obtain ⟨hfa, hfb, -, -⟩ := price_step_ends ht back
  have hs' := Set.uIcc_subset_Icc hfa hfb hs
  exact ⟨by linarith [hE.data.pad_pos, hs'.1], by linarith [hE.data.pad_pos, hs'.2]⟩

/-- The characteristic of a mark is differentiable in the time, on the padded window. -/
lemma trp_path_hasDerivAt {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {I : Step N}
    (ht : I.InTime E.T) (back : Bool) {s : ℝ} (hs : s ∈ paddedWindow E.T pad) (z : Phase) :
    HasDerivAt (fun u => I.path E back u z)
      ((I.path E back s z).2, RepulsiveChaos.E E.f s (I.path E back s z).1) s := by
  have hfrom : I.from' back ∈ paddedWindow E.T pad :=
    trp_step_pad hE ht back (left_mem_uIcc)
  exact hE.flow.deriv (I.from' back) hfrom s hs z

/-- The position difference of two characteristics and its derivative, the velocity difference. -/
lemma trp_diff_hasDerivAt {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {I : Step N}
    (ht : I.InTime E.T) (back : Bool) {s : ℝ} (hs : s ∈ paddedWindow E.T pad) (z w : Phase) :
    HasDerivAt (fun u => (I.path E back u z).1 - (I.path E back u w).1)
      ((I.path E back s z).2 - (I.path E back s w).2) s ∧
    HasDerivAt (fun u => (I.path E back u z).2 - (I.path E back u w).2)
      (RepulsiveChaos.E E.f s (I.path E back s z).1 - RepulsiveChaos.E E.f s (I.path E back s w).1) s := by
  have hz := trp_path_hasDerivAt hE ht back hs z
  have hw := trp_path_hasDerivAt hE ht back hs w
  have hz1 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s hz
  have hw1 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s hw
  have hz2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s hz
  have hw2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s hw
  exact ⟨hz1.sub hw1, hz2.sub hw2⟩

/-- The product norm is at most the sum of the component norms. -/
lemma trp_phase_norm_le (a b : Phase) : ‖a - b‖ ≤ ‖a.1 - b.1‖ + ‖a.2 - b.2‖ := by
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- The sup bound of the kernel, in terms of the position difference `X` and the velocity difference `V`
at the time `s` of the step: `‖M‖ ≤ C_K (1 + ‖V‖/max(r, ‖X‖) 1_{‖X‖ ≤ 2})`. -/
lemma trp_pt_bound {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N)
    (ht : I.InTime E.T) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (K : Pos → Pos)
    (g : Phase → Phase → ℝ) (CK : ℝ) (hK : TrpKernel (E.ε N) CK K) (hC : 0 ≤ CK) (hN1 : 1 ≤ N)
    (hε : 0 < E.ε N) (hε1 : E.ε N ≤ 1) (hg : ∀ z z', |g z z'| ≤ 1) (t s : ℝ)
    (hs : ro_cl (I.from' back) (I.to' back) t = s) (z w : Phase) :
    ‖trpM I E χ K back g t z w‖ ≤
      (|charge N| * (Cf * CK * ((E.ε N / trpRs E N) ^ sigmaStar * (E.ε N ^ 2)⁻¹))) *
        (1 + (if ‖(I.path E back s z).1 - (I.path E back s w).1‖ ≤ 2 then
          ‖(I.path E back s z).2 - (I.path E back s w).2‖ /
            max (trpRs E N) ‖(I.path E back s z).1 - (I.path E back s w).1‖ else 0)) := by
  have hsP : s ∈ paddedWindow E.T pad := by
    rw [← hs]; exact dns_stop_padded hE.data.toDensData (trp_clamp_mem ht back t).2
  have hr : 0 < trpRs E N := mul_pos hε (prc_powScale_pos _ hN1)
  have hrε : trpRs E N ≤ E.ε N :=
    mul_le_of_le_one_right hε.le (prc_powScale_le_one hN1 (j := -10350) (by norm_num))
  have hCf : 0 ≤ Cf := hE.data.C_pos.le
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hKc : 0 ≤ |charge N| * (Cf * CK * ((E.ε N / trpRs E N) ^ sigmaStar * (E.ε N ^ 2)⁻¹)) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hCf hC)
      (mul_nonneg (Real.rpow_nonneg (div_nonneg hε.le hr.le) _) (inv_nonneg.2 (pow_two_nonneg _))))
  have hprod := trp_phase_norm_le
  rw [trpM_eq_vel]
  dsimp only
  rw [hs]
  set x := I.path E back s z with hx
  set y := I.path E back s w with hy
  have hscore : ‖E.s s x - E.s s y‖ ≤ Cf * (‖x.1 - y.1‖ + ‖x.2 - y.2‖) :=
    (hE.vel.lip hsP x y).trans
      (mul_le_mul_of_nonneg_left (hprod x y) hCf)
  have hG0 : 0 ≤ (if ‖x.1 - y.1‖ ≤ 2 then ‖x.2 - y.2‖ / max (trpRs E N) ‖x.1 - y.1‖ else 0) := by
    split_ifs
    · exact div_nonneg (norm_nonneg _) (le_max_of_le_left hr.le)
    · exact le_rfl
  rcases le_or_gt ‖x.1 - y.1‖ (trpRs E N) with hX0 | hX0
  · have h1 : χ (‖x.1 - y.1‖ / trpRs E N) = 1 := hχ.inner _ ((div_le_one hr).2 hX0)
    rw [h1]
    simp only [sub_self, mul_zero, zero_smul, norm_zero]
    exact mul_nonneg hKc (by linarith)
  by_cases h2 : 2 < ‖x.1 - y.1‖
  · rw [trp_deriv_far hK h2]
    simp only [ContinuousLinearMap.comp_zero, smul_zero, norm_zero]
    exact mul_nonneg hKc (by linarith)
  have h2' : ‖x.1 - y.1‖ ≤ 2 := not_lt.mp h2
  have hXpos : 0 < ‖x.1 - y.1‖ := hr.trans hX0
  have hx0 : x.1 - y.1 ≠ 0 := norm_pos_iff.1 hXpos
  have hD := (trp_deriv hK hC hε hε1 hx0).1 (trpRs E N) hr hrε hX0.le
  have hθ : |1 - χ (‖x.1 - y.1‖ / trpRs E N)| ≤ 1 := by
    have h := hχ.range (‖x.1 - y.1‖ / trpRs E N)
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have hA : |g z w| * (charge N * |1 - χ (‖x.1 - y.1‖ / trpRs E N)|) ≤ charge N := by
    calc |g z w| * (charge N * |1 - χ (‖x.1 - y.1‖ / trpRs E N)|)
        ≤ 1 * (charge N * 1) := mul_le_mul (hg z w) (mul_le_mul_of_nonneg_left hθ hq)
          (mul_nonneg hq (abs_nonneg _)) zero_le_one
      _ = charge N := by ring
  have hL : ‖(innerSL ℝ (E.s s x - E.s s y)).comp (fderiv ℝ K (x.1 - y.1))‖ ≤
      Cf * (‖x.1 - y.1‖ + ‖x.2 - y.2‖) *
        (CK * (E.ε N / trpRs E N) ^ sigmaStar * (E.ε N ^ 2)⁻¹ / ‖x.1 - y.1‖) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_ hD (norm_nonneg _) ?_)
    · rw [innerSL_apply_norm]; exact hscore
    · exact mul_nonneg hCf (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hq]
  refine (mul_le_mul hA hL (norm_nonneg _) hq).trans_eq ?_
  rw [if_pos h2', max_eq_right hX0.le]
  have hXne : ‖x.1 - y.1‖ ≠ 0 := hXpos.ne'
  field_simp

/-- The time integral of the kernel over the step, with the logarithmic bound of `trp_log_time`. -/
lemma trp_time_bound {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N)
    (ht : I.InTime E.T) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (K : Pos → Pos)
    (g : Phase → Phase → ℝ) (CK : ℝ) (hK : TrpKernel (E.ε N) CK K) (hC : 0 ≤ CK) (hN1 : 1 ≤ N)
    (hε : 0 < E.ε N) (hε1 : E.ε N ≤ 1) (hg : ∀ z z', |g z z'| ≤ 1)
    (hsm : 10 * Cf * I.h ^ 2 ≤ 1) (z w : Phase) :
    ∫ t, ‖trpM I E χ K back g t z w‖ ∂(trpNu I) ≤
      (|charge N| * (Cf * CK * ((E.ε N / trpRs E N) ^ sigmaStar * (E.ε N ^ 2)⁻¹))) *
        (I.h + (5 + 4 * Real.log (3 / trpRs E N))) := by
  obtain ⟨hfa, hfb, huI, -⟩ := price_step_ends ht back
  have hab : I.a ≤ I.b := ht.order
  have hlen : I.b - I.a ≤ I.h := ht.length
  have hCf : 0 ≤ Cf := hE.data.C_pos.le
  have hr : 0 < trpRs E N := mul_pos hε (prc_powScale_pos _ hN1)
  have hrε : trpRs E N ≤ E.ε N :=
    mul_le_of_le_one_right hε.le (prc_powScale_le_one hN1 (j := -10350) (by norm_num))
  have hr3 : trpRs E N ≤ 3 := hrε.trans (hε1.trans (by norm_num))
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hKc : 0 ≤ |charge N| * (Cf * CK * ((E.ε N / trpRs E N) ^ sigmaStar * (E.ε N ^ 2)⁻¹)) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hCf hC)
      (mul_nonneg (Real.rpow_nonneg (div_nonneg hε.le hr.le) _) (inv_nonneg.2 (pow_two_nonneg _))))
  set X : ℝ → Pos := fun s => (I.path E back s z).1 - (I.path E back s w).1 with hXdef
  set V : ℝ → Pos := fun s => (I.path E back s z).2 - (I.path E back s w).2 with hVdef
  have hpad : ∀ s ∈ Icc I.a I.b, s ∈ paddedWindow E.T pad := fun s hs =>
    trp_step_pad hE ht back (by rw [huI]; exact hs)
  have hD : ∀ s ∈ Icc I.a I.b, HasDerivAt X (V s) s ∧ HasDerivAt V
      (RepulsiveChaos.E E.f s (I.path E back s z).1 - RepulsiveChaos.E E.f s (I.path E back s w).1) s :=
    fun s hs => trp_diff_hasDerivAt hE ht back (hpad s hs) z w
  have hXc : ContinuousOn X (Icc I.a I.b) := fun s hs => (hD s hs).1.continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc I.a I.b) := fun s hs => (hD s hs).2.continuousAt.continuousWithinAt
  have hLip := prc_diff_deriv I E hE ht back z w
  -- the largest value of the position difference on the step
  obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc (a := I.a) (b := I.b)).exists_isMaxOn
    (nonempty_Icc.2 hab) hXc.norm
  set R := ‖X t₀‖ with hRdef
  have hR : ∀ s ∈ Icc I.a I.b, ‖X s‖ ≤ R := fun s hs => hmax hs
  -- the field difference is Lipschitz in the position difference
  have hEb : ∀ s ∈ Icc I.a I.b, ‖RepulsiveChaos.E E.f s (I.path E back s z).1 -
      RepulsiveChaos.E E.f s (I.path E back s w).1‖ ≤ Cf * R := by
    intro s hs
    have h1 := hLip.2.2.2 s hs
    have h2 : ‖(I.path E back s z - I.path E back s w).1‖ = ‖X s‖ := by
      simp only [Prod.fst_sub, hXdef]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hR s hs) hCf)
  -- the velocity difference moves at most `Cf R h` on the step
  have hVa : ∀ s ∈ Icc I.a I.b, ‖V s - V I.a‖ ≤ Cf * R * I.h := by
    intro s hs
    have hia : I.a ∈ Icc I.a I.b := ⟨le_rfl, hab⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := V)
      (f' := fun u => RepulsiveChaos.E E.f u (I.path E back u z).1 - RepulsiveChaos.E E.f u (I.path E back u w).1)
      (C := Cf * R) (s := Icc I.a I.b) (fun u hu => (hD u hu).2.hasDerivWithinAt)
      (fun u hu => hEb u hu) (convex_Icc I.a I.b) hia hs
    have hsa : ‖s - I.a‖ ≤ I.h := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs.1, hs.2]
    exact hmv.trans (mul_le_mul_of_nonneg_left hsa (mul_nonneg hCf (le_trans (norm_nonneg _) (hR I.a hia))))
  -- the time integrand, restricted to the region `‖X‖ ≤ 2`
  set S : Set ℝ := Icc I.a I.b ∩ (fun s => ‖X s‖) ⁻¹' Iic 2 with hSdef
  have hSc : IsClosed S := hXc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set G0 : ℝ → ℝ := S.indicator (fun s => ‖V s‖ / max (trpRs E N) ‖X s‖) with hG0def
  have hmx : ContinuousOn (fun s => max (trpRs E N) ‖X s‖) (Icc I.a I.b) :=
    (continuous_fst.max continuous_snd).comp_continuousOn (continuousOn_const.prodMk hXc.norm)
  have hg0c : ContinuousOn (fun s => ‖V s‖ / max (trpRs E N) ‖X s‖) (Icc I.a I.b) :=
    hVc.norm.div hmx (fun s _ => (lt_of_lt_of_le hr (le_max_left _ _)).ne')
  have hG0i : IntegrableOn G0 (Icc I.a I.b) :=
    (hg0c.integrableOn_Icc).indicator hSc.measurableSet
  have hGi : IntervalIntegrable G0 volume I.a I.b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hG0i
  have hG0eq : ∀ s ∈ Icc I.a I.b, G0 s =
      (if ‖X s‖ ≤ 2 then ‖V s‖ / max (trpRs E N) ‖X s‖ else 0) := by
    intro s hs
    by_cases h2 : ‖X s‖ ≤ 2
    · have hm : s ∈ S := ⟨hs, h2⟩
      rw [hG0def, indicator_of_mem hm, if_pos h2]
    · have hm : s ∉ S := fun h => h2 h.2
      rw [hG0def, indicator_of_notMem hm, if_neg h2]
  have hlog := trp_log_time hab (by linarith) hCf hsm hr hr3 X V
    (fun s hs => (hD s hs).1) hVc hR ⟨t₀, ht₀, rfl⟩ (fun s hs => by
      have := hVa s hs
      linarith [show Cf * R * I.h = Cf * I.h * R by ring]) G0 hGi
    (fun s hs => (hG0eq s hs).le)
  have hpt : ∀ t ∈ Ioc I.a I.b, ‖trpM I E χ K back g t z w‖ ≤
      (|charge N| * (Cf * CK * ((E.ε N / trpRs E N) ^ sigmaStar * (E.ε N ^ 2)⁻¹))) * (1 + G0 t) := by
    intro t htm
    have htI : t ∈ uIcc (I.from' back) (I.to' back) := by
      rw [huI]; exact Ioc_subset_Icc_self htm
    have hb := trp_pt_bound hE I ht χ hχ back K g CK hK hC hN1 hε hε1 hg t t (trp_ro_id htI) z w
    rw [hG0eq t (Ioc_subset_Icc_self htm)]
    exact hb
  have hI1 : IntegrableOn (fun t => (|charge N| * (Cf * CK * ((E.ε N / trpRs E N) ^ sigmaStar * (E.ε N ^ 2)⁻¹))) *
      (1 + G0 t)) (Ioc I.a I.b) :=
    ((continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).add
      (hG0i.mono_set Ioc_subset_Icc_self)).const_mul _
  have hGI : ∫ t in Ioc I.a I.b, G0 t ≤ 5 + 4 * Real.log (3 / trpRs E N) := by
    rw [← intervalIntegral.integral_of_le hab]; exact hlog
  have h1int : IntegrableOn (fun _t : ℝ => (1 : ℝ)) (Ioc I.a I.b) :=
    continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hvol : ∫ _t in Ioc I.a I.b, (1 : ℝ) = I.b - I.a := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hab]
  unfold trpNu
  calc ∫ t, ‖trpM I E χ K back g t z w‖ ∂(volume.restrict (Ioc I.a I.b))
      ≤ ∫ t, (|charge N| * (Cf * CK * ((E.ε N / trpRs E N) ^ sigmaStar * (E.ε N ^ 2)⁻¹))) *
          (1 + G0 t) ∂(volume.restrict (Ioc I.a I.b)) :=
        integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _) hI1
          ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => hpt t ht))
    _ = (|charge N| * (Cf * CK * ((E.ε N / trpRs E N) ^ sigmaStar * (E.ε N ^ 2)⁻¹))) *
          ((I.b - I.a) + ∫ t in Ioc I.a I.b, G0 t) := by
        rw [integral_const_mul, integral_add h1int (hG0i.mono_set Ioc_subset_Icc_self), hvol]
    _ ≤ (|charge N| * (Cf * CK * ((E.ε N / trpRs E N) ^ sigmaStar * (E.ε N ^ 2)⁻¹))) *
          (I.h + (5 + 4 * Real.log (3 / trpRs E N))) :=
        mul_le_mul_of_nonneg_left (by linarith) hKc

/-- The logarithm of `3 / r_*` is at most `2 + (3/4) log N`. -/
lemma trp_log_r {E : Env} {N : ℕ} (hβ : BetaRange E.β) (hN1 : 1 ≤ N) :
    Real.log (3 / trpRs E N) ≤ 2 + 3 / 4 * Real.log (N : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : E.ε N = (N : ℝ) ^ (-E.β) := rfl
  have hpS : powScale (-10350) N = (N : ℝ) ^ (((-10350 : ℤ) : ℝ) * eta) := rfl
  have hεp : 0 < E.ε N := by rw [hε]; exact Real.rpow_pos_of_pos hNp _
  have hrpos : 0 < trpRs E N := mul_pos hεp (prc_powScale_pos _ hN1)
  have hlogr : Real.log (trpRs E N) = (-E.β - 10350 * eta) * Real.log N := by
    unfold trpRs
    rw [Real.log_mul hεp.ne' (prc_powScale_pos _ hN1).ne', hε, hpS, Real.log_rpow hNp,
      Real.log_rpow hNp]
    push_cast
    ring
  rw [Real.log_div (by norm_num) hrpos.ne', hlogr]
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hη : eta = 1 / 1000000 := rfl
  have hc : E.β + 10350 * eta ≤ 3 / 4 := by
    rw [hη]; linarith [hβ.2]
  nlinarith [mul_nonneg hlN (show (0 : ℝ) ≤ 3 / 4 - (E.β + 10350 * eta) by linarith)]

/-- The logarithmic scale dominates `1` and `log N` for `N ≥ 2`. -/
lemma trp_logScale_bounds {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ logScale N ∧ Real.log (N : ℝ) ≤ logScale N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : logScale N = Real.log (2 * N) := rfl
  rw [hL]
  refine ⟨?_, Real.log_le_log (by linarith) (by linarith)⟩
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- A negative power of `N` is eventually below any positive level. -/
lemma trp_rpow_small {c : ℝ} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ (-c) < δ := by
  have ht : Filter.Tendsto (fun x : ℝ => x ^ (-c)) Filter.atTop (nhds 0) := tendsto_rpow_neg_atTop hc
  have h2 := ht.comp tendsto_natCast_atTop_atTop
  have h3 := (tendsto_order.1 h2).2 δ hδ
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 h3
  exact ⟨N₀, fun N hN => hN₀ N hN⟩

end ChaosF.Proofs
