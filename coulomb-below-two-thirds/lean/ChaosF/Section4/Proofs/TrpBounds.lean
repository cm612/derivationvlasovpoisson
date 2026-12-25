module
public import ChaosF.Section4.Proofs.TrpAsm
public import ChaosF.Section4.Proofs.PrcNum
public import ChaosF.Section4.Proofs.TrpBoundsK2
public import ChaosF.Section4.Proofs.TrpBoundsK1

/-! # `triple_sum_test`: the common bounds K1, K2, K5 (helper prefix `trp_`)

Statements first (proofs open): `trp_sup` (K1), `trp_meanK` (K2), `trp_add` (K5a), `trp_one` (K5b).
Constants are uniform in `E`, `N`, `I`, `back`; the kernel is `TrpHyp` of `TrpTop`. -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The scale `w = |q| h ε^{-2} (ε/r_*)^{σ}` of the kernel (K1). -/
noncomputable def trpW {N : ℕ} (I : Step N) (E : Env) : ℝ :=
  |charge N| * I.h * (E.ε N ^ 2)⁻¹ * (E.ε N / trpRs E N) ^ sigmaStar

/-- The time-integrated kernel `V(z,z') = h ∫ ‖M_t(z,z')‖ dν(t)`. -/
noncomputable def trpV {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool)
    (g : Phase → Phase → ℝ) (z z' : Phase) : ℝ :=
  I.h * ∫ t, ‖trpM I E χ K back g t z z'‖ ∂(trpNu I)

/-- The Gram kernel `Γ(z,z') = N ∫ V(z,u) V(z',u) dμ(u)`, `μ` the mark law of the step. -/
noncomputable def trpGram {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool)
    (g : Phase → Phase → ℝ) (z z' : Phase) : ℝ :=
  (N : ℝ) * ∫ u, trpV I E χ K back g z u * trpV I E χ K back g z' u ∂(RepulsiveChaos.markLaw E.f (I.from' back))

/-- **K1 (sup bound).** For all marks, `h ∫ ‖M_t(z,z')‖ dν ≤ C L^m w`, with no speed restriction. -/
theorem trp_sup (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf CK : ℝ) (hC : 0 ≤ CK) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (I : Step N) (back : Bool) (K : Pos → Pos) (g : Phase → Phase → ℝ),
        TrpHyp I E T CK K g → ∀ z z' : Phase,
          trpV I E χ K back g z z' ≤ C * logScale N ^ m * trpW I E := by
  obtain ⟨N₀, hN₀⟩ := trp_rpow_small (c := 260880 * eta) (by unfold eta; norm_num)
    (δ := 1 / (10 * |Cf| + 1)) (by positivity)
  have hCpos : (0 : ℝ) < 17 * |Cf| * CK + 1 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 17) (abs_nonneg Cf)) hC
    linarith
  refine ⟨17 * |Cf| * CK + 1, hCpos, 1, N₀, fun E hE hT N hN hN2 I back K g H z z' => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hεp : 0 < E.ε N := by
    show 0 < (N : ℝ) ^ (-E.β)
    exact Real.rpow_pos_of_pos (by linarith) _
  have hε1 : E.ε N ≤ 1 := by
    show (N : ℝ) ^ (-E.β) ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1r (by linarith [hE.beta.1])
  have hT' : I.InTime E.T := by rw [hT]; exact H.time
  obtain ⟨hh, -⟩ := H.inner
  have hhN : I.h = (N : ℝ) ^ (-(260880 * eta)) := by
    rw [hh]; unfold scH powScale; congr 1; push_cast; ring
  have hh0 : 0 ≤ I.h := by rw [hhN]; exact Real.rpow_nonneg (by linarith) _
  have hh1 : I.h ≤ 1 := by
    rw [hhN]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1r (by unfold eta; norm_num)
  have hlt : I.h * (10 * |Cf| + 1) < 1 := by
    have := hN₀ N (by omega)
    rw [← hhN] at this
    exact (lt_div_iff₀ (by positivity)).1 this
  have hsm : 10 * Cf * I.h ^ 2 ≤ 1 := by
    have hsq : I.h ^ 2 ≤ I.h := by nlinarith
    have h10 : 10 * Cf * I.h ^ 2 ≤ 10 * |Cf| * I.h := by
      have : Cf ≤ |Cf| := le_abs_self Cf
      nlinarith [abs_nonneg Cf, sq_nonneg I.h]
    nlinarith [abs_nonneg Cf]
  have hrpos : 0 < trpRs E N := mul_pos hεp (prc_powScale_pos _ hN1)
  have hr3 : trpRs E N ≤ 3 := by
    have : trpRs E N ≤ E.ε N := mul_le_of_le_one_right hεp.le (prc_powScale_le_one hN1 (j := -10350) (by norm_num))
    linarith
  have hlog0 : 0 ≤ Real.log (3 / trpRs E N) :=
    Real.log_nonneg ((one_le_div hrpos).2 hr3)
  obtain ⟨hL1, hLN⟩ := trp_logScale_bounds hN2
  have hX : I.h + (5 + 4 * Real.log (3 / trpRs E N)) ≤ 17 * logScale N := by
    have := trp_log_r hE.beta hN1
    have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1r
    linarith
  have hX0 : 0 ≤ I.h + (5 + 4 * Real.log (3 / trpRs E N)) := by linarith
  have hint := trp_time_bound hE I hT' χ hχ back K g CK H.kernel hC hN1 hεp hε1 H.bound hsm z z'
  have hW : 0 ≤ trpW I E := by
    unfold trpW
    exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hh0) (inv_nonneg.2 (pow_two_nonneg _)))
      (Real.rpow_nonneg (div_nonneg hεp.le hrpos.le) _)
  have hmain : Cf * CK * (I.h + (5 + 4 * Real.log (3 / trpRs E N))) ≤
      (17 * |Cf| * CK + 1) * logScale N := by
    have h1 : Cf * CK * (I.h + (5 + 4 * Real.log (3 / trpRs E N))) ≤
        |Cf| * CK * (I.h + (5 + 4 * Real.log (3 / trpRs E N))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cf) hC) hX0
    have h2 : |Cf| * CK * (I.h + (5 + 4 * Real.log (3 / trpRs E N))) ≤ |Cf| * CK * (17 * logScale N) :=
      mul_le_mul_of_nonneg_left hX (mul_nonneg (abs_nonneg _) hC)
    nlinarith [abs_nonneg Cf]
  calc trpV I E χ K back g z z'
      = I.h * ∫ t, ‖trpM I E χ K back g t z z'‖ ∂(trpNu I) := rfl
    _ ≤ I.h * ((|charge N| * (Cf * CK * ((E.ε N / trpRs E N) ^ sigmaStar * (E.ε N ^ 2)⁻¹))) *
          (I.h + (5 + 4 * Real.log (3 / trpRs E N)))) := mul_le_mul_of_nonneg_left hint hh0
    _ = trpW I E * (Cf * CK * (I.h + (5 + 4 * Real.log (3 / trpRs E N)))) := by unfold trpW; ring
    _ ≤ trpW I E * ((17 * |Cf| * CK + 1) * logScale N) := mul_le_mul_of_nonneg_left hmain hW
    _ = (17 * |Cf| * CK + 1) * logScale N ^ 1 * trpW I E := by ring

/-- **K2 (mean bound).** For every time and mark, `∫ ‖M_t(z,w)‖ dμ(w) ≤ C |q| ε^{-δ}`, `δ = 1/10000`. -/
theorem trp_meanK (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf CK : ℝ) (hC : 0 ≤ CK) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (I : Step N) (back : Bool) (K : Pos → Pos) (g : Phase → Phase → ℝ),
        TrpHyp I E T CK K g → ∀ (t : ℝ) (z : Phase),
          ∫ w, ‖trpM I E χ K back g t z w‖ ∂(RepulsiveChaos.markLaw E.f (I.from' back))
            ≤ C * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) := by
  obtain ⟨c, hc0, hcb⟩ := trpPsi_ball (α := 3 - 1 / 10000) (by norm_num) (by norm_num)
  set R := RepulsiveChaos.rhoBound Cf cf with hRdef
  set C := 2 * |Cf| * CK * |R| * c + 1 with hCdef
  have hCpos : 0 < C := by
    have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (abs_nonneg Cf)) hC) (abs_nonneg R)) hc0
    linarith
  refine ⟨C, hCpos, 1, fun E hE hT N hN hN2 I back K g hH t z => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos (by linarith) _
  have hε1 : E.ε N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [hE.beta.1])
  have hRnn : 0 ≤ R := RepulsiveChaos.rhoBound_nonneg hE.data.C_pos.le
  have hmean := trp_mean_bound hE I (by rw [hT]; exact hH.time) χ hχ back K g CK (1 / 10000) c hH.kernel
    hC (by norm_num) (by norm_num) hε hε1 hH.bound hc0 hcb t z
  have hK0 : 0 ≤ |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hε.le _)
  have h2 : 2 * Cf * CK * R * c ≤ 2 * |Cf| * CK * |R| * c := by
    have hcc : 0 ≤ 2 * CK * c := mul_nonneg (mul_nonneg two_pos.le hC) hc0
    have hm : Cf * R ≤ |Cf| * |R| := mul_le_mul (le_abs_self _) (le_abs_self _) hRnn (abs_nonneg _)
    calc 2 * Cf * CK * R * c = (2 * CK * c) * (Cf * R) := by ring
      _ ≤ (2 * CK * c) * (|Cf| * |R|) := mul_le_mul_of_nonneg_left hm hcc
      _ = 2 * |Cf| * CK * |R| * c := by ring
  calc ∫ w, ‖trpM I E χ K back g t z w‖ ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      ≤ (|charge N| * (2 * Cf) * (CK * (E.ε N) ^ (-(1 / 10000 : ℝ)))) * (R * c) := hmean
    _ = (|charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * (2 * Cf * CK * R * c) := by ring
    _ ≤ (|charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * C := mul_le_mul_of_nonneg_left (by linarith) hK0
    _ = C * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) := by ring

/-- Single-source row bound (helper for K5b). -/
lemma trp_row_single {N : ℕ} (Kout : Pos → Pos) (f : ℝ → Phase → ℝ) (u B Cf : ℝ) (hB : 0 ≤ B) (hCf : 0 ≤ Cf)
    (hK : ∀ x, ‖Kout x‖ ≤ B) (hEb : ∀ x, ‖E f u x‖ ≤ Cf) (hN : 2 ≤ N) (X : Config N) (k i : Fin N) :
    ‖outRow Kout f u X {k} i‖ ≤ (N : ℝ)⁻¹ * B + ((N : ℝ) - 1)⁻¹ * Cf := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  by_cases hki : k = i
  · subst hki
    simp only [outRow, Finset.erase_singleton, Finset.sum_empty, norm_zero]
    exact add_nonneg (mul_nonneg hN0 hB) (mul_nonneg hN1 hCf)
  · have hE' : ({k} : Finset (Fin N)).erase i = {k} :=
      Finset.erase_eq_of_notMem (by rw [Finset.mem_singleton]; exact fun h => hki h.symm)
    unfold outRow
    rw [hE', Finset.sum_singleton]
    refine (norm_sub_le _ _).trans ?_
    have hc : ‖charge N‖ = (N : ℝ)⁻¹ := by
      rw [Real.norm_eq_abs, charge, abs_of_nonneg hN0]
    have hc2 : ‖((N : ℝ) - 1)⁻¹‖ = ((N : ℝ) - 1)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonneg hN1]
    rw [norm_smul, norm_smul, hc, hc2]
    exact add_le_add (mul_le_mul_of_nonneg_left (hK _) hN0) (mul_le_mul_of_nonneg_left (hEb _) hN1)

/-- `d♭ > 0` for `N ≥ 2`. -/
lemma trp_dFlat_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Step.dFlat N := by
  unfold Step.dFlat
  exact mul_pos (prc_powScale_pos _ (by omega)) (prc_powScale_pos _ (by omega))

/-- `d♭ ≤ 1` for `N ≥ 2`. -/
lemma trp_dFlat_le_one {N : ℕ} (hN : 2 ≤ N) : Step.dFlat N ≤ 1 := by
  have h1 : Step.dFlat N ≤ scd N := prc_dFlat_le_scd (by omega)
  have h2 : scd N ≤ 1 := prc_powScale_le_one (j := -370559) (by omega) (by norm_num)
  linarith

/-- Two points of a segment are within the length of the segment. -/
lemma trp_abs_uIcc {a b u v : ℝ} (hu : u ∈ uIcc a b) (hv : v ∈ uIcc a b) : |u - v| ≤ |b - a| := by
  refine abs_le.mpr ⟨?_, ?_⟩ <;>
    rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases Set.mem_uIcc.mp hv with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases abs_cases (b - a) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith

/-- The weight `(τ - u)/h` of the impulse is at most one on the step. -/
lemma trp_weight_le {a b τ x h : ℝ} (hτ : τ ∈ uIcc a b) (hx : x ∈ uIcc a b) (hlen : |b - a| ≤ h) :
    ‖(τ - x) / h‖ ≤ 1 := by
  have hh0 : 0 ≤ h := (abs_nonneg _).trans hlen
  rcases hh0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, norm_zero]; norm_num
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_one hpos]
    exact (trp_abs_uIcc hτ hx).trans hlen

/-- The row of a source list is the sum of the single-source rows. -/
lemma trp_row_split {N : ℕ} (Kout : Pos → Pos) (f : ℝ → Phase → ℝ) (u : ℝ) (X : Config N)
    (S : Finset (Fin N)) (i : Fin N) :
    outRow Kout f u X S i = ∑ k ∈ S.erase i, outRow Kout f u X {k} i := by
  unfold outRow
  refine Finset.sum_congr rfl fun k hk => ?_
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  rw [Finset.erase_eq_of_notMem (by rw [Finset.mem_singleton]; exact fun h => hki h.symm),
    Finset.sum_singleton]

/-- The single-source position integrand is interval integrable (helper for K5a). -/
lemma trp_intble {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N)
    (ht : I.InTime E.T) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (hN2 : 2 ≤ N) (hε : 0 < E.ε N)
    (k i : Fin N) (Z : Config N) (t : ℝ) :
    IntervalIntegrable (fun u => ((ro_cl (I.from' back) (I.to' back) t - u) / I.h) •
      priceExtRow I E χ (Step.dFlat N) back {k} Z u i) volume (I.from' back)
      (ro_cl (I.from' back) (I.to' back) t) := by
  have hd : 0 < Step.dFlat N := trp_dFlat_pos hN2
  obtain ⟨hfa, hfb, -, hlen⟩ := price_step_ends ht back
  have hpad : uIcc (I.from' back) (I.to' back) ⊆ paddedWindow E.T pad := fun x hx => by
    have hx' := Set.uIcc_subset_Icc hfa hfb hx
    exact ⟨by linarith [hE.data.pad_pos, hx'.1], by linarith [hE.data.pad_pos, hx'.2]⟩
  have hEb : ∀ w ∈ uIcc (I.from' back) (I.to' back), ∀ y : Pos, ‖RepulsiveChaos.E E.f w y‖ ≤ Cf :=
    fun w hw y => ro_E_bound hE.data (hpad hw) y
  have hCf : 0 ≤ Cf := (norm_nonneg _).trans (hEb _ left_mem_uIcc 0)
  have hrow : ∀ x ∈ uIcc (I.from' back) (I.to' back), ‖priceExtRow I E χ (Step.dFlat N) back {k} Z x i‖ ≤
      (N : ℝ)⁻¹ * (16 / Step.dFlat N ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf := fun x hx =>
    trp_row_single (outForce χ E.ζ (E.ε N) (Step.dFlat N)) E.f (ro_cl (I.from' back) (I.to' back) x)
      (16 / Step.dFlat N ^ 2) Cf (by positivity) hCf (fun y => (xt_out_le hχ hE.cut hε hd y).2)
      (hEb _ (ro_mem_uIcc _ _ x)) hN2 (fun j => I.path E back (ro_cl (I.from' back) (I.to' back) x) (Z j)) k i
  have hmeas : Measurable (fun u => ((ro_cl (I.from' back) (I.to' back) t - u) / I.h) •
      priceExtRow I E χ (Step.dFlat N) back {k} Z u i) := by
    have hZ : Measurable (fun u : ℝ => (Z, u)) := Measurable.prodMk measurable_const measurable_id
    have hY := (price_ext_row_meas I E hE ht χ hχ (Step.dFlat N) hd hε back {k} i).comp hZ
    exact ((measurable_const.sub measurable_id).div_const _).smul hY
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := (N : ℝ)⁻¹ * (16 / Step.dFlat N ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf)
    ?_ hmeas.aestronglyMeasurable ?_
  · exact measure_Ioc_lt_top.ne
  · refine ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => ?_
    have hxI := Set.uIcc_subset_uIcc (left_mem_uIcc (a := I.from' back) (b := I.to' back))
      (ro_mem_uIcc (I.from' back) (I.to' back) t) (Set.uIoc_subset_uIcc hx)
    rw [norm_smul]
    exact (mul_le_mul (trp_weight_le (ro_mem_uIcc _ _ t) hxI hlen) (hrow x hxI) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)

/-- **K5a (additivity).** The position impulse of a list of sources is the sum of the single-source impulses. -/
theorem trp_add {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (hN : 2 ≤ N) (hbig : 32 + 2 * Cf ≤ (N : ℝ))
    (hR : 0 < Step.dFlat N) (hRN : (N : ℝ)⁻¹ ≤ Step.dFlat N) (he : 0 < E.ε N) (hh : 0 < I.h)
    (S : Finset (Fin N)) (Z : Config N) (t : ℝ) (i : Fin N) :
    trpP I E χ back S Z t i = ∑ k ∈ S.erase i, trpP I E χ back {k} Z t i := by
  have hε := he
  unfold trpP impulseVec
  dsimp only
  have hsum := intervalIntegral.integral_finsetSum (μ := volume) (s := S.erase i)
    (f := fun k u => ((ro_cl (I.from' back) (I.to' back) t - u) / I.h) •
      priceExtRow I E χ (Step.dFlat N) back {k} Z u i)
    (fun k _ => trp_intble hE I ht χ hχ back (by omega) he k i Z t)
  refine Eq.trans ?_ hsum
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  rw [← Finset.smul_sum]
  congr 1
  simp only [priceExtRow]
  exact trp_row_split _ _ _ _ _ _

/-- **K5b (single source).** `‖trpP {k}‖ ≤ C h |q| / d♭²`, uniformly in the sources, the marks and the time. -/
theorem trp_one (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (I : Step N) (back : Bool), I.InTime T →
        ∀ (k i : Fin N) (Z : Config N) (t : ℝ),
          ‖trpP I E χ back {k} Z t i‖ ≤ C * I.h * |charge N| / (Step.dFlat N) ^ 2 := by
  refine ⟨16 + 2 * |Cf| + 1, by positivity, 2, ?_⟩
  intro E hE hT N hN hN2 I back ht k i Z t
  have ht' : I.InTime E.T := hT ▸ ht
  obtain ⟨hfa, hfb, -, hlen⟩ := price_step_ends ht' back
  have hpad : uIcc (I.from' back) (I.to' back) ⊆ paddedWindow E.T pad := fun x hx => by
    have hx' := Set.uIcc_subset_Icc hfa hfb hx
    exact ⟨by linarith [hE.data.pad_pos, hx'.1], by linarith [hE.data.pad_pos, hx'.2]⟩
  have hε : 0 < E.ε N := by
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hd : 0 < Step.dFlat N := trp_dFlat_pos hN2
  have hd1 : Step.dFlat N ^ 2 ≤ 1 := by nlinarith [trp_dFlat_le_one hN2]
  have hEb : ∀ w ∈ uIcc (I.from' back) (I.to' back), ∀ y : Pos, ‖RepulsiveChaos.E E.f w y‖ ≤ Cf :=
    fun w hw y => ro_E_bound hE.data (hpad hw) y
  have hCf : 0 ≤ Cf := (norm_nonneg _).trans (hEb _ left_mem_uIcc 0)
  have hrow : ∀ x ∈ uIcc (I.from' back) (I.to' back), ‖priceExtRow I E χ (Step.dFlat N) back {k} Z x i‖ ≤
      (N : ℝ)⁻¹ * (16 / Step.dFlat N ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf := fun x hx =>
    trp_row_single (outForce χ E.ζ (E.ε N) (Step.dFlat N)) E.f (ro_cl (I.from' back) (I.to' back) x)
      (16 / Step.dFlat N ^ 2) Cf (by positivity) hCf (fun y => (xt_out_le hχ hE.cut hε hd y).2)
      (hEb _ (ro_mem_uIcc _ _ x)) hN2 (fun j => I.path E back (ro_cl (I.from' back) (I.to' back) x) (Z j)) k i
  have hint : ‖∫ u in (I.from' back)..(ro_cl (I.from' back) (I.to' back) t),
      ((ro_cl (I.from' back) (I.to' back) t - u) / I.h) • priceExtRow I E χ (Step.dFlat N) back {k} Z u i‖ ≤
      ((N : ℝ)⁻¹ * (16 / Step.dFlat N ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf) * |ro_cl (I.from' back) (I.to' back) t - I.from' back| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hxI := Set.uIcc_subset_uIcc (left_mem_uIcc (a := I.from' back) (b := I.to' back))
      (ro_mem_uIcc (I.from' back) (I.to' back) t) (Set.uIoc_subset_uIcc hx)
    have hw : ‖(ro_cl (I.from' back) (I.to' back) t - x) / I.h‖ ≤ 1 := by
      have hh0 : 0 ≤ I.h := (abs_nonneg _).trans hlen
      rcases hh0.eq_or_lt with h0 | hpos
      · rw [← h0, div_zero, norm_zero]; norm_num
      · rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_one hpos]
        exact (trp_abs_uIcc (ro_mem_uIcc _ _ t) hxI).trans hlen
    rw [norm_smul]
    exact (mul_le_mul hw (hrow x hxI) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hab : |ro_cl (I.from' back) (I.to' back) t - I.from' back| ≤ I.h :=
    (trp_abs_uIcc (ro_mem_uIcc _ _ t) (left_mem_uIcc)).trans hlen
  unfold trpP impulseVec
  dsimp only
  refine hint.trans ?_
  have hq0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hNinv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNne
  have hN1 : ((N : ℝ) - 1)⁻¹ ≤ 2 * (N : ℝ)⁻¹ := by
    have hpos : 0 < (N : ℝ) - 1 := by linarith
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hN2') hq0]
  have hD : 0 < Step.dFlat N ^ 2 := pow_pos hd 2
  have hC0 : (0 : ℝ) ≤ 2 * |Cf| + 1 := by positivity
  have h1 : ((N : ℝ) - 1)⁻¹ * Cf ≤ 2 * (N : ℝ)⁻¹ * Cf :=
    mul_le_mul_of_nonneg_right hN1 hCf
  have h2 : 2 * (N : ℝ)⁻¹ * Cf ≤ (2 * |Cf| + 1) * (N : ℝ)⁻¹ / Step.dFlat N ^ 2 := by
    rw [le_div_iff₀ hD]
    have hA : 0 ≤ 2 * (N : ℝ)⁻¹ * Cf := mul_nonneg (by positivity) hCf
    have hB : 2 * (N : ℝ)⁻¹ * Cf * Step.dFlat N ^ 2 ≤ 2 * (N : ℝ)⁻¹ * Cf :=
      mul_le_of_le_one_right hA hd1
    rw [abs_of_nonneg hCf]
    nlinarith
  have hMle : (N : ℝ)⁻¹ * (16 / Step.dFlat N ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf ≤
      (16 + 2 * |Cf| + 1) * |charge N| / Step.dFlat N ^ 2 := by
    have hc : |charge N| = (N : ℝ)⁻¹ := by rw [charge, abs_of_nonneg hq0]
    rw [hc]
    have h3 : (16 + 2 * |Cf| + 1) * (N : ℝ)⁻¹ / Step.dFlat N ^ 2 =
        (N : ℝ)⁻¹ * (16 / Step.dFlat N ^ 2) + (2 * |Cf| + 1) * (N : ℝ)⁻¹ / Step.dFlat N ^ 2 := by
      ring
    linarith
  have hM0 : 0 ≤ (N : ℝ)⁻¹ * (16 / Step.dFlat N ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf :=
    add_nonneg (mul_nonneg hq0 (by positivity)) (mul_nonneg (inv_nonneg.mpr (by linarith)) hCf)
  have hh0 : 0 ≤ I.h := (abs_nonneg _).trans hlen
  calc _ ≤ ((N : ℝ)⁻¹ * (16 / Step.dFlat N ^ 2) + ((N : ℝ) - 1)⁻¹ * Cf) * I.h :=
        mul_le_mul_of_nonneg_left (hab) hM0
    _ ≤ ((16 + 2 * |Cf| + 1) * |charge N| / Step.dFlat N ^ 2) * I.h :=
        mul_le_mul_of_nonneg_right hMle hh0
    _ = (16 + 2 * |Cf| + 1) * I.h * |charge N| / Step.dFlat N ^ 2 := by ring

end ChaosF.Proofs
