module

public import ChaosF.Section4.Proofs.SttDefs
public import ChaosF.Section4.Proofs.SttFd
public import ChaosF.Section4.Proofs.SttA
public import ChaosF.Section4.Proofs.PrcDeg
public import ChaosF.Section4.Proofs.RatioDwell
public import ChaosF.Section4.Proofs.PackingRow

/-! # `signed_to_triple`, P7 (fifth part): the two far sums from the cells -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Classical
open ChaosF ChaosF.S4

variable {N : ℕ} {E : Env} {I : Step N} {back : Bool} {pad Cf cf : ℝ}

/-- The dwell bounds of all pairs of slow marks. -/
def stt_Dwell (E : Env) (I : Step N) (back : Bool) : Prop :=
  ∀ z z' : Phase, ‖z.2‖ ≤ logScale N ^ 2 → ‖z'.2‖ ≤ logScale N ^ 2 →
    (∫ v in Icc I.a I.b, charge N / (ratioRho I E back z z' v) ^ 2) ≤ 16 * I.pb E back z z' ∧
    ∀ t ∈ Icc I.a I.b, (∫ v in Icc I.a I.b, |t - v| * (charge N / (ratioRho I E back z z' v) ^ 2)) ≤
      112 * logScale N * ratioRho I E back z z' t * I.pb E back z z' / I.pu E back z z'

lemma stt_pr_le_rho (z z' : Phase) {t : ℝ} (ht : t ∈ Icc I.a I.b) : I.pr E back z z' ≤ ratioRho I E back z z' t := by
  unfold Step.pr ratioRho
  refine csInf_le ⟨E.ε N, ?_⟩ (mem_image_of_mem _ ht)
  rintro _ ⟨u, _, rfl⟩
  exact le_max_left _ _

/-- On a far pair the three truncated distances agree. -/
lemma stt_far_rho {z z' : Phase} (hε : E.ε N ≤ dPlus I.h N) (hfar : ¬ I.near E back z z') {t : ℝ} (ht : t ∈ Icc I.a I.b) :
    I.pr E back z z' ≤ ‖(I.path E back t z).1 - (I.path E back t z').1‖ ∧
      max (dPlus I.h N) ‖(I.path E back t z).1 - (I.path E back t z').1‖ = ratioRho I E back z z' t := by
  have hf : dPlus I.h N < I.pr E back z z' := not_le.1 hfar
  have h1 := stt_pr_le_rho (E := E) (back := back) z z' ht
  unfold ratioRho at h1 ⊢
  set d := ‖(I.path E back t z).1 - (I.path E back t z').1‖
  have h2 : I.pr E back z z' ≤ d := by
    rcases le_max_iff.1 h1 with h | h
    · linarith
    · exact h
  exact ⟨h2, by rw [max_eq_right (show dPlus I.h N ≤ d by linarith), max_eq_right (show E.ε N ≤ d by linarith)]⟩

/-- The three bounds of the kernels of a far pair. -/
theorem stt_far_bounds (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : 0 < I.h) (hN : 2 ≤ N)
    (hε : E.ε N ≤ dPlus I.h N) (hdw : stt_Dwell E I back) {z z' : Phase} (hz : ‖z.2‖ ≤ logScale N ^ 2)
    (hz' : ‖z'.2‖ ≤ logScale N ^ 2) (hfar : ¬ I.near E back z z') :
    stt_J I E back z z' ≤ 1792 * logScale N * (I.pb E back z z' ^ 2 / I.pu E back z z') ∧
    stt_J I E back z z' ≤ charge N ^ 2 * I.h ^ 3 / I.pr E back z z' ^ 5 ∧
    I.Bker E back (dPlus I.h N) z z' ≤ charge N / I.pr E back z z' ^ 3 ∧
    I.Bker E back (dPlus I.h N) z z' ≤ 16 * I.pb E back z z' / (I.h * I.pr E back z z') := by
  have hL := prc_logScale_ge_one hN
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 ≤ charge N := inv_nonneg.2 hn.le
  have hε0 : 0 < E.ε N := by unfold Env.ε coreRadius; exact Real.rpow_pos_of_pos hn _
  obtain ⟨d1, d2⟩ := hdw z z' hz hz'
  set r := I.pr E back z z' with hrd
  set b := I.pb E back z z' with hbd
  set u := I.pu E back z z' with hud
  have hr : 0 < r := lt_trans (lt_of_lt_of_le hε0 hε) (not_le.1 hfar)
  have hu : 0 < u := lt_of_lt_of_le (div_pos hr hh) (le_max_right _ _)
  have hb : 0 ≤ b := div_nonneg hq (mul_nonneg hr.le hu.le)
  set ρ := ratioRho I E back z z' with hρd
  have hρr (t : ℝ) (htm : t ∈ Icc I.a I.b) : r ≤ ρ t := stt_pr_le_rho z z' htm
  have hρ0 (t : ℝ) : 0 < ρ t := lt_of_lt_of_le hε0 (le_max_left _ _)
  have hρc : ContinuousOn ρ (Icc I.a I.b) := by
    have h1 := (ratio_path_cont I E hE ht back z).fst
    have h2 := (ratio_path_cont I E hE ht back z').fst
    exact continuousOn_const.sup (h1.sub h2).norm
  have hinvc (k : ℕ) : ContinuousOn (fun t => (ρ t ^ k)⁻¹) (Icc I.a I.b) :=
    (hρc.pow k).inv₀ fun t _ => pow_ne_zero _ (hρ0 t).ne'
  have hIoc : ∀ f : ℝ → ℝ, (∫ t in I.a..I.b, f t) = ∫ t in Icc I.a I.b, f t := fun f => by
    rw [intervalIntegral.integral_of_le ht.order, integral_Icc_eq_integral_Ioc]
  have hlen : (volume.restrict (Icc I.a I.b)).real univ ≤ I.h := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le ht.order]; exact ht.length
  set G := fun t => ∫ v in Icc I.a I.b, |t - v| * (ρ v ^ 2)⁻¹ with hGd
  have hG0 (t : ℝ) : 0 ≤ G t := integral_nonneg fun v => mul_nonneg (abs_nonneg _) (inv_nonneg.2 (sq_nonneg _))
  have hJ : stt_J I E back z z' = charge N ^ 2 * ∫ t in Icc I.a I.b, (ρ t ^ 3)⁻¹ * G t := by
    unfold stt_J
    rw [hIoc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun t htm => ?_
    rw [(stt_far_rho hε hfar htm).2, hIoc]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun v hvm => by
      simp only [(stt_far_rho hε hfar hvm).2, ← hρd]
  have hmono (f g : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t) (hg : ContinuousOn g (Icc I.a I.b)) (hfg : ∀ t ∈ Icc I.a I.b, f t ≤ g t) :
      (∫ t in Icc I.a I.b, f t) ≤ ∫ t in Icc I.a I.b, g t :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall hf) (hg.integrableOn_Icc) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t htm using hfg t htm)
  have hJ0 (t : ℝ) : 0 ≤ (ρ t ^ 3)⁻¹ * G t := mul_nonneg (inv_nonneg.2 (pow_nonneg (hρ0 t).le _)) (hG0 t)
  have hqG (t : ℝ) : charge N * G t = ∫ v in Icc I.a I.b, |t - v| * (charge N / ρ v ^ 2) := by
    rw [hGd, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => by simp only [div_eq_mul_inv]; ring)
  have hq2 : (∫ t in Icc I.a I.b, charge N * (ρ t ^ 2)⁻¹) ≤ 16 * b := by
    simpa only [div_eq_mul_inv] using d1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hJ, pow_two (charge N), mul_assoc, ← integral_const_mul]
    have h1 : (∫ t in Icc I.a I.b, charge N * ((ρ t ^ 3)⁻¹ * G t)) ≤
        ∫ t in Icc I.a I.b, 112 * logScale N * b / u * (ρ t ^ 2)⁻¹ := by
      refine hmono _ _ (fun t => mul_nonneg hq (hJ0 t)) (continuousOn_const.mul (hinvc 2)) fun t htm => ?_
      have h2 : charge N * G t ≤ 112 * logScale N * ρ t * b / u := (hqG t).trans_le (d2 t htm)
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (pow_nonneg (hρ0 t).le 3))
      refine le_trans (le_of_eq (by ring)) (h3.trans_eq ?_)
      field_simp [(hρ0 t).ne']
    refine (mul_le_mul_of_nonneg_left h1 hq).trans ?_
    have e : charge N * ∫ t in Icc I.a I.b, 112 * logScale N * b / u * (ρ t ^ 2)⁻¹ =
        112 * logScale N * b / u * ∫ t in Icc I.a I.b, charge N * (ρ t ^ 2)⁻¹ := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun v => by ring)
    rw [e]
    refine (mul_le_mul_of_nonneg_left hq2 (div_nonneg (mul_nonneg (by linarith) hb) hu.le)).trans_eq (by ring)
  · have hGb (t : ℝ) (htm : t ∈ Icc I.a I.b) : G t ≤ I.h * (r ^ 2)⁻¹ * I.h := by
      have h1 : G t ≤ ∫ _v in Icc I.a I.b, I.h * (r ^ 2)⁻¹ := by
        refine hmono _ _ (fun v => mul_nonneg (abs_nonneg _) (inv_nonneg.2 (sq_nonneg _))) continuousOn_const fun v hvm => ?_
        refine mul_le_mul ?_ (inv_anti₀ (pow_pos hr 2) (pow_le_pow_left₀ hr.le (hρr v hvm) 2))
          (inv_nonneg.2 (sq_nonneg _)) hh.le
        have := ht.length
        rw [abs_le]; constructor <;> linarith [htm.1, htm.2, hvm.1, hvm.2]
      rw [setIntegral_const, smul_eq_mul, ← measureReal_restrict_apply_univ] at h1
      refine h1.trans ((mul_le_mul_of_nonneg_right hlen (mul_nonneg hh.le (inv_nonneg.2 (sq_nonneg _)))).trans_eq (by ring))
    have h1 : (∫ t in Icc I.a I.b, (ρ t ^ 3)⁻¹ * G t) ≤ ∫ _t in Icc I.a I.b, (r ^ 3)⁻¹ * (I.h * (r ^ 2)⁻¹ * I.h) := by
      refine hmono _ _ hJ0 continuousOn_const fun t htm => ?_
      exact mul_le_mul (inv_anti₀ (pow_pos hr 3) (pow_le_pow_left₀ hr.le (hρr t htm) 3)) (hGb t htm) (hG0 t)
        (inv_nonneg.2 (pow_nonneg hr.le _))
    rw [setIntegral_const, smul_eq_mul, ← measureReal_restrict_apply_univ] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hlen (mul_nonneg (inv_nonneg.2 (pow_nonneg hr.le 3))
      (mul_nonneg (mul_nonneg hh.le (inv_nonneg.2 (sq_nonneg _))) hh.le)))
    rw [hJ]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
    field_simp
  all_goals
    have hB : I.Bker E back (dPlus I.h N) z z' = charge N / I.h * ∫ t in Icc I.a I.b, (ρ t ^ 3)⁻¹ := by
      unfold Step.Bker
      rw [hIoc]
      congr 1
      exact setIntegral_congr_fun measurableSet_Icc fun t htm => by
        simp only [(stt_far_rho hε hfar htm).2, ← hρd]
  · have h1 : (∫ t in Icc I.a I.b, (ρ t ^ 3)⁻¹) ≤ ∫ _t in Icc I.a I.b, (r ^ 3)⁻¹ :=
      hmono _ _ (fun t => inv_nonneg.2 (pow_nonneg (hρ0 t).le _)) continuousOn_const fun t htm =>
        inv_anti₀ (pow_pos hr 3) (pow_le_pow_left₀ hr.le (hρr t htm) 3)
    rw [setIntegral_const, smul_eq_mul, ← measureReal_restrict_apply_univ] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hlen (inv_nonneg.2 (pow_nonneg hr.le 3)))
    rw [hB]
    refine (mul_le_mul_of_nonneg_left h2 (div_nonneg hq hh.le)).trans_eq ?_
    field_simp
  · have h1 : (∫ t in Icc I.a I.b, (ρ t ^ 3)⁻¹) ≤ ∫ t in Icc I.a I.b, r⁻¹ * (ρ t ^ 2)⁻¹ := by
      refine hmono _ _ (fun t => inv_nonneg.2 (pow_nonneg (hρ0 t).le _)) (continuousOn_const.mul (hinvc 2)) fun t htm => ?_
      rw [pow_succ', mul_inv]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hr (hρr t htm)) (inv_nonneg.2 (sq_nonneg _))
    rw [integral_const_mul] at h1
    have e : charge N / I.h * (r⁻¹ * ∫ t in Icc I.a I.b, (ρ t ^ 2)⁻¹) =
        (I.h * r)⁻¹ * ∫ t in Icc I.a I.b, charge N * (ρ t ^ 2)⁻¹ := by
      rw [integral_const_mul (charge N), mul_inv]; ring
    rw [hB]
    refine (mul_le_mul_of_nonneg_left h1 (div_nonneg hq hh.le)).trans ?_
    rw [e]
    refine (mul_le_mul_of_nonneg_left hq2 (inv_nonneg.2 (mul_nonneg hh.le hr.le))).trans_eq (by ring)

/-- The distance of the initial positions of a slow pair with `pr ≥ h`. -/
theorem stt_initial_dist (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : 0 < I.h) (hN : 2 ≤ N) (hCh : Cf * I.h ≤ 1)
    {z z' : Phase} (hz : ‖z.2‖ ≤ logScale N ^ 2) (hz' : ‖z'.2‖ ≤ logScale N ^ 2) (hL : 1 ≤ logScale N)
    (hfar : I.h < I.pr E back z z') : ‖z'.1 - z.1‖ ≤ 6 * logScale N ^ 2 * I.pr E back z z' := by
  set r := I.pr E back z z' with hrd
  have hr : 0 < r := hh.trans hfar
  have hne : ((fun u => max (E.ε N) ‖(I.path E back u z).1 - (I.path E back u z').1‖) '' Icc I.a I.b).Nonempty :=
    (Set.nonempty_Icc.2 ht.order).image _
  obtain ⟨_, ⟨t, htm, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf _ < r + I.h by
    change r < r + I.h; linarith)
  have hd : ‖(I.path E back t z).1 - (I.path E back t z').1‖ < r + I.h := lt_of_le_of_lt (le_max_right _ _) hlt
  set s := I.from' back with hsd
  have hs : s ∈ Icc I.a I.b := stt_from_mem I ht back
  have e1 := prc_flow_err hE.data hE.flow ht.start ht.order ht.stop ht.length hh.le hs z t htm
  have e2 := prc_flow_err hE.data hE.flow ht.start ht.order ht.stop ht.length hh.le hs z' t htm
  have hts : |t - s| ≤ I.h := by
    have := ht.length
    rw [abs_le]; constructor <;> linarith [htm.1, htm.2, hs.1, hs.2]
  have hv : ‖(t - s) • (z.2 - z'.2)‖ ≤ I.h * (2 * logScale N ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hts ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) hh.le
  have hid : z'.1 - z.1 = -(((I.path E back t z).1 - (I.path E back t z').1) -
      (((I.path E back t z).1 - (z.1 + (t - s) • z.2)) - ((I.path E back t z').1 - (z'.1 + (t - s) • z'.2))) -
      (t - s) • (z.2 - z'.2)) := by
    rw [smul_sub]; abel
  rw [hid, norm_neg]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))) le_rfl).trans ?_
  have e1' : ‖(I.path E back t z).1 - (z.1 + (t - s) • z.2)‖ ≤ Cf * I.h * I.h := e1
  have e2' : ‖(I.path E back t z').1 - (z'.1 + (t - s) • z'.2)‖ ≤ Cf * I.h * I.h := e2
  have hC := mul_le_mul_of_nonneg_right hCh hh.le
  have hL2 : 1 ≤ logScale N ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hL2 hh.le
  have h2 := mul_le_mul_of_nonneg_left hfar.le (show (0:ℝ) ≤ 5 * logScale N ^ 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hL2 hr.le
  nlinarith

/-- **The row of the pairs which stay at distance above `h`**, from the ball occupancy of the contact list. -/
theorem stt_far_row {Cp : ℝ} (hCp : 0 < Cp)
    (hpack : ∀ (N : ℕ), 1 ≤ N → ∀ (X : Fin N → Pos) (S : Finset (Fin N)) (d M : ℝ), 0 < d → 1 ≤ M →
      (∀ x : Pos, ((S.filter fun j => ‖X j - x‖ ≤ d).card : ℝ) ≤ M) → ∀ x : Pos,
        ∑ j ∈ S, (max d ‖x - X j‖ ^ 3)⁻¹ ≤ Cp * M * Real.log (2 * N) / d ^ 3) (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : 0 < I.h) (hN : 2 ≤ N) (hCh : Cf * I.h ≤ 1)
    (hD : scD N ≤ I.h) (X : Fin N → Phase) (S₀ : Finset (Fin N)) (hsl : ∀ i ∈ S₀, ‖(X i).2‖ ≤ logScale N ^ 2)
    (hL : 1 ≤ logScale N) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hball : ∀ x : Pos, ((S₀.filter fun j => ‖(X j).1 - x‖ ≤ scD N).card : ℝ) ≤ Λ)
    {i : Fin N} (hi : i ∈ S₀) (T : Finset (Fin N)) (hT : T ⊆ S₀) :
    ∑ j ∈ T.filter (fun j => I.h < I.pr E back (X i) (X j)), charge N / I.pr E back (X i) (X j) ^ 3
      ≤ 216 * Cp * Λ * logScale N ^ 7 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 ≤ charge N := inv_nonneg.2 hn.le
  have hD0 : 0 < scD N := by unfold scD; exact Real.rpow_pos_of_pos hn _
  have hD3 : scD N ^ 3 = charge N := by
    change _ = (N : ℝ)⁻¹
    unfold scD
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le,
      show (-(1/3) : ℝ) * ((3:ℕ):ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hrow' : ∀ x : Pos, ∑ j ∈ S₀, (max (scD N) ‖x - (X j).1‖ ^ 3)⁻¹ ≤ Cp * Λ * Real.log (2 * N) / scD N ^ 3 :=
    fun x => hpack N (by omega) (fun j => (X j).1) S₀ (scD N) Λ hD0 hΛ hball x
  have hL2 : 1 ≤ logScale N ^ 2 := by nlinarith
  have hterm (j : Fin N) (hj : j ∈ T.filter fun j => I.h < I.pr E back (X i) (X j)) :
      charge N / I.pr E back (X i) (X j) ^ 3 ≤
        charge N * (216 * logScale N ^ 6) * (max (scD N) ‖(X i).1 - (X j).1‖ ^ 3)⁻¹ := by
    obtain ⟨hjT, hfar⟩ := mem_filter.1 hj
    have hr : 0 < I.pr E back (X i) (X j) := hh.trans hfar
    have h1 := stt_initial_dist hE ht hh hN hCh (hsl i hi) (hsl j (hT hjT)) hL hfar
    rw [norm_sub_rev] at h1
    have h2 : max (scD N) ‖(X i).1 - (X j).1‖ ≤ 6 * logScale N ^ 2 * I.pr E back (X i) (X j) :=
      max_le (hD.trans (hfar.le.trans (le_mul_of_one_le_left hr.le (by linarith)))) h1
    have hm : 0 < max (scD N) ‖(X i).1 - (X j).1‖ := lt_of_lt_of_le hD0 (le_max_left _ _)
    have h3 := pow_le_pow_left₀ hm.le h2 3
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hr 3) (pow_pos hm 3)]
    refine (mul_le_mul_of_nonneg_left h3 hq).trans_eq (by ring)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have h1 : ∑ j ∈ T.filter (fun j => I.h < I.pr E back (X i) (X j)), (max (scD N) ‖(X i).1 - (X j).1‖ ^ 3)⁻¹ ≤
      ∑ j ∈ S₀, (max (scD N) ‖(X i).1 - (X j).1‖ ^ 3)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hT) fun j _ _ =>
      inv_nonneg.2 (pow_nonneg (hD0.le.trans (le_max_left _ _)) _)
  refine (mul_le_mul_of_nonneg_left (h1.trans (hrow' (X i).1)) (mul_nonneg hq (by positivity))).trans ?_
  rw [hD3]
  have hq0 : 0 < charge N := inv_pos.2 hn
  refine le_of_eq ?_
  rw [show Real.log (2 * N) = logScale N from rfl]
  field_simp

/-- **The two far sums** from the cells. -/
theorem stt_far_of_cells (hE : E.Good pad Cf cf) (ht : I.InTime E.T) {X : Config N} {S : Finset (Fin N)} {C K Rw : ℝ} {m : ℕ}
    (h : stt_Cells E I back X S C K m) (hε : E.ε N ≤ dPlus I.h N) (hdp : dPlus I.h N ≤ I.h) (hdw : stt_Dwell E I back)
    (hRw : 0 ≤ Rw) (hrow : ∀ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => I.h < I.pr E back (X i) (X j)),
      charge N / I.pr E back (X i) (X j) ^ 3 ≤ Rw) {Λ : ℝ}
    (hΛ1 : Rw + 1792 * logScale N * (16 * logScale N ^ 2 * (64 * stt_Cn N C K m * logScale N ^ 2)) ≤ Λ)
    (hΛ2 : Rw * (16 * logScale N ^ 2 * (32 * stt_Cn N C K m * logScale N ^ 6)) +
      16 * (256 * logScale N ^ 4 * (2048 * stt_Ct N C K m * logScale N ^ 12)) ≤ Λ) :
    stt_FarPrices I E back Λ S X := by
  have hL := prc_logScale_ge_one h.hs.two_le
  have hh := h.hs.h_pos
  have hN := h.hs.two_le
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 ≤ charge N := inv_nonneg.2 hn.le
  have hNq := stt_charge_N h
  have hd0 : 0 ≤ Step.dFlat N := by unfold Step.dFlat scd powScale; positivity
  have hb0 (i j : Fin N) (hi : i ∈ S) (hj : j ∈ S) (hp : I.pr E back (X i) (X j) ≤ I.h) :
      0 ≤ I.pb E back (X i) (X j) ∧ 0 < I.pr E back (X i) (X j) ∧ 0 ≤ I.pu E back (X i) (X j) := by
    obtain ⟨p1, p2⟩ := stt_adm_pos h (stt_adm h hi hj hp)
    exact ⟨div_nonneg hq (mul_nonneg p1.le p2.le), p1, p2.le⟩
  have hfar (i j : Fin N) (hi : i ∈ S) (hj : j ∈ S) (hf : ¬ I.near E back (X i) (X j)) :=
    stt_far_bounds hE ht hh hN hε hdw (h.slow i hi) (h.slow j hj) hf
  -- sums over the sets of pairs
  have hQ (d : ℝ) (f : Fin N → Fin N → ℝ) : ∑ x ∈ stt_Q E I back X S d, f x.1 x.2 =
      ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => I.pr E back (X i) (X j) ≤ d), f i j := by
    unfold stt_Q
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter]
    exact sum_congr (by ext j; simp only [mem_filter, mem_erase, ne_eq]; tauto) fun _ _ => rfl
  have hQ0 (i : Fin N) (hi : i ∈ S) (d : ℝ) (hd : d ≤ I.h) :
      0 ≤ ∑ k ∈ (S.erase i).filter (fun k => I.pr E back (X i) (X k) ≤ d), I.pb E back (X i) (X k) := by
    refine sum_nonneg fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
    exact (hb0 i k hi (mem_of_mem_erase hk1) (hk2.trans hd)).1
  refine ⟨?_, ?_⟩
  · set w := fun i j => I.pb E back (X i) (X j) ^ 2 / I.pu E back (X i) (X j) with hw
    have hrowb (i : Fin N) (hi : i ∈ S) : ∑ j ∈ (S.erase i).filter (fun j => ¬ I.near E back (X i) (X j)), stt_J I E back (X i) (X j)
        ≤ 1792 * logScale N * (∑ j ∈ (S.erase i).filter (fun j => I.pr E back (X i) (X j) ≤ I.h), w i j)
          + charge N * I.h * Rw := by
      have hterm (j : Fin N) (hj : j ∈ (S.erase i).filter (fun j => ¬ I.near E back (X i) (X j))) :
          stt_J I E back (X i) (X j) ≤ (if I.pr E back (X i) (X j) ≤ I.h then 1792 * logScale N * w i j else 0)
            + (if I.h < I.pr E back (X i) (X j) then charge N * I.h * (charge N / I.pr E back (X i) (X j) ^ 3) else 0) := by
        obtain ⟨hj1, hjf⟩ := mem_filter.1 hj
        have hjS := mem_of_mem_erase hj1
        obtain ⟨f1, f2, _, _⟩ := hfar i j hi hjS hjf
        rcases le_or_gt (I.pr E back (X i) (X j)) I.h with hp | hp
        · rw [if_pos hp, if_neg (not_lt.2 hp), add_zero]; exact f1
        · rw [if_neg (not_le.2 hp), if_pos hp, zero_add]
          have hr : 0 < I.pr E back (X i) (X j) := hh.trans hp
          refine f2.trans ?_
          have h2 := pow_le_pow_left₀ hh.le hp.le 2
          rw [div_le_iff₀ (pow_pos hr 5)]
          have e : charge N * I.h * (charge N / I.pr E back (X i) (X j) ^ 3) * I.pr E back (X i) (X j) ^ 5 =
              charge N ^ 2 * I.h * I.pr E back (X i) (X j) ^ 2 := by field_simp
          rw [e]
          exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg _) hh.le))
      refine (sum_le_sum hterm).trans ?_
      rw [sum_add_distrib, ← sum_filter, ← sum_filter, mul_sum, ← mul_sum (a := charge N * I.h)]
      refine add_le_add (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => ?_)
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hq hh.le))
      · obtain ⟨h1, h2⟩ := mem_filter.1 hj
        exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 hj
        have := hb0 i j hi (mem_of_mem_erase h1) h2
        exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (div_nonneg (sq_nonneg _) this.2.2)
      · refine le_trans (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => ?_) (hrow i hi)
        · obtain ⟨h1, h2⟩ := mem_filter.1 hj
          exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
        · exact div_nonneg hq (pow_nonneg (hh.le.trans (mem_filter.1 hj).2.le) _)
    refine (sum_le_sum hrowb).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← hQ I.h w, sum_const, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (stt_sum_w h) (show (0:ℝ) ≤ 1792 * logScale N by linarith)
    have h2 : (S.card : ℝ) * (charge N * I.h * Rw) ≤ I.h * Rw := by
      have hS : (S.card : ℝ) ≤ N := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin N)
      refine (mul_le_mul_of_nonneg_right hS (mul_nonneg (mul_nonneg hq hh.le) hRw)).trans_eq ?_
      rw [show (N:ℝ) * (charge N * I.h * Rw) = ((N:ℝ) * charge N) * (I.h * Rw) by ring, hNq, one_mul]
    have h3 := mul_le_mul_of_nonneg_right hΛ1 hh.le
    refine (add_le_add h1 h2).trans (le_trans (le_of_eq (by ring)) h3)
  · set b := fun i j => I.pb E back (X i) (X j) with hbb
    set g := fun i j k => b i j * b i k / I.pr E back (X i) (X j) with hg
    set F := fun i => (S.erase i).filter (fun k => I.pr E back (X i) (X k) ≤ Step.dFlat N) with hF
    set T3 := fun i => ∑ j ∈ (S.erase i).filter (fun j => I.pr E back (X i) (X j) ≤ I.h),
      ∑ k ∈ (F i).erase j, g i j k with hT3
    have hrowb (i : Fin N) (hi : i ∈ S) :
        ∑ j ∈ (S.erase i).filter (fun j => ¬ I.near E back (X i) (X j)),
          ∑ k ∈ ((S.erase i).erase j).filter (fun k => I.pr E back (X i) (X k) ≤ Step.dFlat N),
            I.Bker E back (dPlus I.h N) (X i) (X j) * I.pb E back (X i) (X k)
        ≤ 16 / I.h * T3 i + Rw * ∑ k ∈ F i, b i k := by
      have hFeq (j : Fin N) : ((S.erase i).erase j).filter (fun k => I.pr E back (X i) (X k) ≤ Step.dFlat N) = (F i).erase j := by
        rw [hF]; exact filter_erase _ _ _
      have hFmem (k : Fin N) (hk : k ∈ F i) : k ∈ S ∧ I.pr E back (X i) (X k) ≤ I.h ∧ 0 ≤ b i k := by
        obtain ⟨h1, h2⟩ := mem_filter.1 hk
        have hkS := mem_of_mem_erase h1
        exact ⟨hkS, h2.trans h.flat, (hb0 i k hi hkS (h2.trans h.flat)).1⟩
      have hFsum : 0 ≤ ∑ k ∈ F i, b i k := sum_nonneg fun k hk => (hFmem k hk).2.2
      have hterm (j : Fin N) (hj : j ∈ (S.erase i).filter (fun j => ¬ I.near E back (X i) (X j))) :
          ∑ k ∈ ((S.erase i).erase j).filter (fun k => I.pr E back (X i) (X k) ≤ Step.dFlat N),
            I.Bker E back (dPlus I.h N) (X i) (X j) * I.pb E back (X i) (X k)
          ≤ (if I.pr E back (X i) (X j) ≤ I.h then 16 / I.h * ∑ k ∈ (F i).erase j, g i j k else 0)
            + (if I.h < I.pr E back (X i) (X j) then charge N / I.pr E back (X i) (X j) ^ 3 * ∑ k ∈ F i, b i k else 0) := by
        obtain ⟨hj1, hjf⟩ := mem_filter.1 hj
        have hjS := mem_of_mem_erase hj1
        obtain ⟨_, _, f3, f4⟩ := hfar i j hi hjS hjf
        rw [hFeq]
        rcases le_or_gt (I.pr E back (X i) (X j)) I.h with hp | hp
        · rw [if_pos hp, if_neg (not_lt.2 hp), add_zero, mul_sum]
          refine sum_le_sum fun k hk => ?_
          have hk' := hFmem k (mem_of_mem_erase hk)
          refine (mul_le_mul_of_nonneg_right f4 hk'.2.2).trans_eq ?_
          rw [hg]; simp only [hbb]
          rw [div_mul_eq_div_mul_one_div]; ring
        · rw [if_neg (not_le.2 hp), if_pos hp, zero_add]
          have h0 : 0 ≤ charge N / I.pr E back (X i) (X j) ^ 3 := div_nonneg hq (pow_nonneg (hh.le.trans hp.le) _)
          rw [← mul_sum]
          exact mul_le_mul f3 (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun k hk _ => (hFmem k hk).2.2)
            (sum_nonneg fun k hk => (hFmem k (mem_of_mem_erase hk)).2.2) h0
      refine (sum_le_sum hterm).trans ?_
      rw [sum_add_distrib, ← sum_filter, ← sum_filter, ← mul_sum, ← sum_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) hh.le))
        (mul_le_mul_of_nonneg_right ?_ hFsum)
      · refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => sum_nonneg fun k hk => ?_
        · obtain ⟨h1, h2⟩ := mem_filter.1 hj
          exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
        · obtain ⟨h1, h2⟩ := mem_filter.1 hj
          have p := hb0 i j hi (mem_of_mem_erase h1) h2
          exact div_nonneg (mul_nonneg p.1 (hFmem k (mem_of_mem_erase hk)).2.2) p.2.1.le
      · refine le_trans (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => ?_) (hrow i hi)
        · obtain ⟨h1, h2⟩ := mem_filter.1 hj
          exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
        · exact div_nonneg hq (pow_nonneg (hh.le.trans (mem_filter.1 hj).2.le) _)
    refine (sum_le_sum hrowb).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hQ (Step.dFlat N) b]
    have hT3sum : ∑ i ∈ S, T3 i = ∑ x ∈ stt_T E I back X S, g x.1 x.2.1 x.2.2 := by
      unfold stt_T
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_product, hT3]
      dsimp only
      rw [sum_filter]
      have h0 : ∑ j ∈ S.erase i, (if I.pr E back (X i) (X j) ≤ I.h then ∑ k ∈ (F i).erase j, g i j k else 0) =
          ∑ j ∈ S, (if i ≠ j ∧ I.pr E back (X i) (X j) ≤ I.h then ∑ k ∈ (F i).erase j, g i j k else 0) := by
        rw [← filter_ne S i, sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases hij : i = j <;> simp [hij]
      rw [h0]
      refine sum_congr rfl fun j _ => ?_
      have e : (F i).erase j = S.filter fun k => i ≠ k ∧ j ≠ k ∧ I.pr E back (X i) (X k) ≤ Step.dFlat N := by
        ext k; simp only [hF, mem_erase, mem_filter, ne_eq]; tauto
      rw [e, sum_filter]
      split_ifs with hp
      · refine sum_congr rfl fun k _ => ?_
        exact if_congr (by simp only [ne_eq]; tauto) rfl rfl
      · exact (sum_eq_zero fun k _ => if_neg fun hc => hp ⟨hc.1, hc.2.2.2.1⟩).symm
    rw [hT3sum]
    have h1 := mul_le_mul_of_nonneg_left (stt_sum_bb h) (div_nonneg (show (0:ℝ) ≤ 16 by norm_num) hh.le)
    have h2 := mul_le_mul_of_nonneg_left (stt_sum_b h) hRw
    have h3 := mul_le_mul_of_nonneg_right hΛ2 (show 0 ≤ (N:ℝ) * I.h * Step.dFlat N from
      mul_nonneg (mul_nonneg hn.le hh.le) hd0)
    refine (add_le_add h1 h2).trans (le_trans (le_of_eq ?_) h3)
    field_simp
    ring

end ChaosF.Proofs
