module

public import ChaosF.Section7.Proofs.OutOPastMean
public import ChaosF.Section7.Proofs.ArrExtScales
public import ChaosF.Section4.Proofs.PrcMeas

/-! # Measurable near-price rows and their receiver means -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set S6 S7
open scoped ENNReal

open Classical in
noncomputable def out_o_near {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (J : Finset (Fin N)) (Y : ℝ) (Z : Config N) (x : Phase) :=
  scLam N * ∑ l ∈ J, if L.I.pr F.E b x (Z l) ≤ Y*rr L then L.I.pb F.E b x (Z l) else 0

private lemma out_o_pb_bound {N : ℕ} (hn : 2 ≤ N)
    (E : Env) (I : Step N) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (ht : I.InTime E.T) (hh : 0 < I.h) (hh₁ : I.h ≤ 1) (b : Bool) (x z : Phase) :
    0 ≤ I.pb E b x z ∧ I.pb E b x z ≤ N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hq : 0 < charge N := inv_pos.mpr hN
  have hε : charge N ≤ E.ε N := by
    change (N:ℝ)⁻¹ ≤ (N:ℝ)^(-E.β)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith [hE.beta.2])
  have hr := hε.trans (ratio_price_min I E hE ht hn b x z).1
  have hu : charge N ≤ I.pu E b x z := by
    refine hr.trans ((?_: I.pr E b x z ≤ I.pr E b x z / I.h).trans (le_max_right _ _))
    exact (le_div_iff₀ hh).mpr (mul_le_of_le_one_right (hq.le.trans hr) hh₁)
  unfold Step.pb
  refine ⟨div_nonneg hq.le (mul_nonneg (hq.le.trans hr) (hq.le.trans hu)), ?_⟩
  calc
    _ ≤ charge N / (charge N * charge N) := by
      exact div_le_div_of_nonneg_left hq.le (mul_pos hq hq) (mul_le_mul hr hu hq.le (hq.le.trans hr))
    _ = _ := by unfold charge; field_simp [hN.ne']

theorem out_o_near_price (pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ (F : Pred) (L : Restart N),
      F.E.Good pad Cf cf → L.I.InTime F.E.T → (∃ A, L.Ok F A) →
      L.I.h ≤ pad → Cf*(2*L.I.h)^2 ≤ 1/4 → ∀ b J Y, 0 < Y →
      Measurable (Function.uncurry (out_o_near F L b J Y)) ∧
      (∀ Z x, 0 ≤ out_o_near F L b J Y Z x ∧ out_o_near F L b J Y Z x ≤ (N:ℝ)^3) ∧
      (∀ Z, (∫⁻ x, ENNReal.ofReal (out_o_near F L b J Y Z x)
        ∂RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤ ENNReal.ofReal (C*Y*L.sq)) := by
  classical
  obtain ⟨C,hC,hmean⟩ := out_o_past_mean pad Cf cf
  refine ⟨C,hC,?_⟩
  intro N hn F L hE ht ho hp hsmall b J Y hY
  obtain ⟨hqh,_,hh₁,hqd,_,_,hid,_⟩ := arr_ext_scales L hn ho
  have hn₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hq : 0 < charge N := inv_pos.mpr hn₀
  have hh : 0 < L.I.h := hq.trans_le hqh
  have hlam : 0 < scLam N := Real.rpow_pos_of_pos hn₀ _
  have hlamN : scLam N ≤ (N : ℝ) := by
    change (N : ℝ) ^ (108759 * eta) ≤ _
    simpa using Real.rpow_le_rpow_of_exponent_le hN₁
      (by norm_num [eta] : 108759 * eta ≤ (1 : ℝ))
  have hR : 0 < Y*rr L := mul_pos hY (div_pos (hq.trans_le hqd) hlam)
  let P (Z : Config N) (x : Phase) (l : Fin N) :=
    if L.I.pr F.E b x (Z l) ≤ Y*rr L then L.I.pb F.E b x (Z l) else 0
  have hm (l : Fin N) : Measurable (fun p : Config N × Phase => P p.1 p.2 l) := by
    have hmap : Measurable (fun p : Config N × Phase => (p.2, p.1 l)) :=
      measurable_snd.prodMk ((measurable_pi_apply l).comp measurable_fst)
    have hpr := (prc_pr_measurable hE L.I ht b).comp hmap
    have hpu := (prc_pu_measurable hE L.I ht b).comp hmap
    exact Measurable.ite (measurableSet_le hpr measurable_const)
      (measurable_const.div (hpr.mul hpu)) measurable_const
  have hbd (Z : Config N) (x : Phase) (l : Fin N) : 0 ≤ P Z x l ∧ P Z x l ≤ N := by
    unfold P
    split_ifs
    · exact out_o_pb_bound hn F.E L.I hE ht hh hh₁ b x (Z l)
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  have hcard : (J.card : ℝ) ≤ N := by exact_mod_cast (J.card_le_univ.trans_eq (Fintype.card_fin N))
  refine ⟨measurable_const.mul (Finset.measurable_sum _ fun l _ => hm l), ?_, ?_⟩
  · intro Z x
    change 0 ≤ scLam N * (∑ l ∈ J, P Z x l) ∧ _ ≤ _
    have hs : 0 ≤ ∑ l ∈ J, P Z x l := Finset.sum_nonneg fun l _ => (hbd Z x l).1
    have hs' : (∑ l ∈ J, P Z x l) ≤ (N : ℝ)^2 := by
      calc
        _ ≤ ∑ _l ∈ J, (N:ℝ) := Finset.sum_le_sum fun l _ => (hbd Z x l).2
        _ = (J.card:ℝ)*N := by simp
        _ ≤ _ := by rw [pow_two]; gcongr
    exact ⟨mul_nonneg hlam.le hs, (mul_le_mul hlamN hs' hs (Nat.cast_nonneg _)).trans_eq (by ring)⟩
  · intro Z
    let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' b)
    change (∫⁻ x, ENNReal.ofReal (scLam N * ∑ l ∈ J, P Z x l) ∂μ) ≤ _
    have hmap : Measurable (fun x : Phase => (Z,x)) := measurable_const.prodMk measurable_id
    have hmeas (l : Fin N) : Measurable (fun x => ENNReal.ofReal (P Z x l)) := by
      have hcomp := (hm l).comp hmap
      exact ENNReal.measurable_ofReal.comp hcomp
    have heq (x : Phase) : ENNReal.ofReal (scLam N * ∑ l ∈ J, P Z x l) =
        ENNReal.ofReal (scLam N) * ∑ l ∈ J, ENNReal.ofReal (P Z x l) := by
      rw [ENNReal.ofReal_mul hlam.le, ENNReal.ofReal_sum_of_nonneg (fun l _ => (hbd Z x l).1)]
    simp_rw [heq]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun l _ => hmeas l),
      lintegral_finsetSum J (f := fun l x => ENNReal.ofReal (P Z x l)) (fun l _ => hmeas l)]
    have hB : 0 ≤ C * charge N * L.I.h * (Y*rr L) := by positivity
    calc
      _ ≤ ENNReal.ofReal (scLam N) * ∑ _l ∈ J, ENNReal.ofReal (C * charge N * L.I.h * (Y*rr L)) := by
        gcongr with l hl
        exact hmean hn F.E L.I hE ht hh hp hsmall b (Z l) _ hR
      _ = ENNReal.ofReal (scLam N * (J.card * (C * charge N * L.I.h * (Y*rr L)))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hB), ← ENNReal.ofReal_mul hlam.le]
        simp
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have he : (N : ℝ)*charge N = 1 := mul_inv_cancel₀ hn₀.ne'
        have hrr : scLam N * rr L = dPlus L.I.h N := by
          rw [rr, ← mul_div_assoc, mul_div_cancel_left₀ _ hlam.ne']
        calc
          _ ≤ scLam N * ((N : ℝ) * (C * charge N * L.I.h * (Y*rr L))) := by gcongr
          _ = C * Y * ((N : ℝ)*charge N) * (L.I.h * (scLam N * rr L)) := by ring
          _ = _ := by rw [he, hrr, hid, mul_one]

end ChaosF.Proofs
