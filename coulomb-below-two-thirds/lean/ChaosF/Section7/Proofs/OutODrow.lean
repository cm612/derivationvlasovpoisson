module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrExtScales
public import ChaosF.Section4.Proofs.PrcMeas
public import ChaosF.Section7.Proofs.TwoVisitSide
public import ChaosF.Section6.Proofs.CoarseFirstRows
public import ChaosF.Section6.Proofs.CoarseScales

/-! # Receiver price for the exterior derivative row -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set S6 S7
open scoped ENNReal

noncomputable def out_o_drow_pair (φ : ℝ → ℝ → Phase → Phase)
    (s a b r : ℝ) (x z : Phase) :=
  ∫ u in a..b, ((r + ‖(φ u s x - φ u s z).1‖)^3)⁻¹

noncomputable def out_o_drow {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (J : Finset (Fin N)) (Z : Config N) (x : Phase) :=
  scLam N * (scRf N * charge N * ∑ l ∈ J,
    out_o_drow_pair F.E.φ (L.I.from' b) L.I.a L.I.b (rr L) x (Z l))

private theorem out_o_drow_pair_bounds {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s a b r R : ℝ} (hs : s ∈ paddedWindow T pad) (hab : a ≤ b)
    (hW : Icc a b ⊆ paddedWindow T pad) (hR : 0 < R) (hR₁ : R ≤ 1) (hRr : R ≤ r) :
    let P := out_o_drow_pair φ s a b r
    let μ := RepulsiveChaos.markLaw f s
    Measurable (Function.uncurry P) ∧ (∀ x z, 0 ≤ P x z ∧ P x z ≤ (b-a)*(r^3)⁻¹) ∧
      ∀ z, (∫⁻ x, ENNReal.ofReal (P x z) ∂μ) ≤
        ENNReal.ofReal ((8*coarseMassK Cf cf*(Real.logb 2 (1/R)+2)+1)*(b-a)) := by
  intro P μ
  have : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData s hs).1
  let c (u : ℝ) := max a (min u b)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcm (u : ℝ) : c u ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hce (u : ℝ) (hu : u ∈ Icc a b) : c u = u := by
    simp [c, min_eq_left hu.2, max_eq_right hu.1]
  have hflow := visit_flow_continuous_on_clock hφ hs c hc (fun u => hW (hcm u))
  let g (p : (Phase × Phase) × ℝ) :=
    ((r + ‖(φ (c p.2) s p.1.1 - φ (c p.2) s p.1.2).1‖)^3)⁻¹
  have hg : Measurable g := by
    have h₁ : Continuous (fun p : (Phase × Phase) × ℝ => φ (c p.2) s p.1.1) :=
      hflow.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h₂ : Continuous (fun p : (Phase × Phase) × ℝ => φ (c p.2) s p.1.2) :=
      hflow.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact ((measurable_const.add (continuous_fst.comp (h₁.sub h₂)).norm.measurable).pow_const 3).inv
  have hr : 0 < r := hR.trans_le hRr
  have hg0 (p : (Phase × Phase) × ℝ) : 0 ≤ g p := by dsimp [g]; positivity
  have hgb (p : (Phase × Phase) × ℝ) : g p ≤ (r^3)⁻¹ := by
    unfold g
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le (le_add_of_nonneg_right (norm_nonneg _)) 3)
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  have : IsFiniteMeasure ν := ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hν : ν univ = ENNReal.ofReal (b-a) := by
    rw [show ν = volume.restrict (Ioc a b) from rfl, Measure.restrict_apply_univ, Real.volume_Ioc]
  have he (x z : Phase) : P x z = ∫ t, g ((x,z),t) ∂ν := by
    unfold P out_o_drow_pair
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => by simp [g, hce t ⟨ht.1.le,ht.2⟩])
  refine ⟨?_, ?_, ?_⟩
  · change Measurable (fun p : Phase × Phase => P p.1 p.2)
    simp_rw [he]
    exact (hg.stronglyMeasurable.integral_prod_right (ν := ν)).measurable
  · intro x z
    rw [he]
    refine ⟨integral_nonneg fun t => hg0 _, ?_⟩
    have heB := integral_mono_of_nonneg (μ := ν) (Filter.Eventually.of_forall fun t => hg0 ((x,z),t))
      (integrable_const ((r^3)⁻¹)) (Filter.Eventually.of_forall fun t => hgb ((x,z),t))
    rwa [integral_const, Measure.real, hν, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul] at heB
  · intro z
    let gz (p : Phase × ℝ) := g ((p.1,z),p.2)
    have hgz : Measurable gz := by
      have hmap : Measurable (fun p : Phase × ℝ => ((p.1,z),p.2)) :=
        (measurable_fst.prodMk measurable_const).prodMk measurable_snd
      exact hg.comp hmap
    let B := 8*coarseMassK Cf cf*(Real.logb 2 (1/R)+2)+1
    have hmean : ∀ᵐ t ∂ν, ∫⁻ x, ENNReal.ofReal (gz (x,t)) ∂μ ≤ ENNReal.ofReal B := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      have ht' : t ∈ Icc a b := ⟨ht.1.le,ht.2⟩
      let d (x : Phase) := ‖(φ t s x).1 - (φ t s z).1‖
      have hm : Measurable d := (((coarse_reference_transport hf hφ hs (hW ht')).1.measurable.fst).sub
        measurable_const).norm
      refine (lintegral_mono (g := fun x => ENNReal.ofReal (((R+d x)^3)⁻¹)) ?_).trans ?_
      · intro x
        dsimp [gz,g,d]
        rw [hce t ht']
        apply ENNReal.ofReal_le_ofReal
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (add_nonneg hR.le (norm_nonneg _))
          (add_le_add hRr le_rfl) 3)
      · apply coarse_static_cube μ d hm (fun _ => norm_nonneg _) R _ hR hR₁
          (coarseMassK_nonneg Cf cf hf.C_pos.le)
        intro y hy _
        have hh := coarse_one_mass hf hφ hs (hW ht') μ 1 zero_le_one (by simp [μ])
          (φ t s z).1 y (hR.trans_le hy)
        simpa only [d, norm_sub_rev, one_mul] using hh
    simp_rw [he]
    have hb : 0 ≤ B := by
      have hl : 0 ≤ Real.logb 2 (1/R) :=
        Real.logb_nonneg (by norm_num) ((le_div_iff₀ hR).mpr (by simpa using hR₁))
      have := coarseMassK_nonneg Cf cf hf.C_pos.le
      dsimp [B]
      positivity
    exact (coarse_row_tonelli μ ν gz hgz (fun p => hg0 _) _ (fun p => hgb _) _ hmean).trans_eq
      (by rw [hν, ← ENNReal.ofReal_mul hb])

set_option maxHeartbeats 480000 in
theorem out_o_drow_price (pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ {N : ℕ}, n ≤ N → ∀ (F : Pred) (L : Restart N),
      F.E.Good pad Cf cf → L.I.InTime F.E.T → (∃ A, L.Ok F A) → L.Outer → ∀ b J,
      Measurable (Function.uncurry (out_o_drow F L b J)) ∧
      (∀ Z x, 0 ≤ out_o_drow F L b J Z x ∧ out_o_drow F L b J Z x ≤ (N:ℝ)^3) ∧
      ∀ Z, (∫⁻ x, ENNReal.ofReal (out_o_drow F L b J Z x)
        ∂RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤ ENNReal.ofReal (C*logScale N*L.sq) := by
  let C := 32*max 0 (coarseMassK Cf cf)+1
  refine ⟨C, by dsimp [C]; positivity, 2, ?_⟩
  intro N hN F L hE ht ho hO b J
  have hn₂ : 2 ≤ N := by omega
  obtain ⟨_,_,hh₁,_,hd₁,_,hid,_⟩ := arr_ext_scales L hn₂ ho
  have hn₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hq : 0 < charge N := inv_pos.mpr hn₀
  have hql : (N : ℝ)*charge N = 1 := mul_inv_cancel₀ hn₀.ne'
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn₀ _
  have hqR : charge N ≤ scRf N := by
    change (N:ℝ)⁻¹ ≤ (N:ℝ)^((-501919 : ℤ)*eta)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hreq : rr L = (N : ℝ) ^ (-(0.4989675 : ℝ)) := by
    rw [rr, hO.1]
    unfold dPlus sch1 scLam powScale
    conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hn₀, ← Real.rpow_mul hn₀.le, ← Real.rpow_sub hn₀]
    congr 1
    norm_num [eta]
  have hRr : scRf N ≤ rr L := by
    rw [hreq]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hrr : 0 < rr L := hR.trans_le hRr
  have hlam : 0 < scLam N := Real.rpow_pos_of_pos hn₀ _
  have hLamR : scLam N * scRf N ≤ dPlus L.I.h N := by
    have he : scLam N * rr L = dPlus L.I.h N := by
      rw [rr, ← mul_div_assoc, mul_div_cancel_left₀ _ hlam.ne']
    exact (mul_le_mul_of_nonneg_left hRr hlam.le).trans_eq he
  have hLamR₁ := hLamR.trans hd₁
  have hrl : ((rr L)^3)⁻¹ ≤ (N:ℝ)^3 := by
    calc
      _ ≤ ((charge N)^3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hq.le (hqR.trans hRr) 3)
      _ = _ := by unfold charge; simp
  have hlen : L.I.b-L.I.a ≤ 1 := ht.length.trans hh₁
  have hcard : (J.card : ℝ) ≤ N := by exact_mod_cast (J.card_le_univ.trans_eq (Fintype.card_fin N))
  let A := scLam N * scRf N * charge N
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let P := out_o_drow_pair F.E.φ (L.I.from' b) L.I.a L.I.b (rr L)
  have hW := prc_Icc_sub_window hE ht
  obtain ⟨hm,hb,hμ⟩ := out_o_drow_pair_bounds hE.data hE.flow (hW (prc_from'_mem ht b))
    ht.order hW hR (od_scRf_bounds (by omega)).2 hRr
  change Measurable (Function.uncurry P) at hm
  have hre (Z : Config N) (x : Phase) : out_o_drow F L b J Z x = A * ∑ l ∈ J, P x (Z l) := by
    unfold out_o_drow A P
    ring
  have hmeas (l : Fin N) : Measurable (fun p : Config N × Phase => P p.2 (p.1 l)) := by
    have hmap : Measurable (fun p : Config N × Phase => (p.2,p.1 l)) :=
      measurable_snd.prodMk ((measurable_pi_apply l).comp measurable_fst)
    have hcomp := hm.comp hmap
    exact hcomp
  refine ⟨?_, ?_, ?_⟩
  · change Measurable (fun p : Config N × Phase => out_o_drow F L b J p.1 p.2)
    simp_rw [hre]
    exact measurable_const.mul (Finset.measurable_sum _ fun l _ => hmeas l)
  · intro Z x
    rw [hre, Finset.mul_sum]
    refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg hA (hb x (Z l)).1, ?_⟩
    have hpb (l : Fin N) : P x (Z l) ≤ (N:ℝ)^3 :=
      (hb x (Z l)).2.trans ((mul_le_of_le_one_left (by positivity) hlen).trans hrl)
    calc
      _ ≤ ∑ _l ∈ J, A*(N:ℝ)^3 := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hpb l) hA
      _ = (J.card:ℝ)*(A*(N:ℝ)^3) := by simp
      _ ≤ (N:ℝ)*(A*(N:ℝ)^3) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (scLam N*scRf N)*((N:ℝ)*charge N)*(N:ℝ)^3 := by unfold A; ring
      _ ≤ _ := by rw [hql, mul_one]; exact mul_le_of_le_one_left (by positivity) hLamR₁
  · intro Z
    let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' b)
    let B := 8*coarseMassK Cf cf*(Real.logb 2 (1/scRf N)+2)+1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hlog,hlogR⟩ := coarse_scale_bounds N hn₂
    have hC' : B ≤ C*logScale N := by
      have hK := coarseMassK_nonneg Cf cf hE.data.C_pos.le
      have a := mul_le_mul_of_nonneg_left
        (show Real.logb 2 (1/scRf N)+2 ≤ 4*logScale N by linarith) hK
      dsimp [B,C]
      rw [max_eq_right hK]
      linarith
    have hmel (l : Fin N) : Measurable (fun x => ENNReal.ofReal (P x (Z l))) := by
      have hmap : Measurable (fun x : Phase => (x,Z l)) := measurable_id.prodMk measurable_const
      have hcomp := hm.comp hmap
      exact ENNReal.measurable_ofReal.comp hcomp
    have hsum (x : Phase) : ENNReal.ofReal (out_o_drow F L b J Z x) =
        ENNReal.ofReal A * ∑ l ∈ J, ENNReal.ofReal (P x (Z l)) := by
      rw [hre, ENNReal.ofReal_mul hA, ENNReal.ofReal_sum_of_nonneg (fun l _ => (hb x (Z l)).1)]
    simp_rw [hsum]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun l _ => hmel l),
      lintegral_finsetSum J (f := fun l x => ENNReal.ofReal (P x (Z l))) (fun l _ => hmel l)]
    have hY : 0 ≤ C*logScale N*L.I.h := by
      have := zero_le_one.trans hlog
      have := (sub_nonneg.mpr ht.order).trans ht.length
      positivity
    calc
      _ ≤ ENNReal.ofReal A * ∑ _l ∈ J, ENNReal.ofReal (C*logScale N*L.I.h) := by
        gcongr with l hl
        exact (hμ (Z l)).trans (ENNReal.ofReal_le_ofReal <|
          (mul_le_mul_of_nonneg_right hC' (sub_nonneg.mpr ht.order)).trans
          (mul_le_mul_of_nonneg_left ht.length (by
            exact mul_nonneg (by dsimp [C]; positivity) (zero_le_one.trans hlog))))
      _ = ENNReal.ofReal (A*((J.card : ℝ)*(C*logScale N*L.I.h))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hY), ← ENNReal.ofReal_mul hA]
        simp
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ A*((N:ℝ)*(C*logScale N*L.I.h)) := by gcongr
          _ = ((N:ℝ)*charge N)*(C*logScale N)*(L.I.h*(scLam N*scRf N)) := by unfold A; ring
          _ ≤ _ := by
            rw [hql, one_mul, ← hid]
            gcongr
            exact (sub_nonneg.mpr ht.order).trans ht.length

end ChaosF.Proofs
