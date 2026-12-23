module

public import VPFPChaos.Endgame.Setting
public import VPFPChaos.Endgame.Likelihood
import VPFPChaos.Endgame.Bias
import VPFPChaos.Endgame.Close
import VPFPChaos.Endgame.Inner
import VPFPChaos.Limit.Field

/-! Likelihood transfer and the centered moment for the stopped comparison. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory InformationTheory ProbabilityTheory Set Filter
open VPFPChaos.Hierarchy VPFPChaos.Stops VPFPChaos.Dynkin VPFPChaos.Girsanov
open scoped NNReal ENNReal

variable {I : Interaction} {α Mα Λ Cρ Cℓ : ℝ} {T : ℝ≥0} {c : StopConsts}

namespace CompSetting

variable (S : CompSetting I α Mα Λ T c Cρ Cℓ)

/-- Exact E2 hypothesis `delta_good` while the comparison construction is assembled. -/
def DeltaGood : Prop :=
  IsProg S.delta ∧ (Measurable fun q : ℝ≥0 × Sp S.N => S.delta q.1 q.2) ∧
    (∃ Cδ : ℝ, ∀ u p i, ‖S.delta u p i‖ ≤ Cδ) ∧ (∀ i, IsStopTime (S.tau i))

/-- Exact E2 hypothesis `comp_eq_original`. -/
def CompEqOriginal : Prop :=
  ∀ᵐ p ∂S.P, ∀ (i : Fin S.N) (s : Icc (0 : ℝ) (T : ℝ)),
    (s.1.toNNReal : ℝ≥0∞) ≤ S.tau i p → S.compMap s p i = S.Z s.1.toNNReal p i

/-- Wrapped comparison positions at a fixed time. -/
noncomputable def cmpX (t : ℝ≥0) (ht : t ≤ T) (p : Sp S.N) (i : Fin S.N) : Pos :=
  I.geom.wrap (S.compMap ⟨(t : ℝ), ⟨t.2, NNReal.coe_le_coe.mpr ht⟩⟩ p i).1

/-- Exact E2 hypothesis `comp_entropy_time`. -/
def CompEntropyTime : Prop :=
  ∀ (t : ℝ≥0) (ht : t ≤ T),
    klDiv (S.P.map (S.cmpX t ht)) (Measure.pi fun _ : Fin S.N => S.rho t)
      ≤ ENNReal.ofReal (S.calA t / (4 * I.σ))

instance probabilityP : IsProbabilityMeasure S.P := by
  have : IsProbabilityMeasure S.W := S.hW.isProbabilityMeasure
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  change IsProbabilityMeasure ((margin S.fIn S.N).prod _)
  unfold margin
  infer_instance

theorem probabilityRho (t : ℝ≥0) (ht : t ≤ T) : IsProbabilityMeasure (S.rho t) := by
  have : IsProbabilityMeasure (S.f t) := S.hsol.choose_spec.isProbabilityMeasure t
    ⟨t.2,NNReal.coe_le_coe.mpr ht⟩
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance

theorem calA_nonnegative (t : ℝ≥0) : 0 ≤ S.calA t := by
  apply mul_nonneg (by linarith [I.σ_pos])
  unfold driftEnergy
  exact integral_nonneg fun p => intervalIntegral.integral_nonneg t.2 (fun _ _ =>
    Finset.sum_nonneg fun i _ => sq_nonneg _)

private theorem cmpX_ae_measurable (hδ : S.DeltaGood) (t : ℝ≥0) (ht : t ≤ T) :
    AEMeasurable (S.cmpX t ht) S.P := by
  have hδm := hδ.2.1
  obtain ⟨Cδ,hδb⟩ := hδ.2.2.1
  let z0 : Config S.N × ℝ → Config S.N := Prod.fst
  let s : Icc (0 : ℝ) (T : ℝ) := ⟨t, t.2, NNReal.coe_le_coe.mpr ht⟩
  let X (p : Sp S.N) (i : Fin S.N) :=
    I.geom.wrap (compPathsM I T (canonicalField I S.f) z0 S.delta p i s).1
  have hpaths := measurable_compPathsM I S.hF z0 measurable_fst hδm hδb
  have hX : Measurable X := Measurable.of_eval fun i =>
    (measurable_wrap I.geom).comp (measurable_fst.comp
      ((continuous_eval_const s).measurable.comp ((measurable_pi_apply i).comp hpaths)))
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (margin S.fIn S.N) := by unfold margin; infer_instance
  have he := compPaths_ae_eq (ν := margin S.fIn S.N) S.hW I T (canonicalField I S.f) z0 hδm hδb
  refine hX.aemeasurable.congr ?_
  filter_upwards [he] with p hp
  funext i
  simp only [cmpX, compMap, X, ← hp]
  rfl

/-- The uniform likelihood estimate from the E2 entropy of the time marginal. -/
theorem likelihood_transfer (CA q : ℝ) (hCA : 0 < CA) (hq : 0 < q)
    (hq4 : q ≤ min (1 / 4) (1 / (4 * CA ^ 2))) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ,
      S.DeltaGood → S.CompEntropyTime → N0 ≤ S.N → ∀ (t : ℝ≥0) (ht : t ≤ T),
      ∫ p, Vfun I S.N (Dd S.N) q CA (S.rho t) (S.cmpX t ht p) ∂S.P
        ≤ S.calA t / (4 * I.σ) + C / Dd S.N := by
  obtain ⟨C,N0,h⟩ := VPFPChaos.likelihood_transfer I Cρ CA q hCA hq hq4
  refine ⟨C,N0,fun S hδ he hN t ht => ?_⟩
  have : IsProbabilityMeasure (S.rho t) := S.probabilityRho t ht
  have hρ : PosLaw I.geom (S.rho t) Cρ := S.hρ t ⟨t.2,NNReal.coe_le_coe.mpr ht⟩
  have hX := S.cmpX_ae_measurable hδ t ht
  have hmap : S.P.map (S.cmpX t ht) = S.P.map (hX.mk _) := Measure.map_congr hX.ae_eq_mk
  have hb := he t ht
  rw [hmap] at hb
  have hh := h S.N hN (S.rho t) hρ S.P (hX.mk _) hX.measurable_mk
    (S.calA t / (4 * I.σ)) (div_nonneg (S.calA_nonnegative t) (by linarith [I.σ_pos])) hb
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hh
  filter_upwards [hX.ae_eq_mk] with p hp
  rw [hp]

end CompSetting


private theorem rd_wrap (G : Geometry) (x y : Pos) : rd G (G.wrap x) (G.wrap y) = rd G x y := by
  cases G
  · rfl
  · have h₁ : x - Geometry.wrap .torus x ∈ latticeSub := sub_wrap_mem_periods_gen .torus x
    have h₂ : y - Geometry.wrap .torus y ∈ latticeSub := sub_wrap_mem_periods_gen .torus y
    have hp := sub_mem h₁ h₂
    change dper .torus (Geometry.wrap .torus x - Geometry.wrap .torus y) = dper .torus (x-y)
    rw [← dper_torus_add_lattice hp (Geometry.wrap .torus x - Geometry.wrap .torus y)]
    congr 1
    abel

private theorem hD_measurable (I : Interaction) (D : ℝ) (ρ : Measure Pos) [IsProbabilityMeasure ρ] :
    Measurable (hD I D ρ) :=
  (((measurable_KD I D).comp (f := fun p : Pos × Pos => p.1 - p.2)
     (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right').measurable

private theorem hD_uniform (I : Interaction) (Cρ : ℝ) :
    ∃ B ≥ 0, ∀ (N : ℕ), 1 ≤ N → ∀ ρ : Measure Pos, ∀ [IsProbabilityMeasure ρ],
      PosLaw I.geom ρ Cρ → ∀ x, ‖hD I (Dd N) ρ x‖ ≤ B := by
  obtain ⟨K,hK,hKb⟩ := thin_KD_bounds I
  obtain ⟨R,hR,hRb⟩ := iid_Q_row_mean I.geom Cρ
  refine ⟨K*R, mul_nonneg hK.le hR,fun N hN ρ _ hρ x => ?_⟩
  have hd : 0 < Dd N := Real.rpow_pos_of_pos (by exact_mod_cast Nat.zero_lt_of_lt hN) _
  have hqm : Measurable (fun y : Pos => Qf N (rd I.geom x y)) := by
    unfold Qf rd
    have hd : Measurable (fun y : Pos => dper I.geom (x-y)) :=
      (measurable_dper I.geom).comp (measurable_const.sub measurable_id)
    exact (hd.max measurable_const).pow_const _
  have hq0 (y : Pos) : 0 ≤ Qf N (rd I.geom x y) :=
    Real.rpow_nonneg (hd.le.trans (le_max_right _ _)) _
  have hqi : Integrable (fun y : Pos => Qf N (rd I.geom x y)) ρ := by
    refine Integrable.of_bound hqm.aestronglyMeasurable ((Dd N)^(-2 : ℝ)) ?_
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hq0 y)]
      exact Real.rpow_le_rpow_of_nonpos hd (le_max_right _ _) (by norm_num)
  calc
    _ ≤ ∫ y, ‖KD I (Dd N) (x-y)‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, K * Qf N (rd I.geom x y) ∂ρ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hqi.const_mul K) (Filter.Eventually.of_forall fun y => (hKb N hN (x-y)).1)
    _ ≤ K*R := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hRb N hN ρ hρ x) hK.le

namespace CompSetting

variable (S : CompSetting I α Mα Λ T c Cρ Cℓ)

private theorem Iact_mem_measurable (hδ : S.DeltaGood) (t : ℝ≥0) (i : Fin S.N) :
    MeasurableSet {p | i ∈ S.Iact t p} := by
  classical
  have he : {p | i ∈ S.Iact t p} = {p | (t : ℝ≥0∞) < S.ζ p} ∩
      {p | (t : ℝ≥0∞) < S.tau i p} := by
    ext p
    by_cases hh : (t : ℝ≥0∞) < S.ζ p <;> simp [CompSetting.Iact,hh]
  rw [he]
  exact (measurableSet_lt measurable_const S.hstop.meas).inter
    (measurableSet_lt measurable_const (measurable_stopTime' (hδ.2.2.2 i)))

theorem mAct_measurable (hδ : S.DeltaGood) (t : ℝ≥0) :
    Measurable (fun p => (S.mAct t p : ℝ)) := by
  classical
  let A (p : Sp S.N) := ∑ i : Fin S.N, if i ∈ S.Iact t p then (1 : ℕ) else 0
  have hA : Measurable A := Finset.measurable_sum _ fun i _ =>
    Measurable.ite (S.Iact_mem_measurable hδ t i) measurable_const measurable_const
  have he (p : Sp S.N) : A p = (S.Iact t p).card := by
    dsimp [A]
    rw [Finset.sum_boole]
    exact congrArg Finset.card (by ext i; simp)
  have heq : (fun p => (S.mAct t p : ℝ)) = fun p =>
      if (t : ℝ≥0∞) < S.ζ p then ((S.N - A p : ℕ) : ℝ) else 0 := by
    funext p
    by_cases hh : (t : ℝ≥0∞) < S.ζ p <;> simp [CompSetting.mAct, hh, he]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const S.hstop.meas)
    ((measurable_of_countable (fun a : ℕ => ((S.N - a : ℕ) : ℝ))).comp hA) measurable_const

private theorem mAct_integrable (hδ : S.DeltaGood) (t : ℝ≥0) :
    Integrable (fun p => (S.mAct t p : ℝ)) S.P := by
  refine Integrable.of_bound (S.mAct_measurable hδ t).aestronglyMeasurable S.N ?_
  exact Filter.Eventually.of_forall fun p => by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (show S.mAct t p ≤ S.N by
      unfold CompSetting.mAct
      split <;> omega)

private theorem row_Q_cmpX (t : ℝ≥0) (ht : t ≤ T) (heq : S.CompEqOriginal) :
    ∀ᵐ p ∂S.P, (t : ℝ≥0∞) < S.ζ p → ∀ i ∈ S.Iact t p,
      (S.N : ℝ)⁻¹ * ∑ j ∈ S.Iact t p, Qf S.N (rd I.geom (S.cmpX t ht p i) (S.cmpX t ht p j)) ≤ c.A := by
  classical
  filter_upwards [heq] with p hp
  intro hζ i hi
  have hX (j : Fin S.N) (hj : j ∈ S.Iact t p) :
      S.cmpX t ht p j = I.geom.wrap (S.Z t p j).1 := by
    have hjt : (t : ℝ≥0∞) < S.tau j p := by simpa [CompSetting.Iact,hζ] using hj
    let s : Icc (0 : ℝ) (T : ℝ) := ⟨t,t.2,NNReal.coe_le_coe.mpr ht⟩
    have hst : s.1.toNNReal = t := Real.toNNReal_coe
    have hh := hp j s (by rw [hst]; exact hjt.le)
    rw [hst] at hh
    exact congrArg (fun z : Phase => I.geom.wrap z.1) hh
  have hlt := hζ.trans_le (S.hstop.le_life p)
  have hgood := S.hstop.good p t hlt hζ
  have horig : S.Z t p = solOf I hlt t := by
    rw [CompSetting.Z, min_eq_left hζ.le, ENNReal.toNNReal_coe, solAt_eq_solOf I hlt le_rfl]
  refine le_trans ?_ ((hgood.2.2.1 i).le)
  change _ ≤ Qi I.geom S.N (solOf I hlt t) i
  rw [← horig]
  unfold Qi
  gcongr
  calc
    _ = ∑ j ∈ S.Iact t p, Qf S.N (rd I.geom (S.Z t p i).1 (S.Z t p j).1) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hX i hi, hX j hj, rd_wrap]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => Real.rpow_nonneg ((Metric.infDist_nonneg :
        0 ≤ rd I.geom (S.Z t p i).1 (S.Z t p j).1).trans (le_max_left _ _)) _)

end CompSetting

namespace CompSetting

open Classical in
private theorem Ynorm_aeStronglyMeasurable (S : CompSetting I α Mα Λ T c Cρ Cℓ)
    (hδ : S.DeltaGood) (t : ℝ≥0) (ht : t ≤ T) :
    AEStronglyMeasurable (fun p => ∑ i, ‖Yvec I S.N (Dd S.N) (hD I (Dd S.N) (S.rho t))
      (S.cmpX t ht p) (S.Iact t p) i‖ ^ 2) S.P := by
  have : IsProbabilityMeasure (S.rho t) := S.probabilityRho t ht
  have ha := S.cmpX_ae_measurable hδ t ht
  let X := ha.mk _
  have hx (i : Fin S.N) : Measurable (fun p => X p i) :=
    (measurable_pi_apply i).comp ha.measurable_mk
  let H := hD I (Dd S.N) (S.rho t)
  have hh := hD_measurable I (Dd S.N) (S.rho t)
  let F (p : Sp S.N) (i j : Fin S.N) :=
    if j ∈ (S.Iact t p).erase i then KD I (Dd S.N) (X p i - X p j) - H (X p i) else 0
  have hF (i j : Fin S.N) : Measurable (fun p => F p i j) := by
    have he : {p | j ∈ (S.Iact t p).erase i} = {p | j ≠ i} ∩ {p | j ∈ S.Iact t p} := by
      ext p; simp
    have hm : MeasurableSet {p | j ∈ (S.Iact t p).erase i} := by
      rw [he]
      by_cases h : j ≠ i
      · simpa [h] using S.Iact_mem_measurable hδ t j
      · simp [h]
    exact Measurable.ite hm (((measurable_KD I _).comp ((hx i).sub (hx j))).sub
      (hh.comp (hx i))) measurable_const
  have hY (i : Fin S.N) : Measurable (fun p => Yvec I S.N (Dd S.N) H (X p) (S.Iact t p) i) := by
    have hm : Measurable (fun p : Sp S.N => if i ∈ S.Iact t p then
        (S.N : ℝ)⁻¹ • ∑ j : Fin S.N, F p i j else 0) :=
      Measurable.ite (S.Iact_mem_measurable hδ t i)
        ((measurable_const (a := (S.N : ℝ)⁻¹)).smul (Finset.measurable_sum Finset.univ fun j _ => hF i j)) measurable_const
    convert hm using 1
    funext p
    unfold Yvec
    split_ifs
    · congr 1
      calc
        _ = ∑ j ∈ (S.Iact t p).erase i, F p i j :=
          Finset.sum_congr rfl fun j hj => by simp only [F, ite_eq_left hj]
        _ = _ := Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by simp only [F, ite_eq_right hj]
    · rfl
  refine (Finset.measurable_sum Finset.univ (fun i _ => (hY i).norm.pow_const 2)).aestronglyMeasurable.congr ?_
  filter_upwards [ha.ae_eq_mk] with p hp
  simp [X, H, hp]

end CompSetting

open Classical in
/-- The centered field of the surviving labels, after likelihood transfer. -/
theorem Y_second_moment (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts)
    (Cρ Cℓ : ℝ) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ,
      S.DeltaGood → S.CompEqOriginal → S.CompEntropyTime →
      N0 ≤ S.N → ∀ (t : ℝ≥0) (ht : t ≤ T),
        ∫ p, ∑ i, ‖Yvec I S.N (Dd S.N) (hD I (Dd S.N) (S.rho t))
          (S.cmpX t ht p) (S.Iact t p) i‖ ^ 2 ∂S.P
          ≤ C * (S.calA t + (Dd S.N)⁻¹ + ∫ p, (S.mAct t p : ℝ) ∂S.P) := by
  obtain ⟨Bh,_,hBh⟩ := hD_uniform I Cρ
  obtain ⟨A0,hA0⟩ := iid_Q_bound I.geom Cρ
  obtain ⟨Ci,Ni,hqi⟩ := hA0 A0 le_rfl
  obtain ⟨CA,hCA,hthin⟩ := thin_inequality I c.A A0 Cρ Bh
  let q := min (1 / 4 : ℝ) (1 / (4 * CA ^ 2))
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  obtain ⟨Cj,Nj,hY⟩ := hthin q hq le_rfl
  obtain ⟨Cv,Nv,hV⟩ := CompSetting.likelihood_transfer
    (I := I) (α := α) (Mα := Mα) (Λ := Λ) (T := T) (c := c)
    (Cρ := Cρ) (Cℓ := Cℓ) CA q hCA hq le_rfl
  let K := max (1 / (4 * I.σ)) (max (max Cj 0 + max Cv 0) (Real.log 2))
  refine ⟨(256 / q) * K,max (max Ni Nj) (max Nv ⌈Ci⌉₊),fun S hδ he he' hN t ht => ?_⟩
  have : IsProbabilityMeasure (S.rho t) := S.probabilityRho t ht
  have hρ : PosLaw I.geom (S.rho t) Cρ := S.hρ t ⟨t.2, NNReal.coe_le_coe.mpr ht⟩
  have hN1 : 1 ≤ S.N := by have := S.hN; omega
  have hn1 : (1 : ℝ) ≤ S.N := by exact_mod_cast hN1
  have hn : (0 : ℝ) < S.N := by linarith
  have hd : 0 < Dd S.N := Real.rpow_pos_of_pos hn _
  have hd1 : Dd S.N ≤ 1 :=
    (Real.rpow_le_rpow_of_nonpos (by norm_num) hn1 (by norm_num)).trans_eq (Real.one_rpow _)
  have hvD : 1 ≤ (Dd S.N)⁻¹ := (one_le_inv₀ hd).mpr hd1
  let Y (p : Sp S.N) := ∑ i, ‖Yvec I S.N (Dd S.N) (hD I (Dd S.N) (S.rho t))
    (S.cmpX t ht p) (S.Iact t p) i‖ ^ 2
  let V (p : Sp S.N) := Vfun I S.N (Dd S.N) q CA (S.rho t) (S.cmpX t ht p)
  have hVb := Vfun_bounded I S.N (Dd S.N) q CA hq.le (S.rho t)
  have hVi : Integrable V S.P := by
    refine Integrable.of_bound (hVb.1.comp_aemeasurable (S.cmpX_ae_measurable hδ t ht)).aestronglyMeasurable
      (q * S.N * CA^2) ?_
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (hVb.2 _).1]
      exact (hVb.2 _).2
  have hm := S.mAct_integrable hδ t
  have haux : (Measure.pi fun _ : Fin S.N => S.rho t) {x | ∃ i, A0 ≤ QiP I.geom S.N x i} ≤
      ENNReal.ofReal ((S.N : ℝ) ^ (-(9 : ℝ))) := by
    have hi := hqi S.N (by omega) (S.rho t) hρ
    have hCi : Ci ≤ (S.N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Ci⌉₊ ≤ S.N by omega))
    refine hi.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (S.N : ℝ) * (S.N : ℝ) ^ (-(10 : ℝ)) :=
        mul_le_mul_of_nonneg_right hCi (Real.rpow_nonneg hn.le _)
      _ = _ := by
        calc
          _ = (S.N : ℝ) ^ (1 : ℝ) * (S.N : ℝ) ^ (-(10 : ℝ)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hn]; norm_num
  have hYpt : ∀ᵐ p ∂S.P, (q/256)*Y p ≤ max Cj 0 + (S.mAct t p : ℝ)*Real.log 2 + V p := by
    filter_upwards [S.row_Q_cmpX t ht he] with p hp
    by_cases hz : (t : ℝ≥0∞) < S.ζ p
    · have hcard : (S.Iact t p).card + S.mAct t p = S.N := by
        unfold CompSetting.mAct
        rw [ite_eq_left hz]
        have hl : (S.Iact t p).card ≤ S.N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
        omega
      refine (hY S.N (by omega) (S.rho t) hρ (S.cmpX t ht p) (S.Iact t p)
        (hD I (Dd S.N) (S.rho t)) (S.mAct t p) hcard (hBh S.N hN1 (S.rho t) hρ)
        (hp hz) haux (fun _ => rfl)).trans ?_
      gcongr
      exact le_max_left _ _
    · have hy : Y p = 0 := by simp [Y,CompSetting.Iact,hz,Yvec]
      rw [hy, mul_zero]
      exact add_nonneg (add_nonneg (le_max_right _ _)
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))) (hVb.2 _).1
  have hYi : Integrable (fun p => (q/256)*Y p) S.P := by
    refine (((integrable_const (max Cj 0)).add (hm.mul_const (Real.log 2))).add hVi).mono'
      ((S.Ynorm_aeStronglyMeasurable hδ t ht).const_mul (q/256)) ?_
    filter_upwards [hYpt] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    exact hp
  have hInt := integral_mono_ae hYi (((integrable_const (max Cj 0)).add
    (hm.mul_const (Real.log 2))).add hVi) hYpt
  change (∫ p, (q/256) * Y p ∂S.P) ≤
    ∫ p, (max Cj 0 + (S.mAct t p : ℝ) * Real.log 2) + V p ∂S.P at hInt
  have hs : (∫ p, (max Cj 0 + (S.mAct t p : ℝ) * Real.log 2) + V p ∂S.P) =
      (∫ p, max Cj 0 + (S.mAct t p : ℝ) * Real.log 2 ∂S.P) + ∫ p, V p ∂S.P :=
    integral_add ((integrable_const (max Cj 0)).add (hm.mul_const (Real.log 2))) hVi
  have hs' : (∫ p, max Cj 0 + (S.mAct t p : ℝ) * Real.log 2 ∂S.P) =
      (∫ _p, max Cj 0 ∂S.P) + ∫ p, (S.mAct t p : ℝ) * Real.log 2 ∂S.P :=
    integral_add (integrable_const (max Cj 0)) (hm.mul_const (Real.log 2))
  rw [integral_const_mul, hs, hs', integral_const, integral_mul_const] at hInt
  simp only [probReal_univ, one_smul] at hInt
  have hV' := hV S hδ he' (by omega) t ht
  have hE : 0 ≤ S.calA t := S.calA_nonnegative t
  have hM : 0 ≤ ∫ p, (S.mAct t p : ℝ) ∂S.P := integral_nonneg fun _ => Nat.cast_nonneg _
  have hbound : (q/256)*(∫ p, Y p ∂S.P) ≤ K * (S.calA t + (Dd S.N)⁻¹ +
      ∫ p, (S.mAct t p : ℝ) ∂S.P) := by
    refine hInt.trans ?_
    calc
      _ ≤ max Cj 0 + (∫ p, (S.mAct t p : ℝ) ∂S.P) * Real.log 2 +
          (S.calA t / (4*I.σ) + Cv / Dd S.N) := add_le_add_right hV' _
      _ ≤ (1/(4*I.σ)) * S.calA t + (max Cj 0 + max Cv 0) * (Dd S.N)⁻¹ +
          Real.log 2 * (∫ p, (S.mAct t p : ℝ) ∂S.P) := by
        simp only [div_eq_mul_inv, one_mul]
        nlinarith [mul_nonneg (le_max_right Cj 0) (sub_nonneg.mpr hvD),
          mul_le_mul_of_nonneg_right (le_max_left Cv 0) (inv_nonneg.mpr hd.le)]
      _ ≤ _ := by
        rw [mul_add, mul_add]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (inv_nonneg.mpr hd.le)))
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hM)
  change (∫ p, Y p ∂S.P) ≤ _
  apply le_of_mul_le_mul_left ?_ (show 0 < q/256 by positivity)
  refine hbound.trans_eq ?_
  field_simp [hq.ne']

end VPFPChaos.Endgame
