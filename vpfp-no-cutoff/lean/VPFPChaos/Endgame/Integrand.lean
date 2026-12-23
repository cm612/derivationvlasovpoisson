module

public import VPFPChaos.Endgame.Setting
public import VPFPChaos.Endgame.Likelihood
import VPFPChaos.Endgame.Bias
import VPFPChaos.Endgame.Close
import VPFPChaos.Endgame.Inner
import VPFPChaos.Endgame.Columns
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
private theorem Y_second_moment_integrable (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts)
    (Cρ Cℓ : ℝ) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ,
      S.DeltaGood → S.CompEqOriginal → S.CompEntropyTime →
      N0 ≤ S.N → ∀ (t : ℝ≥0) (ht : t ≤ T),
        Integrable (fun p => ∑ i, ‖Yvec I S.N (Dd S.N) (hD I (Dd S.N) (S.rho t))
          (S.cmpX t ht p) (S.Iact t p) i‖ ^ 2) S.P ∧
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
  refine ⟨?_,?_⟩
  · refine (hYi.const_mul ((q/256)⁻¹)).congr (Filter.Eventually.of_forall fun p => ?_)
    change (q/256)⁻¹ * ((q/256) * Y p) = Y p
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity : q / 256 ≠ 0), one_mul]
  · change (∫ p, Y p ∂S.P) ≤ _
    apply le_of_mul_le_mul_left ?_ (show 0 < q/256 by positivity)
    refine hbound.trans_eq ?_
    field_simp [hq.ne']


/-- The centered field of the surviving labels, after likelihood transfer. -/
theorem Y_second_moment (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts)
    (Cρ Cℓ : ℝ) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ,
      S.DeltaGood → S.CompEqOriginal → S.CompEntropyTime →
      N0 ≤ S.N → ∀ (t : ℝ≥0) (ht : t ≤ T),
        ∫ p, ∑ i, ‖Yvec I S.N (Dd S.N) (hD I (Dd S.N) (S.rho t))
          (S.cmpX t ht p) (S.Iact t p) i‖ ^ 2 ∂S.P
          ≤ C * (S.calA t + (Dd S.N)⁻¹ + ∫ p, (S.mAct t p : ℝ) ∂S.P) := by
  obtain ⟨C,N,h⟩ := Y_second_moment_integrable I α Mα Λ T c Cρ Cℓ
  exact ⟨C,N,fun S hd he ht hN t ht' => (h S hd he ht hN t ht').2⟩


private theorem KD_period (I : Interaction) {D : ℝ} (hD : 0 < D) {a : Pos}
    (ha : a ∈ I.geom.periods) (x : Pos) : KD I D (x+a) = KD I D x := by
  cases hg : I.geom with
  | whole =>
    have ha0 : a = 0 := by simpa [hg,Geometry.periods] using ha
    simp [ha0]
  | torus =>
    have hd : dper I.geom (x+a) = dper I.geom x := by
      rw [hg]
      have ha' : a ∈ Geometry.torus.periods := hg ▸ ha
      exact dper_torus_add_lattice ha' x
    unfold KD
    rw [hd]
    split_ifs with h
    · apply kernel_periodic I hg x _ a ha
      intro hx
      have he : dper I.geom x = 0 := Metric.infDist_zero_of_mem hx
      linarith
    · rfl

private theorem KD_wrap_sub (I : Interaction) {D : ℝ} (hD : 0 < D) (x y : Pos) :
    KD I D (I.geom.wrap x - I.geom.wrap y) = KD I D (x-y) := by
  let a := x - I.geom.wrap x
  let b := y - I.geom.wrap y
  have ha : a ∈ I.geom.periods := sub_wrap_mem_periods_gen I.geom x
  have hb : b ∈ I.geom.periods := sub_wrap_mem_periods_gen I.geom y
  have hab : a-b ∈ I.geom.periods := by
    cases hg : I.geom with
    | whole =>
      have ha0 : a = 0 := by simpa [hg,Geometry.periods] using ha
      have hb0 : b = 0 := by simpa [hg,Geometry.periods] using hb
      simp [ha0,hb0,hg,Geometry.periods]
    | torus =>
      have ha' : a ∈ Geometry.torus.periods := hg ▸ ha
      have hb' : b ∈ Geometry.torus.periods := hg ▸ hb
      exact sub_mem (show a ∈ latticeSub from ha') (show b ∈ latticeSub from hb')
  rw [← KD_period I hD hab (I.geom.wrap x - I.geom.wrap y)]
  congr 1
  dsimp [a,b]
  abel

private theorem hD_wrap (I : Interaction) {D : ℝ} (hDpos : 0 < D)
    (ρ : Measure Pos) (x : Pos) : hD I D ρ (I.geom.wrap x) = hD I D ρ x := by
  unfold hD
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change KD I D (I.geom.wrap x - y) = KD I D (x-y)
    rw [← KD_period I hDpos (sub_wrap_mem_periods_gen I.geom x) (I.geom.wrap x - y)]
    congr 1
    abel

namespace CompSetting

variable (S : CompSetting I α Mα Λ T c Cρ Cℓ)

theorem tau_le_stop (p : Sp S.N) (i : Fin S.N) : S.tau i p ≤ S.ζ p := min_le_left _ _

open Classical in
private theorem active_sep (t : ℝ≥0) (p : Sp S.N) (i : Fin S.N) (hi : i ∈ S.Iact t p)
    (j : Fin S.N) (hji : j ≠ i) :
    bR S.N < rd I.geom (S.Z t p i).1 (S.Z t p j).1 := by
  have hti : (t : ℝ≥0∞) < S.tau i p := by
    by_cases hs : (t : ℝ≥0∞) < S.ζ p <;> simpa [Iact,hs] using hi
  by_contra! hnear
  have he : ∃ j, j ≠ i ∧ rd I.geom (S.Z t p i).1 (S.Z t p j).1 ≤ bR S.N :=
    ⟨j,hji,hnear⟩
  have hh : S.tau i p ≤ (t : ℝ≥0∞) :=
    (min_le_right _ _).trans (iInf_le_of_le t (iInf_le_of_le he le_rfl))
  exact not_le_of_gt hti hh

open Classical in
private theorem Yvec_cmpX (h : S.CompEqOriginal) (t : ℝ≥0) (ht : t ≤ T)
    (hDpos : 0 < Dd S.N) :
    ∀ᵐ p ∂S.P, ∀ i, Yvec I S.N (Dd S.N) (hD I (Dd S.N) (S.rho t))
      (S.cmpX t ht p) (S.Iact t p) i = Yvec I S.N (Dd S.N) (hD I (Dd S.N) (S.rho t))
      (fun j => (S.Z t p j).1) (S.Iact t p) i := by
  filter_upwards [h] with p hp
  have he (i : Fin S.N) (hi : i ∈ S.Iact t p) : S.cmpX t ht p i = I.geom.wrap (S.Z t p i).1 := by
    have hjt : (t : ℝ≥0∞) < S.tau i p := by
      by_cases hs : (t : ℝ≥0∞) < S.ζ p <;> simpa [Iact,hs] using hi
    let s : Icc (0 : ℝ) (T : ℝ) := ⟨t,t.2,NNReal.coe_le_coe.mpr ht⟩
    have hst : s.1.toNNReal = t := Real.toNNReal_coe
    have hh := hp i s (by rw [hst]; exact hjt.le)
    rw [hst] at hh
    exact congrArg (fun z : Phase => I.geom.wrap z.1) hh
  intro i
  unfold Yvec
  split_ifs with hi
  · congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [he i hi, he j (Finset.mem_erase.mp hj).2, KD_wrap_sub I hDpos, hD_wrap I hDpos]
  · rfl

end CompSetting

namespace CompSetting

variable (S : CompSetting I α Mα Λ T c Cρ Cℓ)

/-- Pointwise squared inner force on the active labels. -/
noncomputable def innerSq (t : ℝ≥0) (p : Sp S.N) : ℝ :=
  ∑ i ∈ S.Iact t p, ‖(S.N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
    KbD I (bR S.N) (Dd S.N) ((S.Z t p i).1 - (S.Z t p j).1)‖ ^ 2

/-- The mean inner-force cost. The time integral of this quantity is the
input needed in the sharper Gronwall estimate. -/
noncomputable def innerCost (t : ℝ≥0) : ℝ := ∫ p, S.innerSq t p ∂S.P

/-- The mean number of labels removed before the global stop. -/
noncomputable def labelCost (t : ℝ≥0) : ℝ := ∫ p, (S.mAct t p : ℝ) ∂S.P

theorem innerSq_nonnegative (t : ℝ≥0) (p : Sp S.N) : 0 ≤ S.innerSq t p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem innerCost_nonnegative (t : ℝ≥0) : 0 ≤ S.innerCost t :=
  integral_nonneg (S.innerSq_nonnegative t)

theorem labelCost_nonnegative (t : ℝ≥0) : 0 ≤ S.labelCost t :=
  integral_nonneg fun _ => Nat.cast_nonneg _

open Classical in
private theorem delta_sq_eq (t : ℝ≥0) (ht : t ≤ T) (p : Sp S.N) :
    (2*I.σ) * (∑ i, ‖S.delta t p i‖ ^ 2) =
      ∑ i ∈ S.Iact t p, ‖force I S.N (S.Z t p) i - canonicalField I S.f (t:ℝ) (S.Z t p i).1‖ ^ 2 := by
  have he (i : Fin S.N) : i ∈ S.Iact t p ↔ (t : ℝ≥0∞) < S.tau i p := by
    by_cases hh : (t : ℝ≥0∞) < S.ζ p
    · simp [Iact,hh]
    · have hn : ¬ (t : ℝ≥0∞) < S.tau i p := fun hii => hh (hii.trans_le (S.tau_le_stop p i))
      simp [Iact,hh,hn]
  let F (i : Fin S.N) := ‖force I S.N (S.Z t p) i - canonicalField I S.f (t:ℝ) (S.Z t p i).1‖ ^ 2
  have hf : (2*I.σ) * ((Real.sqrt (2*I.σ))⁻¹ ^ 2) = 1 := by
    have hσ : 0 < 2*I.σ := by linarith [I.σ_pos]
    rw [inv_pow, Real.sq_sqrt hσ.le, mul_inv_cancel₀ hσ.ne']
  rw [Finset.mul_sum]
  calc
    _ = ∑ i : Fin S.N, if i ∈ S.Iact t p then F i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ S.Iact t p
      · rw [ite_eq_left hi]
        unfold delta
        rw [ite_eq_left ⟨ht,(he i).mp hi⟩, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, ← mul_assoc, hf, one_mul]
      · simp only [ite_eq_right hi, delta, ht, true_and, ite_eq_right (mt (he i).mpr hi),
          norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp

end CompSetting

namespace CompSetting

variable (S : CompSetting I α Mα Λ T c Cρ Cℓ)

private theorem innerSq_integrable (hδ : S.DeltaGood) (t : ℝ≥0) :
    Integrable (S.innerSq t) S.P := by
  classical
  let K := KbD I (bR S.N) (Dd S.N)
  let z (p : Sp S.N) := S.Z t p
  have hzm : Measurable z := (S.hstop.adapted t).mono (filt_le _) le_rfl
  have hxm (i : Fin S.N) : Measurable (fun p => (z p i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp hzm)
  have hKm : Measurable K := by
    unfold K KbD
    have h := measurable_dper I.geom
    exact Measurable.ite ((measurableSet_le measurable_const h).inter
      (measurableSet_lt h measurable_const)) (kernel_measurable I) measurable_const
  let F (i : Fin S.N) (p : Sp S.N) := ‖(S.N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, K ((z p i).1 - (z p j).1)‖^2
  have hFm (i : Fin S.N) : Measurable (F i) :=
    ((measurable_const (a := (S.N : ℝ)⁻¹)).smul (Finset.measurable_sum _ fun j _ =>
      hKm.comp ((hxm i).sub (hxm j)))).norm.pow_const 2
  have hsm : Measurable (S.innerSq t) := by
    have hm : Measurable (fun p => ∑ i, if i ∈ S.Iact t p then F i p else 0) :=
      Finset.measurable_sum _ fun i _ => Measurable.ite (S.Iact_mem_measurable hδ t i)
        (hFm i) measurable_const
    convert hm using 1
    funext p
    unfold innerSq
    change ∑ i ∈ S.Iact t p, F i p = _
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  obtain ⟨C,hC,hKb⟩ := kernel_bounds I
  let b := bR S.N
  have hb : 0 < b := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < S.N by have := S.hN; omega)) _
  let B := C * b ^ (-(2 : ℝ))
  have hB : 0 ≤ B := mul_nonneg hC (Real.rpow_nonneg hb.le _)
  have hKbound (x : Pos) : ‖K x‖ ≤ B := by
    by_cases hcut : b ≤ dper I.geom x ∧ dper I.geom x < Dd S.N
    · have hn : x ∉ I.geom.periods := by
        intro hx
        have hh : dper I.geom x = 0 := Metric.infDist_zero_of_mem hx
        linarith [hcut.1]
      calc
        _ = ‖I.K x‖ := by simp [K,KbD,b] at hcut ⊢; split_ifs <;> simp_all
        _ ≤ C * dper I.geom x ^ (-(2 : ℝ)) := (hKb x hn).1
        _ ≤ B := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb hcut.1 (by norm_num)) hC
    · simpa [K,KbD,b] using (show ‖(if b ≤ dper I.geom x ∧ dper I.geom x < Dd S.N then I.K x else 0)‖ ≤ B by
        simp [hcut,hB])
  let B' := ((S.N : ℝ)⁻¹ * ((S.N : ℝ)*B))^2
  refine Integrable.of_bound hsm.aestronglyMeasurable ((S.N : ℝ)*B') ?_
  exact Filter.Eventually.of_forall fun p => by
    rw [Real.norm_of_nonneg (S.innerSq_nonnegative t p)]
    calc
      _ ≤ ∑ _i : Fin S.N, B' := by
        refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
        intro i _
        change F i p ≤ B'
        unfold F B'
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        gcongr
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hKbound _).trans ?_)
        have h : (∑ _j : Fin S.N, B) = (S.N : ℝ) * B := by simp [nsmul_eq_mul]
        rw [← h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hB
      _ = _ := by simp [nsmul_eq_mul]

end CompSetting

open Classical in
private theorem pointwise_drift_decomp (I : Interaction) :
    ∃ C ≥ 0, ∃ K > 0, ∀ {α Mα Λ Cρ Cℓ : ℝ} {T : ℝ≥0} {c : StopConsts}
      (S : CompSetting I α Mα Λ T c Cρ Cℓ) (he : S.CompEqOriginal) (t : ℝ≥0) (ht : t ≤ T)
      (Bb Bh : ℝ) (hbias : ∀ y, ‖hD I (Dd S.N) (S.rho t) y - canonicalField I S.f t y‖ ≤ Bb)
      (hfar : ∀ y, ‖hD I (Dd S.N) (S.rho t) y‖ ≤ Bh),
    ∀ᵐ p ∂S.P, (2*I.σ) * (∑ i, ‖S.delta t p i‖ ^ 2) ≤
      C * (S.innerSq t p + (∑ i, ‖Yvec I S.N (Dd S.N) (hD I (Dd S.N) (S.rho t))
        (S.cmpX t ht p) (S.Iact t p) i‖ ^ 2) + (K * max c.A 0) ^ 2 * (S.mAct t p : ℝ) +
        ((S.mAct t p : ℝ) + 1) ^ 2 * Bh ^ 2 / S.N + S.N * Bb ^ 2) := by
  obtain ⟨Cf,hCf⟩ := VPFPChaos.force_decomposition' I
  obtain ⟨K,hK,hKb⟩ := thin_KD_bounds I
  -- The row constant also depends on the stops; keep it explicit below.
  refine ⟨max Cf 0, le_max_right _ _, K, hK, ?_⟩
  intro α Mα Λ Cρ Cℓ T c S he t ht Bb Bh hbias hfar
  let A1 := K * max c.A 0
  -- The exact deletion cost retains the squared row constant.
  have hN1 : 1 ≤ S.N := by have := S.hN; omega
  have hn : (0 : ℝ) < S.N := by exact_mod_cast Nat.zero_lt_of_lt hN1
  have hDpos : 0 < Dd S.N := Real.rpow_pos_of_pos hn _
  have hbpos : 0 < bR S.N := Real.rpow_pos_of_pos hn _
  have hA1 : 0 ≤ A1 := mul_nonneg hK.le (le_max_right _ _)
  filter_upwards [S.Yvec_cmpX he t ht hDpos] with p hY
  rw [S.delta_sq_eq t ht p]
  by_cases hz : (t : ℝ≥0∞) < S.ζ p
  swap
  · simp only [CompSetting.Iact, hz, ite_false, Finset.sum_empty]
    have hY0 : 0 ≤ ∑ i, ‖Yvec I S.N (Dd S.N) (hD I (Dd S.N) (S.rho t))
        (S.cmpX t ht p) ∅ i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact mul_nonneg (le_max_right _ _) (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (S.innerSq_nonnegative t p) hY0) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
      (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hn.le))
      (mul_nonneg hn.le (sq_nonneg _)))
  let z := S.Z t p
  let J := S.Iact t p
  let m := S.mAct t p
  let E := canonicalField I S.f t
  let H := hD I (Dd S.N) (S.rho t)
  have hcard : J.card + m = S.N := by
    unfold m CompSetting.mAct
    rw [ite_eq_left hz]
    have hh : (S.Iact t p).card ≤ S.N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    change (S.Iact t p).card + (S.N - (S.Iact t p).card) = S.N
    omega
  have hlt := hz.trans_le (S.hstop.le_life p)
  have hgood := S.hstop.good p t hlt hz
  have hsol : z = solOf I hlt t := by
    dsimp only [z, CompSetting.Z]
    rw [min_eq_left hz.le, ENNReal.toNNReal_coe, solAt_eq_solOf I hlt le_rfl]
  have hrow (i : Fin S.N) :
      (S.N : ℝ)⁻¹ * ∑ j, ‖KD I (Dd S.N) ((z i).1 - (z j).1)‖ ≤ A1 := by
    calc
      _ ≤ (S.N : ℝ)⁻¹ * ∑ j, K * Qf S.N (rd I.geom (z i).1 (z j).1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hKb S.N hN1 _).1) (inv_nonneg.mpr hn.le)
      _ = K * Qi I.geom S.N z i := by rw [← Finset.mul_sum, Qi]; ring
      _ ≤ A1 := mul_le_mul_of_nonneg_left (by rw [hsol]; exact (hgood.2.2.1 i).le.trans (le_max_left _ _)) hK.le
  have hh := hCf S.N z J (fun j => (z j).1) E H (bR S.N) (Dd S.N) A1 Bb Bh m
    hDpos hbpos.le hA1 hcard (fun _ _ => rfl)
    (fun i hi j hj => S.active_sep t p i hi j hj) hrow hbias hfar
  have hy : (∑ i, ‖Yvec I S.N (Dd S.N) H (fun j => (z j).1) J i‖^2) =
      ∑ i, ‖Yvec I S.N (Dd S.N) (hD I (Dd S.N) (S.rho t)) (S.cmpX t ht p)
        (S.Iact t p) i‖^2 := Finset.sum_congr rfl fun i _ =>
    congrArg (fun v : Pos => ‖v‖^2) (hY i).symm
  rw [hy] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
  change 0 ≤ S.innerSq t p + _ + A1 ^ 2 * (m : ℝ) +
    ((m : ℝ) + 1) ^ 2 * Bh ^ 2 / S.N + S.N * Bb ^ 2
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (S.innerSq_nonnegative t p)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
      (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hn.le))
      (mul_nonneg hn.le (sq_nonneg _))

namespace CompSetting

variable (S : CompSetting I α Mα Λ T c Cρ Cℓ)

theorem driftSum_measurable (hδ : S.DeltaGood) :
    Measurable (fun q : ℝ≥0 × Sp S.N => ∑ i, ‖S.delta q.1 q.2 i‖ ^ 2) :=
  by
    have hm (i : Fin S.N) : Measurable (fun q : ℝ≥0 × Sp S.N => S.delta q.1 q.2 i) :=
      (measurable_pi_apply i).comp hδ.2.1
    exact Finset.measurable_sum _ fun i _ => (hm i).norm.pow_const 2

theorem driftSum_integrable (hδ : S.DeltaGood) (t : ℝ≥0) :
    Integrable (fun p => ∑ i, ‖S.delta t p i‖ ^ 2) S.P := by
  obtain ⟨B,hB⟩ := hδ.2.2.1
  have hj : Measurable (fun p : Sp S.N => S.delta t p) :=
    hδ.2.1.comp (f := fun p : Sp S.N => (t,p)) (measurable_const.prodMk measurable_id)
  apply integrable_finsetSum Finset.univ
  intro i _
  have hi : Measurable (fun p : Sp S.N => S.delta t p i) := (measurable_pi_apply i).comp hj
  refine Integrable.of_bound (hi.norm.pow_const 2).aestronglyMeasurable (B^2)
    (Filter.Eventually.of_forall fun p => ?_)
  have hnon : 0 ≤ ‖S.delta t p i‖ := norm_nonneg _
  have hle := hB t p i
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ B + ‖S.delta t p i‖ by linarith)]

theorem innerCost_eq_lintegral (hδ : S.DeltaGood) (t : ℝ≥0) :
    S.innerCost t = (∫⁻ p, ENNReal.ofReal (S.innerSq t p) ∂S.P).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (S.innerSq_nonnegative t))
    (S.innerSq_integrable hδ t).aestronglyMeasurable

theorem labelCost_eq_lintegral (hδ : S.DeltaGood) (t : ℝ≥0) :
    S.labelCost t = (∫⁻ p, (S.mAct t p : ℝ≥0∞) ∂S.P).toReal := by
  unfold labelCost
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _) (S.mAct_integrable hδ t).aestronglyMeasurable]
  simp [ENNReal.ofReal_natCast]

end CompSetting

/-- The drift estimate before substituting uniform bounds on the two costs.
The costs can instead be integrated in time before applying Gronwall. -/
theorem integrand_cost_bound (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts) (Cρ Cℓ : ℝ) :
    ∃ C ≥ 0, ∃ N0 : ℕ, ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, S.DeltaGood →
      S.CompEqOriginal → S.CompEntropyTime → N0 ≤ S.N → ∀ t : ℝ≥0, t ≤ T →
    S.drift2 t ≤ C * (S.calA t + (Dd S.N)⁻¹ + S.labelCost t + S.innerCost t +
      (S.N : ℝ) * Dd S.N ^ (2 * (d0 - 2))) := by
  obtain ⟨C0,hC0,K,hK,hpt⟩ := pointwise_drift_decomp I
  obtain ⟨Bh,hBh,hfar⟩ := hD_uniform I Cρ
  obtain ⟨B0,Nb,hbias⟩ := bias_bound I α Mα Λ T c Cρ Cℓ
  obtain ⟨Cy,Ny,hy⟩ := Y_second_moment_integrable I α Mα Λ T c Cρ Cℓ
  let A := (K * max c.A 0)^2 + 2*Bh^2
  let B := max B0 0
  let C := max Cy 0 + 2*Bh^2 + A + 1 + B^2
  have hC : 0 ≤ C := by dsimp [C,A]; positivity
  have hσ : 0 < 2*I.σ := by linarith [I.σ_pos]
  refine ⟨C0*C/(2*I.σ), by positivity, max Nb Ny,
    fun S hδ he hEt hN t ht => ?_⟩
  have hn1 : 1 ≤ S.N := by have := S.hN; omega
  have hn : 0 < (S.N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn1
  have hnr : 1 ≤ (S.N : ℝ) := by exact_mod_cast hn1
  let D := Dd S.N
  have hD : 0 < D := Real.rpow_pos_of_pos hn _
  have hD1 : D ≤ 1 :=
    (Real.rpow_le_rpow_of_nonpos (by norm_num) hnr (by norm_num)).trans_eq (Real.one_rpow _)
  have hDi : 1 ≤ D⁻¹ := (one_le_inv₀ hD).2 hD1
  let R := (S.N : ℝ) * D ^ (2 * (d0 - 2))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have : IsProbabilityMeasure (S.rho t) := S.probabilityRho t ht
  have hρ := S.hρ t ⟨t.2, NNReal.coe_le_coe.mpr ht⟩
  let Y (p : Sp S.N) := ∑ i, ‖Yvec I S.N D (VPFPChaos.hD I D (S.rho t)) (S.cmpX t ht p) (S.Iact t p) i‖ ^ 2
  have hYi := (hy S hδ he hEt (by omega) t ht).1
  have hYb := (hy S hδ he hEt (by omega) t ht).2
  have hI := S.innerSq_integrable hδ t
  have hM := S.mAct_integrable hδ t
  let Bb := B * D ^ (d0-2)
  have hbias' (x : Pos) :
      ‖VPFPChaos.hD I D (S.rho t) x - canonicalField I S.f t x‖ ≤ Bb :=
    (hbias S (by omega) t ht x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hD.le _))
  have hh := hpt S he t ht Bb Bh hbias' (hfar S.N hn1 (S.rho t) hρ)
  let main (p : Sp S.N) := S.innerSq t p + Y p + A * (S.mAct t p : ℝ) + 2*Bh^2 + B^2*R
  have hmain : Integrable main S.P := (((hI.add hYi).add (hM.const_mul A)).add (integrable_const _)).add (integrable_const _)
  have hh' : ∀ᵐ p ∂S.P, (2*I.σ) * (∑ i, ‖S.delta t p i‖ ^ 2) ≤ C0 * main p := by
    filter_upwards [hh] with p hp
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    let m := (S.mAct t p : ℝ)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hmN : m ≤ S.N := by
      change (S.mAct t p : ℝ) ≤ S.N
      exact_mod_cast (show S.mAct t p ≤ S.N by unfold CompSetting.mAct; split <;> omega)
    have hm2 : (m+1)^2 * Bh^2 / S.N ≤ 2*(m+1)*Bh^2 := by
      apply (div_le_iff₀ hn).mpr
      have hml : m+1 ≤ 2*(S.N : ℝ) := by linarith
      have hm1 : 0 ≤ m+1 := by positivity
      calc
        _ ≤ (2*(S.N : ℝ)) * (m+1) * Bh^2 :=
          mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_mul_of_nonneg_right hml hm1) (sq_nonneg _)
        _ = _ := by ring
    have hBpow : (S.N : ℝ) * Bb^2 = B^2 * R := by
      unfold Bb R
      rw [mul_pow, ← Real.rpow_natCast (D ^ (d0-2)) 2, ← Real.rpow_mul hD.le]
      norm_num [mul_comm, mul_left_comm, mul_assoc]
    change S.innerSq t p + Y p + (K * max c.A 0)^2 * m + _ + _ ≤ _
    rw [hBpow]
    unfold main A
    change _ ≤ S.innerSq t p + Y p + ((K * max c.A 0)^2 + 2*Bh^2)*m + 2*Bh^2 + B^2*R
    nlinarith only [hm2]
  have hInt := integral_mono_ae ((S.driftSum_integrable hδ t).const_mul (2*I.σ))
    (hmain.const_mul C0) hh'
  have heq : (∫ p, main p ∂S.P) = S.innerCost t + (∫ p, Y p ∂S.P) + A*S.labelCost t + 2*Bh^2 + B^2*R := by
    let M (p : Sp S.N) := (S.mAct t p : ℝ)
    have ha : Integrable (fun p => S.innerSq t p + Y p) S.P := hI.add hYi
    have hb : Integrable (fun p => (S.innerSq t p + Y p) + A * M p) S.P := ha.add (hM.const_mul A)
    have hc' : Integrable (fun p => (S.innerSq t p + Y p) + A * M p + 2*Bh^2) S.P :=
      hb.add (integrable_const _)
    calc
      _ = (∫ p, (S.innerSq t p + Y p) + A * M p + 2*Bh^2 ∂S.P) + (∫ _p : Sp S.N, B^2*R ∂S.P) :=
        integral_add hc' (integrable_const _)
      _ = ((∫ p, (S.innerSq t p + Y p) + A * M p ∂S.P) + 2*Bh^2) + B^2*R := by
        have hEq : (∫ p, (S.innerSq t p + Y p) + A * M p + 2*Bh^2 ∂S.P) =
          (∫ p, (S.innerSq t p + Y p) + A * M p ∂S.P) + ∫ _p : Sp S.N, 2*Bh^2 ∂S.P :=
          integral_add hb (integrable_const _)
        rw [hEq]; simp
      _ = _ := by
        have hEq : (∫ p, (S.innerSq t p + Y p) + A * M p ∂S.P) =
          (∫ p, S.innerSq t p + Y p ∂S.P) + ∫ p, A * M p ∂S.P := integral_add ha (hM.const_mul A)
        rw [hEq, integral_add hI hYi, integral_const_mul]
        rfl
  rw [integral_const_mul, integral_const_mul, heq] at hInt
  change (2*I.σ) * S.drift2 t ≤ _ at hInt
  let F := S.calA t + D⁻¹ + S.labelCost t + S.innerCost t + R
  have hF : 0 ≤ F := add_nonneg (add_nonneg (add_nonneg (add_nonneg (S.calA_nonnegative t)
    (inv_nonneg.mpr hD.le)) (S.labelCost_nonnegative t)) (S.innerCost_nonnegative t)) hR
  have hmainMax : S.innerCost t + (∫ p, Y p ∂S.P) + A*S.labelCost t + 2*Bh^2 + B^2*R ≤ C*F := by
    have hY : (∫ p, Y p ∂S.P) ≤ max Cy 0 * F := by
      change (∫ p, Y p ∂S.P) ≤ Cy * (S.calA t + D⁻¹ + S.labelCost t) at hYb
      refine hYb.trans ?_
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
        change 0 ≤ S.calA t + D⁻¹ + S.labelCost t
        exact add_nonneg (add_nonneg (S.calA_nonnegative t) (inv_nonneg.mpr hD.le)) (S.labelCost_nonnegative t))).trans
        (mul_le_mul_of_nonneg_left (by dsimp [F]; linarith [S.innerCost_nonnegative t]) (le_max_right _ _))
    have hM' : A*S.labelCost t ≤ A*F := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [A]; positivity)
      dsimp [F]
      linarith [S.calA_nonnegative t,S.innerCost_nonnegative t]
    have hC' : 2*Bh^2 ≤ (2*Bh^2)*F := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show 1 ≤ F by dsimp [F]; linarith [S.calA_nonnegative t,S.labelCost_nonnegative t,S.innerCost_nonnegative t])
        (mul_nonneg (by norm_num) (sq_nonneg _))
    have hI' : S.innerCost t ≤ F := by
      dsimp [F]
      linarith [S.calA_nonnegative t,S.labelCost_nonnegative t]
    have hR' : B^2 * R ≤ B^2 * F := mul_le_mul_of_nonneg_left
      (by dsimp [F]; linarith [S.calA_nonnegative t,S.labelCost_nonnegative t,S.innerCost_nonnegative t]) (sq_nonneg _)
    dsimp [C]
    nlinarith only [hY,hM',hC',hI',hR']
  have hh'' := hInt.trans (mul_le_mul_of_nonneg_left hmainMax hC0)
  change S.drift2 t ≤ C0*C/(2*I.σ)*F
  rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
  simpa only [mul_comm (S.drift2 t), mul_assoc] using hh''

/-- The uniform E5 drift bound, obtained by substituting the E3 cost estimates. -/
theorem integrand_bound (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts) (Cρ Cℓ : ℝ) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, S.DeltaGood →
      S.CompEqOriginal → S.CompEntropyTime → N0 ≤ S.N → ∀ t : ℝ≥0, t ≤ T →
    S.drift2 t ≤ C * (S.calA t + (Dd S.N)⁻¹ + (S.N : ℝ) ^ 2 * bR S.N ^ (d0 - 1) +
      bR S.N ^ (d0 - 4) + (S.N : ℝ) ^ (1 + 1 / 256 : ℝ) * Dd S.N ^ (2 * (d0 - 2))) := by
  obtain ⟨C,hC,N,h⟩ := integrand_cost_bound I α Mα Λ T c Cρ Cℓ
  obtain ⟨Cl,Nl,hl⟩ := labels_bound I α Mα Λ T c Cρ Cℓ
  obtain ⟨Ci,Ni,hi⟩ := inner_bound I α Mα Λ T c Cρ Cℓ
  let K := 2 + max Cl 0 + max Ci 0
  refine ⟨C*K,max N (max Nl Ni),fun S hd he hEt hN t ht => ?_⟩
  have hn1 : (1 : ℝ) ≤ S.N := by exact_mod_cast (show 1 ≤ S.N by have := S.hN; omega)
  have hn : (0 : ℝ) < S.N := by linarith
  have hb : 0 < bR S.N := Real.rpow_pos_of_pos hn _
  have hD : 0 < Dd S.N := Real.rpow_pos_of_pos hn _
  let L := (S.N : ℝ)^2 * bR S.N ^ (d0-1)
  let P := bR S.N ^ (d0-4)
  let Q := (S.N : ℝ) ^ (1 + 1/256 : ℝ) * Dd S.N ^ (2*(d0-2))
  let F := S.calA t + (Dd S.N)⁻¹ + L + P + Q
  have hL : 0 ≤ L := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hb.le _)
  have hP : 0 ≤ P := Real.rpow_nonneg hb.le _
  have hQ : 0 ≤ Q := mul_nonneg (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hD.le _)
  have hE := S.calA_nonnegative t
  have hDinv := inv_nonneg.mpr hD.le
  have hLab : S.labelCost t ≤ max Cl 0 * L := by
    rw [S.labelCost_eq_lintegral hd]
    have hraw : (∫⁻ p, (S.mAct t p : ℝ≥0∞) ∂S.P) ≤ ENNReal.ofReal (Cl*L) := by
      simpa only [L,mul_assoc] using hl S (by omega) t ht
    have hh := hraw.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left Cl 0) hL))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (le_max_right Cl 0) hL))
  have hIn : S.innerCost t ≤ max Ci 0 * (P+Q) := by
    rw [S.innerCost_eq_lintegral hd]
    have hh := (hi S (by omega) t ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left Ci 0) (add_nonneg hP hQ)))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (le_max_right Ci 0) (add_nonneg hP hQ)))
  have hBI : (S.N : ℝ)*Dd S.N ^ (2*(d0-2)) ≤ Q := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hD.le _)
    nth_rw 1 [← Real.rpow_one (S.N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hLF : L ≤ F := by dsimp [F]; linarith
  have hIQF : P+Q ≤ F := by dsimp [F]; linarith
  have hQF : Q ≤ F := by dsimp [F]; linarith
  have hAF : S.calA t + (Dd S.N)⁻¹ ≤ F := by dsimp [F]; linarith
  change S.drift2 t ≤ C*K*F
  rw [mul_assoc]
  refine (h S hd he hEt (by omega) t ht).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hLab' := hLab.trans (mul_le_mul_of_nonneg_left hLF (le_max_right Cl 0))
  have hIn' := hIn.trans (mul_le_mul_of_nonneg_left hIQF (le_max_right Ci 0))
  dsimp [K]
  nlinarith only [hAF,hLab',hIn',hBI.trans hQF]
end VPFPChaos.Endgame
