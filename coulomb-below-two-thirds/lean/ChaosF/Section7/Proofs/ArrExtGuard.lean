module

public import ChaosF.Section7.Proofs.ArrExtCost

/-! # A measurable truncation determined by the two external colours -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

private theorem arr_ext_cost_aux {Ω : Type} [MeasurableSpace Ω] (t x y v w u : Ω → ℝ) (a : ℝ)
    (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) (hv : Measurable v)
    (hw : Measurable w) (hu : Measurable u) :
    Measurable fun p => t p * ((x p + y p + a*(1+v p)) + a*(w p+u p)) := by
  fun_prop

private theorem arr_ext_cost_comp (T : Phase → Phase → ℝ) (V : Pos → Phase → ℝ)
    (a : ℝ) (hv : Measurable (Function.uncurry V))
    (ht : Measurable (Function.uncurry T))
    {Ω : Type} [MeasurableSpace Ω] (A : Ω → Phase → ℝ) (z : Ω → Phase)
    (w : Ω → Fin 2 → Phase) (ha : Measurable (Function.uncurry A))
    (hz : Measurable z) (hw : Measurable w) :
    Measurable fun p => T (z p) (w p 0)*((A p (w p 0)+A p (z p)+a*(1+V (z p).2 (w p 0)))+a*(V (w p 0).2 (w p 1)+V (z p).2 (w p 1))) := by
  have hx : Measurable (fun p => w p 0) := (measurable_pi_apply (0:Fin 2)).comp hw
  have hy : Measurable (fun p => w p 1) := (measurable_pi_apply (1:Fin 2)).comp hw
  have hm : Measurable (fun p => T (z p) (w p 0)) := ht.comp (hz.prodMk hx)
  have h₁ : Measurable (fun p => A p (w p 0)) := ha.comp (measurable_id.prodMk hx)
  have h₂ : Measurable (fun p => A p (z p)) := ha.comp (measurable_id.prodMk hz)
  have h₃ : Measurable (fun p => V (z p).2 (w p 0)) := hv.comp (hz.snd.prodMk hx)
  have h₄ : Measurable (fun p => V (w p 0).2 (w p 1)) := hv.comp (hx.snd.prodMk hy)
  have h₅ : Measurable (fun p => V (z p).2 (w p 1)) := hv.comp (hz.snd.prodMk hy)
  exact arr_ext_cost_aux _ _ _ _ _ _ a hm h₁ h₂ h₃ h₄ h₅

theorem arr_ext_cost_meas {N : ℕ} {F : Pred} {L : Restart N} {b : Bool}
    (ht : Measurable (Function.uncurry (arr_rep_tw F L b)))
    {Ω : Type} [MeasurableSpace Ω] (A : Ω → Phase → ℝ) (z : Ω → Phase)
    (w : Ω → Fin 2 → Phase) (ha : Measurable (Function.uncurry A))
    (hz : Measurable z) (hw : Measurable w) :
    Measurable fun p => arr_ext_cost F L b (A p) (z p) (w p) := by
  exact arr_ext_cost_comp _ _ L.sq (arr_ext_V_meas N) ht A z w ha hz hw

variable {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
  (A : Config N → Phase → ℝ) (K : Finset (Fin N)) (M U : ℝ)

noncomputable def arr_ext_keep (Z : Config N) : Finset (Fin N) :=
  K.filter fun k => arr_ext_P F L b (A Z) (Z k) ≤ ENNReal.ofReal (M / likelihoodScale N)

noncomputable def arr_ext_total (Z : Config N) : ℝ≥0∞ :=
  ∑ k ∈ arr_ext_keep F L b A K M Z, arr_ext_P F L b (A Z) (Z k)

noncomputable def arr_ext_guard {Ω α ι : Type} (S : Finset ι)
    (P : ι → Ω → ℝ≥0∞) (g : ι → Ω → α → ℝ)
    (R B : ℝ≥0∞) (Z : Ω) (w : α) : ℝ :=
  if (∑ k ∈ S.filter (fun k => P k Z ≤ R), P k Z) ≤ B then
    ∑ k ∈ S.filter (fun k => P k Z ≤ R), g k Z w else 0

noncomputable def arr_ext_price : Config N → (Fin 2 → Phase) → ℝ :=
  arr_ext_guard K (fun k Z => arr_ext_P F L b (A Z) (Z k))
    (fun k Z w => arr_ext_cost F L b (A Z) (Z k) w)
    (ENNReal.ofReal (M / likelihoodScale N)) (ENNReal.ofReal U)

theorem arr_ext_price_eq (Z : Config N) (w : Fin 2 → Phase) :
    arr_ext_price F L b A K M U Z w =
      if arr_ext_total F L b A K M Z ≤ ENNReal.ofReal U then
        ∑ k ∈ arr_ext_keep F L b A K M Z, arr_ext_cost F L b (A Z) (Z k) w
      else 0 := rfl

variable [IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' b))]

include F L b in
theorem arr_ext_P_meas (ht : Measurable (Function.uncurry (arr_rep_tw F L b)))
    (ha : Measurable (Function.uncurry A)) :
    Measurable (Function.uncurry fun Z => arr_ext_P F L b (A Z)) := by
  let Ω := (Config N × Phase) × (Fin 2 → Phase)
  have hA : Measurable (Function.uncurry fun p : Ω => A p.1.1) :=
    ha.comp (measurable_fst.fst.fst.prodMk measurable_snd)
  exact ((arr_ext_cost_meas ht _ _ _ hA measurable_fst.snd measurable_snd).ennreal_ofReal).lintegral_prod_right'

private theorem arr_ext_guard_aux {Ω α ι : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    (S : Finset ι) (P : ι → Ω → ℝ≥0∞) (g : ι → Ω → α → ℝ)
    (R B : ℝ≥0∞) (hp : ∀ k, Measurable (P k))
    (hg : ∀ k, Measurable (Function.uncurry (g k))) :
    Measurable (Function.uncurry (arr_ext_guard S P g R B)) := by
  unfold Function.uncurry arr_ext_guard
  simp_rw [Finset.sum_filter]
  have hm (k : ι) : Measurable (fun p : Ω × α => P k p.1) := (hp k).comp measurable_fst
  refine Measurable.ite (measurableSet_le ?_ measurable_const) ?_ measurable_const
  · exact Finset.measurable_sum _ fun k _ =>
      Measurable.ite (measurableSet_le (hm k) measurable_const) (hm k) measurable_const
  exact Finset.measurable_sum _ fun k _ =>
    Measurable.ite (measurableSet_le (hm k) measurable_const) (hg k) measurable_const

theorem arr_ext_cost_k (ht : Measurable (Function.uncurry (arr_rep_tw F L b)))
    (ha : Measurable (Function.uncurry A)) (k : Fin N) :
    Measurable (fun p : Config N × (Fin 2 → Phase) =>
      arr_ext_cost F L b (A p.1) (p.1 k) p.2) := by
  let Ω := Config N × (Fin 2 → Phase)
  have hA : Measurable (Function.uncurry fun p : Ω => A p.1) :=
    ha.comp (measurable_fst.fst.prodMk measurable_snd)
  exact arr_ext_cost_meas ht (fun p : Ω => A p.1) (fun p => p.1 k) Prod.snd hA
    ((measurable_pi_apply k).comp measurable_fst) measurable_snd

private theorem arr_ext_diag_aux (P : Config N → Phase → ℝ≥0∞)
    (h : Measurable (Function.uncurry P)) (k : Fin N) :
    Measurable (fun Z => P Z (Z k)) :=
  h.comp (measurable_id.prodMk (measurable_pi_apply k))

theorem arr_ext_diag (ht : Measurable (Function.uncurry (arr_rep_tw F L b)))
    (ha : Measurable (Function.uncurry A)) (k : Fin N) :
    Measurable (fun Z => arr_ext_P F L b (A Z) (Z k)) :=
  arr_ext_diag_aux (fun Z => arr_ext_P F L b (A Z)) (arr_ext_P_meas F L b A ht ha) k

theorem arr_ext_price_meas (ht : Measurable (Function.uncurry (arr_rep_tw F L b)))
    (ha : Measurable (Function.uncurry A)) :
    Measurable (Function.uncurry (arr_ext_price F L b A K M U)) :=
  arr_ext_guard_aux K (fun k Z => arr_ext_P F L b (A Z) (Z k))
    (fun k Z w => arr_ext_cost F L b (A Z) (Z k) w)
    (ENNReal.ofReal (M / likelihoodScale N)) (ENNReal.ofReal U)
    (arr_ext_diag F L b A ht ha) (arr_ext_cost_k F L b A ht ha)

theorem arr_ext_price_congr {X Y : Config N} (he : A X = A Y)
    (hk : ∀ i∈K, X i = Y i) :
    arr_ext_price F L b A K M U X = arr_ext_price F L b A K M U Y := by
  have h : arr_ext_keep F L b A K M X = arr_ext_keep F L b A K M Y := by
    apply Finset.filter_congr
    intro i hi
    rw [he,hk i hi]
  have hh : arr_ext_total F L b A K M X = arr_ext_total F L b A K M Y := by
    unfold arr_ext_total
    rw [h,he]
    exact Finset.sum_congr rfl fun i hi => by rw [hk i (Finset.mem_filter.mp hi).1]
  funext w
  rw [arr_ext_price_eq,arr_ext_price_eq]
  rw [hh,h,he]
  split
  · exact Finset.sum_congr rfl fun i hi => by rw [hk i (Finset.mem_filter.mp hi).1]
  · rfl

theorem arr_ext_price_shift (Z : Config N) (w : Fin 2 → Phase) (ξ : Pos) :
    arr_ext_price F L b A K M U Z (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2)) =
      arr_ext_price F L b A K M U Z w := by
  simp only [arr_ext_price_eq,arr_ext_cost,arr_ext_V,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),Function.update_self]

theorem arr_ext_price_good (ht : Measurable (Function.uncurry (arr_rep_tw F L b)))
    (ha : Measurable (Function.uncurry A)) (hnn : ∀ Z x, 0 ≤ A Z x)
    (hU : 0 ≤ U) (J : Finset (Fin N))
    (hj : ∀ X Y : Config N, (∀ i∈J, X i = Y i) → A X = A Y) :
    arr_ExtPrice F L b (J ∪ K) (arr_ext_price F L b A K M U) ((N:ℝ)^2 * U) := by
  refine ⟨by positivity, arr_ext_price_meas F L b A K M U ht ha,
    fun X Y he => arr_ext_price_congr F L b A K M U
      (hj X Y (fun i hi => he i (Finset.mem_union_left _ hi)))
      (fun i hi => he i (Finset.mem_union_right _ hi)), arr_ext_price_shift F L b A K M U, ?_⟩
  intro X
  rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  let S := arr_ext_keep F L b A K M X
  have hm (k : Fin N) : Measurable (fun w => arr_ext_cost F L b (A X) (X k) w) := by
    have hA : Measurable (Function.uncurry (fun _ : Fin 2 → Phase => A X)) :=
      (ha.of_uncurry_left (x:=X)).comp measurable_snd
    exact arr_ext_cost_meas ht _ _ _ hA measurable_const measurable_id
  by_cases h : arr_ext_total F L b A K M X ≤ ENNReal.ofReal U
  · have he (w : Fin 2 → Phase) : ENNReal.ofReal (arr_ext_price F L b A K M U X w) =
        ∑ k ∈ S, ENNReal.ofReal (arr_ext_cost F L b (A X) (X k) w) := by
      rw [arr_ext_price_eq,ite_eq_left h]
      exact ENNReal.ofReal_sum_of_nonneg (fun k _ => arr_ext_cost_nn F L b (hnn X) _ _)
    simp_rw [he]
    rw [lintegral_finsetSum S (f := fun k w => ENNReal.ofReal (arr_ext_cost F L b (A X) (X k) w))
      (fun k _ => (hm k).ennreal_ofReal)]
    exact h
  simp [arr_ext_price_eq,h]

end ChaosF.Proofs
