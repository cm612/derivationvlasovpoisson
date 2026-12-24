module

public import RepulsiveChaos.Likelihood.Outer.RawRows

/-! A05: inverse-cube visit bounds and raw primitive estimates assembled. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The two elementary uniform caps for the middle force, including x=0. -/
theorem outer_middle_caps {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    {δ σ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hRτ : radiusR δ N ≤ avgTau δ N) (hεR : coreRadius δ N < radiusR δ N)
    {B : ℝ} (hB : 0 ≤ B)
    (hDb : ∀ x : Pos, x ≠ 0 → ‖fderiv ℝ (middleForce χ δ σ N) x‖ ≤ B/‖x‖^3) :
    (∀ x, ‖middleForce χ δ σ N x‖ ≤ 1/(radiusR δ N)^2) ∧
    (∀ x, ‖fderiv ℝ (middleForce χ δ σ N) x‖ ≤ B/(radiusR δ N)^3) := by
  let R := radiusR δ N
  let K := middleForce χ δ σ N
  have hR : 0 < R := (coreRadius_pos hN δ).trans hεR
  have hsm := outer_middle_smooth (σ:=σ) hχ hN hRτ hεR
  change (∀ x, ‖K x‖ ≤ 1/R^2) ∧ (∀ x, ‖fderiv ℝ K x‖ ≤ B/R^3)
  refine ⟨?_,?_⟩
  · intro x
    by_cases hx : ‖x‖ < R
    · rw [show K x=0 from (hsm.2.2.2 x (Or.inl hx)).1,norm_zero]; positivity
    · have h := hsm.2.2.1 x
      rw [norm_coulombKernel_eq,abs_one,one_mul,Real.rpow_neg (norm_nonneg _),Real.rpow_two] at h
      rw [← one_div] at h
      exact h.trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ hR.le (le_of_not_gt hx) 2))
  · intro x
    by_cases hx : ‖x‖ < R
    · rw [show fderiv ℝ K x=0 from (hsm.2.2.2 x (Or.inl hx)).2,norm_zero]; positivity
    · have hn : R ≤ ‖x‖ := le_of_not_gt hx
      exact (hDb x (norm_pos_iff.mp (hR.trans_le hn))).trans
        (div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ hR.le hn 3))

/-- Extension of the visit bound to all radii, and replacement of φ by the
smooth global extension within the averaging window. -/
theorem outer_weight_visit {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {φ ψ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ)
    (hψC : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => ψ p.1 p.2.1 p.2.2))
    {t τ V τ₀ : ℝ} (ht : averagingWindow T pad τ t) (hτ₀ : τ ≤ τ₀) (hV : 1 ≤ V)
    (heq : ∀ u ∈ Icc 0 τ, φ (t+u) t = ψ (t+u) t)
    (hvisit : ∀ r, 0 < r → r ≤ τ → ∀ z z',
      (∫ u in Icc 0 τ, if ‖(φ (t+u) t z).1-(φ (t+u) t z').1‖ ≤ 2*r then
        min 1 (r+‖(φ (t+u) t z).2-(φ (t+u) t z').2‖) else 0) ≤ V*r)
    (z z' : Phase) :
    ∀ r, 0 < r →
      (∫ u in Icc 0 τ, if ‖(ψ (t+u) t z).1-(ψ (t+u) t z').1‖ ≤ 2*r then
        min 1 (r+‖(ψ (t+u) t z).2-(ψ (t+u) t z').2‖) else 0) ≤ V*r := by
  intro r hr
  by_cases hrt : r ≤ τ
  · have he : (∫ u in Icc 0 τ, if ‖(ψ (t+u) t z).1-(ψ (t+u) t z').1‖ ≤ 2*r then
        min 1 (r+‖(ψ (t+u) t z).2-(ψ (t+u) t z').2‖) else 0) =
      ∫ u in Icc 0 τ, if ‖(φ (t+u) t z).1-(φ (t+u) t z').1‖ ≤ 2*r then
        min 1 (r+‖(φ (t+u) t z).2-(φ (t+u) t z').2‖) else 0 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      simp only [heq u hu]
    rw [he]
    exact hvisit r hr hrt z z'
  · let d : ℝ → ℝ := fun u => ‖(ψ (t+u) t z).1-(ψ (t+u) t z').1‖
    let v : ℝ → ℝ := fun u => ‖(ψ (t+u) t z).2-(ψ (t+u) t z').2‖
    let U : ℝ → ℝ := fun u => if d u ≤ 2*r then min 1 (r+v u) else 0
    have hc (w : Phase) : Continuous (fun u => ψ (t+u) t w) :=
      hψC.continuous.comp (by fun_prop : Continuous (fun u : ℝ => (t+u,t,w)))
    have hd : Continuous d := ((hc z).fst.sub (hc z').fst).norm
    have hv : Continuous v := ((hc z).snd.sub (hc z').snd).norm
    have hUm : Measurable U := Measurable.ite (measurableSet_le hd.measurable measurable_const)
      (measurable_const.min (measurable_const.add hv.measurable)) measurable_const
    let μ : Measure ℝ := volume.restrict (Icc 0 τ)
    haveI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
    have hU0 (u : ℝ) : 0 ≤ U u := by
      dsimp [U]; split
      · exact le_min zero_le_one (add_nonneg hr.le (norm_nonneg _))
      · norm_num
    have hU1 (u : ℝ) : U u ≤ 1 := by dsimp [U]; split; exact min_le_left _ _; norm_num
    have hi : Integrable U μ := Integrable.of_bound hUm.aestronglyMeasurable 1
      (ae_of_all _ fun u => by rw [Real.norm_of_nonneg (hU0 u)]; exact hU1 u)
    change (∫ u, U u ∂μ) ≤ V*r
    calc _ ≤ ∫ _u, (1:ℝ) ∂μ := integral_mono hi (integrable_const _) hU1
      _ = τ := by simp [integral_const,Measure.real,μ,Real.volume_Icc,ht.2.2.le]
      _ ≤ V*r := (le_of_lt (lt_of_not_ge hrt)).trans (le_mul_of_one_le_left hr.le hV)


/-- A localized inverse cube from the derivative of the middle kernel. -/
theorem outer_middle_weight_major {K : Pos → Pos} {R τ B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B)
    (hDb : ∀ x : Pos, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ B/‖x‖^3)
    (hzero : ∀ x : Pos, ‖x‖ < R ∨ 2*τ < ‖x‖ → fderiv ℝ K x = 0)
    (x : Pos) (v : ℝ) (hv : 0 ≤ v) :
    min 1 (‖x‖+v)*‖fderiv ℝ K x‖ ≤ B *
      (if R ≤ ‖x‖ ∧ ‖x‖ ≤ 2*τ then min 1 (‖x‖+v)/(‖x‖)^3 else 0) := by
  have hm : 0 ≤ min 1 (‖x‖+v) := le_min zero_le_one (add_nonneg (norm_nonneg _) hv)
  by_cases hh : R ≤ ‖x‖ ∧ ‖x‖ ≤ 2*τ
  · rw [if_pos hh]
    exact (mul_le_mul_of_nonneg_left (hDb x (norm_pos_iff.mp (hR.trans_le hh.1))) hm).trans_eq (by ring)
  · have hh' : ‖x‖ < R ∨ 2*τ < ‖x‖ := by
      by_cases h : ‖x‖ < R
      · exact Or.inl h
      · exact Or.inr (lt_of_not_ge fun hx => hh ⟨le_of_not_gt h,hx⟩)
    rw [if_neg hh,hzero x hh', norm_zero,mul_zero,mul_zero]

/-- Scalar time-weight estimate, kept separate from the large proof of
regularity to avoid unfolding the reference field in the arithmetic. -/
theorem outer_time_major_arith {C L B τ R u m k dk w : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B) (hu : 0 ≤ u) (hut : u ≤ τ)
    (hw : 0 ≤ w) (hk : k ≤ 1/R^2) (hd : m*dk ≤ B*w) :
    C*L*k + 2*C*m*(dk*(u*L)) ≤ C*L/R^2 + (2*C*τ*L*B)*w := by
  have h1 := mul_le_mul_of_nonneg_left hk (mul_nonneg hC hL)
  have h2 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*C*u*L by positivity)
  have h3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hut (show 0 ≤ 2*C by positivity)) hL)
    (mul_nonneg hB hw)
  calc
    _ = (C*L)*k + (2*C*u*L)*(m*dk) := by ring
    _ ≤ (C*L)*(1/R^2) + (2*C*u*L)*(B*w) := add_le_add h1 h2
    _ ≤ (C*L)*(1/R^2) + (2*C*τ*L)*(B*w) := add_le_add le_rfl h3
    _ = _ := by ring

/-- Integrate a scalar majorant from the inverse-cube visit estimate. -/
theorem outer_time_integral_major {R τ V C L B : ℝ}
    (hR : 0 < R) (hτ : 0 < τ) (hV : 0 ≤ V) (hC : 0 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (F d v : ℝ → ℝ) (hd : Measurable d) (hv : Measurable v)
    (hd0 : ∀ u, 0 ≤ d u) (hv0 : ∀ u, 0 ≤ v u)
    (hFi : IntegrableOn F (Icc 0 τ))
    (hvisit : ∀ r, 0 < r → (∫ u in Icc 0 τ,
      if d u ≤ 2*r then min 1 (r+v u) else 0) ≤ V*r)
    (hpt : ∀ u ∈ Icc 0 τ, F u ≤ C*L/R^2 + (2*C*τ*L*B)*
      (if R ≤ d u ∧ d u ≤ 2*τ then min 1 (d u+v u)/(d u)^3 else 0)) :
    (∫ u in Icc 0 τ, F u) ≤ (C*L+8*C*L*B*V)*τ/R^2 := by
  let U : ℝ → ℝ := fun u => if R ≤ d u ∧ d u ≤ 2*τ then min 1 (d u+v u)/(d u)^3 else 0
  have hUb : (∫ u in Icc 0 τ, U u) ≤ 4*V/R^2 :=
    outer_inverseCube_visit R τ V hR hτ hV d v hd hv hd0 hv0 hvisit
  have hU0 (u : ℝ) : 0 ≤ U u := by
    dsimp [U]; split
    · exact div_nonneg (le_min zero_le_one (add_nonneg (hd0 u) (hv0 u))) (pow_nonneg (hd0 u) _)
    · norm_num
  let μ : Measure ℝ := volume.restrict (Icc 0 τ)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
  have hUi : Integrable U μ := by
    have hm : Measurable U := Measurable.ite
      ((measurableSet_le measurable_const hd).inter (measurableSet_le hd measurable_const))
      ((measurable_const.min (hd.add hv)).div (hd.pow_const 3)) measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable (1/R^3) (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (hU0 u)]
    dsimp [U]
    split
    · rename_i hdu
      have hdpos : 0 < d u := hR.trans_le hdu.1
      exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ hR.le hdu.1 3))
    · positivity
  change (∫ u, F u ∂μ) ≤ (C*L+8*C*L*B*V)*τ/R^2
  calc _ ≤ ∫ u, C*L/R^2 + (2*C*τ*L*B)*U u ∂μ :=
      integral_mono_ae hFi ((integrable_const _).add (hUi.const_mul _))
        (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu; exact hpt u hu)
    _ = (C*L/R^2)*τ + (2*C*τ*L*B)*(∫ u, U u ∂μ) := by
      rw [integral_add (integrable_const _) (hUi.const_mul _),integral_const,integral_const_mul]
      simp [Measure.real,μ,Real.volume_Icc,hτ.le,mul_comm]
    _ ≤ (C*L/R^2)*τ + (2*C*τ*L*B)*(4*V/R^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hUb (by positivity))
    _ = _ := by ring

set_option maxHeartbeats 100000 in
theorem outer_weightVel_time_generic {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hK : ContDiff ℝ 1 K)
    {R τ : ℝ} (hR : 0 < R)
    (hKsup : ∀ x, ‖K x‖ ≤ 1/R^2)
    (hzero : ∀ x : Pos, ‖x‖ < R ∨ 2*τ < ‖x‖ → fderiv ℝ K x = 0)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψC : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => ψ p.1 p.2.1 p.2.2))
    {t : ℝ} (ht : averagingWindow T pad τ t)
    {L V B : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hD : ∀ u ∈ Icc 0 τ, ∀ x v, ‖fderiv ℝ (fun w : Pos => ψ (t+u) t (x,w)) v‖ ≤ L)
    (hX : ∀ u ∈ Icc 0 τ, ∀ x v, ‖fderiv ℝ (fun w : Pos => (ψ (t+u) t (x,w)).1) v‖ ≤ u*L)
    (hDb : ∀ x : Pos, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ B/‖x‖^3)
    (hvisit : ∀ r, 0 < r → ∀ z z',
      (∫ u in Icc 0 τ, if ‖(ψ (t+u) t z).1-(ψ (t+u) t z').1‖ ≤ 2*r then
        min 1 (r+‖(ψ (t+u) t z).2-(ψ (t+u) t z').2‖) else 0) ≤ V*r)
    (z z' : Phase) :
    (∫ u in Icc 0 τ, ‖outerWeightVel f K ψ t τ z z' u‖) ≤ (C*L+8*C*L*B*V)*τ/R^2 := by
  have hτ : 0 < τ := ht.2.2
  have hC := hf.C_pos
  have hψ (u : ℝ) (_ : u ∈ Icc 0 τ) : Differentiable ℝ (ψ (t+u) t) :=
    by
      have hm : ContDiff ℝ 1 (fun z : Phase => (t+u,t,z)) := by fun_prop
      exact (hψC.comp hm).differentiable one_ne_zero
  let d : ℝ → ℝ := fun u => ‖(ψ (t+u) t z).1-(ψ (t+u) t z').1‖
  let v : ℝ → ℝ := fun u => ‖(ψ (t+u) t z).2-(ψ (t+u) t z').2‖
  have hc (w : Phase) : Continuous (fun u => ψ (t+u) t w) :=
    hψC.continuous.comp (by fun_prop : Continuous (fun u : ℝ => (t+u,t,w)))
  have hd : Continuous d := ((hc z).fst.sub (hc z').fst).norm
  have hv : Continuous v := ((hc z).snd.sub (hc z').snd).norm
  have hDcont : ContinuousOn (fun u => outerWeightVel f K ψ t τ z z' u) (Icc 0 τ) :=
    by
      have hcW := (outer_weight_continuous (f:=f) (K:=K) (ψ:=ψ) hf hK hψC ht).2
      let pmap : ℝ → (Phase × Phase) × ℝ := fun u => ((z,z'),u)
      have hm : Continuous pmap := continuous_const.prodMk continuous_id
      have hmaps : MapsTo pmap (Icc 0 τ) (univ ×ˢ Icc 0 τ) := fun u hu => ⟨mem_univ _,hu⟩
      exact hcW.comp hm.continuousOn hmaps
  refine outer_time_integral_major hR hτ hV hC.le hL hB
    (fun u => ‖outerWeightVel f K ψ t τ z z' u‖) d v hd.measurable hv.measurable
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (hDcont.norm.integrableOn_compact isCompact_Icc) (fun r hr => hvisit r hr z z') ?_
  intro u hu
  let x := (ψ (t+u) t z).1-(ψ (t+u) t z').1
  have h0 := outer_weightVel_bound hf (hK.differentiable one_ne_zero) ht hL hψ hD hX z z' hu
  let w := if R ≤ d u ∧ d u ≤ 2*τ then min 1 (d u+v u)/(d u)^3 else 0
  have hw : 0 ≤ w := by
    dsimp [w]
    split
    · exact div_nonneg (le_min zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _))) (pow_nonneg (norm_nonneg _) _)
    · norm_num
  have h2 : min 1 (‖x‖+v u)*‖fderiv ℝ K x‖ ≤ B*w :=
    outer_middle_weight_major hR hB hDb hzero x (v u) (norm_nonneg _)
  exact h0.trans (outer_time_major_arith hC.le hL hB hu.1 hu.2 hw (hKsup x) h2)

set_option maxHeartbeats 100000 in
set_option maxRecDepth 4096 in
/-- The raw averaged velocity derivative has the sharper uniform bound.
This is where the visit estimate is used before taking the supremum. -/
theorem outer_weightVel_time_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    {δ σ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hRτ : radiusR δ N ≤ avgTau δ N) (hεR : coreRadius δ N < radiusR δ N)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψC : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => ψ p.1 p.2.1 p.2.2))
    {t : ℝ} (ht : averagingWindow T pad (avgTau δ N) t)
    {L V B : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hD : ∀ u ∈ Icc 0 (avgTau δ N), ∀ x v, ‖fderiv ℝ (fun w : Pos => ψ (t+u) t (x,w)) v‖ ≤ L)
    (hX : ∀ u ∈ Icc 0 (avgTau δ N), ∀ x v, ‖fderiv ℝ (fun w : Pos => (ψ (t+u) t (x,w)).1) v‖ ≤ u*L)
    (hDb : ∀ x : Pos, x ≠ 0 → ‖fderiv ℝ (middleForce χ δ σ N) x‖ ≤ B/‖x‖^3)
    (hvisit : ∀ r, 0 < r → ∀ z z',
      (∫ u in Icc 0 (avgTau δ N), if ‖(ψ (t+u) t z).1-(ψ (t+u) t z').1‖ ≤ 2*r then
        min 1 (r+‖(ψ (t+u) t z).2-(ψ (t+u) t z').2‖) else 0) ≤ V*r)
    (z z' : Phase) :
    (∫ u in Icc 0 (avgTau δ N), ‖outerWeightVel f (middleForce χ δ σ N) ψ t
      (avgTau δ N) z z' u‖) ≤ (C*L+8*C*L*B*V)*avgTau δ N/(radiusR δ N)^2 := by
  have hsm := outer_middle_smooth (σ:=σ) hχ hN hRτ hεR
  exact outer_weightVel_time_generic hf hsm.1 ((coreRadius_pos hN δ).trans hεR)
    (outer_middle_caps hχ hN hRτ hεR hB hDb).1
    (fun x hx => (hsm.2.2.2 x hx).2) hψC ht hL hV hB hD hX hDb hvisit z z'

end RepulsiveChaos
