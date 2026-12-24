module
public import RepulsiveChaos.Restart.Defs
public import RepulsiveChaos.Step.Rest.ScaledError
public import RepulsiveChaos.Step.Rest.ForceSecant
public import RepulsiveChaos.Restart.Pure.Clip

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Pair encounters on a reference array whose marks are at the right
endpoint, not on the actual Newton configuration. -/
noncomputable def localSet {N : ℕ} (side : ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ)
    (Z : Config N) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun k => k ≠ i ∧ ∃ u ∈ Icc a b, ‖(φ u b (Z i)).1-(φ u b (Z k)).1‖ < side)

theorem clip_bounds (ell bound : ℝ) (hell : 0 ≤ ell) (hb : 0 ≤ bound) (A : Phase) :
    ‖clipImpulse ell bound A‖ ≤ min ‖A‖ (ell+2*bound) ∧
    ((clipImpulse ell bound A).2 = 0 ∨ (clipImpulse ell bound A).2 = ell) ∧
    ((clipImpulse ell bound A).2 ≠ 0 → ell+2*bound < ‖A‖) := by
  have h := clip_norm_le ell bound hell hb A
  unfold clipImpulse at *
  split_ifs with hc
  · exact ⟨le_min (by simpa only [if_pos hc] using h) (by rw [Prod.norm_def];simpa using hc),Or.inl rfl,fun hne => (hne rfl).elim⟩
  · refine ⟨le_min (by simpa only [if_neg hc] using h) ?_,Or.inr rfl,fun _=>lt_of_not_ge hc⟩
    rw [Prod.norm_def,Real.norm_of_nonneg hell,norm_zero,max_eq_right hell]
    linarith

theorem coreForce_norm_away (ε σ d : ℝ) (hε : 0<ε) (hσ : σ<1) (hd : 0<d)
    (x : Pos) (hx : d≤‖x‖) : ‖coreForce ε σ x‖≤d⁻¹^2 := by
  have hxp : 0<‖x‖ := hd.trans_le hx
  have hx' : x≠0 := norm_pos_iff.mp hxp
  rw [StepRest.coreForce_eq_softCoeff ε σ hε hσ x hx',norm_smul,
    Real.norm_of_nonneg (StepRest.softCoeff_nonneg ε σ _ hε hxp)]
  unfold StepRest.softCoeff
  calc _ ≤ ‖x‖^(-3:ℝ)*‖x‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hxp.le
    _ = ‖x‖^(-2:ℝ) := by nth_rw 2 [← Real.rpow_one ‖x‖];rw [← Real.rpow_add hxp];norm_num
    _ ≤ d^(-2:ℝ) := Real.rpow_le_rpow_of_nonpos hd hx (by norm_num)
    _ = d⁻¹^2 := by rw [Real.rpow_neg hd.le,Real.rpow_two,inv_pow]

/-- CC1: exterior sources have a deterministic impulse bound. No absolute
velocity restriction or probabilistic estimate is needed. -/
theorem exterior_below_clip (δ σ T pad Cdata cdata : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N → ∀ back : Bool, ∀ (Z : Config N) (i k : Fin N),
      k ≠ i → k ∉ localSet (stepSide tuning N) φ a b Z i → ∀ ell : ℝ, 0 ≤ ell →
        ‖impulseAtEnd δ σ N back f φ a b (Z i) (Z k)‖ ≤ B*(spacingD N)^2 ∧
        clipImpulse ell (B*(spacingD N)^2) (impulseAtEnd δ σ N back f φ a b (Z i) (Z k)) =
          (impulseAtEnd δ σ N back f φ a b (Z i) (Z k), 0) := by
  let B := tuning.c₀⁻¹^2 + 2*|Cdata|+1
  have hB : 0<B := by unfold B;positivity
  refine ⟨B,hB,0,?_⟩
  intro N hN hN2 f hf φ hφ a b ha hb hlen back Z i k hik hloc ell hell
  let D := spacingD N
  let d := stepSide tuning N
  have hD : 0<D := spacingD_pos (by omega)
  have hD1 : D≤1 := spacingD_le_one N (by omega)
  have hd : 0<d := mul_pos ht.1 hD
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN2r : (2:ℝ)≤N := by exact_mod_cast hN2
  have hε : 0<coreRadius δ N := by unfold coreRadius;positivity
  have hσ1 : σ<1 := by linarith
  have hlenD : b-a≤D := hlen.trans ((mul_le_of_le_one_left hd.le ht.2.2.2.1).trans (mul_le_of_le_one_left hD.le ht.2.1))
  have hDist (u : ℝ) (hu : u∈Icc a b) : d≤‖(φ u b (Z i)).1-(φ u b (Z k)).1‖ := by
    by_contra! hn
    exact hloc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hik,⟨u,hu,hn⟩⟩)
  have hq : charge N=D^3 := by
    unfold D spacingD charge
    rw [← Real.rpow_mul_natCast hn.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one]
  have hq0 : 0≤charge N := by unfold charge;positivity
  have hfac : ((N:ℝ)-1)⁻¹≤2*charge N := by
    unfold charge
    rw [inv_eq_one_div,inv_eq_one_div,← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by linarith) hn).2
    linarith
  let A := fun u : ℝ => charge N • coreForce (coreRadius δ N) σ ((φ u b (Z i)).1-(φ u b (Z k)).1) -
      ((N:ℝ)-1)⁻¹ • E f u (φ u b (Z i)).1
  have hA (u : ℝ) (hu : u∈Icc a b) : ‖A u‖≤B*D := by
    have hforce := coreForce_norm_away (coreRadius δ N) σ d hε hσ1 hd _ (hDist u hu)
    have hE := E_norm_le hf (stop_padded hf ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩) (φ u b (Z i)).1
    have hQd : charge N*d⁻¹^2=D*tuning.c₀⁻¹^2 := by rw [hq];unfold d stepSide D;field_simp [ht.1.ne',hD.ne']
    have hqD : charge N≤D := by
      rw [hq]
      have h1 := mul_le_of_le_one_right hD.le hD1
      have h2 := mul_le_of_le_one_right (sq_nonneg D) hD1
      nlinarith only [h1,h2]
    unfold A
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hq0,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    have h₁ := mul_le_mul_of_nonneg_left hforce hq0
    rw [hQd] at h₁
    have h₂ := mul_le_mul hfac hE (norm_nonneg _) (by positivity : 0≤2*charge N)
    have h₃ := mul_le_mul_of_nonneg_left hqD (by have := hf.C_pos;positivity : 0≤2*Cdata)
    unfold B
    rw [abs_of_pos hf.C_pos]
    nlinarith only [h₁,h₂,h₃,hD.le]
  let l := if back then b else a
  let t := if back then a else b
  have he : uIcc l t=Icc a b := by cases back <;> simp [l,t,uIcc_of_le hb.1,uIcc_comm]
  have hlt : |t-l|=b-a := by
    cases back
    · exact abs_of_nonneg (sub_nonneg.mpr hb.1)
    · change |a-b|=b-a
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hb.1)]
  have ht' : t∈Icc a b := by cases back <;> simp [t,hb.1]
  have hcap : ‖impulseAtEnd δ σ N back f φ a b (Z i) (Z k)‖≤B*D^2 := by
    change ‖∫ u in l..t,StepRest.phaseWeight D t u (A u)‖≤_
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=l) (b:=t) (C:=B*D)
      (f:=fun u=>StepRest.phaseWeight D t u (A u)) (by
        intro u hu
        have hu' : u∈Icc a b := by rw [← he];exact uIoc_subset_uIcc hu
        have hgap : |t-u|≤D := (abs_le.mpr ⟨by linarith [ht'.1,hu'.2],by linarith [ht'.2,hu'.1]⟩).trans hlenD
        exact (StepRest.phaseWeight_norm_le D t u hD hgap _).trans (hA _ hu'))
    rw [hlt] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hlenD (by positivity : 0≤B*D)).trans_eq (by ring))
  refine ⟨hcap,?_⟩
  unfold clipImpulse
  rw [if_pos (hcap.trans (by nlinarith [show 0≤B*D^2 by positivity]))]

end RepulsiveChaos.RestartRest
