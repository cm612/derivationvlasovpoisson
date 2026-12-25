module
public import ChaosF.Section4.Proofs.ContactTestVelocity
public import ChaosF.Section3.Proofs.VisitCountsGrid
public import RepulsiveChaos.Step.Rest.Packing

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
set_option backward.isDefEq.respectTransparency false

/-- Unit lattice points have mutual distance at least one. -/
theorem contact_grid_sep (K : ℕ) {v w : Pos}
    (hv : v∈vc_vgrid 1 K) (hw : w∈vc_vgrid 1 K) (hne : v≠w) : 1≤‖v-w‖ := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
  have hij : i≠j := fun h => hne (congrArg (vc_pt 1) h)
  have hex : ∃ k, i k ≠ j k := by
    by_contra! h; exact hij (funext h)
  obtain ⟨k,hk⟩ := hex
  have hki : (1:ℤ)≤|i k-j k| := by
    have : i k-j k ≠ 0 := sub_ne_zero.mpr hk
    have := abs_pos.mpr this; omega
  have hc : (1:ℝ) ≤ ‖(vc_pt 1 i-vc_pt 1 j) k‖ := by
    simp only [vc_pt,PiLp.sub_apply,PiLp.toLp_apply,one_mul,Real.norm_eq_abs]
    exact_mod_cast hki
  exact hc.trans (PiLp.norm_apply_le _ _)

/-- The selected velocity centres lie in the one-unit enlargement of the
desired speed class. -/
noncomputable def contact_speed_centres (V₀ V₁ : ℝ) : Finset Pos :=
  (vc_vgrid 1 (⌈V₁⌉₊+1)).filter (fun w => V₀-1≤‖w‖ ∧ ‖w‖≤V₁+1)

noncomputable def contact_speed_gamma (V₀ V₁ : ℝ) : Pos → ℝ :=
  contact_gamma (contact_speed_centres V₀ V₁) id

theorem contact_speed_gamma_lower (V₀ V₁ : ℝ) (v : Pos)
    (hv₀ : V₀≤‖v‖) (hv₁ : ‖v‖≤V₁) :
    Real.exp (-6) ≤ contact_speed_gamma V₀ V₁ v := by
  obtain ⟨w,hw,hd⟩ := vc_vgrid_approx (ε:=1) (R:=V₁) one_pos hv₁
  have hw' : w∈contact_speed_centres V₀ V₁ := by
    refine Finset.mem_filter.mpr ⟨by simpa using hw,?_⟩
    have ht := norm_sub_norm_le v w
    have ht' := norm_sub_norm_le w v
    rw [norm_sub_rev] at ht'
    constructor <;> linarith
  calc
    _ ≤ Real.exp (-(3*(1+‖v-w‖))) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ cbBetaVec (v-w) := cbBetaVec_lower _
    _ ≤ _ := Finset.single_le_sum (f:=fun w => cbBetaVec (v-w))
      (fun _ _ => (cbBetaVec_pos _).le) hw'

theorem contact_speed_gamma_tail (V₀ V₁ D : ℝ) (v : Pos)
    (h : ∀ w∈contact_speed_centres V₀ V₁,D≤‖v-w‖) :
    contact_speed_gamma V₀ V₁ v ≤ (contact_speed_centres V₀ V₁).card*Real.exp (-D) := by
  unfold contact_speed_gamma contact_gamma
  calc
    _ ≤ ∑ w∈contact_speed_centres V₀ V₁,Real.exp (-D) :=
      Finset.sum_le_sum fun w hw => (cbBetaVec_decay _).trans (Real.exp_le_exp.mpr (neg_le_neg (h w hw)))
    _ = _ := by simp [nsmul_eq_mul]

/-- The lattice sum is uniformly bounded up to a polynomial-radius
count and an exponentially small tail. -/
theorem contact_speed_gamma_bound (V₀ V₁ H : ℝ) (v : Pos) (hH : 0≤H) :
    contact_speed_gamma V₀ V₁ v ≤ (2*H+1)^3 +
      (contact_speed_centres V₀ V₁).card*Real.exp (-H) := by
  let S := contact_speed_centres V₀ V₁
  let B := S.filter (fun w => ‖w-v‖≤H)
  have hc (w : Pos) (hw : w∈B) :
      ((B.filter (fun z => ‖z-w‖ < 2*(1/2:ℝ))).card:ℝ) ≤ 1 := by
    have hs : B.filter (fun z => ‖z-w‖ < 2*(1/2:ℝ)) ⊆ {w} := by
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hzS := (Finset.mem_filter.mp hz'.1).1
      have hwS := (Finset.mem_filter.mp hw).1
      have hzG := (Finset.mem_filter.mp hzS).1
      have hwG := (Finset.mem_filter.mp hwS).1
      have he : z=w := by
        by_contra! hne
        have h1 := contact_grid_sep _ hzG hwG hne
        linarith
      simpa using he
    exact_mod_cast ((Finset.card_le_card hs).trans_eq (Finset.card_singleton w))
  have hB := RepulsiveChaos.StepRest.ball_packing_multiplicity B id v H (1/2) 1 hH
      (by norm_num) (by norm_num) (fun w hw => (Finset.mem_filter.mp hw).2) hc
  have hB' : (B.card:ℝ) ≤ (2*H+1)^3 := by convert hB using 1 <;> ring
  have hb : Finset.sum B (fun w => cbBetaVec (v-w)) ≤ B.card := by
    calc
      _ ≤ ∑ _w∈B,(1:ℝ) := Finset.sum_le_sum fun w _ => (cbBetaVec_decay (v-w)).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _)))
      _ = _ := by simp
  have htail (w : Pos) (hw : w∈S \ B) : cbBetaVec (v-w) ≤ Real.exp (-H) := by
    have hh : H < ‖w-v‖ := by
      by_contra! h
      exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1,h⟩)
    rw [norm_sub_rev] at hh
    exact (cbBetaVec_decay _).trans (Real.exp_le_exp.mpr (by linarith))
  have hsplit := Finset.sum_sdiff (f:=fun w => cbBetaVec (v-w)) (Finset.filter_subset (fun w => ‖w-v‖≤H) S)
  unfold contact_speed_gamma contact_gamma
  change (∑ w∈S, cbBetaVec (v-w)) ≤ _
  rw [← hsplit]
  calc
    _ ≤ (∑ _w∈S \ B, Real.exp (-H))+B.card := add_le_add (Finset.sum_le_sum htail) hb
    _ = (S \ B).card*Real.exp (-H)+B.card := by simp [nsmul_eq_mul]
    _ ≤ S.card*Real.exp (-H)+(2*H+1)^3 :=
      add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (Real.exp_pos _).le) hB'
    _ = _ := by ring

/-- A speed multiplier in units of B; this gives relative derivative
bounds on scale B instead of unit scale, including the jump Hessian. -/
noncomputable def contact_speed_scaled (V₀ V₁ B : ℝ) (v : Pos) : ℝ :=
  contact_speed_gamma V₀ V₁ (B⁻¹ • v)

theorem contact_speed_scaled_smooth (V₀ V₁ B : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (contact_speed_scaled V₀ V₁ B) :=
  (contact_gamma_smooth (contact_speed_centres V₀ V₁) id).comp (contDiff_id.const_smul B⁻¹)

theorem contact_speed_scaled_nonneg (V₀ V₁ B : ℝ) (v : Pos) :
    0≤contact_speed_scaled V₀ V₁ B v :=
  contact_gamma_nonneg (contact_speed_centres V₀ V₁) id (B⁻¹•v)

theorem contact_speed_scaled_vel (V₀ V₁ B : ℝ) (hB : 0<B) (n : ℕ) (hn : n≤3) (v : Pos) :
    ‖iteratedFDeriv ℝ n (contact_speed_scaled V₀ V₁ B) v‖ ≤
      (6/B)^n*contact_speed_scaled V₀ V₁ B v := by
  let L : Pos →L[ℝ] Pos := B⁻¹ • ContinuousLinearMap.id ℝ Pos
  let g := contact_speed_gamma V₀ V₁
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := contact_gamma_smooth (contact_speed_centres V₀ V₁) id
  have he : contact_speed_scaled V₀ V₁ B = g ∘ L := rfl
  rw [he,L.iteratedFDeriv_comp_right hg v (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ by exact le_top))]
  have hL : ‖L‖ ≤ B⁻¹ := by
    unfold L
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hB.le) ContinuousLinearMap.norm_id_le
  have hD := contact_gamma_vel (contact_speed_centres V₀ V₁) id n hn (L v)
  calc
    _ ≤ ‖iteratedFDeriv ℝ n g (L v)‖ * ∏ _i : Fin n,‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ n g (L v)‖ * ‖L‖^n := by simp
    _ ≤ (6^n*g (L v)) * (B⁻¹)^n :=
      mul_le_mul hD (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity)
        (mul_nonneg (by positivity) (contact_gamma_nonneg (contact_speed_centres V₀ V₁) id _))
    _ = _ := by rw [div_eq_mul_inv,mul_pow]; simp [Function.comp_def]; ring

end ChaosF.Proofs
