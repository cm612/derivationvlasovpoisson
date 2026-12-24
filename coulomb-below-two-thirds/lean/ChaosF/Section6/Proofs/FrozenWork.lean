module

public import ChaosF.Section6.Proofs.FrozenMajorant
public import ChaosF.Section6.Proofs.FrozenVisit
public import ChaosF.Section6.Proofs.PairCap

@[expose] public section
namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs
open scoped RealInnerProductSpace

noncomputable def frozenShell {N : ℕ} (F : Pred) (s a b z w K : ℝ) (i j : Fin N) (Z : Config N) : ℝ :=
  if scBf N < ‖(F.rel s Z i j F.α).2‖ then
    K * charge N * min 1 w / z^2 * volume.real (frozenVisit F s a b z i j Z)
  else 0

theorem frozen_coef_by_coarse {N : ℕ} (F : Pred) (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) (i j : Fin N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hsmall : 8*scRf N ≤ scBf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2)
    (hspace : 3*scRf N ≤ scBf N) (hrho : scRho N ≤ scRf N)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (hc : scBf N/2 ≤ ‖(F.rel s Zh i j F.α).2‖)
    (hf : scBf N < ‖(F.rel s (shift Zh ξ) i j F.α).2‖) :
    (∀ t ∈ Icc s F.θ, ‖(F.dz s (shift Zh ξ) i j t).1‖ ≤ scRho N →
      ‖F.coef s (shift Zh ξ) i j t‖ ≤ 4*Cf*min 1 ‖(F.rel s Zh i j F.α).2‖) ∧
      (‖(F.rel s Zh i j F.α).2‖ ≤ 2 * ‖(F.rel s (shift Zh ξ) i j F.α).2‖) := by
  let Z := shift Zh ξ
  let v := (F.rel s Zh i j F.α).2
  let v' := (F.rel s Z i j F.α).2
  let w := ‖v‖
  let w' := ‖v'‖
  have hcfg := nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i j F.α (left_mem_Icc.mpr h.ok.order)
  have hv : ‖v'-v‖ ≤ 4*scRf N := (norm_snd_le _).trans hcfg
  have hww' : w' ≤ 2*w := by
    have hle := norm_add_le (v'-v) v
    rw [sub_add_cancel] at hle
    linarith
  have hw'w : w ≤ 2*w' := by
    have hle := norm_sub_le v' (v'-v)
    rw [sub_sub_cancel] at hle
    linarith
  obtain ⟨_,_,_,_,hcoef⟩ := cap_fast_projection s Z P Bs T pad Cf cf h hP i j hs hspace hrho hf
  refine ⟨?_,hw'w⟩
  intro t ht hdt
  have hb := frozen_fast_coef s Z P Bs T pad Cf cf h hP i j t ht w' (hcoef t ht hdt)
  have hsat : min 1 w' ≤ 2*min 1 w := by
    by_cases hmin : w ≤ 1
    · rw [min_eq_right hmin]
      exact (min_le_right _ _).trans hww'
    · rw [min_eq_left (le_of_not_ge hmin)]
      exact (min_le_left _ _).trans (by norm_num)
  exact (hb.trans (mul_le_mul_of_nonneg_left hsat (by linarith [h.env.data.C_pos]))).trans_eq (by ring)

theorem frozen_fine_norm {N : ℕ} (F : Pred) (Bs : ℕ → ℝ)
    (hζ : Cutoff F.E.ζ) (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt)
    (he : 0 < F.E.ε N) (hρ : F.E.ε N ≤ scRho N) (x : Pos) :
    ‖fineK F.E F.Kt N x‖ ≤
      (2+max 0 (Bs 0)) * (if ‖x‖ ≤ scRho N then ((max (F.E.ε N) ‖x‖)^2)⁻¹ else 0) := by
  by_cases hx : ‖x‖ ≤ scRho N
  · rw [if_pos hx,←div_eq_mul_inv]
    exact cap_fine_bound hζ hsm he hρ x
  · rw [if_neg hx,cap_fine_support hζ hsm he hρ (le_of_not_ge hx),norm_zero,mul_zero]


set_option maxHeartbeats 1300000 in
theorem frozen_work_domination {N : ℕ} (F : Pred) (s a b : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) (i j : Fin N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hsmall : 8*scRf N ≤ scBf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hspace : 3*scRf N ≤ scBf N)
    (hrho : scRho N ≤ scRf N) (he : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (hc : scBf N/2 ≤ ‖(F.rel s Zh i j F.α).2‖)
    (ha : s ≤ a) (hb : b ≤ F.θ)
    (S : Finset ℕ) (z : ℕ → ℝ)
    (hdom : ∀ r : ℝ, 0 ≤ r →
      (if r ≤ scRho N then ((max (F.E.ε N) r)^2)⁻¹ else 0) ≤
        ∑ l ∈ S, if r ≤ z l then 4*((z l)^2)⁻¹ else 0) :
    |F.mult s (shift Zh ξ) i j * F.work s (shift Zh ξ) (Icc a b) i j| ≤
      ∑ l ∈ S, frozenShell F s a b (z l) ‖(F.rel s Zh i j F.α).2‖
        (16*Cf*(2+max 0 (Bs 0))) i j (shift Zh ξ) := by
  let Z := shift Zh ξ
  let w := ‖(F.rel s Zh i j F.α).2‖
  let K := 16*Cf*(2+max 0 (Bs 0))
  let J := Icc a b
  let B := 2+max 0 (Bs 0)
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hb₀ : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hcf : 0 < Cf := h.env.data.C_pos
  have hQ : 0 ≤ charge N := by unfold charge; positivity
  have hw : 0 < w := (half_pos hb₀).trans_le hc
  have hmul := cap_mult_unit s Z hP i j
  by_cases hfast : scBf N < ‖(F.rel s Z i j F.α).2‖
  swap
  · have hzwork : F.work s Z J i j = 0 := by
      by_contra hnz
      exact hfast (nc_work_speed s Z hP i j hb₀ J hnz)
    change |F.mult s Z i j * F.work s Z J i j| ≤ _
    rw [hzwork,mul_zero,abs_zero]
    simp [frozenShell,show ¬ scBf N < ‖(F.rel s (shift Zh ξ) i j F.α).2‖ from hfast]
  have hJ : J ⊆ Icc s F.θ := Icc_subset_Icc ha hb
  have hcoef := (frozen_coef_by_coarse F s Zh ξ P Bs T pad Cf cf h hP i j hexp hsmall hs hspace hrho hξ hc hfast).1
  let g (t : ℝ) := inner ℝ (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t)
  let q (l : ℕ) (t : ℝ) := (frozenVisit F s a b (z l) i j Z).indicator
    (fun _ => K*min 1 w/(z l)^2) t
  have hqmeas (l : ℕ) : MeasurableSet (frozenVisit F s a b (z l) i j Z) :=
    (measurable_const.prodMk measurable_id) (frozen_visit_joint F s a b (z l) i j P Bs T pad Cf cf h ha hb)
  have hqi (l : ℕ) : IntegrableOn (q l) J :=
    (integrableOn_const (C := K*min 1 w/(z l)^2) measure_Icc_lt_top.ne).indicator (hqmeas l)
  have hg : ContinuousOn g J := (pi_work_integrand_cont s Z P Bs T pad Cf cf h i j).mono hJ
  have hle (t : ℝ) (ht : t ∈ J) : ‖g t‖ ≤ ∑ l ∈ S, q l t := by
    let r := ‖(F.dz s Z i j t).1‖
    by_cases hr : r ≤ scRho N
    · have hfn := frozen_fine_norm F Bs h.env.cut h.ok.smoothed he heρ (F.dz s Z i j t).1
      change ‖fineK F.E F.Kt N (F.dz s Z i j t).1‖ ≤ B*(if r ≤ scRho N then _ else _) at hfn
      have hm := mul_le_mul hfn (hcoef t (hJ ht) hr) (norm_nonneg _) (by
        rw [if_pos hr]; unfold B; positivity)
      have hmajor := mul_le_mul_of_nonneg_left (hdom r (norm_nonneg _))
        (show 0 ≤ 4*Cf*B*min 1 w by positivity)
      rw [Finset.mul_sum] at hmajor
      change |g t| ≤ _
      calc
        _ ≤ _ := abs_real_inner_le_norm _ _
        _ ≤ _ := hm
        _ = (4*Cf*B*min 1 w)*(if r ≤ scRho N then ((max (F.E.ε N) r)^2)⁻¹ else 0) := by ring
        _ ≤ _ := hmajor
        _ = _ := by
          apply Finset.sum_congr rfl
          intro l _
          by_cases hl : r ≤ z l
          · have hlt : t ∈ frozenVisit F s a b (z l) i j Z := ⟨ht,hl⟩
            simp only [hl,if_pos,q,indicator_of_mem hlt]
            unfold K B
            ring
          · have hlt : t ∉ frozenVisit F s a b (z l) i j Z := fun hx => hl hx.2
            simp [hl,q,indicator_of_notMem hlt]
    · have hz := cap_fine_support h.env.cut h.ok.smoothed he heρ (le_of_not_ge hr)
      simp only [g,hz,inner_zero_left,norm_zero]
      apply Finset.sum_nonneg
      intro l _
      unfold q
      by_cases htV : t ∈ frozenVisit F s a b (z l) i j Z
      · rw [indicator_of_mem htV]; positivity
      · rw [indicator_of_notMem htV]
  have hi := setIntegral_mono_on hg.norm.integrableOn_Icc
    (integrable_finsetSum _ (fun l _ => hqi l)) measurableSet_Icc hle
  have hqeq (l : ℕ) : (∫ t in J, q l t) =
      K*min 1 w/(z l)^2 * volume.real (frozenVisit F s a b (z l) i j Z) := by
    have hsub : frozenVisit F s a b (z l) i j Z ⊆ J := fun _ ht => ht.1
    unfold q
    rw [integral_indicator (hqmeas l),Measure.restrict_restrict (hqmeas l),
      inter_eq_left.mpr hsub,integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
    ring
  change |F.mult s Z i j * (charge N * ∫ t in J, g t)| ≤ _
  rw [abs_mul,abs_mul,abs_of_nonneg hmul.1,abs_of_nonneg hQ]
  calc
    _ ≤ charge N * |∫ t in J, g t| := mul_le_of_le_one_left (by positivity) hmul.2
    _ ≤ charge N * ∫ t in J, ‖g t‖ :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm g) hQ
    _ ≤ charge N * ∫ t in J, ∑ l ∈ S, q l t := mul_le_mul_of_nonneg_left hi hQ
    _ = _ := by
      rw [integral_finsetSum S (fun l _ => hqi l),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [hqeq,frozenShell,if_pos (show scBf N < ‖(F.rel s (shift Zh ξ) i j F.α).2‖ from hfast)]
      change _ = K * charge N * min 1 w / (z l)^2 *
        volume.real (frozenVisit F s a b (z l) i j Z)
      ring


set_option maxHeartbeats 800000 in
theorem frozen_shell_cap {N : ℕ} (F : Pred) (s a b z K : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) (i j : Fin N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hsmall : 8*scRf N ≤ scBf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hspace : 3*scRf N ≤ scBf N)
    (hrho : scRho N ≤ scRf N) (hξ : ∀ l, ‖ξ l‖ ≤ 1)
    (hc : scBf N/2 ≤ ‖(F.rel s Zh i j F.α).2‖)
    (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ F.θ) (hz : 0 < z) (hK : 0 ≤ K) :
    frozenShell F s a b z ‖(F.rel s Zh i j F.α).2‖ K i j (shift Zh ξ) ≤ 32*K*charge N/z := by
  let Z := shift Zh ξ
  let w := ‖(F.rel s Zh i j F.α).2‖
  let w' := ‖(F.rel s Z i j F.α).2‖
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hb₀ : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  change (if scBf N < w' then K*charge N*min 1 w/z^2 *
    volume.real (frozenVisit F s a b z i j Z) else 0) ≤ _
  split_ifs with hfast
  · have hw' : 0 < w' := hb₀.trans hfast
    have hratio := (frozen_coef_by_coarse F s Zh ξ P Bs T pad Cf cf h hP i j hexp hsmall hs hspace hrho hξ hc hfast).2
    have hh := frozen_visit_cap F s a b z i j Z P Bs T pad Cf cf h hP hs hspace hrho ha hab hb hz hfast
    have hsmin : 0 ≤ min 1 w := le_min zero_le_one (norm_nonneg _)
    calc
      _ ≤ (K*charge N*min 1 w/z^2)*(16*z/w') :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (16*K*charge N/z)*(min 1 w/w') := by field_simp [hz.ne',hw'.ne']
      _ ≤ (16*K*charge N/z)*2 := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hw').2 ((min_le_right _ _).trans hratio)) (by positivity)
      _ = _ := by ring
  · positivity

end ChaosF.S6
