module

public import ChaosF.MathlibImports
public import ChaosF.Level0.Proofs.FaaScaling

@[expose] public section

namespace ChaosF.Proofs
open Set Metric
open scoped BigOperators

-- We prove the statement in any real normed space; specialization to Pos is exact.
theorem kernel_shift_derivatives_proof {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Cs : ℕ  →  ℝ) (A c : ℝ) (hA : 0  ≤  A) (hc : 0 < c) :
    ∃ C : ℝ, 0  ≤  C ∧ ∀ (R Δ : ℝ), 0 < R  →  R  ≤  1  →  0  ≤  Δ  →  Δ  ≤  1  →  ∀ (K : E  →  E), ContDiff ℝ 3 K  → 
      (∀ r  ≤  3, ∀ z, ‖iteratedFDeriv ℝ r K z‖  ≤  Cs r * (R + ‖z‖) ^ (-(2 : ℝ) - r))  → 
      ∀ (xh : E) (y U : E  →  E), ContDiffOn ℝ 3 y (ball xh (3 * R))  → 
        ContDiffOn ℝ 3 U (ball xh (3 * R))  → 
        (∀ x  ∈  ball xh (3 * R), ‖fderivWithin ℝ y (ball xh (3 * R)) x - ContinuousLinearMap.id ℝ E‖  ≤  1 / 2)  → 
        (∀ x  ∈  ball xh (3 * R), ‖iteratedFDerivWithin ℝ 2 y (ball xh (3 * R)) x‖  ≤  A * R⁻¹)  → 
        (∀ x  ∈  ball xh (3 * R), ‖U x‖  ≤  Δ)  → 
        (∀ a, 1  ≤  a  →  a  ≤  2  →  ∀ x  ∈  ball xh (3 * R), ‖iteratedFDerivWithin ℝ a U (ball xh (3 * R)) x‖  ≤  Δ)  → 
        (∀ x  ∈  ball xh (3 * R), ∀ θ  ∈  Icc (0 : ℝ) 1, c * (R + ‖y xh‖)  ≤  R + ‖y x + θ • U x‖)  → 
        ∀ m  ≤  2, ∀ x  ∈  ball xh (3 * R),
          ‖iteratedFDerivWithin ℝ m (fun x => K (y x + U x) - K (y x)) (ball xh (3 * R)) x‖  ≤ 
            C * R ^ (-(m : ℝ)) * (R + ‖y xh‖) ^ (-(3 : ℝ)) * Δ := by
  classical
  let B := ∑ j  ∈  Finset.range 4, |Cs j| * c^(-(2:ℝ)-j)
  let D := max 3 (A+1)
  let P := max 1 (max (Fintype.card (OrderedFinpartition 1)) (Fintype.card (OrderedFinpartition 2)))
  let C := (P:ℝ)*B*(2*D+D^2)
  have hB : 0 ≤ B := by positivity
  have hD : 3 ≤ D := le_max_left _ _
  have hP : (1:ℝ) ≤ P := by exact_mod_cast (le_max_left 1 _)
  have hCB : B ≤ C := by
    have hh : 1 ≤ (P:ℝ)*(2*D+D^2) := by nlinarith [mul_nonneg (sub_nonneg.mpr hP) (show 0 ≤ 2*D+D^2 by positivity)]
    unfold C
    calc B = B*1 := by ring
         _  ≤  B*((P:ℝ)*(2*D+D^2)) := mul_le_mul_of_nonneg_left hh hB
         _ = _ := by ring
  refine ⟨C,by positivity,?_⟩
  intro R Δ hR hR1 hΔ hΔ1 K hK hKb xh y U hy hU hy1 hy2 hU0 hU12 hscale m hm x hx
  let H := R + ‖y xh‖
  let S := ball xh (3*R)
  let f := fun z=>y z+U z
  have hH : 0<H := by positivity
  have hRH : R ≤ H := by unfold H; linarith [norm_nonneg (y xh)]
  have hs : UniqueDiffOn ℝ S := isOpen_ball.uniqueDiffOn
  have hf : ContDiffOn ℝ 3 f S := hy.add hU
  have hb_all (j : ℕ) (hj : 1 ≤ j) (hj3 : j ≤ 3) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ j K (y x+θ•U x)‖  ≤  B*R^((1:ℝ)-j)*H^(-(3:ℝ)) :=
    scaled_outer_bound 3 Cs c hc R H hR hRH K hKb _ (hscale x hx θ hθ) j hj hj3
  have hdif (r : ℕ) (hr : r ≤ 2) :
      ‖iteratedFDeriv ℝ r K (f x)-iteratedFDeriv ℝ r K (y x)‖  ≤ 
        B*R^(-(r:ℝ))*H^(-(3:ℝ))*Δ := by
    let T := segment ℝ (y x) (f x)
    have hD (z : E) (hz : z ∈ T) : ‖fderiv ℝ (iteratedFDeriv ℝ r K) z‖  ≤  B*R^(-(r:ℝ))*H^(-(3:ℝ)) := by
      rw [norm_fderiv_iteratedFDeriv]
      obtain ⟨θ,hθ,hθz⟩ : ∃ θ  ∈  Icc (0:ℝ) 1, y x+θ•U x=z := by
        have hh := hz
        rw [show T=segment ℝ (y x) (f x) from rfl,segment_eq_image'] at hh
        simpa [f] using hh
      rw [←hθz]
      convert hb_all (r+1) (by omega) (by omega) θ hθ using 2 <;> push_cast <;> ring
    have hdiff : ∀ z ∈ T,DifferentiableAt ℝ (iteratedFDeriv ℝ r K) z := by
      intro z _
      exact (hK.differentiable_iteratedFDeriv (by exact_mod_cast (by omega : r<3))) z
    have hb := (convex_segment (𝕜:=ℝ) (y x) (f x)).norm_image_sub_le_of_norm_fderiv_le hdiff hD
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    have he : f x-y x=U x := by unfold f; abel
    rw [he] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (hU0 x hx) (by positivity))
  have hout (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2) : ‖iteratedFDeriv ℝ r K (f x)‖  ≤  B*R^((1:ℝ)-r)*H^(-(3:ℝ)) := by
    simpa [f] using hb_all r hr (by omega) 1 (by norm_num)
  have hys (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2) :
      ‖iteratedFDerivWithin ℝ r y S x‖  ≤  max 2 A*R^((1:ℝ)-r) := by
    rcases (show r=1∨r=2 by omega) with rfl|rfl
    · rw [norm_iteratedFDerivWithin_one y (hs x hx)]
      simp only [Nat.cast_one,sub_self,Real.rpow_zero,mul_one]
      have he : fderivWithin ℝ y S x = (fderivWithin ℝ y S x-ContinuousLinearMap.id ℝ E)+ContinuousLinearMap.id ℝ E := by abel
      rw [he]
      apply (norm_add_le _ _).trans
      have hh := hy1 x hx
      have hid := ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=E)
      have hmax : (2:ℝ) ≤ max 2 A := le_max_left _ _
      linarith
    · have he : R^((1:ℝ)-(2:ℕ))=R⁻¹ := by norm_num [Real.rpow_neg_one]
      rw [he]
      exact (hy2 x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hder (r : ℕ) (hr : r ≤ 2) :
      iteratedFDerivWithin ℝ r f S x =
        iteratedFDerivWithin ℝ r y S x + iteratedFDerivWithin ℝ r U S x :=
    fun_iteratedFDerivWithin_add_apply ((hy.of_le (by exact_mod_cast (by omega : r ≤ 3))) x hx)
      ((hU.of_le (by exact_mod_cast (by omega : r ≤ 3))) x hx) hs hx
  have hrpow (r : ℕ) (hr : 1 ≤ r) : 1 ≤ R^((1:ℝ)-r) := by
    apply Real.one_le_rpow_of_pos_of_le_one_of_nonpos hR hR1
    have h : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hmax : max 2 A+1 ≤ D := by
    rw [←max_add_add_right]
    norm_num [D]
  have hfs (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2) :
      ‖iteratedFDerivWithin ℝ r f S x‖  ≤  D*R^((1:ℝ)-r) := by
    rw [hder r hr2]
    apply (norm_add_le _ _).trans
    have hh := hys r hr hr2
    have hU' := hU12 r hr hr2 x hx
    calc
      _  ≤  max 2 A*R^((1:ℝ)-r)+Δ := add_le_add hh hU'
      _  ≤  (max 2 A+1)*R^((1:ℝ)-r) := by nlinarith [hrpow r hr]
      _  ≤  _ := mul_le_mul_of_nonneg_right hmax (by positivity)
  have hys' (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2) :
      ‖iteratedFDerivWithin ℝ r y S x‖  ≤  D*R^((1:ℝ)-r) :=
    (hys r hr hr2).trans (mul_le_mul_of_nonneg_right (by linarith [hmax]) (by positivity))
  have hinner_diff (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2) :
      ‖iteratedFDerivWithin ℝ r f S x-iteratedFDerivWithin ℝ r y S x‖ ≤ Δ := by
    rw [hder r hr2,add_sub_cancel_left]
    exact hU12 r hr hr2 x hx
  have hsmall (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2) : R^((1:ℝ)-r) ≤ R⁻¹ := by
    rw [←Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_ge hR hR1
    have hh : (r:ℝ) ≤ 2 := by exact_mod_cast hr2
    linarith
  by_cases hm0 : m=0
  · subst m
    rw [norm_iteratedFDerivWithin_zero]
    simp only [Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one]
    have hd := hdif 0 (by norm_num)
    simpa [f,norm_iteratedFDeriv_zero,iteratedFDeriv_zero_eq_comp] using
      (show ‖K (f x)-K (y x)‖ ≤ C*H^(-(3:ℝ))*Δ from by
        have he : ‖K (f x)-K (y x)‖ =
            ‖iteratedFDeriv ℝ 0 K (f x)-iteratedFDeriv ℝ 0 K (y x)‖ := by
          rw [iteratedFDeriv_zero_eq_comp]
          simp only [Function.comp_apply,←map_sub,LinearIsometryEquiv.norm_map]
        rw [he]
        apply hd.trans
        simp only [Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one]
        gcongr)
  have hm1 : 1 ≤ m := by omega
  have hcomp1 : iteratedFDerivWithin ℝ m (K ∘ f) S x =
      (ftaylorSeriesWithin ℝ K univ (f x)).taylorComp (ftaylorSeriesWithin ℝ f S x) m :=
    iteratedFDerivWithin_comp hK.contDiffWithinAt (hf x hx) uniqueDiffOn_univ hs hx (mapsTo_univ _ _) (by exact_mod_cast (by omega : m ≤ 3))
  have hcomp2 : iteratedFDerivWithin ℝ m (K ∘ y) S x =
      (ftaylorSeriesWithin ℝ K univ (y x)).taylorComp (ftaylorSeriesWithin ℝ y S x) m :=
    iteratedFDerivWithin_comp hK.contDiffWithinAt (hy x hx) uniqueDiffOn_univ hs hx (mapsTo_univ _ _) (by exact_mod_cast (by omega : m ≤ 3))
  have h1c : ContDiffWithinAt ℝ m (K ∘ f) S x :=
    ((hK.comp_contDiffOn hf).of_le (by exact_mod_cast (by omega : m ≤ 3))) x hx
  have h2c : ContDiffWithinAt ℝ m (K ∘ y) S x :=
    ((hK.comp_contDiffOn hy).of_le (by exact_mod_cast (by omega : m ≤ 3))) x hx
  have hsub := fun_iteratedFDerivWithin_sub_apply h1c h2c hs hx
  change ‖iteratedFDerivWithin ℝ m (fun z=>(K ∘ f) z-(K ∘ y) z) S x‖ ≤ _
  rw [hsub,hcomp1,hcomp2]
  unfold FormalMultilinearSeries.taylorComp
  rw [←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _  ≤  ∑ p : OrderedFinpartition m, (B*(2*D+D^2))*R^(-(m:ℝ))*H^(-(3:ℝ))*Δ := by
      apply Finset.sum_le_sum
      intro p _
      let r := p.length
      let q1 := iteratedFDeriv ℝ r K (f x)
      let q2 := iteratedFDeriv ℝ r K (y x)
      let g1 := fun i : Fin p.length=>iteratedFDerivWithin ℝ (p.partSize i) f S x
      let g2 := fun i : Fin p.length=>iteratedFDerivWithin ℝ (p.partSize i) y S x
      have hr : 1 ≤ r := p.length_pos (by omega)
      have hrm : r ≤ m := p.length_le
      have hr2 : r ≤ 2 := hrm.trans hm
      have hri (i : Fin p.length) : 1 ≤ p.partSize i := p.partSize_pos i
      have hrj (i : Fin p.length) : p.partSize i ≤ 2 := (p.partSize_le i).trans hm
      have hg1 : ‖g1‖ ≤ D*R⁻¹ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i=>
        (hfs _ (hri i) (hrj i)).trans (mul_le_mul_of_nonneg_left (hsmall _ (hri i) (hrj i)) (by positivity))
      have hg2 : ‖g2‖ ≤ D*R⁻¹ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i=>
        (hys' _ (hri i) (hrj i)).trans (mul_le_mul_of_nonneg_left (hsmall _ (hri i) (hrj i)) (by positivity))
      have hgd : ‖g1-g2‖ ≤ Δ := (pi_norm_le_iff_of_nonneg hΔ).mpr fun i=>hinner_diff _ (hri i) (hrj i)
      have hprod : ∏ i,‖g2 i‖  ≤  D^r*R^((r:ℝ)-m) := by
        rw [←fp_prod_scale p hR]
        exact Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>hys' _ (hri i) (hrj i))
      have hmaxpow : max ‖g1‖ ‖g2‖ ^ (r-1) ≤ D*R⁻¹ := by
        have hh : 1 ≤ D*R⁻¹ := by rw [←div_eq_mul_inv,le_div_iff₀ hR,one_mul]; linarith
        rcases (show r=1∨r=2 by omega) with h|h
        · rw [h]; norm_num; exact hh
        · rw [h]; norm_num; exact ⟨hg1,hg2⟩
      have hq1 := hout r hr hr2
      have hq2 := hdif r hr2
      have ht1 : ‖q1‖*(r:ℝ)*max ‖g1‖ ‖g2‖ ^ (r-1)*‖g1-g2‖  ≤ 
          (B*(2*D))*R^(-(m:ℝ))*H^(-(3:ℝ))*Δ := by
        calc
          _  ≤  (B*R^((1:ℝ)-r)*H^(-(3:ℝ)))*2*(D*R⁻¹)*Δ := by gcongr; exact_mod_cast hr2
          _ = (B*(2*D))*R^(-(r:ℝ))*H^(-(3:ℝ))*Δ := by
            rw [←Real.rpow_neg_one]
            calc _ = (B*(2*D))*(R^((1:ℝ)-r)*R^(-1:ℝ))*H^(-(3:ℝ))*Δ := by ring
                 _ = _ := by rw [←Real.rpow_add hR]; congr 3 <;> ring
          _  ≤  _ := by
            have hh : R^(-(r:ℝ)) ≤ R^(-(m:ℝ)) := Real.rpow_le_rpow_of_exponent_ge hR hR1 (neg_le_neg (by exact_mod_cast hrm))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)) hΔ
      have ht2 : ‖q1-q2‖ * ∏ i,‖g2 i‖  ≤ 
          (B*D^2)*R^(-(m:ℝ))*H^(-(3:ℝ))*Δ := by
        calc
          _  ≤  (B*R^(-(r:ℝ))*H^(-(3:ℝ))*Δ)*(D^r*R^((r:ℝ)-m)) := by gcongr
          _ = (B*D^r)*R^(-(m:ℝ))*H^(-(3:ℝ))*Δ := by
            calc _ = (B*D^r)*(R^(-(r:ℝ))*R^((r:ℝ)-m))*H^(-(3:ℝ))*Δ := by ring
                 _ = _ := by rw [←Real.rpow_add hR]; congr 3 <;> ring
          _  ≤  _ := by
            have h1D : 1≤D := by linarith
            gcongr
      have hpart := p.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le q1 q2 g1 g2
      have he : ‖(ftaylorSeriesWithin ℝ K univ (f x)).compAlongOrderedFinpartition (ftaylorSeriesWithin ℝ f S x) p -
          (ftaylorSeriesWithin ℝ K univ (y x)).compAlongOrderedFinpartition (ftaylorSeriesWithin ℝ y S x) p‖ =
          ‖p.compAlongOrderedFinpartition q1 g1 - p.compAlongOrderedFinpartition q2 g2‖ := by
        simp [FormalMultilinearSeries.compAlongOrderedFinpartition,ftaylorSeriesWithin,iteratedFDerivWithin_univ,q1,q2,g1,g2,r]
      rw [he]
      exact hpart.trans ((add_le_add ht1 ht2).trans_eq (by ring))
    _ = (Fintype.card (OrderedFinpartition m):ℝ)*(B*(2*D+D^2))*R^(-(m:ℝ))*H^(-(3:ℝ))*Δ := by
      simp [Finset.sum_const,nsmul_eq_mul]; ring
    _  ≤  _ := by
      change _  ≤  (P:ℝ)*B*(2*D+D^2)*R^(-(m:ℝ))*H^(-(3:ℝ))*Δ
      have hcard : Fintype.card (OrderedFinpartition m) ≤ P := by
        rcases (show m=1∨m=2 by omega) with rfl|rfl
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      calc
        _  ≤  (P:ℝ)*(B*(2*D+D^2))*R^(-(m:ℝ))*H^(-(3:ℝ))*Δ := by gcongr
        _ = _ := by ring

end ChaosF.Proofs
