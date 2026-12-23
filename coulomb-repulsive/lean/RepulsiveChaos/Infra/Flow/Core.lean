module

public import RepulsiveChaos.Infra.Flow.Defs

public import RepulsiveChaos.Setting.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Order.Lattice

/-! Bounded core force and its globally Lipschitz linear continuation. -/

@[expose] public section
namespace RepulsiveChaos

open Set Filter Topology InnerProductSpace
open scoped NNReal

private theorem neg_rpow_lipschitz {a p : ℝ} (ha : 0 < a) (hp : p ≤ 0) :
    ∃ L : NNReal, LipschitzOnWith L (fun r : ℝ => r ^ p) (Ici a) := by
  let L := (|p| * a ^ (p-1)).toNNReal
  refine ⟨L, Convex.lipschitzOnWith_of_nnNorm_deriv_le ?_ ?_ (convex_Ici a)⟩
  · intro x hx
    exact (Real.hasDerivAt_rpow_const (p:=p) (Or.inl (ha.trans_le hx).ne')).differentiableAt
  · intro x hx
    have hx0 := ha.trans_le hx
    rw [(Real.hasDerivAt_rpow_const (p:=p) (Or.inl hx0.ne')).deriv]
    apply NNReal.coe_le_coe.mp
    change ‖p*x^(p-1)‖ ≤ (L:ℝ)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    dsimp [L]
    rw [max_eq_left (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx (by linarith)) (abs_nonneg p)

private noncomputable def radialUnit (ε : ℝ) (x : Pos) : Pos :=
  (max ε ‖x‖)⁻¹ • x

private theorem radialUnit_bound {ε : ℝ} (hε : 0 < ε) (x : Pos) : ‖radialUnit ε x‖ ≤ 1 := by
  have hp : 0 < max ε ‖x‖ := hε.trans_le (le_max_left _ _)
  rw [radialUnit,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_eq_div]
  exact (div_le_one hp).mpr (le_max_right _ _)

private theorem radialUnit_lip {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ((2/ε).toNNReal) (radialUnit ε) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (by positivity)]
  let r := max ε ‖x‖
  let s := max ε ‖y‖
  have hr : 0 < r := hε.trans_le (le_max_left _ _)
  have hs : 0 < s := hε.trans_le (le_max_left _ _)
  have hnr : ‖x‖ ≤ r := le_max_right _ _
  have hns : ‖y‖ ≤ s := le_max_right _ _
  have hrε : ε ≤ r := le_max_left _ _
  have hsr : |r-s| ≤ ‖x-y‖ := by
    have hL := (lipschitzWith_one_norm (E:=Pos)).max_const ε
    have h := hL.dist_le_mul x y
    simpa [Real.dist_eq,dist_eq_norm,r,s,max_comm] using h
  have he : radialUnit ε x - radialUnit ε y =
      r⁻¹ • (x-y) + (r⁻¹-s⁻¹) • y := by
    dsimp [radialUnit,r,s]
    module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
  have hInv : |r⁻¹-s⁻¹| = |r-s|/(r*s) := by
    rw [show r⁻¹-s⁻¹ = (s-r)/(r*s) by field_simp,abs_div,abs_of_nonneg (mul_nonneg hr.le hs.le),abs_sub_comm]
  rw [hInv]
  have h1 : |r-s|/(r*s)*‖y‖ ≤ |r-s|/r := calc
    _ ≤ |r-s|/(r*s)*s := mul_le_mul_of_nonneg_left hns (by positivity)
    _ = _ := by field_simp
  have h2 : |r-s|/r ≤ ‖x-y‖/r := div_le_div_of_nonneg_right hsr hr.le
  have h3 : ‖x-y‖/r ≤ ‖x-y‖/ε := div_le_div_of_nonneg_left (norm_nonneg _) hε hrε
  rw [inv_mul_eq_div]
  calc _ ≤ ‖x-y‖/ε + ‖x-y‖/ε := add_le_add h3 (h1.trans (h2.trans h3))
       _ = _ := by ring

private noncomputable def coreCoeff (ε σ η : ℝ) (x : Pos) : ℝ :=
  ε ^ (-2:ℝ) * (min ε (max η ‖x‖) / ε) ^ (-σ) * (max ε ‖x‖ / ε) ^ (-2:ℝ)

private theorem coeff_eq_continued {ε σ η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε) (x : Pos) :
    continuedForce ε σ η x = coreCoeff ε σ η x • radialUnit ε x := by
  rw [coreCoeff,radialUnit,smul_smul]
  by_cases h : ‖x‖ < η
  · rw [continuedForce,if_pos h,max_eq_left h.le,min_eq_right hηε,max_eq_left (h.le.trans hηε),div_self hε.ne',Real.one_rpow,mul_one]
    congr 1
    have he : ε ^ (-2:ℝ) * ε⁻¹ = ε^(-3:ℝ) := by
      rw [← Real.rpow_neg_one,← Real.rpow_add hε]
      congr 1 <;> norm_num
    rw [mul_right_comm,he]
  · push_neg at h
    have hx : x ≠ 0 := norm_pos_iff.mp (hη.trans_le h)
    rw [continuedForce,if_neg (not_lt.mpr h),coreForce,if_neg hx,max_eq_right h]
    by_cases he : ε ≤ ‖x‖
    · rw [if_pos he,min_eq_left he,max_eq_right he,div_self hε.ne',Real.one_rpow,mul_one,
        CoulombCutoff.coulombKernel,one_mul,Real.div_rpow (norm_nonneg _) hε.le]
      congr 1
      rw [show ε ^ (-2:ℝ) * (‖x‖ ^ (-2:ℝ) / ε ^ (-2:ℝ)) = ‖x‖ ^ (-2:ℝ) by field_simp]
      rw [Real.rpow_neg (norm_nonneg _),Real.rpow_two]
      field_simp
    · push_neg at he
      rw [if_neg (not_le.mpr he),min_eq_right he.le,max_eq_left he.le,div_self hε.ne',Real.one_rpow,mul_one]
      congr 1
      have he' : ε ^ (-2:ℝ) * ε⁻¹ = ε^(-3:ℝ) := by
        rw [← Real.rpow_neg_one,← Real.rpow_add hε]
        congr 1 <;> norm_num
      rw [mul_right_comm,he']

private theorem lip_smul_bdd {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → ℝ} {g : X → E} {Lf Lg Bf Bg : NNReal}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (hbf : ∀ x, ‖f x‖ ≤ Bf) (hbg : ∀ x, ‖g x‖ ≤ Bg) :
    LipschitzWith (Bf*Lg + Lf*Bg) (fun x => f x • g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm]
  have he : f x • g x-f y • g y = f x • (g x-g y)+(f x-f y) • g y := by module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,NNReal.coe_add,NNReal.coe_mul]
  have hg' := hg.dist_le_mul x y
  rw [dist_eq_norm] at hg'
  have hf' := hf.dist_le_mul x y
  rw [dist_eq_norm] at hf'
  have h1 := mul_le_mul (hbf x) hg' (norm_nonneg _) Bf.2
  have h2 := mul_le_mul hf' (hbg y) (norm_nonneg _) (by positivity : 0 ≤ (Lf:ℝ)*dist x y)
  calc _ ≤ (Bf:ℝ)*((Lg:ℝ)*dist x y)+((Lf:ℝ)*dist x y)*(Bg:ℝ) := add_le_add h1 h2
       _ = _ := by ring

private theorem coreCoeff_lip {ε σ η : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hη : 0 < η) (hηε : η ≤ ε) :
    ∃ L B : NNReal, LipschitzWith L (coreCoeff ε σ η) ∧ ∀ x, ‖coreCoeff ε σ η x‖ ≤ B := by
  let u : Pos → ℝ := fun x => min ε (max η ‖x‖)/ε
  let v : Pos → ℝ := fun x => max ε ‖x‖/ε
  have hu : ∀ x, η/ε ≤ u x := fun x => div_le_div_of_nonneg_right (le_min hηε (le_max_left _ _)) hε.le
  have hv : ∀ x, 1 ≤ v x := fun x => (le_div_iff₀ hε).mpr (by simpa using le_max_left ε ‖x‖)
  have hnorm : LipschitzWith 1 (norm : Pos → ℝ) := lipschitzWith_one_norm
  have hclamp : LipschitzWith 1 (fun x : Pos => min ε (max η ‖x‖)) := by
    simpa only [min_comm,max_comm] using (hnorm.max_const η).min_const ε
  have hmax : LipschitzWith 1 (fun x : Pos => max ε ‖x‖) := by simpa only [max_comm] using hnorm.max_const ε
  have hLipU : LipschitzWith (ε⁻¹.toNNReal) u := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    dsimp [u]
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hε,max_eq_left (inv_nonneg.mpr hε.le)]
    have hh := hclamp.dist_le_mul x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at hh
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hε.le)
  have hLipV : LipschitzWith (ε⁻¹.toNNReal) v := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    dsimp [v]
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hε,max_eq_left (inv_nonneg.mpr hε.le)]
    have hh := hmax.dist_le_mul x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at hh
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hε.le)
  obtain ⟨Lu,hLu⟩ := neg_rpow_lipschitz (div_pos hη hε) (neg_nonpos.mpr hσ.le)
  obtain ⟨Lv,hLv⟩ := neg_rpow_lipschitz (show (0:ℝ)<1 by norm_num) (show (-2:ℝ)≤0 by norm_num)
  have hu' : LipschitzWith (Lu*ε⁻¹.toNNReal) (fun x => (u x)^(-σ)) :=
    by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      calc _ ≤ (Lu:ℝ)*dist (u x) (u y) := hLu.dist_le_mul (u x) (hu x) (u y) (hu y)
           _ ≤ (Lu:ℝ)*((ε⁻¹.toNNReal:NNReal):ℝ)*dist x y := by
             rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hLipU.dist_le_mul x y) Lu.2
           _ = _ := rfl
  have hv' : LipschitzWith (Lv*ε⁻¹.toNNReal) (fun x => (v x)^(-2:ℝ)) :=
    by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      calc _ ≤ (Lv:ℝ)*dist (v x) (v y) := hLv.dist_le_mul (v x) (hv x) (v y) (hv y)
           _ ≤ (Lv:ℝ)*((ε⁻¹.toNNReal:NNReal):ℝ)*dist x y := by
             rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hLipV.dist_le_mul x y) Lv.2
           _ = _ := rfl
  have hbu : ∀ x, ‖(u x)^(-σ)‖ ≤ ((η/ε)^(-σ)).toNNReal := by
    intro x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ((div_pos hη hε).le.trans (hu x)) _),Real.coe_toNNReal _ (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (div_pos hη hε) (hu x) (neg_nonpos.mpr hσ.le)
  have hbv : ∀ x, ‖(v x)^(-2:ℝ)‖ ≤ (1:NNReal) := by
    intro x
    rw [NNReal.coe_one,Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hv x)) _)]
    simpa using Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<1 by norm_num) (hv x) (show (-2:ℝ)≤0 by norm_num)
  have hl := lip_smul_bdd hu' hv' hbu hbv
  have hL : LipschitzWith _ (fun x => (u x)^(-σ)*(v x)^(-2:ℝ)) := hl
  let B : NNReal := ((η/ε)^(-σ)).toNNReal
  have hB : ∀ x, ‖(u x)^(-σ)*(v x)^(-2:ℝ)‖ ≤ B := by
    intro x
    rw [norm_mul]
    exact (mul_le_mul (hbu x) (hbv x) (norm_nonneg _) B.2).trans (by simp [B])
  have hconst : LipschitzWith 0 (fun _ : Pos => ε^(-2:ℝ)) := LipschitzWith.const _
  have hA : ∀ x : Pos, ‖ε^(-2:ℝ)‖ ≤ ‖ε^(-2:ℝ)‖₊ := fun _ => le_rfl
  have hl2 := lip_smul_bdd hconst hL hA hB
  refine ⟨‖ε^(-2:ℝ)‖₊ * ((((η/ε)^(-σ)).toNNReal)*(Lv*ε⁻¹.toNNReal)+Lu*ε⁻¹.toNNReal*1)+0*B,‖ε^(-2:ℝ)‖₊*B,?_,?_⟩
  · convert hl2 using 1
    funext x
    dsimp [coreCoeff,u,v]
    change _ = ε^(-2:ℝ) * ((min ε (max η ‖x‖)/ε)^(-σ)*(max ε ‖x‖/ε)^(-2:ℝ))
    ring
  · intro x
    change ‖ε^(-2:ℝ)*(u x)^(-σ)*(v x)^(-2:ℝ)‖ ≤ ‖ε^(-2:ℝ)‖ * (B:ℝ)
    rw [mul_assoc,norm_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

private theorem core_inner_norm {ε σ : ℝ} (hε : 0 < ε) (hσ' : σ < 1) {x : Pos} (hx : ‖x‖ < ε) :
    ‖coreForce ε σ x‖ = ε^(-2:ℝ)*(‖x‖/ε)^(1-σ) := by
  by_cases h : x = 0
  · subst h
    simp [coreForce,Real.zero_rpow (show 1-σ ≠ 0 by linarith)]
  have hn := norm_pos_iff.mpr h
  rw [coreForce,if_neg h,if_neg (not_le.mpr hx),norm_smul,Real.norm_of_nonneg (by positivity)]
  have he : ε^(-3:ℝ)*ε = ε^(-2:ℝ) := by
    calc ε^(-3:ℝ)*ε = ε^(-3:ℝ)*ε^(1:ℝ) := by rw [Real.rpow_one]
         _ = _ := by rw [← Real.rpow_add hε]; norm_num
  calc
    _ = ε^(-3:ℝ)*ε*((‖x‖/ε)^(-σ)*(‖x‖/ε)) := by field_simp
    _ = _ := by
      rw [he]
      congr 1
      calc _ = (‖x‖/ε)^(-σ)*(‖x‖/ε)^(1:ℝ) := by rw [Real.rpow_one]
           _ = _ := by rw [← Real.rpow_add (div_pos hn hε)]; congr 1 <;> ring

private theorem core_norm_bound {ε σ : ℝ} (hε : 0 < ε) (hσ' : σ < 1) (x : Pos) :
    ‖coreForce ε σ x‖ ≤ ε^(-2:ℝ) := by
  by_cases hx : ‖x‖ < ε
  · rw [core_inner_norm hε hσ' hx]
    have hh := Real.rpow_le_rpow (div_nonneg (norm_nonneg x) hε.le)
      ((div_le_one hε).mpr hx.le) (show 0 ≤ 1-σ by linarith)
    simp only [Real.one_rpow] at hh
    simpa using mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hε.le (-2))
  · push_neg at hx
    have hn := hε.trans_le hx
    rw [coreForce,if_neg (norm_pos_iff.mp hn),if_pos hx,CoulombCutoff.coulombKernel,one_mul,norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have he : (‖x‖^3)⁻¹ * ‖x‖ = ‖x‖ ^ (-2:ℝ) := by
      rw [Real.rpow_neg hn.le,Real.rpow_two]
      field_simp
    rw [he]
    exact Real.rpow_le_rpow_of_nonpos hε hx (by norm_num)

/-- The continued force is globally Lipschitz, uniformly bounded, and agrees with the core away from eta. -/
theorem continuedForce_bound_proof {ε σ η : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1)
    (hη : 0 < η) (hηε : η ≤ ε) :
    (∃ L : NNReal, LipschitzWith L (continuedForce ε σ η)) ∧
    (∀ x, ‖continuedForce ε σ η x‖ ≤ ε ^ (-2 : ℝ)) ∧
    (∀ x, η ≤ ‖x‖ → continuedForce ε σ η x = coreForce ε σ x) := by
  obtain ⟨L,B,hL,hB⟩ := coreCoeff_lip hε hσ hη hηε
  have hLip := lip_smul_bdd (Bg:=1) hL (radialUnit_lip hε) hB (fun x => by
    simpa only [NNReal.coe_one] using radialUnit_bound hε x)
  refine ⟨⟨_,by simpa only [← coeff_eq_continued hε hη hηε] using hLip⟩,fun x => ?_,fun x hx => ?_⟩
  · by_cases hx : ‖x‖ < η
    · rw [continuedForce,if_pos hx,norm_smul,Real.norm_of_nonneg (by positivity)]
      have h1 : ε^(-3:ℝ)*(η/ε)^(-σ)*η = ε^(-2:ℝ)*(η/ε)^(1-σ) := by
        have he : ε^(-3:ℝ)*ε = ε^(-2:ℝ) := by
          calc ε^(-3:ℝ)*ε = ε^(-3:ℝ)*ε^(1:ℝ) := by rw [Real.rpow_one]
               _ = _ := by rw [← Real.rpow_add hε]; norm_num
        calc _ = ε^(-3:ℝ)*ε*((η/ε)^(-σ)*(η/ε)) := by field_simp
             _ = _ := by
               rw [he]
               congr 1
               calc _ = (η/ε)^(-σ)*(η/ε)^(1:ℝ) := by rw [Real.rpow_one]
                    _ = _ := by rw [← Real.rpow_add (div_pos hη hε)]; congr 1 <;> ring
      calc _ ≤ ε^(-3:ℝ)*(η/ε)^(-σ)*η := mul_le_mul_of_nonneg_left hx.le (by positivity)
           _ = ε^(-2:ℝ)*(η/ε)^(1-σ) := h1
           _ ≤ _ := by
              have h := Real.rpow_le_rpow (div_nonneg hη.le hε.le)
                ((div_le_one hε).mpr hηε) (show 0 ≤ 1-σ by linarith)
              simp only [Real.one_rpow] at h
              simpa using mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hε.le (-2))
    · rw [continuedForce,if_neg hx]
      exact core_norm_bound hε hσ' x
  · rw [continuedForce,if_neg (not_lt.mpr hx)]

/-- The core is continuous, including zero, and uniformly bounded. -/
theorem coreForce_bound_proof {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) :
    Continuous (coreForce ε σ) ∧ ∀ x, ‖coreForce ε σ x‖ ≤ ε ^ (-2 : ℝ) := by
  refine ⟨continuous_iff_continuousAt.mpr fun x => ?_,core_norm_bound hε hσ'⟩
  by_cases hx : x = 0
  · subst hx
    change Tendsto (coreForce ε σ) (𝓝 0) (𝓝 (coreForce ε σ 0))
    rw [show coreForce ε σ 0 = 0 by simp [coreForce],tendsto_zero_iff_norm_tendsto_zero]
    have hc : Continuous (fun x : Pos => ε^(-2:ℝ)*(‖x‖/ε)^(1-σ)) :=
      continuous_const.mul ((continuous_norm.div_const ε).rpow_const fun _ => Or.inr (by linarith))
    have h := hc.continuousAt (x:= (0:Pos))
    have hz : ε^(-2:ℝ)*(‖(0:Pos)‖/ε)^(1-σ) = 0 := by simp [Real.zero_rpow (show 1-σ ≠ 0 by linarith)]
    rw [ContinuousAt,hz] at h
    apply h.congr'
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖(0:Pos)‖ < ε by simpa))] with y hy
    exact (core_inner_norm hε hσ' hy).symm
  · let η := min (‖x‖/2) ε
    have hη : 0 < η := lt_min (by have := norm_pos_iff.mpr hx; positivity) hε
    have hηε : η ≤ ε := min_le_right _ _
    have hηx : η < ‖x‖ := (min_le_left _ _).trans_lt (by have := norm_pos_iff.mpr hx; linarith)
    obtain ⟨⟨L,hL⟩,_,ha⟩ := continuedForce_bound_proof hε hσ hσ' hη hηε
    apply hL.continuous.continuousAt.congr
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hηx)] with y hy
    exact ha y hy.le

/-- A secant bound when both arguments avoid the origin. -/
theorem coreForce_secant_proof {ε σ η : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1)
    (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Pos, η ≤ ‖x‖ → η ≤ ‖y‖ →
      ‖coreForce ε σ x - coreForce ε σ y‖ ≤ L * ‖x-y‖ := by
  obtain ⟨⟨L,hL⟩,_,ha⟩ := continuedForce_bound_proof hε hσ hσ' (lt_min hη hε) (min_le_right η ε)
  refine ⟨L,L.2,fun x y hx hy => ?_⟩
  rw [← ha x ((min_le_left _ _).trans hx),← ha y ((min_le_left _ _).trans hy)]
  exact hL.norm_sub_le x y

private theorem norm_rpow_deriv_off (x : Pos) (p : ℝ) (hx : x ≠ 0) :
    HasFDerivAt (fun x : Pos => ‖x‖^p) ((p * ‖x‖^(p-2)) • innerSL ℝ x) x := by
  apply HasStrictFDerivAt.hasFDerivAt
  convert (hasStrictFDerivAt_norm_sq x).rpow_const (p := p/2) (by simp [hx]) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

private theorem radial_deriv {x : Pos} (hx : x ≠ 0) (p c : ℝ) :
    HasFDerivAt (fun y : Pos => (c*‖y‖^p) • y)
      ((c*‖x‖^p) • ContinuousLinearMap.id ℝ Pos +
        ((c*p*‖x‖^(p-2)) • innerSL ℝ x).smulRight x) x := by
  have h := (norm_rpow_deriv_off x p hx).const_mul c
  have hh := h.smul (hasFDerivAt_id x)
  convert hh using 1
  · rfl
  · congr 2
    simp [smul_smul,mul_assoc]

/-- The derivative on the inner smooth region. -/
theorem core_inner_derivative_proof {ε σ : ℝ} (hε : 0 < ε) (x : Pos)
    (hx : 0 < ‖x‖) (hxε : ‖x‖ < ε) :
    DifferentiableAt ℝ (coreForce ε σ) x ∧
      ∀ v : Pos, fderiv ℝ (coreForce ε σ) x v =
      (ε^(-3:ℝ)*(‖x‖/ε)^(-σ)) •
        (v - (σ * inner ℝ x v / ‖x‖^2) • x) := by
  let c := ε^(-3:ℝ)/ε^(-σ)
  have he : coreForce ε σ =ᶠ[𝓝 x] fun y => (c*‖y‖^(-σ)) • y := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx),
      continuous_norm.continuousAt.eventually (gt_mem_nhds hxε)] with y hpos hlt
    rw [coreForce,if_neg (norm_pos_iff.mp hpos),if_neg (not_le.mpr hlt),Real.div_rpow hpos.le hε.le]
    dsimp [c]
    congr 1; ring
  have hd := (radial_deriv (norm_pos_iff.mp hx) (-σ) c).congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt,fun v => ?_⟩
  rw [hd.fderiv]
  change (c*‖x‖^(-σ)) • v + (c * -σ * ‖x‖^(-σ-2) * inner ℝ x v) • x = _
  rw [smul_sub,smul_smul]
  rw [Real.div_rpow hx.le hε.le]
  have hp : ‖x‖^(-σ-2:ℝ) = ‖x‖^(-σ:ℝ)/‖x‖^2 := by
    rw [Real.rpow_sub hx,Real.rpow_two]
  rw [hp]
  dsimp [c]
  module

/-- The derivative on the exterior smooth region. -/
theorem core_outer_derivative_proof {ε σ : ℝ} (hε : 0 < ε) (x : Pos) (hx : ε < ‖x‖) :
    DifferentiableAt ℝ (coreForce ε σ) x ∧
      ∀ v : Pos, fderiv ℝ (coreForce ε σ) x v =
      (‖x‖^(-3:ℝ)) • (v - (3 * inner ℝ x v / ‖x‖^2) • x) := by
  have hn := hε.trans hx
  have he : coreForce ε σ =ᶠ[𝓝 x] fun y => (1*‖y‖^(-3:ℝ)) • y := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    rw [coreForce,if_neg (norm_pos_iff.mp (hε.trans hy)),if_pos hy.le,CoulombCutoff.coulombKernel,
      Real.rpow_neg (norm_nonneg _)]
    norm_num
  have hd := (radial_deriv (norm_pos_iff.mp hn) (-3) 1).congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt,fun v => ?_⟩
  rw [hd.fderiv]
  change (1*‖x‖^(-3:ℝ)) • v + (1 * (-3:ℝ) * ‖x‖^((-3:ℝ)-2) * inner ℝ x v) • x = _
  rw [smul_sub,smul_smul]
  simp only [one_mul]
  have hp : ‖x‖^((-3:ℝ)-2) = ‖x‖^(-3:ℝ)/‖x‖^2 := by rw [Real.rpow_sub hn,Real.rpow_two]
  rw [hp]
  module

theorem coreForce_odd_proof (ε σ : ℝ) (x : Pos) :
    coreForce ε σ (-x) = -coreForce ε σ x := by
  unfold coreForce CoulombCutoff.coulombKernel
  simp only [neg_eq_zero,norm_neg]
  split_ifs <;> simp

end RepulsiveChaos
